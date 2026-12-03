import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

-- uses note #1045597 by @gabriellignelli
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n lower upper
  interval_cases n
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inl ((isPrimePow_nat_iff 4).2 ⟨2, 2, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
  · exact Or.inl ((isPrimePow_nat_iff 8).2 ⟨2, 3, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff 9).2 ⟨3, 2, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (Nat.Prime.isPrimePow (by norm_num))
