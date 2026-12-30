import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.PieriCosets
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

theorem pieri_len {c h h' : GL (Fin k) K} {n : ℕ} (a : Len O π c n) (b : h ∈ IntegralGeneralLinearSubgroup O k) (b' : h' ∈ IntegralGeneralLinearSubgroup O k) : Len O π (h * c * h') n :=
  ⟨integral_matrix_mul (integral_matrix_mul (int_of_mem_Kg b) a.1) (int_of_mem_Kg b'), by
    simp only [Units.val_mul, det_mul, map_mul, valuation_det_eq_one_of_mem_maximalCompact b, valuation_det_eq_one_of_mem_maximalCompact b', a.2, one_mul, mul_one]⟩
theorem pieri_tt {c h h' : GL (Fin k) K} (a : Int O (pw π 1 * c⁻¹)) (b : h ∈ IntegralGeneralLinearSubgroup O k) (b' : h' ∈ IntegralGeneralLinearSubgroup O k) :
    Int O (pw π 1 * (h * c * h')⁻¹) := by
  convert integral_matrix_mul (integral_matrix_mul (int_of_mem_Kg (inv_mem b')) a) (int_of_mem_Kg (inv_mem b)) using 1
  rw [← mul_assoc h'⁻¹, ← pieriA_cen]; group
theorem length_uniformizerDiagonal_iff (F : Fr O π ψ) {a : Fin k → ℤ} {n : ℕ} : Len O π (pw π a) n ↔ 0 ≤ a ∧ ∑ i, a i = n := by
  rw [Len, integral_uniformizerDiagonal_iff_nonneg F, det_diagonalZpow, map_zpow₀, ← zpow_natCast, le_antisymm_iff, valuation_uniformizer_zpow_le_zpow_iff₂ F, valuation_uniformizer_zpow_le_zpow_iff₂ F, ← ge_antisymm_iff]
theorem pieri_length_uniformizerDiagonal_indicator_card (F : Fr O π ψ) (I : Finset (Fin k)) :
    Len O π (pw π (pieriA_i I)) I.card ∧ Int O (pw π 1 * (pw π (pieriA_i I))⁻¹) := by
  rw [length_uniformizerDiagonal_iff F, diagonalZpow_inv, ← diagonalZpow_add, integral_uniformizerDiagonal_iff_nonneg F]
  refine ⟨⟨fun i => ?_, by simp [pieriA_i]⟩, fun i => ?_⟩ <;> simp [pieriA_i] <;> split_ifs <;> simp
theorem pieri_out (g : GL (Fin k) K) : ∃ h ∈ IntegralGeneralLinearSubgroup O k, (QuotientGroup.mk g : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k).out = g * h := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (IntegralGeneralLinearSubgroup O k) g
  exact ⟨h, h.2, e⟩
theorem pieri_set (F : Fr O π ψ) [Fintype (κ O)] (j : ℕ) (c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k) :
    (Len O π c.out j ∧ Int O (pw π 1 * c.out⁻¹)) ↔ c ∈ ((Finset.powersetCard j Finset.univ).sigma fun _ => Finset.univ).image
      fun x : (I : Finset (Fin k)) × (pieriInversionPairs I → κ O) => QuotientGroup.mk (pieriA_n x.2 * pw π (pieriA_i x.1)) := by
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨I, f, h⟩ := pieriA_surj F _ a.1 b
    refine ⟨⟨I, f⟩, ?_, by rw [← c.out_eq]; exact QuotientGroup.eq.2 h⟩
    have := (pieri_len (pieri_length_uniformizerDiagonal_indicator_card F I).1 (pieriUnipotent_mem_integralGeneralLinearSubgroup f) h).2
    rw [mul_inv_cancel_left, a.2, ← zpow_natCast, ← zpow_natCast, le_antisymm_iff, valuation_uniformizer_zpow_le_zpow_iff₂ F, valuation_uniformizer_zpow_le_zpow_iff₂ F] at this
    simp only; omega
  · rintro ⟨⟨I, f⟩, rfl, rfl⟩
    obtain ⟨h, hh, e⟩ := pieri_out (O := O) (pieriA_n f * pw π (pieriA_i I))
    rw [e]
    exact ⟨pieri_len (pieri_length_uniformizerDiagonal_indicator_card F I).1 (pieriUnipotent_mem_integralGeneralLinearSubgroup f) hh, pieri_tt (pieri_length_uniformizerDiagonal_indicator_card F I).2 (pieriUnipotent_mem_integralGeneralLinearSubgroup f) hh⟩
theorem pieri_fin (F : Fr O π ψ) (j : ℕ) :
    {c : GL (Fin k) K ⧸ IntegralGeneralLinearSubgroup O k | Len O π c.out j ∧ Int O (pw π 1 * c.out⁻¹)}.Finite := by
  have := F.1
  have := Fintype.ofFinite (κ O)
  simp only [pieri_set F]
  exact Finset.finite_toSet _
theorem pieri_sum (F : Fr O π ψ) [Fintype (κ O)] (j : ℕ) (W : GL (Fin k) K → Om) (R : IsRightIntegralInvariant₄ O W) (g) :
    LocalHeckeOperator₄ O π j W g = ∑ I ∈ Finset.powersetCard j Finset.univ, ∑ f : pieriInversionPairs I → κ O, W (g * (pieriA_n f * pw π (pieriA_i I))) := by
  unfold LocalHeckeOperator₄
  simp only [pieri_set F]
  rw [finsum_mem_finset_eq_sum, Finset.sum_image fun x _ y _ h => pieriA_inj F x y (QuotientGroup.eq.1 h), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨h, hh, e⟩ := pieri_out (O := O) (pieriA_n f * pw π (pieriA_i I))
  rw [e, ← mul_assoc, R _ _ hh]
private theorem cv (a : Fin k → ℤ) (u : GL (Fin k) K) (i j) :
    (pw π a * u * (pw π a)⁻¹).val i j = π ^ (a i - a j) * u.val i j := by
  rw [diagonalZpow_inv, Units.val_mul, Units.val_mul, diagonalZpow_val, diagonalZpow_val, mul_diagonal, diagonal_mul, zpow_sub₀ π.ne_zero,
    Pi.neg_apply, _root_.zpow_neg]
  ring
private theorem cu (a : Fin k → ℤ) {u : GL (Fin k) K} (h : Up u) : Up (pw π a * u * (pw π a)⁻¹) := fun i j l => by
  rw [cv, h i j l]; split_ifs with q <;> simp [q]
theorem pieri_holds : Pieri := by
  intro K _ O π Om _ ψ k F W L R a
  refine ⟨fun h => by_contra fun w => h (Fin.antitone_iff_succ_le.2 fun i => ?_), fun h j => ?_⟩
  · rw [← sub_nonneg, ← zpow_divisible_iff_le F]
    refine isDivisibleByUniformizerPow_of_character_eq_one F fun c hc => ?_
    have ne := (Fin.castSucc_lt_succ (i := i)).ne
    let u := oneAddSqZeroUnit (single i.castSucc i.succ c) (single_mul_single_of_ne _ _ _ _ ne.symm _)
    have uu : Up u := unipotentUpper_oneAddSqZeroUnit _ _ fun a b l => single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; exact l.not_gt Fin.castSucc_lt_succ)
    have uk : u ∈ IntegralGeneralLinearSubgroup O (k + 1) := oneAddSqZeroUnit_mem_maximalCompact _ _ fun a b => by
      rw [single_apply]; split_ifs; exacts [isDivisibleByUniformizerPow_zero_iff_mem.1 hc, zero_mem _]
    have := L _ (pw π a) (cu (π := π) a uu)
    rw [inv_mul_cancel_right, R _ _ uk, eq_comm, mul_eq_right₀ w] at this
    rw [← this, sd, Finset.sum_eq_single i _ (by simp), cv]
    · simp [u, oneAddSqZeroUnit_val, ne]
    · intro j _ hj
      rw [cv]; simp [u, oneAddSqZeroUnit_val, Fin.castSucc_lt_succ.ne, hj.symm]
  · have := F.1
    have := Fintype.ofFinite (κ O)
    rw [pieri_sum F j W R]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => W (pw π (a + pieriA_i I))) fun f _ => ?_]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow,
        Nat.card_eq_fintype_card, pieriInversionPairs]
    · have := L _ (pw π (a + pieriA_i I)) (cu (π := π) a (pieriUnipotent_upperUnitriangular f))
      rw [F.2.2.2.2.1, one_mul] at this
      · rw [← this, diagonalZpow_add]; congr 1; group
      · refine sum_mem fun i _ => ?_
        rw [cv]
        exact mul_mem (isDivisibleByUniformizerPow_zero_iff_mem.1 ((zpow_divisible_iff_le F).2 (sub_nonneg.2 (h Fin.castSucc_lt_succ.le)))) (int_of_mem_Kg (pieriUnipotent_mem_integralGeneralLinearSubgroup f) _ _)
end PadicSections.G.FunctionFieldLanglands.Lo
