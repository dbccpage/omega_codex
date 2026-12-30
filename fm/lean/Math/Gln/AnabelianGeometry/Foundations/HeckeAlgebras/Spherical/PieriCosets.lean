import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.Iwasawa
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

theorem integral_uniformizerDiagonal_inv_mul_mul_iff (u : GL (Fin k) K) (s t : Fin k → ℤ) :
    Int O ((pw π s)⁻¹ * u * pw π t) ↔ ∀ a b, IsDivisibleByUniformizerPow O π (u.val a b) (s a - t b) := by
  refine forall₂_congr fun a b => ?_
  rw [diagonalZpow_inv, Units.val_mul, Units.val_mul, diagonalZpow_val, diagonalZpow_val, mul_diagonal, diagonal_mul, IsDivisibleByUniformizerPow, zpow_sub₀ π.ne_zero,
    Pi.neg_apply, _root_.zpow_neg]
  congr! 1
  field_simp
theorem uniformizerDiagonal_conj_mem_integralGeneralLinearSubgroup {u : GL (Fin k) K} (s : Fin k → ℤ) (h : Up u) (i : ∀ a b, IsDivisibleByUniformizerPow O π (u.val a b) (s a - s b)) :
    (pw π s)⁻¹ * u * pw π s ∈ IntegralGeneralLinearSubgroup O k :=
  mem_Kg_of_int_of_valuation_det ((integral_uniformizerDiagonal_inv_mul_mul_iff u s s).2 i) (by rw [Units.val_mul, Units.val_mul, det_units_conj', det_eq_one_of_unipotentUpper h, map_one])
theorem uniformizerDiagonal_zero : pw π (0 : Fin k → ℤ) = 1 := Units.ext (by simp [diagonalZpow_val])
theorem pieriA_cen (g : GL (Fin k) K) : pw π 1 * g = g * pw π 1 :=
  Units.ext (by ext a b; simp [diagonalZpow_val, mul_comm])
theorem pieriA_res (F : Fr O π ψ) (x y : O) :
    IsLocalRing.residue O x = IsLocalRing.residue O y ↔ IsDivisibleByUniformizerPow O π ((x : K) - y) 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
  push_cast
  refine ⟨fun h => by_contra fun q => ?_, fun h => ((Dv_iff_valuation_le_zpow₂ _ _).1 h).trans_lt (by simpa using F.2.1)⟩
  obtain ⟨a, b⟩ := isDivisibleByUniformizerPow_inv_of_not F q
  rw [Dv_iff_valuation_le_zpow₂, sub_self, zpow_zero, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using a))] at b
  exact h.not_ge b
def pieriInversionPairs (I : Finset (Fin k)) : Finset (Fin k × Fin k) := Finset.univ.filter fun x => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I
theorem pieriA_mem {I : Finset (Fin k)} {a b} : (a, b) ∈ pieriInversionPairs I ↔ a < b ∧ a ∈ I ∧ b ∉ I := by simp [pieriInversionPairs]
def pieriA_l (x : κ O) : O := Function.surjInv (IsLocalRing.residue_surjective (R := O)) x
theorem pieriA_lr (x : κ O) : IsLocalRing.residue O (pieriA_l x) = x := Function.surjInv_eq _ x
def pieriA_X {I : Finset (Fin k)} (f : pieriInversionPairs I → κ O) : Matrix (Fin k) (Fin k) K :=
  of fun a b => if h : (a, b) ∈ pieriInversionPairs I then (pieriA_l (f ⟨_, h⟩) : K) else 0
theorem pieriMatrix_apply_eq_zero {I : Finset (Fin k)} (f : pieriInversionPairs I → κ O) {a b} (h : ¬ (a < b ∧ a ∈ I ∧ b ∉ I)) : pieriA_X f a b = 0 :=
  dif_neg (mt pieriA_mem.1 h)
theorem pieriA_X1 {I : Finset (Fin k)} (f : pieriInversionPairs I → κ O) {a b} (h) : pieriA_X f a b = pieriA_l (f ⟨(a, b), h⟩) :=
  dif_pos h
theorem pieriA_Xi {I : Finset (Fin k)} (f : pieriInversionPairs I → κ O) (a b) : pieriA_X f a b ∈ O := by
  simp only [pieriA_X, of_apply]; split_ifs; exacts [Subtype.property _, zero_mem _]
theorem pieriMatrix_mul_pieriMatrix {I : Finset (Fin k)} (f g : pieriInversionPairs I → κ O) : pieriA_X f * pieriA_X g = 0 := by
  ext a b
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : c ∈ I
  · rw [pieriMatrix_apply_eq_zero f (by tauto), zero_mul]
  · rw [pieriMatrix_apply_eq_zero g (by tauto), mul_zero]
def pieriA_n {I : Finset (Fin k)} (f : pieriInversionPairs I → κ O) : GL (Fin k) K := oneAddSqZeroUnit _ (pieriMatrix_mul_pieriMatrix f f)
theorem pieriUnipotent_upperUnitriangular {I : Finset (Fin k)} (f : pieriInversionPairs I → κ O) : Up (pieriA_n f) :=
  unipotentUpper_oneAddSqZeroUnit _ _ fun _ _ l => pieriMatrix_apply_eq_zero f fun q => l.not_gt q.1
theorem pieriUnipotent_mem_integralGeneralLinearSubgroup {I : Finset (Fin k)} (f : pieriInversionPairs I → κ O) : pieriA_n f ∈ IntegralGeneralLinearSubgroup O k := oneAddSqZeroUnit_mem_maximalCompact _ _ (pieriA_Xi f)
abbrev pieriA_i (I : Finset (Fin k)) : Fin k → ℤ := fun i => if i ∈ I then 1 else 0
theorem integral_uniformizerDiagonal_iff_nonneg (F : Fr O π ψ) {a : Fin k → ℤ} : Int O (pw π a) ↔ 0 ≤ a := by
  refine ⟨fun h i => (zpow_divisible_iff_le F).1 (isDivisibleByUniformizerPow_zero_iff_mem.2 (by simpa [diagonalZpow_val] using h i i)), fun h i j => ?_⟩
  rw [diagonalZpow_val, diagonal_apply]; split_ifs
  exacts [isDivisibleByUniformizerPow_zero_iff_mem.1 ((zpow_divisible_iff_le F).2 (h i)), zero_mem _]
theorem pieriA_one (F : Fr O π ψ) {n : ℤ} : IsDivisibleByUniformizerPow O π 1 n ↔ n ≤ 0 := by rw [← zpow_zero (π : K), zpow_divisible_iff_le F]
theorem pieriA_surj (F : Fr O π ψ) (c : GL (Fin k) K) (h1 : Int O c) (h2 : Int O (pw π 1 * c⁻¹)) :
    ∃ (I : Finset (Fin k)) (f : pieriInversionPairs I → κ O), (pieriA_n f * pw π (pieriA_i I))⁻¹ * c ∈ IntegralGeneralLinearSubgroup O k := by
  obtain ⟨n, b, h, hh, un, rfl⟩ := (iwasawa_holds K O π Om ψ k F c).1
  have a1 := (integral_uniformizerDiagonal_inv_mul_mul_iff (O := O) (π := π) n 0 b).1 (by
    simpa [uniformizerDiagonal_zero] using integral_matrix_mul h1 (int_of_mem_Kg (inv_mem hh)))
  have a2 := (integral_uniformizerDiagonal_inv_mul_mul_iff (O := O) (π := π) n⁻¹ b 1).1 (by
    convert integral_matrix_mul (int_of_mem_Kg hh) h2 using 1
    rw [pieriA_cen]; group)
  have ui := upperTriangular_inv₄ un
  obtain ⟨I, rfl⟩ : ∃ I, b = pieriA_i I := ⟨Finset.univ.filter (b · = 1), funext fun i => by
    have p := a1 i i
    have q := a2 i i
    rw [(upperUnitriangular_iff_blockTriangular.1 un).2, pieriA_one F] at p
    rw [(upperUnitriangular_iff_blockTriangular.1 ui).2, pieriA_one F] at q
    simp only [pieriA_i, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, Pi.one_apply] at *
    split_ifs <;> omega⟩
  let M : Matrix (Fin k) (Fin k) K := of fun a b => if a ∈ I then n⁻¹.val a b else (1 : Matrix _ _ K) a b
  have m1 : ∀ a b, b ≤ a → M a b = if a = b then 1 else 0 := fun a b l => by
    simp only [M, of_apply, ui a b l, one_apply, ite_self]
  let D := GeneralLinearGroup.mkOfDetNeZero M (by
    rw [det_of_upperTriangular fun a b l => by rw [m1 a b (le_of_lt l), if_neg (show a ≠ b from ne_of_gt l)]]
    simp [m1])
  have Dv' : D.val = M := rfl
  have uD : Up D := m1
  have kD : Int O D⁻¹ := int_of_mem_Kg (inv_mem (mem_maximalCompact_of_unipotentUpper_of_integral uD fun a b => by
    simp only [Dv', M, of_apply]
    split_ifs with q
    exacts [(isDivisibleByUniformizerPow_zero_iff_mem (π := π)).1 (by simpa [q, pieriA_i] using a2 a b), one_apply_mem_valuationSubring _ _]))
  have r1 : ∀ (g : GL (Fin k) K) a b, (D * g).val a b = if a ∈ I then (n⁻¹ * g).val a b else g.val a b := fun g a b => by
    simp only [Units.val_mul, mul_apply, Dv', M, of_apply]
    split_ifs
    · rfl
    · rw [← mul_apply, one_mul]
  let f : pieriInversionPairs I → κ O := fun x => IsLocalRing.residue O ⟨_, kD x.1.1 x.1.2⟩
  have xd : pieriA_X f * D⁻¹.val = pieriA_X f := by
    conv_rhs => rw [← mul_one (pieriA_X f)]
    ext a b
    rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases q : c ∈ I
    · simp [pieriMatrix_apply_eq_zero f (a := a) (b := c) (by tauto)]
    · have := r1 D⁻¹ c b
      rw [if_neg q, mul_inv_cancel] at this
      rw [← this, Units.val_one]
  have k1 := uniformizerDiagonal_conj_mem_integralGeneralLinearSubgroup (O := O) (π := π) (pieriA_i I) (unipotentUpper_mul uD un) fun a b => by
    rw [r1]
    split_ifs with q
    · rw [inv_mul_cancel, Units.val_one, one_apply]
      split_ifs with t
      exacts [(pieriA_one F).2 (by simp [pieriA_i, ← t, q]), isDivisibleByUniformizerPow_zero_left _]
    · simpa [q] using a1 a b
  have u2 := unipotentUpper_mul (upperTriangular_inv₄ (pieriUnipotent_upperUnitriangular f)) (upperTriangular_inv₄ uD)
  have k2 := uniformizerDiagonal_conj_mem_integralGeneralLinearSubgroup (O := O) (π := π) (pieriA_i I) u2 fun a b => by
    by_cases q : a ∈ I ∧ b ∉ I
    · rcases lt_or_ge a b with l | l
      · rw [Units.val_mul, pieriA_n, oneAddSqZeroUnit_inv_val, sub_mul, one_mul, xd, Matrix.sub_apply, pieriA_X1 f (pieriA_mem.2 ⟨l, q⟩)]
        simp only [pieriA_i, q.1, q.2, if_true, if_false, sub_zero]
        exact (pieriA_res F ⟨_, kD a b⟩ _).1 (pieriA_lr _).symm
      · rw [u2 a b l, if_neg (by rintro rfl; tauto)]; exact isDivisibleByUniformizerPow_zero_left _
    · refine isDivisibleByUniformizerPow_mono F (isDivisibleByUniformizerPow_zero_iff_mem.2 (integral_matrix_mul (int_of_mem_Kg (inv_mem (pieriUnipotent_mem_integralGeneralLinearSubgroup f))) kD a b)) ?_
      simp only [pieriA_i]
      split_ifs <;> first | omega | tauto
  refine ⟨I, f, ?_⟩
  convert mul_mem (mul_mem k2 k1) hh using 1
  group
theorem pieriA_inj (F : Fr O π ψ) (x y : (I : Finset (Fin k)) × (pieriInversionPairs I → κ O))
    (h : (pieriA_n x.2 * pw π (pieriA_i x.1))⁻¹ * (pieriA_n y.2 * pw π (pieriA_i y.1)) ∈ IntegralGeneralLinearSubgroup O k) : x = y := by
  obtain ⟨I, f⟩ := x
  obtain ⟨J, g⟩ := y
  have a1 := (integral_uniformizerDiagonal_inv_mul_mul_iff (O := O) (π := π) ((pieriA_n f)⁻¹ * pieriA_n g) (pieriA_i I) (pieriA_i J)).1 (by
    convert int_of_mem_Kg h using 1; group)
  have a2 := (integral_uniformizerDiagonal_inv_mul_mul_iff (O := O) (π := π) ((pieriA_n g)⁻¹ * pieriA_n f) (pieriA_i J) (pieriA_i I)).1 (by
    convert int_of_mem_Kg (inv_mem h) using 1; group)
  obtain rfl : I = J := by
    ext i
    have p := a1 i i
    have q := a2 i i
    rw [(upperUnitriangular_iff_blockTriangular.1 (unipotentUpper_mul (upperTriangular_inv₄ (pieriUnipotent_upperUnitriangular _)) (pieriUnipotent_upperUnitriangular _))).2, pieriA_one F] at p q
    simp only [pieriA_i] at p q
    split_ifs at p q <;> first | omega | tauto
  congr 1
  funext ⟨⟨a, b⟩, q⟩
  have q' := pieriA_mem.1 q
  have := a1 a b
  rw [Units.val_mul, pieriA_n, pieriA_n, oneAddSqZeroUnit_inv_val, oneAddSqZeroUnit_val, sub_mul, one_mul, mul_add, pieriMatrix_mul_pieriMatrix, mul_one, add_zero,
    Matrix.sub_apply, Matrix.add_apply, one_apply_ne q'.1.ne, zero_add, pieriA_X1 f q, pieriA_X1 g q] at this
  simp only [pieriA_i, q'.2.1, q'.2.2, if_true, if_false, sub_zero] at this
  rw [← pieriA_res F, pieriA_lr, pieriA_lr] at this
  exact this.symm
end PadicSections.G.FunctionFieldLanglands.Lo
