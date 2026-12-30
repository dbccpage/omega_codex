import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter Complex
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.RankinSelbergFunctionalEquation₃
open ArtinGalois ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.AutomorphicParameterComparison

theorem quaternion_coe_complex_mul_comm (z w : ℂ) : (z : ℍ[ℝ]) * (w : ℍ[ℝ]) = (w : ℍ[ℝ]) * (z : ℍ[ℝ]) := by
  rw [← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]

theorem ex_mem (z : ℂ) (hz : z ≠ 0) :
    ∃ x : (ℍ[ℝ])ˣ, x.val = (z : ℍ[ℝ]) := by
  refine ⟨Units.mk0 _ ?_, rfl⟩
  intro h
  apply hz
  have h1 := congrArg (fun q : ℍ[ℝ] => (q.re, q.imI)) h
  simp at h1
  exact Complex.ext h1.1 h1.2

variable {F : Type} [Field F] [NumberField F] {τ : F →+* ℂ}

theorem ex_W (z : ℂ) (hz : z ≠ 0) : ∃ x : ArchimedeanLanglandsParameter.W τ, x.1.val = (z : ℍ[ℝ]) := by
  obtain ⟨x, hx⟩ := ex_mem z hz
  refine ⟨⟨x, ?_, ?_⟩, hx⟩
  · refine Subgroup.mem_set_normalizer_iff.2 fun h => ?_
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [Units.val_mul, Units.val_mul, hx, hw, quaternion_coe_complex_mul_comm z w, ← hx, mul_assoc, Units.mul_inv, mul_one]
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have : x * h * x⁻¹ * x = x * h := by group
      have h1 := congrArg Units.val this
      rw [Units.val_mul (x * h * x⁻¹), Units.val_mul x h, hw, hx, quaternion_coe_complex_mul_comm w z, ← hx] at h1
      exact ((Units.mul_right_inj x).1 h1).symm
  · refine Subgroup.mem_centralizer_iff.2 ?_
    rintro h ⟨y, hy⟩
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hy, hx]
    exact quaternion_coe_complex_mul_comm _ _

theorem norm_complex_character_two (l : ℤ) (u : ℂ) : ‖ArchimedeanLanglandsParameter.complexQuasiCharacter l u 2‖ = (2 : ℝ) ^ (2 * u.re) := by
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  norm_num

theorem complex_character_exp_I (l : ℤ) (u : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u (exp I) = exp ((l : ℂ) * I) := by
  have h : ‖exp I‖ = 1 := by simp [Complex.norm_exp]
  simp [ArchimedeanLanglandsParameter.complexQuasiCharacter, h, ← Complex.exp_int_mul]

theorem complex_character_inj_re {l L : ℤ} {u U : ℂ} (h : ∀ z : ℂ, z ≠ 0 → ArchimedeanLanglandsParameter.complexQuasiCharacter l u z = ArchimedeanLanglandsParameter.complexQuasiCharacter L U z) :
    l = L ∧ u.re = U.re := by
  constructor
  · have h1 := h _ (exp_ne_zero I)
    rw [complex_character_exp_I, complex_character_exp_I, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    have h2 := congrArg Complex.im hk
    simp at h2
    by_cases hk0 : k = 0
    · subst hk0
      simp at h2
      exact_mod_cast h2
    · exfalso
      refine irrational_pi.ne_rat (((l - L : ℤ) : ℚ) / (2 * k : ℤ)) ?_
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk0
      push_cast
      rw [eq_div_iff (by simpa using hk')]
      linarith
  · have h1 := congrArg norm (h 2 two_ne_zero)
    rw [norm_complex_character_two, norm_complex_character_two] at h1
    have := (Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).1 h1
    linarith

variable {n : ℕ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)}
  {l : Fin n → ℤ} {u : Fin n → ℂ}

theorem find_wt (hW : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) {L : ℤ} {U : ℂ} {y : Fin n → ℂ} (hy : y ≠ 0)
    (h : ∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = (z : ℍ[ℝ]) → a x y = ArchimedeanLanglandsParameter.complexQuasiCharacter L U z • y) :
    ∃ i, l i = L ∧ (u i).re = U.re := by
  obtain ⟨i, hi⟩ : ∃ i, b.repr y i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (b.ext_elem fun i => by simpa using hc i)
  refine ⟨i, complex_character_inj_re fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := ex_W (τ := τ) z hz
  have h1 : b.repr (a x y) i = ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) z * b.repr y i := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, hW.1 x z _ hx, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
    simp [mul_comm]
  rw [h x z hx] at h1
  simp at h1
  exact ((h1).resolve_right hi).symm

theorem wt_eig {L : ℤ} {U : ℂ} {y : Fin n → ℂ} (hy : y ∈ CompletedLFunctionResults.wt a L U) (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ)
    (hx : x.1.val = (z : ℍ[ℝ])) : a x y = ArchimedeanLanglandsParameter.complexQuasiCharacter L U z • y := by
  simp only [CompletedLFunctionResults.wt, Submodule.mem_iInf] at hy
  exact Module.End.mem_eigenspace_iff.1 (hy x z hx)

theorem exists_complex_exponent_of_weight_ne_bot {P : Multiset (ℤ × ℂ)} (hP : HasComplexParameter₂ a P) {L : ℤ} {U : ℂ} (h : CompletedLFunctionResults.wt a L U ≠ ⊥) :
    ∃ c ∈ P, c.2.re = U.re := by
  obtain ⟨b, l, u, hW, rfl⟩ := hP
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨i, -, hi⟩ := find_wt hW hy0 (wt_eig hy)
  exact ⟨(l i, u i), Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, by simp⟩, hi⟩

theorem exists_real_exponent_of_weight_ne_bot {P : Multiset (SymmetricPowerDeduction.RI × ℝ)} (hP : HasRealParameter₂ a P) {L : ℤ} {U : ℂ} (h : CompletedLFunctionResults.wt a L U ≠ ⊥) :
    ∃ c ∈ P, c.2 = U.re := by
  obtain ⟨b, l, u, e, j, hj, hW, -, rfl⟩ := hP
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨i, -, hi⟩ := find_wt hW hy0 (wt_eig hy)
  suffices H : ∃ i, 0 ≤ l i ∧ (u i).re = U.re by
    obtain ⟨i, h0, hi⟩ := H
    by_cases hl : 0 < (l i).toNat
    · exact ⟨_, Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, by rw [dif_pos hl]; exact Multiset.mem_singleton_self _⟩, hi⟩
    · exact ⟨_, Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, by
        rw [dif_neg hl, if_pos (by omega)]; exact Multiset.mem_singleton_self _⟩, hi⟩
  rcases le_or_gt 0 (l i) with h0 | h0
  · exact ⟨i, h0, hi⟩
  have hne : a j (b i) ≠ 0 := fun h0' => b.ne_zero i (by
    have := congrArg (a j⁻¹) h0'
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this)
  obtain ⟨i', h1, h2⟩ := find_wt hW (L := -(l i)) (U := u i) hne fun x z hx => by
    have hz : z ≠ 0 := by
      intro hz
      subst hz
      exact x.1.ne_zero (by rw [hx]; simp)
    have hm : (j⁻¹ * x * j).1.val = ((starRingEnd ℂ z : ℂ) : ℍ[ℝ]) := by
      have e1 : x.1.val * j.1.val = j.1.val * ((starRingEnd ℂ z : ℂ) : ℍ[ℝ]) := by
        have g0 : j.1.val.re = 0 := by rw [hj]
        have g1 : j.1.val.imI = 0 := by rw [hj]
        have g2 : j.1.val.imJ = 1 := by rw [hj]
        have g3 : j.1.val.imK = 0 := by rw [hj]
        rw [hx]
        ext <;> simp [g0, g1, g2, g3]
      simp [Units.val_mul, mul_assoc, e1]
    have e2 : x * j = j * (j⁻¹ * x * j) := by group
    rw [← Module.End.mul_apply, ← map_mul, e2, map_mul, Module.End.mul_apply, hW.1 _ _ i hm, map_smul]
    congr 1
    have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Complex.norm_conj, _root_.zpow_neg, ← _root_.inv_zpow]
    congr 2
    rw [inv_div, div_eq_div_iff hn hz, mul_comm, Complex.mul_conj', _root_.sq]
  exact ⟨i', by omega, h2.trans hi⟩

end ArtinGaloisProofs.RankinSelbergFunctionalEquation₃
