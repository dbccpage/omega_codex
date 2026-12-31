import Gln.ForMathlib.Elliptic.Uniformisation
import Gln.ForMathlib.Modular.Hecke.IntegerMatrix
import Gln.ForMathlib.Modular.Expansions.JInvariantExpansion
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Real
open scoped MatrixGroups LaurentSeries

namespace Modular

noncomputable def moebiusAct (X : MatInt) (τ : ℍ) : ℍ :=
  ofComplex ((X 0 0 * (τ : ℂ) + X 0 1) / (X 1 0 * (τ : ℂ) + X 1 1))

def IsIsogeny (X : MatInt) (τ τ' : ℍ) : Prop := 0 < X.det ∧ moebiusAct X τ = τ'

def GeneratesIsogenies (X : MatInt) (τ τ' : ℍ) : Prop := ∀ Y, IsIsogeny Y τ τ' → ∃ k : ℤ, Y = k • X

def HasNoComplexMultiplication (τ : ℍ) : Prop := GeneratesIsogenies 1 τ τ

variable {X Y : MatInt} {τ τ' τ'' : ℍ}

section Action

theorem im_div_pos_iff (X : MatInt) (τ : ℍ) :
    0 < ((X 0 0 * (τ : ℂ) + X 0 1) / (X 1 0 * (τ : ℂ) + X 1 1)).im ↔ 0 < X.det := by
  have im_eq : ((X 0 0 * (τ : ℂ) + X 0 1) / (X 1 0 * (τ : ℂ) + X 1 1)).im =
      X.det * τ.im / Complex.normSq (X 1 0 * (τ : ℂ) + X 1 1) := by
    simp [Complex.div_im, det_fin_two]
    ring
  by_cases zero : X 1 0 * (τ : ℂ) + X 1 1 = 0
  · have c_eq : X 1 0 = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im zero
    simp_all [det_fin_two]
  · simp [im_eq, div_pos_iff_of_pos_right (Complex.normSq_pos.2 zero), τ.im_pos]

theorem denom_ne_zero_of_det_pos (hX : 0 < X.det) (τ : ℍ) : X 1 0 * (τ : ℂ) + X 1 1 ≠ 0 :=
  fun zero => by simpa [zero] using (im_div_pos_iff X τ).2 hX

theorem coe_moebiusAct (hX : 0 < X.det) (τ : ℍ) :
    (moebiusAct X τ : ℂ) = (X 0 0 * (τ : ℂ) + X 0 1) / (X 1 0 * (τ : ℂ) + X 1 1) := by
  rw [moebiusAct, ofComplex_apply_of_im_pos ((im_div_pos_iff X τ).2 hX)]

theorem moebiusAct_coe (g : SL(2, ℤ)) (τ : ℍ) : moebiusAct g τ = g • τ := by
  ext
  rw [coe_moebiusAct (by simp), coe_specialLinearGroup_apply]
  simp

theorem row_mul_of_det_pos (X : MatInt) (hY : 0 < Y.det) (τ : ℍ) (i : Fin 2) :
    (X * Y) i 0 * (τ : ℂ) + (X * Y) i 1 =
      (X i 0 * (moebiusAct Y τ : ℂ) + X i 1) * (Y 1 0 * (τ : ℂ) + Y 1 1) := by
  rw [coe_moebiusAct hY, add_mul, mul_assoc, div_mul_cancel₀ _ (denom_ne_zero_of_det_pos hY τ)]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring

theorem moebiusAct_mul (X : MatInt) (hY : 0 < Y.det) (τ : ℍ) :
    moebiusAct (X * Y) τ = moebiusAct X (moebiusAct Y τ) := by
  rw [moebiusAct, row_mul_of_det_pos X hY, row_mul_of_det_pos X hY,
    mul_div_mul_right _ _ (denom_ne_zero_of_det_pos hY τ), ← moebiusAct]

theorem moebiusAct_coe_mul (g : SL(2, ℤ)) (hX : 0 < X.det) (τ : ℍ) :
    moebiusAct (g * X) τ = g • moebiusAct X τ := by
  rw [moebiusAct_mul _ hX, moebiusAct_coe]

theorem moebiusAct_smul {k : ℤ} (hk : k ≠ 0) (X : MatInt) (τ : ℍ) :
    moebiusAct (k • X) τ = moebiusAct X τ := by
  simp only [moebiusAct, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← mul_add]
  rw [mul_div_mul_left _ _ (Int.cast_ne_zero.2 hk)]

@[simp] theorem moebiusAct_one (τ : ℍ) : moebiusAct 1 τ = τ := by simp [moebiusAct]

open Function.Periodic in
theorem qParam_moebiusAct_upperTriangular {N M a d e : ℕ} [NeZero M] (ha : 0 < a)
    (level_eq : N * (e * d) = M) (b : ℤ) (τ : ℍ) :
    qParam N (moebiusAct !![(a : ℤ), b; 0, (d : ℤ)] τ) =
      ZMod.stdAddChar (e * b : ZMod M) * qParam M τ ^ (e * a) := by
  subst level_eq
  obtain ⟨hN, he, hd⟩ : 0 < N ∧ 0 < e ∧ 0 < d := by simpa using NeZero.pos (N * (e * d))
  rw [← Int.cast_natCast e, ← Int.cast_mul, ZMod.stdAddChar_coe, coe_moebiusAct (by simp [ha, hd]),
    qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  refine congrArg _ ?_
  simp
  field [show (e : ℂ) ≠ 0 from mod_cast he.ne']

open PowerSeries in
theorem HasQExpansion.comp_moebiusAct_upperTriangular {N M a d e : ℕ} [NeZero M] {f : ℍ → ℂ}
    {φ : ℂ⟦X⟧} (hf : HasQExpansion N f φ) (ne : e * a ≠ 0) (level_eq : N * (e * d) = M) (b : ℤ) :
    HasQExpansion M (fun τ => f (moebiusAct !![(a : ℤ), b; 0, (d : ℤ)] τ))
      (expand _ ne (rescale (ZMod.stdAddChar (e * b : ZMod M)) φ) : ℂ⟦X⟧) := by
  refine hasQExpansion_ofPowerSeries_iff.2 fun τ => ?_
  simp only [coeff_expand, ite_mul, zero_mul, hasSum_ite_dvd_iff ne]
  refine (hasQExpansion_ofPowerSeries_iff.1 hf _).congr_fun fun n => ?_
  rw [qParam_moebiusAct_upperTriangular (by grind) level_eq, Nat.mul_div_cancel_left _ ne.bot_lt,
    coeff_rescale]
  ring

end Action

section Isogeny

theorem isIsogeny_coe (g : SL(2, ℤ)) (τ : ℍ) : IsIsogeny g τ (g • τ) :=
  ⟨by simp, moebiusAct_coe g τ⟩

theorem isIsogeny_moebiusAct {m : ℕ} (hX : X ∈ heckeReps m) (τ : ℍ) :
    IsIsogeny X τ (moebiusAct X τ) :=
  ⟨det_pos_of_mem_heckeReps hX, rfl⟩

theorem IsIsogeny.mul (hY : IsIsogeny Y τ' τ'') (hX : IsIsogeny X τ τ') :
    IsIsogeny (Y * X) τ τ'' := by
  obtain ⟨detY_pos, rfl⟩ := hY
  obtain ⟨genericDet_pos, rfl⟩ := hX
  exact ⟨by simpa using mul_pos detY_pos genericDet_pos, moebiusAct_mul Y genericDet_pos τ⟩

theorem IsIsogeny.of_mul (h : IsIsogeny (Y * X) τ τ'') (hX : IsIsogeny X τ τ') :
    IsIsogeny Y τ' τ'' :=
  ⟨by simpa [hX.1] using h.1, by rw [← hX.2, ← moebiusAct_mul Y hX.1, h.2]⟩

theorem isIsogeny_smul_iff {k : ℤ} (hk : k ≠ 0) : IsIsogeny (k • X) τ τ' ↔ IsIsogeny X τ τ' := by
  have det_pos_iff : 0 < (k • X).det ↔ 0 < X.det := by
    rw [det_smul, Fintype.card_fin, mul_pos_iff_of_pos_left (by positivity)]
  rw [IsIsogeny, IsIsogeny, det_pos_iff, moebiusAct_smul hk]

theorem IsIsogeny.adjugate (hX : IsIsogeny X τ τ') : IsIsogeny X.adjugate τ' τ :=
  .of_mul (by rw [adjugate_mul, isIsogeny_smul_iff hX.1.ne']; exact ⟨by simp, moebiusAct_one τ⟩) hX

theorem IsIsogeny.jInvariant_eq (hX : IsIsogeny X τ τ') (det_eq : X.det = 1) :
    jInvariant τ' = jInvariant τ := by
  rw [← hX.2]
  exact (congrArg jInvariant (moebiusAct_coe ⟨X, det_eq⟩ τ)).trans (jInvariant_smul _ τ)

theorem GeneratesIsogenies.isIsogeny (h : GeneratesIsogenies X τ τ') (hY : IsIsogeny Y τ τ') :
    IsIsogeny X τ τ' := by
  obtain ⟨k, rfl⟩ := h Y hY
  exact (isIsogeny_smul_iff fun zero => by simpa [zero] using hY.1).1 hY

theorem GeneratesIsogenies.reduce_ne_zero (h : GeneratesIsogenies X τ τ') (hX : IsIsogeny X τ τ')
    {N : ℕ} (hN : 1 < N) :
    reduce N X ≠ 0 := fun zero => by
  obtain ⟨Y, rfl⟩ := reduce_eq_zero_iff.1 zero
  rw [isIsogeny_smul_iff (by omega)] at hX
  obtain ⟨k, eq⟩ := h Y hX
  have one : k * N = 1 := smul_left_injective ℤ (fun zero : Y = 0 => by simpa [zero] using hX.1)
    (by simp only [mul_smul, ← eq, one_smul])
  exact hN.ne' (mod_cast Int.eq_one_of_mul_eq_one_left N.cast_nonneg one)

end Isogeny

section Lattice

theorem IsIsogeny.denom_mul_latticePoint (hX : IsIsogeny X τ τ') (v : Fin 2 → ℤ) :
    (X 1 0 * (τ : ℂ) + X 1 1) * latticePoint τ' v = latticePoint τ (X.adjugate *ᵥ v) := by
  have numerator : (X 1 0 * (τ : ℂ) + X 1 1) * τ' = X 0 0 * τ + X 0 1 := by
    rw [← hX.2, coe_moebiusAct hX.1, mul_div_cancel₀ _ (denom_ne_zero_of_det_pos hX.1 τ)]
  simp [adjugate_fin_two, vecHead, vecTail]
  linear_combination -(v 1 : ℂ) * numerator

theorem exists_isIsogeny_of_mul_mem {u : ℂ} (hu : u ≠ 0)
    (h : ∀ z ∈ (periodPair τ').lattice, u * z ∈ (periodPair τ).lattice) :
    ∃ X, IsIsogeny X τ τ' ∧ X 1 0 * (τ : ℂ) + X 1 1 = u := by
  obtain ⟨d, c, one : d * 1 + c * (τ : ℂ) = u * 1⟩ :=
    PeriodPair.mem_lattice.1 (h 1 (periodPair τ').ω₁_mem_lattice)
  obtain ⟨b, a, image : b * 1 + a * (τ : ℂ) = u * τ'⟩ :=
    PeriodPair.mem_lattice.1 (h τ' (periodPair τ').ω₂_mem_lattice)
  simp only [mul_one, add_comm (Int.cast _ : ℂ)] at one image
  have quotient : (a * (τ : ℂ) + b) / (c * (τ : ℂ) + d) = τ' := by
    rw [one, image, mul_div_cancel_left₀ _ hu]
  refine ⟨!![a, b; c, d], ⟨(im_div_pos_iff _ τ).1 ?_, ?_⟩, one⟩
  · simpa [quotient] using τ'.im_pos
  · simp [moebiusAct, quotient]

theorem IsIsogeny.eq_smul_one (hX : IsIsogeny X τ τ) {k : ℤ}
    (denom_eq : X 1 0 * (τ : ℂ) + X 1 1 = k) : X = k • 1 := by
  have adjugate_eq : X.adjugate = k • 1 := ext_iff_mulVec.2 fun v => latticePoint_injective τ <| by
    rw [← hX.denom_mul_latticePoint, denom_eq, smul_mulVec, one_mulVec, map_zsmul, zsmul_eq_mul]
  rw [← X.adjugate_adjugate_fin_two, adjugate_eq, adjugate_smul]
  simp

theorem exists_smul_eq_of_homothetic_lattice {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, c * z ∈ (periodPair τ').lattice ↔ z ∈ (periodPair τ).lattice) :
    ∃ g : SL(2, ℤ), g • τ = τ' := by
  obtain ⟨X, hX, denom_X⟩ := exists_isIsogeny_of_mul_mem (τ := τ) (τ' := τ') (inv_ne_zero hc)
    fun z hz => (h _).1 (by rwa [mul_inv_cancel_left₀ hc])
  obtain ⟨Y, hY, denom_Y⟩ := exists_isIsogeny_of_mul_mem hc fun z => (h z).2
  have inverse : Y * X = (1 : ℤ) • 1 := (hY.mul hX).eq_smul_one <| by
    rw [row_mul_of_det_pos _ hX.1, hX.2, denom_X, denom_Y, mul_inv_cancel₀ hc, Int.cast_one]
  have det_eq : X.det = 1 :=
    Int.eq_one_of_mul_eq_one_left hX.1.le (by simpa using congr(det $inverse))
  exact ⟨⟨X, det_eq⟩, (moebiusAct_coe _ τ).symm.trans hX.2⟩

theorem weierstrassCurve_j (τ : ℍ) : (weierstrassCurve τ).j = jInvariant τ := by
  simp [WeierstrassCurve.j, jInvariant, div_eq_inv_mul]

open ModularForm in
theorem exists_E₄_E₆_eq {W : WeierstrassCurve ℂ} [W.IsElliptic] (hj : jInvariant τ = W.j) :
    ∃ c : ℂ, c ≠ 0 ∧ c ^ 4 * W.c₄ = E₄ τ ∧ c ^ 6 * W.c₆ = E₆ τ := by
  obtain ⟨C, hC⟩ :=
    W.exists_variableChange_of_j_eq (weierstrassCurve τ) (by rw [weierstrassCurve_j, hj])
  rw [← weierstrassCurve_c₄, ← weierstrassCurve_c₆, ← hC, W.variableChange_c₄, W.variableChange_c₆]
  exact ⟨_, C.u⁻¹.ne_zero, rfl, rfl⟩

open ModularForm Real in
theorem mul_mem_lattice_iff {c : ℂ} (hc : c ≠ 0) (h₄ : c ^ 4 * E₄ τ' = E₄ τ)
    (h₆ : c ^ 6 * E₆ τ' = E₆ τ) (z : ℂ) :
    c * z ∈ (periodPair τ').lattice ↔ z ∈ (periodPair τ).lattice := by
  obtain ⟨L, h, mem_iff⟩ :=
    (weierstrassCurve τ').exists_isPeriodPair τ hc (by simpa using h₄) (by simpa using h₆)
  obtain ⟨L', h', mem_iff'⟩ :=
    (weierstrassCurve τ').exists_isPeriodPair τ' one_ne_zero (by simp) (by simp)
  rw [← mem_iff, ← mem_iff', h.lattice_eq h', mul_one, mul_assoc _ c]

open ModularForm in
theorem jInvariant_eq_iff : jInvariant τ = jInvariant τ' ↔ ∃ g : SL(2, ℤ), g • τ = τ' := by
  refine ⟨fun hj => ?_, fun ⟨g, hg⟩ => by rw [← hg, jInvariant_smul]⟩
  obtain ⟨c, hc, h₄, h₆⟩ := exists_E₄_E₆_eq (hj.trans (weierstrassCurve_j τ').symm)
  exact exists_smul_eq_of_homothetic_lattice hc
    (mul_mem_lattice_iff hc (by simpa using h₄) (by simpa using h₆))

end Lattice

section NonCM

theorem hasNoComplexMultiplication_of_mul_mem (h : ∀ α : ℂ,
    (∀ z ∈ (periodPair τ).lattice, α * z ∈ (periodPair τ).lattice) → ∃ n : ℤ, α = n) : HasNoComplexMultiplication τ := by
  refine fun X hX => (h _ ?_).imp fun _ => hX.eq_smul_one
  simp only [mem_periodPair_lattice]
  rintro _ ⟨v, rfl⟩
  exact ⟨_, (hX.denom_mul_latticePoint v).symm⟩

theorem HasNoComplexMultiplication.exists_det_smul_eq (hτ : HasNoComplexMultiplication τ) (hX : IsIsogeny X τ τ') (hY : IsIsogeny Y τ τ') :
    ∃ m : ℤ, X.det • Y = m • X :=
  (hτ _ (hX.adjugate.mul hY)).imp fun m eq => by
    simpa only [← mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
      using congr(X * $eq)

open Submodule.IsPrincipal in
theorem HasNoComplexMultiplication.exists_generatesIsogenies (hτ : HasNoComplexMultiplication τ) (τ' : ℍ) :
    ∃ X, GeneratesIsogenies X τ τ' := by
  obtain ⟨X, hX⟩ | none := em (∃ X, IsIsogeny X τ τ')
  ·
    let I : Ideal ℤ := (LinearMap.lsmul ℤ _ X.det).range.comap (.toSpanSingleton ℤ _ X)
    have mem_I (m : ℤ) : m ∈ I ↔ ∃ Y : MatInt, X.det • Y = m • X := Iff.rfl
    obtain ⟨Z, hZ : X.det • Z = generator I • X⟩ := (mem_I _).1 (generator_mem I)
    refine ⟨Z, fun Y hY => ?_⟩
    obtain ⟨m, hm : X.det • Y = m • X⟩ := hτ.exists_det_smul_eq hX hY
    obtain ⟨k, hk : m = k • generator I⟩ :=
      (mem_iff_eq_smul_generator I).1 ((mem_I m).2 ⟨Y, hm⟩)
    have scaled : X.det • Y = X.det • k • Z :=
      calc X.det • Y = k • generator I • X := by rw [hm, hk, smul_assoc]
        _ = X.det • k • Z := by rw [← hZ, smul_comm]
    exact ⟨k, smul_right_injective _ hX.1.ne' scaled⟩
  · exact ⟨0, fun Y hY => absurd ⟨Y, hY⟩ none⟩

theorem HasNoComplexMultiplication.of_isIsogeny (hτ : HasNoComplexMultiplication τ) (hX : IsIsogeny X τ τ') : HasNoComplexMultiplication τ' := by
  intro Y hY
  obtain ⟨Z, generator⟩ := hτ.exists_generatesIsogenies τ'
  have hZ := generator.isIsogeny hX
  obtain ⟨k, mul_eq⟩ := generator _ (hY.mul hZ)
  exact ⟨k, (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hZ.1.ne').left).right
    (by simpa using mul_eq)⟩

theorem HasNoComplexMultiplication.exists_eq_smul_of_dvd (hτ : HasNoComplexMultiplication τ) (hX : IsIsogeny X τ τ') (hY : IsIsogeny Y τ τ')
    {e : ℤ} (det_eq : Y.det = e * X.det) : ∃ k : ℤ, Y = k • X ∧ k ^ 2 = e := by
  obtain ⟨m, eq⟩ := hτ.exists_det_smul_eq hX hY
  have sq_eq : m ^ 2 = X.det ^ 2 * e := by
    simpa only [det_smul, Fintype.card_fin, det_eq, ← mul_assoc, mul_left_inj' hX.1.ne']
      using congr(det $eq.symm)
  obtain ⟨k, rfl⟩ : X.det ∣ m := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨e, sq_eq⟩
  exact ⟨k, smul_right_injective _ hX.1.ne' (eq.trans (mul_smul ..)),
    by simpa [mul_pow, hX.1.ne'] using sq_eq⟩

theorem HasNoComplexMultiplication.eq_or_eq_neg (hτ : HasNoComplexMultiplication τ) (hX : IsIsogeny X τ τ') (hY : IsIsogeny Y τ τ')
    (det_eq : X.det = Y.det) : Y = X ∨ Y = -X := by
  obtain ⟨k, rfl, sq_eq⟩ := hτ.exists_eq_smul_of_dvd hX hY (e := 1) (by rw [det_eq, one_mul])
  obtain rfl | rfl := sq_eq_one_iff.1 sq_eq <;> simp

theorem GeneratesIsogenies.exists_mul_eq_smul_of_jInvariant_eq (hX : GeneratesIsogenies X τ τ')
    (hY : IsIsogeny Y τ τ'') (hj : jInvariant τ'' = jInvariant τ') :
    ∃ (n : ℕ) (g : SL(2, ℤ)), g * Y = (n : ℤ) • X ∧ Y.det = n ^ 2 * X.det := by
  obtain ⟨g, rfl⟩ := jInvariant_eq_iff.1 hj
  obtain ⟨k, eq⟩ := hX _ ((isIsogeny_coe g _).mul hY)
  have det_eq : Y.det = k ^ 2 * X.det := by simpa [-zsmul_eq_mul] using congr(det $eq)
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨n, g, eq, det_eq⟩
  · exact ⟨n, -g, by simp [eq], by rwa [neg_sq] at det_eq⟩

open ModularForm in
theorem HasNoComplexMultiplication.E₄_mul_E₆_ne_zero (hτ : HasNoComplexMultiplication τ) : E₄ τ * E₆ τ ≠ 0 := fun zero => by
  obtain ⟨c, h₄, h₆⟩ : ∃ c : ℍ, c ^ 4 * E₄ τ = E₄ τ ∧ c ^ 6 * E₆ τ = E₆ τ := by
    obtain zero | zero := mul_eq_zero.1 zero
    · exact ⟨ρ, by simp [zero], by grind [ρ_sq]⟩
    · exact ⟨.I, by simp, by simp [zero]⟩
  obtain ⟨X, hX, denom_eq⟩ := exists_isIsogeny_of_mul_mem c.ne_zero fun z =>
    (mul_mem_lattice_iff c.ne_zero h₄ h₆ z).2
  obtain ⟨k, rfl⟩ := hτ X hX
  simpa [c.im_ne_zero.symm, -zsmul_eq_mul] using congrArg Complex.im denom_eq

open scoped Classical in
open Finset in
theorem GeneratesIsogenies.sum_heckeReps_le_sum_multiples (hX : GeneratesIsogenies X τ τ') (M : ℕ)
    {Φ : MatInt → ℕ} (invariant : ∀ (g : SL(2, ℤ)) X, Φ (g * X) = Φ X) :
    ∑ x ∈ (Icc 1 M).sigma heckeReps with jInvariant (moebiusAct x.2 τ) = jInvariant τ', Φ x.2 ≤
      ∑ n ∈ Icc 1 M, Φ ((n : ℤ) • X) := by
  set s := {x ∈ (Icc 1 M).sigma heckeReps | jInvariant (moebiusAct x.2 τ) = jInvariant τ'}
  have mem {x} (hx : x ∈ s) : x.1 ∈ Icc 1 M ∧ x.2 ∈ heckeReps x.1 := mem_sigma.1 (mem_filter.1 hx).1
  have multiple (x) (hx : x ∈ s) :
      ∃ (n : ℕ) (g : SL(2, ℤ)), g * x.2 = (n : ℤ) • X ∧ x.1 = n ^ 2 * X.det := by
    simpa only [det_of_mem_heckeReps (mem hx).2] using
      hX.exists_mul_eq_smul_of_jInvariant_eq (isIsogeny_moebiusAct (mem hx).2 τ) (mem_filter.1 hx).2
  choose! n g eq det_eq using multiple
  refine sum_le_sum_of_injOn n ?injective (image_subset_iff.2 fun x hx => ?range)
    (fun x hx => by rw [← eq x hx, invariant]) (by simp)
  case injective =>
    rintro ⟨m, Z⟩ hx ⟨m', Z'⟩ hx' same
    obtain rfl : m = m' := by simpa [same, ← det_eq _ hx'] using det_eq _ hx
    have moved : g ⟨m, Z⟩ * Z = g ⟨m, Z'⟩ * Z' := by rw [eq _ hx, eq _ hx', same]
    exact congrArg _ <| eq_of_mem_heckeReps_of_eq_mul (mem hx').2 (mem hx).2
      (g := (g ⟨m, Z⟩)⁻¹ * g ⟨m, Z'⟩)
      (by simp [mul_assoc, ← moved, ← mul_assoc (adjugate _), adjugate_mul])
  case range =>
    obtain ⟨m_pos, m_le⟩ := mem_Icc.1 (mem hx).1
    have dvd : n x ∣ x.1 := Int.natCast_dvd_natCast.1 ⟨_, by rw [det_eq x hx, sq, mul_assoc]⟩
    exact mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos dvd m_pos, (Nat.le_of_dvd m_pos dvd).trans m_le⟩

end NonCM

end Modular
