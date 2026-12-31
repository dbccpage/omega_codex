import Gln.ForMathlib.LinearAlgebra.Rank.Basic
import Gln.ForMathlib.NumberField.Presentation.Separation
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Finset MvPolynomial SetLike
open scoped Matrix

noncomputable section

namespace WittVanishing.IntegerVarPolynomial

variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {k : ℕ}

variable (S) in
def centeredVar (x : S) : IntegerVarPolynomial F := X x.1 - C (x.1 : F)

variable (hS : BoundsHouses S Y)
include hS

theorem exists_differenceQuotients_monomial {m : 𝓞 F →₀ ℕ} (hm : m ∈ exponents S k) :
    ∃ h : S → IntegerVarPolynomial F, (∀ x, IsShort (𝓞 F) S Y (2 * k) (h x)) ∧
      monomial m 1 = C (value (monomial m (1 : F))) + h ⬝ᵥ centeredVar S := by
  classical
  induction k generalizing m with
  | zero => exact ⟨0, fun _ => ⟨zero_mem _, by simp⟩, by simp [mem_exponents_zero.1 hm]⟩
  | succ k ih =>
    obtain hm | ⟨m, lower, x, hx, rfl⟩ := mem_exponents_succ.1 hm
    · exact (ih hm).imp fun h ⟨short, eq⟩ => ⟨fun y => (short y).mono hS.one_le, eq⟩
    obtain ⟨h, short, eq⟩ := ih lower
    have hM : IsShort (𝓞 F) S Y k (monomial m 1) := isShort_monomial hS lower
    rw [monomial_add_single, pow_one]
    generalize (monomial m 1 : IntegerVarPolynomial F) = M at eq hM ⊢
    let δ (y : S) : 𝓞 F := if y = x then 1 else 0
    have first (y) : IsShort (𝓞 F) S Y (0 + k) (δ y • M) :=
      hM.smul (by unfold δ; split_ifs <;> simp [house])
    have second (y) : IsShort (𝓞 F) S Y (1 + 2 * k) ((-x) • h y) :=
      (short y).smul (by simpa [house] using hS.house_le x hx)
    refine ⟨_, fun y => (((first y).mono hS.one_le).sub hS.two_le (second y)).mono hS.one_le, ?_⟩
    lift x to S using hx
    simp [δ, dotProduct, add_mul, sum_add_distrib, smul_def, mul_assoc, ← mul_sum,
      centeredVar] at eq ⊢
    linear_combination C (x.1 : F) * eq

variable (rational : ∀ P ∈ ofDegreeLE F S 1, ∃ p ∈ ofDegreeLE ℚ S k, p - P ∈ vanishingIdealAt ^ 2)
include rational

theorem span_gradient_eq_top : Submodule.span F ((value ∘ ·) '' {h : S → IntegerVarPolynomial F |
    (∀ x, IsShort (𝓞 F) S Y (3 * k + 4) (h x)) ∧ ∀ σ τ, conjValue σ τ
    (h ⬝ᵥ centeredVar S) = 0}) = ⊤ := by
  classical
  by_contra ne
  obtain ⟨φ, hφ, kills⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
  let D := mkDerivation F fun x : 𝓞 F =>
    (C (φ fun y => if x = y then 1 else 0) : IntegerVarPolynomial F)
  let Φ : IntegerVarPolynomial F →ₗ[ℚ] F × F :=
    (value.toLinearMap.prod (value.toLinearMap ∘ₗ D)).restrictScalars ℚ
  have Φ_apply (z : F) (h : S → IntegerVarPolynomial F) :
      Φ (C z + h ⬝ᵥ centeredVar S) = (z, φ (value ∘ h)) := by
    simp [Φ, D, dotProduct, centeredVar, mkDerivation_X, φ.pi_apply_eq_sum_univ (value ∘ h)]
  have onto : (ofDegreeLE ℚ S k).map Φ = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun ⟨z, y⟩ => ?_
    obtain ⟨v, rfl⟩ := φ.surjective hφ y
    let P : IntegerVarPolynomial F := C z + (C ∘ v) ⬝ᵥ centeredVar S
    have linear : P ∈ ofDegreeLE F S (0 + 1) := add_mem (C_mem_ofDegreeLE z) <| sum_mem fun x _ =>
      mul_mem_graded (C_mem_ofDegreeLE _) (sub_mem (X_mem_ofDegreeLE x.2) (C_mem_ofDegreeLE _))
    obtain ⟨p, hp, near⟩ := rational P linear
    have same : Φ (p - P) = 0 := Submodule.mul_induction_on ((sq vanishingIdealAt).le near)
      (by simp +contextual [Φ]) (by simp +contextual)
    exact ⟨p, hp, by simpa [sub_eq_zero, P, Φ_apply, Function.comp_def, -map_add] using same⟩
  rw [ofDegreeLE, Submodule.map_span, Set.image_image, Set.image_eq_range] at onto
  obtain ⟨m, independent, -⟩ := exists_linearIndependent_comp_of_span_eq
    (α := Fin (2 * finrank ℚ F)) onto (by simp [two_mul])
  obtain ⟨c, ne_zero, c_le, relation⟩ :=
    exists_value_sum_zsmul_eq_zero hS.toBoundsDegreeDiscr fun i => isShort_monomial hS (m i).2
  choose q q_short q_eq using fun i => exists_differenceQuotients_monomial hS (m i).2
  set f : IntegerVarPolynomial F := ∑ i, c i • monomial (m i) 1
  let h := ∑ i, c i • q i
  have f_eq : f = C (value f) + h ⬝ᵥ centeredVar S := by
    simp only [f, h, map_sum, map_zsmul, sum_dotProduct, smul_dotProduct, ← sum_add_distrib,
      ← smul_add, ← q_eq]
  have short (x : S) : IsShort (𝓞 F) S Y (3 * k + 4) (h x) := by
    simpa [h] using (isShort_sum_zsmul hS.toBoundsDegreeDiscr (q_short · x) c_le).mono hS.one_le
  have vanishes (σ τ) : conjValue σ τ (h ⬝ᵥ centeredVar S) = 0 :=
    calc _ = conjValue σ τ f := by rw [f_eq, relation, C_0, zero_add]
      _ = conjValue σ σ f := by simp [f, conjValue, eval₂Hom_monomial, -coe_eval₂Hom]
      _ = 0 := by rw [conjValue_self, relation, map_zero]
  have image_eq : Φ f = 0 := by
    rw [f_eq, Φ_apply, relation, kills (Submodule.subset_span ⟨h, ⟨short, vanishes⟩, rfl⟩)]
    rfl
  have combination : ∑ i, (c i : ℚ) • Φ (monomial (m i) 1) = 0 := by
    simpa only [f, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using image_eq
  refine ne_zero (funext fun i => ?_)
  exact_mod_cast Fintype.linearIndependent_iff.1 independent _ combination i

theorem exists_bezoutian :
    ∃ Γ, IsShort (𝓞 F) S Y (#S * (3 * k + 5)) Γ ∧ SeparatesConjugates Γ ∧ value Γ ≠ 0 := by
  classical
  obtain ⟨h, det_ne⟩ := Matrix.exists_det_ne_zero_of_span_eq_top
    (Set.image_eq_range _ _ ▸ span_gradient_eq_top hS rational)
  obtain ⟨short, vanishes⟩ := forall_and.1 fun i => (h i).2
  let H := Matrix.of fun i => (h i).1
  have term_short (π : Equiv.Perm S) :
      IsShort (𝓞 F) S Y (0 + #univ * (3 * k + 4)) (((π.sign : ℤ) : 𝓞 F) • ∏ i, H (π i) i) :=
    (IsShort.prod fun i _ => short _ _).smul (by simp [-Int.cast_abs, π.sign_abs])
  have count_le : #(univ : Finset (Equiv.Perm S)) ≤ Y ^ #S := by
    grw [card_univ, Fintype.card_perm, Nat.factorial_le_pow, Fintype.card_coe, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [hS.card_lt]) _
  have det_short : IsShort (𝓞 F) S Y (#S * (3 * k + 5)) H.det := by
    convert IsShort.sum (by linarith [hS.one_le]) count_le fun π _ => term_short π using 1
    · simp
      ring
    · simp [Matrix.det_apply', smul_def]
  refine ⟨H.det, det_short, fun σ τ ne => ?_, by rwa [AlgHom.map_det]⟩
  have apart : conjValue σ τ ∘ centeredVar S ≠ 0 := fun zero => ne <| RingHom.ext fun y => by
    obtain ⟨p, hp, near⟩ := rational _ (C_mem_ofDegreeLE y)
    obtain rfl : value p = y := by simpa [sub_eq_zero] using Ideal.pow_le_self two_ne_zero near
    exact value_mem hp (R := σ.eqLocus τ) (by simp) fun x hx => by
      simpa [conjValue, centeredVar, sub_eq_zero] using congrFun zero ⟨x, hx⟩
  exact (RingHom.map_det ..).trans <| Matrix.exists_mulVec_eq_zero_iff.1
    ⟨_, apart, funext fun i => (RingHom.map_dotProduct ..).symm.trans (vanishes i σ τ)⟩

end WittVanishing.IntegerVarPolynomial
