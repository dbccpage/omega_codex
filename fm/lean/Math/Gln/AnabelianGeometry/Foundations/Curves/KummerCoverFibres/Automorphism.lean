import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.PowerBasis
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open Polynomial

variable {F F₁ : Type} [Field F] [Field F₁] [Algebra F F₁]

theorem exists_algEquiv_apply_eq_rootOfUnity_mul {l : ℕ} (hl : l.Prime) {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f)
    (hf : ∀ b : F, b ^ l ≠ f) (hdim : Module.finrank F F₁ = l) {ζ : F₁} (hζ : ζ ^ l = 1) :
    ∃ σ : F₁ ≃ₐ[F] F₁, σ y = ζ * y := by
  have hfin : FiniteDimensional F F₁ := Module.finite_of_finrank_pos (by rw [hdim]; exact hl.pos)
  have hint : IsIntegral F y := IsIntegral.of_finite F y
  have hadj := adjoin_kummerRoot_eq_top_of_finrank hl hy hf hdim
  have hmem : ζ * y ∈ (minpoly F y).aroots F₁ := by
    rw [mem_aroots, minpoly_kummer_eq_X_pow_sub_C hl hy hf]
    refine ⟨X_pow_sub_C_ne_zero hl.pos f, ?_⟩
    simp [mul_pow, hζ, hy]
  let φ : IntermediateField.adjoin F {y} →ₐ[F] F₁ :=
    (IntermediateField.algHomAdjoinIntegralEquiv F hint).symm ⟨ζ * y, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen F y) = ζ * y :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hint _
  let ψ : F₁ ≃ₐ[F] IntermediateField.adjoin F {y} :=
    ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv).symm
  have hψ : ψ y = IntermediateField.AdjoinSimple.gen F y := by
    apply ψ.symm.injective
    simp [ψ]
  let σ0 : F₁ →ₐ[F] F₁ := φ.comp ψ.toAlgHom
  have hσ0 : σ0 y = ζ * y := by
    show φ (ψ y) = _
    rw [hψ, hφ]
  have halg : Algebra.IsAlgebraic F F₁ := Algebra.IsAlgebraic.of_finite F F₁
  refine ⟨AlgEquiv.ofBijective σ0 (Algebra.IsAlgebraic.algHom_bijective σ0), ?_⟩
  rw [AlgEquiv.ofBijective_apply, hσ0]


section Bound

open PadicSections.B

variable {k : Type} [Field k] [Algebra k F] [Algebra k F₁] [IsScalarTower k F F₁]

theorem cover_valuation_const_eq_one (W : HPlace k F₁) {c : k} (hc : c ≠ 0) :
    W.1.valuation (algebraMap k F₁ c) = 1 := by
  have a1 : W.1.valuation (algebraMap k F₁ c) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (W.2.1 c)
  have a2 : W.1.valuation (algebraMap k F₁ c)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (ValuationSubring.valuation_le_one_iff _ _).2 (W.2.1 _)
  have a0 : W.1.valuation (algebraMap k F₁ c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  rw [map_inv₀] at a2
  exact le_antisymm a1 (by
    by_contra h; push_neg at h
    exact absurd a2 (not_le.2 (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 a0, h⟩)))

def ConstantFixingAut (σ : F₁ ≃ₐ[F] F₁) : ConstantPreservingAut₃ k F₁ :=
  ⟨σ.toRingEquiv, fun c => ⟨c, by
      show σ (algebraMap k F₁ c) = _
      rw [IsScalarTower.algebraMap_apply k F F₁, σ.commutes]⟩,
    fun c => ⟨c, by
      show σ.symm (algebraMap k F₁ c) = _
      rw [IsScalarTower.algebraMap_apply k F F₁, σ.symm.commutes]⟩⟩

theorem valuation_kummerAut_le_max_one (σ : F₁ ≃ₐ[F] F₁) {y : F₁} {ζ : k} (hζ : ζ ≠ 0)
    (hσ : σ y = algebraMap k F₁ ζ * y) {x : F₁}
    (hx : ∀ W : HPlace k F₁, W.1.valuation x ≤ max 1 (W.1.valuation y)) :
    ∀ W : HPlace k F₁, W.1.valuation (σ x) ≤ max 1 (W.1.valuation y) := by
  intro W
  set s := (ConstantFixingAut (k := k) σ).inv
  have key : ∀ a b : F₁, (HPlace.push s W).1.valuation a ≤ (HPlace.push s W).1.valuation b ↔
      W.1.valuation (σ a) ≤ W.1.valuation (σ b) := fun a b => HPlace.push_le_iff s W a b
  have h := hx (HPlace.push s W)
  rw [le_max_iff] at h ⊢
  rcases h with h | h
  · left
    rw [← map_one (HPlace.push s W).1.valuation, key, map_one, map_one] at h
    exact h
  · right
    rw [key, hσ, map_mul, cover_valuation_const_eq_one W hζ, one_mul] at h
    exact h

theorem kummerAut_pow_apply_generator (σ : F₁ ≃ₐ[F] F₁) {y : F₁} {ζ : k} (hσ : σ y = algebraMap k F₁ ζ * y)
    (j : ℕ) : (σ ^ j) y = (algebraMap k F₁ ζ) ^ j * y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : σ (algebraMap k F₁ ζ) = algebraMap k F₁ ζ := by
      rw [IsScalarTower.algebraMap_apply k F F₁, σ.commutes]
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, hσ, pow_succ]
    ring

theorem valuation_kummerAut_pow_le_max_one (σ : F₁ ≃ₐ[F] F₁) {y : F₁} {ζ : k} (hζ : ζ ≠ 0)
    (hσ : σ y = algebraMap k F₁ ζ * y) {x : F₁}
    (hx : ∀ W : HPlace k F₁, W.1.valuation x ≤ max 1 (W.1.valuation y)) (j : ℕ) :
    ∀ W : HPlace k F₁, W.1.valuation ((σ ^ j) x) ≤ max 1 (W.1.valuation y) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ']
    exact valuation_kummerAut_le_max_one σ hζ hσ ih

end Bound

end G
end PadicSections
