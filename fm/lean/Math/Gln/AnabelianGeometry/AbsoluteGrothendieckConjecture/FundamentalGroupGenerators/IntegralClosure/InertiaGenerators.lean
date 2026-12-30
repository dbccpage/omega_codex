import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section

theorem rel_inv {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (δ : G) (P : R →ₐ[ℂ] ℂ) (h : Rel ρ δ P P) : Rel ρ δ⁻¹ P P := by
  intro f
  have := h (ρ δ⁻¹ f)
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
  exact this.symm

section Pl
variable {L : Type} [Field L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]

theorem keeps_fwd (R : Subalgebra ℂ L) (ρ : (L ≃ₐ[RatFunc ℂ] L) →* (R ≃ₐ[ℂ] R))
    (hρ : ∀ (g : L ≃ₐ[RatFunc ℂ] L) (f : R), (ρ g f : L) = g f) (P : R →ₐ[ℂ] ℂ) (V : ValuationSubring L)
    (hV : ∀ z : L, z ∈ V ↔ ∃ a b : R, P b ≠ 0 ∧ z * b = a) (δ : L ≃ₐ[RatFunc ℂ] L) (hδ : Rel ρ δ P P)
    (z : L) (hz : z ∈ V) : δ z ∈ V := by
  obtain ⟨a, b, hb, hab⟩ := (hV z).1 hz
  refine (hV _).2 ⟨ρ δ a, ρ δ b, ?_, ?_⟩
  · rwa [← hδ b]
  · rw [hρ, hρ, ← map_mul, hab]

theorem keeps_iff (R : Subalgebra ℂ L) (ρ : (L ≃ₐ[RatFunc ℂ] L) →* (R ≃ₐ[ℂ] R))
    (hρ : ∀ (g : L ≃ₐ[RatFunc ℂ] L) (f : R), (ρ g f : L) = g f) (P : R →ₐ[ℂ] ℂ) (V : ValuationSubring L)
    (hV : ∀ z : L, z ∈ V ↔ ∃ a b : R, P b ≠ 0 ∧ z * b = a) (δ : L ≃ₐ[RatFunc ℂ] L) (hδ : Rel ρ δ P P)
    (z : L) : z ∈ V ↔ δ z ∈ V := by
  refine ⟨keeps_fwd R ρ hρ P V hV δ hδ z, fun h => ?_⟩
  have := keeps_fwd R ρ hρ P V hV δ⁻¹ (rel_inv ρ δ P hδ) _ h
  rwa [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this

theorem lies (R : Subalgebra ℂ L) (x : R) (hx : (x : L) = algebraMap (RatFunc ℂ) L RatFunc.X)
    (P : R →ₐ[ℂ] ℂ) (V : ValuationSubring L)
    (hV : ∀ z : L, z ∈ V ↔ ∃ a b : R, P b ≠ 0 ∧ z * b = a) (d : ℂ) (hd : P x = d) :
    V.valuation (algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) (X - C d))) < 1 := by
  have hz : algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) (X - C d)) =
      ((x - algebraMap ℂ R d : R) : L) := by
    rw [map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, Subalgebra.coe_sub, hx,
      Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) L d, RatFunc.algebraMap_eq_C]
  set z := algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) (X - C d)) with hzdef
  have hz0 : z ≠ 0 := by
    rw [hzdef, map_ne_zero_iff _ (algebraMap (RatFunc ℂ) L).injective,
      map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)]
    exact X_sub_C_ne_zero d
  rw [valuation_lt_one_iff_inv_not_mem₃ V hz0, hV]
  rintro ⟨a, b, hb, hab⟩
  have h1 : (b : L) = (((x - algebraMap ℂ R d) * a : R) : L) := by
    rw [Subalgebra.coe_mul, ← hz, ← hab, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  have h2 : b = (x - algebraMap ℂ R d) * a := Subtype.ext h1
  apply hb
  rw [h2, map_mul, map_sub, AlgHom.commutes, hd]
  simp

end Pl

theorem generatedByInertiaElements_of_primitive_element : PrimitiveElementGivesCovering → Abs_Cut → IntegralClosurePrimitiveElement → GeneratedByInertiaElements ℂ := by
  intro hPS hAbs hAP L _ _ _ _ _ _ D1
  obtain ⟨R, ρ, x, y, F, Δ, hx, hρ, hP, hpl⟩ := hAP L
  have hS : Setup ρ x (D1 ∪ Δ.roots.toFinset) := hPS R _ ρ x y F Δ _ hP fun u hu =>
    Finset.mem_union_right _ (Multiset.mem_toFinset.2 ((mem_roots hP.ne).2 hu))
  obtain ⟨g, hg, hcl⟩ := hAbs R _ ρ x _ hS
  refine ⟨D1 ∪ Δ.roots.toFinset, g, Finset.subset_union_left, fun d hd => ?_, hcl⟩
  obtain ⟨P, hPx, hrel⟩ := hg d hd
  obtain ⟨V, hV⟩ := hpl P
  exact ⟨V, lies R x hx P V.1 hV d hPx, fun z => keeps_iff R ρ hρ P V.1 hV (g d) hrel z⟩

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
