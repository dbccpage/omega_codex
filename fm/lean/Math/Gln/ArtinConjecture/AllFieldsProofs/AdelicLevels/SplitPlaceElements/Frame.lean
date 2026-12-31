import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SplitPlaceComponent
open UnitaryBaseChange
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open scoped TensorProduct

variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅]
  [StarRing 𝔅] [StarModule E 𝔅] (Z : Fr E n 𝔅)

include Z in
theorem localComponent_star_eq_one (w : Pl E) {g : FiniteAdelicUnits₃ E 𝔅} (h : prW (cP w) g = 1) : prW w (star g) = 1 := by
  have e := Z.star_loc (cP w) g 1 (by rw [h, map_one])
  rwa [UnitaryLift.conjPlace_conjPlace₆, star_one, map_one] at e

theorem star_inv_of (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : star g.1 = g.1⁻¹ := eq_inv_of_mul_eq_one_left g.2

include Z in
theorem localComponent_conjPlace_eq (w : Pl E) {g g' : FiniteAdelicUnitaryGroup₃ E 𝔅} (h : prW w g.1 = prW w g'.1) : prW (cP w) g.1 = prW (cP w) g'.1 := by
  have e := Z.star_loc w g.1 g'.1 h
  rw [star_inv_of, star_inv_of, map_inv, map_inv, inv_inj] at e
  exact e

include Z in
theorem eq_of (w : Pl E) {g g' : FiniteAdelicUnitaryGroup₃ E 𝔅} (h : prW w g.1 = prW w g'.1)
    (ho : ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = prW u g'.1) : g = g' := by
  refine Subtype.ext (Z.ext _ _ fun u => ?_)
  by_cases h1 : u = w
  · rw [h1]; exact h
  by_cases h2 : u = cP w
  · rw [h2]; exact localComponent_conjPlace_eq Z w h
  exact ho u h1 h2

include Z in
theorem exists_loc (w : Pl E) (hc : cP w ≠ w) (a : (LocalisedAlgebra 𝔅 w)ˣ) :
    ∃ g : FiniteAdelicUnitaryGroup₃ E 𝔅, prW w g.1 = a ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1 := by
  have hs : ∀ u, u ≠ cP w → prW u (star (Z.inc w a)) = 1 := fun u hu => by
    refine localComponent_star_eq_one Z u (Z.inc_ne w a (cP u) fun e => hu ?_)
    rw [← e, UnitaryLift.conjPlace_conjPlace₆]
  have hcm : Z.inc w a * star (Z.inc w a) = star (Z.inc w a) * Z.inc w a := by
    refine Z.ext _ _ fun u => ?_
    by_cases h1 : u = cP w
    · rw [map_mul, map_mul, Z.inc_ne w a u (h1 ▸ hc), one_mul, mul_one]
    · rw [map_mul, map_mul, hs u h1, one_mul, mul_one]
  refine ⟨⟨Z.inc w a * (star (Z.inc w a))⁻¹, ?_⟩, ?_, fun u h1 h2 => ?_⟩
  · show star (Z.inc w a * (star (Z.inc w a))⁻¹) * (Z.inc w a * (star (Z.inc w a))⁻¹) = 1
    rw [star_mul, star_inv, star_star]
    calc (Z.inc w a)⁻¹ * star (Z.inc w a) * (Z.inc w a * (star (Z.inc w a))⁻¹)
        = (Z.inc w a)⁻¹ * (star (Z.inc w a) * Z.inc w a) * (star (Z.inc w a))⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [← hcm]; group
  · rw [map_mul, map_inv, hs w (Ne.symm hc), inv_one, mul_one, Z.inc_self]
  · rw [map_mul, map_inv, hs u h2, inv_one, mul_one, Z.inc_ne w a u h1]

theorem gl_inj {w : Pl E} (hw : w ∉ Z.SB) : Function.Injective (Z.gl hw) :=
  Units.map_injective (Z.ψ w hw).injective

theorem exists_gl (w : Pl E) (hw : w ∉ Z.SB) (hc : cP w ≠ w) (x : GLv (Fin (2 * n + 1)) w) :
    ∃ g : FiniteAdelicUnitaryGroup₃ E 𝔅, Z.gl hw (prW w g.1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1 := by
  obtain ⟨g, hg, hg'⟩ := exists_loc Z w hc (Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom x)
  exact ⟨g, by rw [hg]; ext i j; simp, hg'⟩

theorem eq_one_of_localComponent_rationalPoint_eq_one (w : Pl E) {γ : UnitarySubgroupOfUnits 𝔅} (h : prW w (rationalUnitaryInclusion γ).1 = 1) : γ = 1 := by
  refine Subtype.ext (Units.ext ?_)
  have e : ((prW w (rationalUnitaryInclusion γ).1 : (LocalisedAlgebra 𝔅 w)ˣ) : LocalisedAlgebra 𝔅 w) = (1 : Fv E w) ⊗ₜ[E] (γ.1 : 𝔅) := by
    show Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] (γ.1 : 𝔅)) = _
    simp
  rw [h, Units.val_one] at e
  exact Algebra.TensorProduct.includeRight_injective (R := E) (A := Fv E w) (B := 𝔅)
    (algebraMap E (Fv E w)).injective (e.symm.trans (map_one _).symm)

end ArtinAllFieldsProofs.SplitPlaceComponent
