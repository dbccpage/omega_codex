import Gln.AnabelianGeometry.ReciprocityLaw.Layers.BaseChange
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateConditions
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateDeterminant
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierComposition
import Gln.AnabelianGeometry.ReciprocityLaw.StrongStatement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Weights Matrix PullBack

theorem hasWeightOneAt_of_isBalancedAt {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ}
    [Fact p.Prime] (hX : X.IsHyperbolic) (hT : X.HodgeTateAt p)
    (hB : ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal → IsBalancedAt X p v) : X.HasWeightOneAt p := by
  obtain ⟨Y, V, hN⟩ := exists_layer_ne_zero p hX
  obtain ⟨V'⟩ := nonempty_layer hX.type (Y.withCusps ∅) p
  obtain ⟨κ, -⟩ := Embedding.exists_extension (IsAlgClosed.lift : K →ₐ[ℚ] PadicAlgCl p).toRingHom
  refine ⟨_, V', embedding Y κ, fun h => ?_⟩
  obtain ⟨v, hp, hv⟩ := exists_isOver K (embedding Y κ)
  obtain ⟨a, ha, hW⟩ := hB v hp Y V _ hv
  obtain ⟨A, hs, hA⟩ := exists_quotient V V'
  obtain ⟨B, hAB⟩ := mulVec_surjective_iff_exists_right_inverse.1 hs
  have top := hT _ V' (embedding Y κ)
  rw [h, sup_bot_eq] at top
  suffices a = 0 by omega
  refine hW.unique (hasHodgeTateWeight_zero (eq_top_mono (Parts.map_hodgeTatePart_le hA 0) ?_))
  rw [top, Submodule.map_top, LinearMap.range_eq_top]
  exact mulVec_surjective_iff_exists_right_inverse.2
    ⟨B.map (algebraMap _ _), by rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]⟩

theorem hodgeTateComplements_of (hodgeTate : HodgeTateOfCurve) (curve : WeightsOfLocalCurve)
    (model : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsCurve →
      Nonempty (X.Model K))
    (kept : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsCurve →
      ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal) : HodgeTateComplements := by
  intro K _ _ X g n hgn h
  refine ⟨fun R => ((X.withCusps ∅).exists_level R).imp fun Y hY =>
    ⟨hY, nonempty_layer ⟨g, n, hgn, h⟩ Y⟩, fun hC p _ odd => ?_⟩
  have hX : X.IsHyperbolic := ⟨⟨g, n, hgn, h⟩, kept K X hC⟩
  have places := baseChange K X hX (model K X hC).some
  have hT := (conversion.hodgeTateAt_iff K X hX.type p).2 fun ι =>
    (exists_induces ι).elim fun v hv => hodgeTate K X hX p ι v odd hv.2 (places v)
  exact ⟨hT, hasWeightOneAt_of_isBalancedAt hX hT fun v hv => (curve K X hX p odd v (places v) hv).2⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
