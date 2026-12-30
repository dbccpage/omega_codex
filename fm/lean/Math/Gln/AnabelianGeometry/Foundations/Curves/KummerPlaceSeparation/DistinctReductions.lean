import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.UniqueRingPreserved

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem kummerReductionSep_contra {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {F' : Type} [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
    {Fb' : Type} [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
    {l : ℕ} (hl : 0 < l) (hlk : (l : IsLocalRing.ResidueField O) ≠ 0)
    (G : GoodRed E O F Fb) (G' : GoodRed E O F' Fb') (hrp' : G'.DegreeOnePlaceReductionUnique)
    (hcomap : G'.A.comap (algebraMap F F') = G.A)
    (huniq : ∀ B : ValuationSubring F', B.comap (algebraMap F F') = G.A → B = G'.A)
    (hcompat : ∀ a : F, a ∈ G.A → G'.red (algebraMap F F' a) = algebraMap Fb Fb' (G.red a))
    {f : F} (hf : f ∈ G.A) {y : F'} (hy : y ^ l = algebraMap F F' f) {yb : Fb'}
    (hyb : G'.red y = yb) (hybl : yb ^ l = algebraMap Fb Fb' (G.red f))
    {ξ : E} (hξl : ξ ^ l = 1) (hξ1 : ξ ≠ 1) (σ : F' ≃ₐ[F] F') (hσy : σ y = algebraMap E F' ξ * y)
    (P₁ P₂ : HPlace E F') (hP₁ : P₁.deg = 1) (hrel : ∀ x, x ∈ P₁.1 ↔ σ x ∈ P₂.1)
    (W' : HPlace (IsLocalRing.ResidueField O) Fb') (hR₁ : G'.RedAt P₁ W') (hR₂ : G'.RedAt P₂ W')
    (Wb : HPlace (IsLocalRing.ResidueField O) Fb) (hWb : W'.1.comap (algebraMap Fb Fb') = Wb.1)
    {tb : Fb} (htb : tb ≠ 0) {k₁ : ℤ}
    (hfb : Wb.1.valuation (G.red f) = Wb.1.valuation tb ^ ((l : ℤ) * k₁)) : False := by
  set k := IsLocalRing.ResidueField O
  set σr : F' ≃+* F' := σ.toRingEquiv
  have hA : ∀ x, σr x ∈ G'.A ↔ x ∈ G'.A := algEquiv_mem_iff_of_unique_over G.A G'.A huniq hcomap σ
  have hσc : ∀ c : E, σr (algebraMap E F' c) = algebraMap E F' c := fun c => by
    change σ (algebraMap E F' c) = _
    rw [IsScalarTower.algebraMap_apply E F F', AlgEquiv.commutes]
  have hbc := inducedAutOnReduction_algebraMap G' σr hA hσc
  set sb := InducedAutOnReduction G' σr hA
  have hR := redAt_placeComapSurjective G' σr hA hσc hbc P₂ W' hR₂
  have hpl : PlaceComapOfSurjective P₂ σr.toRingHom hσc σr.surjective = P₁ := by
    apply Subtype.ext
    ext x
    exact (hrel x).symm
  rw [hpl] at hR
  obtain ⟨⟨W0, hW0, hW0d⟩, hun⟩ := hrp' P₁ hP₁
  have hWW := hun W' _ hR₁ hR
  have hW'deg : W'.deg = 1 := by rw [hun W' W0 hR₁ hW0]; exact hW0d
  have hsW : ∀ x, sb x ∈ W'.1 ↔ x ∈ W'.1 := by
    intro x
    conv_rhs => rw [hWW]
    rfl
  have hvt : Wb.1.valuation tb ≠ 0 := (Valuation.ne_zero_iff _).2 htb
  set gb : Fb := tb ^ k₁ with hgb
  have hgb0 : gb ≠ 0 := zpow_ne_zero _ htb
  set ub : Fb := G.red f / gb ^ l with hub
  have hub1 : Wb.1.valuation ub = 1 := by
    rw [hub, map_div₀, map_pow, hgb, map_zpow₀, hfb, ← zpow_natCast, ← zpow_mul, mul_comm k₁,
      div_self (zpow_ne_zero _ hvt)]
  have hfA' : algebraMap F F' f ∈ G'.A := by
    have : f ∈ G'.A.comap (algebraMap F F') := by rw [hcomap]; exact hf
    exact this
  have hyA : y ∈ G'.A := by
    rw [← G'.A.valuation_le_one_iff]
    by_contra h
    push Not at h
    have h2 := one_lt_pow₀ h hl.ne'
    rw [← map_pow, hy] at h2
    exact absurd ((G'.A.valuation_le_one_iff _).2 hfA') (not_le.2 h2)
  have hσyb : sb yb = algebraMap k Fb' (IsLocalRing.residue O ⟨ξ, rootOfUnity_mem_valuationSubring O hl hξl⟩) * yb := by
    have hξO := rootOfUnity_mem_valuationSubring O hl hξl
    rw [← hyb, inducedAutOnReduction_red G' σr hA hyA]
    change G'.red (σ y) = _
    rw [hσy, goodRed_red_mul₂ G' ((G'.int_iff ξ).2 hξO) hyA, goodRed_red_algebraMap G' hξO]
  have hσgb : sb (algebraMap Fb Fb' gb) = algebraMap Fb Fb' gb := by
    obtain ⟨a, ha⟩ := G.res_surj gb
    have e : gb = G.red a := by rw [Defs_red_mem G a.2]; exact ha.symm
    have haA : algebraMap F F' a ∈ G'.A := by
      have : (a : F) ∈ G'.A.comap (algebraMap F F') := by rw [hcomap]; exact a.2
      exact this
    rw [e, ← hcompat a a.2, inducedAutOnReduction_red G' σr hA haA]
    change G'.red (σ (algebraMap F F' a)) = _
    rw [AlgEquiv.commutes]
  set zb : Fb' := yb / algebraMap Fb Fb' gb with hzbdef
  have hzb : zb ^ l = algebraMap Fb Fb' ub := by
    rw [hzbdef, div_pow, hybl, hub, map_div₀, map_pow]
  have hzb1 : W'.1.valuation zb = 1 := valuation_eq_one_of_pow_eq_unit hWb hl hub1 hzb
  have hσzb : sb zb = algebraMap k Fb' (IsLocalRing.residue O ⟨ξ, rootOfUnity_mem_valuationSubring O hl hξl⟩) * zb := by
    rw [hzbdef, map_div₀, hσyb, hσgb, mul_div_assoc]
  exact false_of_unit_eigenvector_of_place_stable W' hW'deg sb hbc hsW zb hzb1 _ (residue_rootOfUnity_ne_one O hl hlk hξl hξ1) hσzb

end G
end PadicSections
