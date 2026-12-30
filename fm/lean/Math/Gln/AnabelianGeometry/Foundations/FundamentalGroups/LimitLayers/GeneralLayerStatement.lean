import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LayerStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def ForallLayerHypothesesGeneral (R : (As →+* UP U A) → (towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q) →
    (s : ℕ) → (Fin s → ∀ i, HPlace (k i) (L i)) → ℕ → Prop) : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q),
      IsLimNu (m := m) S nu Sf iota pl As J nuL →
      ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
        (∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) → ∀ j : ℕ, R J nuL s P j

def InducedGroupIsoExistsGeneral : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∃ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e

def InducedPreservesStabilizersGeneral : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∀ (t : ℕ) (H : Subgroup (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp),
        H ∈ (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).stab t ↔
          H.map (e i) ∈ (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).stab t

def InducedQuotientMapConjugateGeneral : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∃ q : Q, ∀ x,
        (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).nu (e i x) =
          q * (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).nu x * q⁻¹

def InducedPreservesCanonicalGensGeneral : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∀ (t : ℕ) (x : (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp),
        x ∈ (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).can t ↔
          e i x ∈ (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).can t

def InducedPreservesRankGeneral : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∀ H : Subgroup (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp,
        (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).rk (H.map (e i)) =
          (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).rk H

theorem layer_statement_of_inducedGroupIsoExistsGeneral (hG : InducedGroupIsoExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hS : InducedPreservesStabilizersGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hN : InducedQuotientMapConjugateGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hC : InducedPreservesCanonicalGensGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hR : InducedPreservesRankGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerDataAgreeGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j
  obtain ⟨e, he⟩ := hG hyp J nuL hnu s P hP j
  filter_upwards [he.1, hS hyp J nuL hnu s P hP j e he, hN hyp J nuL hnu s P hP j e he,
    hC hyp J nuL hnu s P hP j e he, hR hyp J nuL hnu s P hP j e he] with i hb h1 h2 h3 h4
  have hm : (MulEquiv.ofBijective (e i) hb).toMonoidHom = e i := MonoidHom.ext fun _ => rfl
  refine ⟨MulEquiv.ofBijective (e i) hb, ?_, ?_, ?_, ?_⟩
  · intro t H; rw [hm]; exact h1 t H
  · obtain ⟨q, hq⟩ := h2; exact ⟨q, fun x => hq x⟩
  · intro t x; exact h3 t x
  · intro H; rw [hm]; exact h4 H

end UltralimitFunctionField
end G
end PadicSections
