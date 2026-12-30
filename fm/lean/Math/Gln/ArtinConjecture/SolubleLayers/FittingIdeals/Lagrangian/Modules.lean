import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.LayersAtPoint

noncomputable section
namespace ArtinSoluble.R.Slice
open Charts Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (X : Slice D) [X.Principal]

structure LagrangianModules where
  𝓛 : Bool → ∀ (L : D.Layer) (Q : Finset D.Probe),
    Submodule (X.O (⊥ : D.Pt X.toSliceRing)) (L.Places Q ⊕ L.Places Q → X.O (⊥ : D.Pt X.toSliceRing))
  act_mem : ∀ {t} {L : D.Layer} {Q}, L.Safe → L.Splits Q → ∀ (g : L.Gal) {v}, v ∈ 𝓛 t L Q →
    v ∘ Sum.map (fun a => (a.1, g * a.2)) (fun a => (a.1, g * a.2)) ∈ 𝓛 t L Q
  pull_mem : ∀ {t} {L B : D.Layer} {Q}, L.Safe → L.Splits Q → ∀ (h : L ≤ B) {v}, v ∈ 𝓛 t B Q →
    v ∘ Sum.map (fun a => (a.1, Layer.res h a.2)) (fun a => (a.1, Layer.res h a.2)) ∈ 𝓛 t L Q
  Unit : Bool → ∀ (L : D.Layer) (Q : Finset D.Probe), D.Pt X.toSliceRing → Finset (L.Places Q) → Prop
  exists_chart : ∀ {t L Q y J}, X.SafeAt L Q y → Unit t L Q y J →
    ∃ A : Matrix (L.Places Q) (L.Places Q) (X.O y), 𝓛 t L Q = graph J (A.map ((X.reduction D.Γ).spec bot_le))
  unit_bot : ∀ {t L Q y J}, X.SafeAt L Q y → Unit t L Q y J → Unit t L Q ⊥ J
  unit_map : ∀ {t L Q Q' y J}, X.SafeAt L Q' y → ∀ h : Q ⊆ Q', Unit t L Q y J → Unit t L Q' y (J.map (L.placesEmb h))
  unit_up : ∀ {t B L Q y I J}, X.SafeAt B Q y → ∀ h : L ∈ Cube.layers B Q (Cube.harmlessSet y), L.Safe →
    (∀ z : L.Places Q, z ∈ I ↔ (z.1, Layer.res h.1 z.2) ∈ J) → Unit t B Q y J → Unit t L Q y I
  𝓛_shrink : ∀ {t} {L : D.Layer} {Q Q' J}, L.Safe → L.Splits Q' → ∀ h : Q ⊆ Q', Unit t L Q ⊥ J → ∀ {A},
    𝓛 t L Q' = graph (J.map (L.placesEmb h)) A → 𝓛 t L Q = graph J (A.submatrix (L.placesEmb h) (L.placesEmb h))
  finrank_le : ∀ {L : D.Layer} {Q J J'}, L.Safe → L.Splits Q → Unit false L Q ⊥ J → Unit true L Q ⊥ J' →
    Module.finrank (X.O (⊥ : D.Pt X.toSliceRing)) ↥(𝓛 false L Q ⊔ 𝓛 true L Q) ≤ Fintype.card (L.Places Q) + L.r
  relabel : Relabel D
  reduces : ∀ {B : D.Layer} {Q y} t, B.IsAnticyclotomic₂ → B.Clean X.n ∨ y = ⊥ → B.Sufficient y Q →
    ∃ (J : _) (A : Matrix (B.Places Q) (B.Places Q) (X.O y)), Unit t B Q y J ∧
      𝓛 t B Q = graph J (A.map ((X.reduction D.Γ).spec bot_le)) ∧
      (graph J (A.map ((X.reduction D.Γ).red y))).map (relabel.equiv B Q _).toLinearMap =
        B.selmerBundle X.toSliceRing Q (Localization.AtPrime y.asIdeal) (D.side t).ConjugatePlaces

end ArtinSoluble.R.Slice
