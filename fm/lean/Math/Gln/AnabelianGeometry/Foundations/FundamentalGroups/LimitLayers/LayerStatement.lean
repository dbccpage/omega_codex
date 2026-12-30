import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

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

abbrev CurveLayerDatum {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (j i : ℕ) : Dat Q :=
  FrattiniFrame.dat (k i) (L i) (A i) l m b j (fun c => S c i) (nu i) (ze i) (fun a => P a i)

abbrev LimitLayerDatum (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q) {s : ℕ}
    (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ) : Dat Q :=
  FrattiniFrame.dat (UP U k) Sf As l m b j (fun c => pl (S c)) nuL (mk U ze) (fun a => pl (P a))

def IsInducedLayerMap (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q) {s : ℕ}
    (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)
    (e : ∀ i, (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp →*
      (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp) : Prop :=
  (∀ᶠ i in (U : Filter ℕ), Function.Bijective (e i)) ∧
  ∀ (gL : towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))
    (gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
    (∀ᶠ i in (U : Filter ℕ), e i (QuotientGroup.mk' _ (gi i)) = QuotientGroup.mk' _ gL) →
    ∀ (y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))
      (yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
      y ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) →
      (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) →
      J (y : As) = mk U (fun i => (yi i : A i)) →
      J ((gL y : twT (UP U k) Sf As l _) : As) = mk U (fun i => ((gi i (yi i) : twT (k i) (L i) (A i) l _) : A i))

def ForallLayerHypotheses (R : (As →+* UP U A) → (towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q) →
    (s : ℕ) → (Fin s → ∀ i, HPlace (k i) (L i)) → ℕ → Prop) : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q),
      IsLimNu (m := m) S nu Sf iota pl As J nuL →
      ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
        (∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) → ∀ j : ℕ, R J nuL s P j

def InducedGroupIsoExists : Prop :=
  ForallLayerHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∃ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e

def InducedPreservesStabilizers : Prop :=
  ForallLayerHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∀ (t : ℕ) (H : Subgroup (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp),
        H ∈ (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).stab t ↔
          H.map (e i) ∈ (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).stab t

def InducedQuotientMapConjugate : Prop :=
  ForallLayerHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∃ q : Q, ∀ x,
        (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).nu (e i x) =
          q * (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).nu x * q⁻¹

def InducedPreservesCanonicalGens : Prop :=
  ForallLayerHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∀ (t : ℕ) (x : (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp),
        x ∈ (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).can t ↔
          e i x ∈ (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).can t

def InducedPreservesRank : Prop :=
  ForallLayerHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ᶠ i in (U : Filter ℕ), ∀ H : Subgroup (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp,
        (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).rk (H.map (e i)) =
          (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).rk H

theorem layer_statement_of_inducedGroupIsoExists (hG : InducedGroupIsoExists (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hS : InducedPreservesStabilizers (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hN : InducedQuotientMapConjugate (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hC : InducedPreservesCanonicalGens (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hR : InducedPreservesRank (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerDataAgree (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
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
