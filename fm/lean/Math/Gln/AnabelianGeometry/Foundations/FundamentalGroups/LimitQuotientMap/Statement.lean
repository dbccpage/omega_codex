import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralLayerStatement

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

def GermsDetectFrattiniGeneral : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J →
    ∀ a : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i),
      (∀ (y : twT (UP U k) Sf As l (Sst S Sf pl))
        (yi : ∀ i, twT (k i) (L i) (A i) l (Set.range fun c => S c i)),
        y ∈ FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl) →
        (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l m (Set.range fun c => S c i)) →
        J (y : As) = mk U (fun i => (yi i : A i)) →
        mk U (fun i => ((a i (yi i) : twT (k i) (L i) (A i) l _) : A i)) = mk U (fun i => (yi i : A i))) →
      ∀ᶠ i in (U : Filter ℕ), a i ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m

def LimitDatumGroupFiniteGeneral : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun _ nuL _ P j =>
    Finite (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp

end UltralimitFunctionField
end G
end PadicSections
