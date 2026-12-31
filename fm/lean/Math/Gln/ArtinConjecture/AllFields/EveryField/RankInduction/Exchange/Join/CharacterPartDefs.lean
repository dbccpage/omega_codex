import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LongExactSequences
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Ext
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex
open CategoryTheory IsLocalRing ArtinAllFields.CyclicPatchedModules
variable {B B' : Type} {Ω : Type*} [CommRing B] [CommRing B']

variable (B Ω) in
structure OrdinaryComplexParts where
  X : CyclicPatchedModules.Cx B
  op : Ω → (X ⟶ X)

structure Unital (𝔐 : Set Ω) (θ : Ω → B) (z : Ω →₀ B) : Prop where
  supp : ∀ T ∈ z.support, T ∈ 𝔐
  unit : IsUnit (Finsupp.linearCombination B θ z)

abbrev emap (f : B →+* B') (e : Ω →₀ B) : Ω →₀ B' := e.mapRange f f.map_zero

namespace OrdinaryComplexParts
variable (X Y : OrdinaryComplexParts B Ω) (𝔐 : Set Ω) (θ : Ω → B) (e : Ω →₀ B)

def act : X.X ⟶ X.X := Finsupp.linearCombination B X.op e
abbrev bc (f : B →+* B') : OrdinaryComplexParts B' Ω := ⟨(ArtinAllFields.OperatorCalculus.tens f).cx.obj X.X, fun T => (ArtinAllFields.OperatorCalculus.tens f).cx.map (X.op T)⟩
def Eqv : Prop := InductionComplexes.Eqv X.op Y.op

structure IsFin [Monoid Ω] : Prop where
  perf : ∃ u, IsUnit u ∧ Sh.Perf u X.X
  bd : ∃ b, ∀ i > b, Subsingleton (X.X.X i)
  hom : ∃ f : Ω →* End X.X, ⇑f = X.op

def Absent : Prop := ∃ z, Unital 𝔐 θ z ∧ ∀ j, HomologicalComplex.homologyMap (X.act z) j = 0

structure IsTr (c : ℕ) (γ : CyclicPatchedModules.Mat X.X Y.X) : Prop where
  ch : IsChainMapMod ⊥ c γ
  inter : ∀ T ∈ 𝔐, CyclicPatchedModules.Inter ⊥ c γ (X.op T) (Y.op T)

structure Sees (j : ℤ) (c : ℕ) (γ : CyclicPatchedModules.Mat X.X Y.X) : Prop extends IsTr X Y 𝔐 c γ where
  ex : ∃ i, i + c = j ∧ ∃ y ∈ cyc X.X ⊥ i, ∃ ε : Y.X.X j →ₗ[B] B, (∀ z ∈ boundary₂ Y.X ⊥ j, ε z = 0) ∧ ∀ T ∈ 𝔐, ε (((Y.op T).f j).hom (γ i j y)) = θ T

abbrev SeesAt (f : B →+* B') (θ : Ω → B') (j : ℤ) (c : ℕ) (γ : CyclicPatchedModules.Mat X.X Y.X) : Prop := Sees (X.bc f) (Y.bc f) 𝔐 θ j c (coefficientGradedMap (ArtinAllFields.OperatorCalculus.tens f) γ)

variable [IsLocalRing B]

structure Part where
  P : CyclicPatchedModules.Cx B
  ι : P ⟶ X.X
  π : X.X ⟶ P
  ff : IsTermwiseFiniteFree P
  min : ArtinAllFields.OperatorCalculus.Minimal P
  ιπ : ArtinAllFields.OperatorCalculus.Htpy (ι ≫ π) (𝟙 _)
  πι : ArtinAllFields.OperatorCalculus.Htpy (π ≫ ι) (X.act e)

def Prim : Prop := ∃ m : X.Part e, ∀ z, Unital 𝔐 θ z → IsIso (m.ι ≫ X.act z ≫ m.π)

def Resolves (j : ℤ) (I : Ideal B) (val : Ω → B) : Prop := ∃ m : X.Part e, CommonCurve.IsRes m.P j I ∧ ∀ T, HasVal ⊥ j (m.ι ≫ X.op T ≫ m.π) (val T)

end ArtinAllFields.EF.RankInduction₂.Ex.OrdinaryComplexParts
