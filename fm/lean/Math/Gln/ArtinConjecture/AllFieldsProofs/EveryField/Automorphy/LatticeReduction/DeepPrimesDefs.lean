import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.DeepPrimesStatements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L

def S1DeepPStage : Prop := ArtinAllFieldsProofs.EfAuto.AlgebraicModule.ChartZeroIn → ∀ (p N : ℕ) [Fact p.Prime] (K R ι : Type) [Fintype ι] [Field K]
  [NumberField K] [CommRing R] [Sh.IsSt p R] (X : ArtinAllFields.Cx.Side p K) (g : ι → Sh.Gen K) (η : ι → Polynomial R) (I : Ideal R)
  (L : Set (ArtinAllFields.Cx.Pl K)) (𝒜 : Set (ArtinAllFields.Cx.Pos K)), Sh.IsChart p g η I → p ≠ 2 → η = 0 → 𝒜 = ∅ →
  ArtinAllFields.Cx.IsLev p L → ArtinAllFields.Cx.IsLev p (ArtinAllFields.Cx.wild p K) → ArtinAllFields.Cx.wild p K ⊆ L →
  L \ ArtinAllFields.Cx.wild p K = Set.range (fun j => (g j).w) →
  ∀ V : Sh.RepCochainComplex R (ArtinAllFields.Cx.GA K N), (∀ k, Sh.IsMod (ArtinAllFields.Cx.wild p K) (V.X k)) →
  ∃ φ : (Sh.tot (Sh.chains X L (Sh.idRel N R L) 𝒜)).obj ((Sh.onComplexes (tensorRight (Sh.chart p N g η))).obj V) ≅
      (Sh.tot (Sh.chains X (ArtinAllFields.Cx.wild p K) (Sh.idRel N R (ArtinAllFields.Cx.wild p K)) 𝒜)).obj V,
    ∀ (w : ArtinAllFields.Cx.Pl K) (k : ℕ), w ∉ L →
      (Sh.totMap ((Sh.Oper.hecke X L w k).nat (Sh.idRel N R L) 𝒜)).app ((Sh.onComplexes (tensorRight (Sh.chart p N g η))).obj V) ≫ φ.hom =
        φ.hom ≫ (Sh.totMap ((Sh.Oper.hecke X (ArtinAllFields.Cx.wild p K) w k).nat (Sh.idRel N R (ArtinAllFields.Cx.wild p K)) 𝒜)).app V

def S1DeepPPatch : Prop := ∀ (R : ℕ → Type) [∀ j, CommRing (R j)] (A ι : Type) [CommRing A] (x : Sh.StageRingProduct R →+* A),
  Sh.FactorsThroughGerm x → ∀ (Y Y' : ∀ i : ArtinAllFields.Pat.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (φ : ∀ i, Y i ⟶ Y' i) (t : ι → ∀ i, Y i ⟶ Y i)
  (t' : ι → ∀ i, Y' i ⟶ Y' i),
  (∀ᶠ i in ArtinAllFields.Pat.StageUltrafilter₃, IsIso (φ i)) → (∀ k, ∀ᶠ i in ArtinAllFields.Pat.StageUltrafilter₃, t k i ≫ φ i = φ i ≫ t' k i) →
  ∃ e : (Sh.patchingFunctor x).obj Y ≅ (Sh.patchingFunctor x).obj Y', e.hom = (Sh.patchingFunctor x).map (X := Y) (Y := Y') φ ∧
    ∀ k, (Sh.patchingFunctor x).map (X := Y) (Y := Y) (t k) ≫ e.hom = e.hom ≫ (Sh.patchingFunctor x).map (X := Y') (Y := Y') (t' k)

def S1DeepPJoin : Prop := S1DeepPStage → S1DeepPPatch → ArtinAllFieldsProofs.EfAuto.AlgebraicModule.DeepPrimesStatements.S1DeepIso

end ArtinAllFieldsProofs.EfAuto
