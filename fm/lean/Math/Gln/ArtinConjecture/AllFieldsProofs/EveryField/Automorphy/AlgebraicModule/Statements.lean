import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L

def AlgebraicModuleRowAction : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (L : V.Lift S δ ρ 0),
  IsConst V L → ∀ (𝒱' : Loc.Weight D.N) (j : ℕ) (u : V.ι),
  let M := V.alg' 𝒱' (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (L.j u)) u
  M.A 1 = 1 ∧ ∀ g ∈ iwahoriSubgroup₈ (V.𝒦 u) D.N, ∀ h ∈ iwahoriSubgroup₈ (V.𝒦 u) D.N, M.A (g * h) = M.A h * M.A g

def AlgebraicModuleTensorRep : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (L : V.Lift S δ ρ 0),
  IsConst V L → ∀ (𝒱' : Loc.Weight D.N) (j : ℕ),
  Sh.IsSmoothRep (V.rep (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (L.j u))) ∧
    Module.Free (Sh.TruncatedStageRing L.B j) (V.rep (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (L.j u)))

def AlgebraicModuleOfActionAndRep : Prop := AlgebraicModuleRowAction → AlgebraicModuleTensorRep → S1AlgMod

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule
