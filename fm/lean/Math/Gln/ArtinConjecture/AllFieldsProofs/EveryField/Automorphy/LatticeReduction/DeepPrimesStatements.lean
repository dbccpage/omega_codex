import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule.DeepPrimesStatements
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory
open ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule

def S1DeepTransfer : Prop := ∀ {A 𝕋 K : Type} [CommRing A] [Zero K] (C C' : ArtinAllFields.OperatorCalculus.Cx A) (e : C ≅ C')
  (act : 𝕋 → End C) (act' : 𝕋 → End C') (θ : 𝕋 → K),
  (∀ T, act T ≫ e.hom = e.hom ≫ act' T) → Absent C act θ → Absent C' act' θ

def S1DeepIso : Prop := ChartZeroIn → ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫)
  (S : D.K.Lev), S.IsDeep → ∀ (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p))
  (L : V.Lift S δ ρ 0), IsConst V L → ∀ Tw : Sh.Tower D.N 𝔫.K (Sh.TruncatedStageRing L.B), Sh.IsTower (ArtinAllFields.Cx.wild p 𝔫.K) Tw →
  ∃ e : (wildPatchedComplex 𝔫 (L.f.comp (Sh.lim L.B))).obj Tw ≅ (𝔫.cx S (L.f.comp (Sh.lim L.B)) ⊥).obj ((𝔫.charted L.y.st).obj Tw),
    ∀ k : FixedTameHeckeIndex S, heckeW 𝔫 S (L.f.comp (Sh.lim L.B)) Tw k ≫ e.hom =
      e.hom ≫ towerHeckeOperator 𝔫 S (L.f.comp (Sh.lim L.B)) ((𝔫.charted L.y.st).obj Tw) k

def S1DeepJ : Prop := S1DeepTransfer → S1DeepIso → S1Deep

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule.DeepPrimesStatements
