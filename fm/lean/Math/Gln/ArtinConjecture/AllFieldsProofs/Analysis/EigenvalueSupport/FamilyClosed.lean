import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyClosedOccurrence
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) {S : D.K.Lev}

def EigenvaluesOccurAt {E : PField p} {B : EveryFieldAutomorphy.Dom E} [Algebra ℤ_[p] B] (y : Sh.Datum D.N (StageRingProduct (TruncatedStageRing B)) S) (W : Tower D.N 𝔫.K (TruncatedStageRing B))
    {ι : Type} (T : ι → 𝔫.Ops D.N S (TruncatedStageRing B)) (c : ι → B) (b : B.Pt) (f : ArtinAllFields.Pat.OO B →+* PadicAlgCl p) : Prop :=
  ∃ (n : ℤ) (hh : ((𝔫.cx S (f.comp (Sh.lim B)) ⊥).obj ((𝔫.sharp y).obj W)).homology n), hh ≠ 0 ∧ ∀ a,
    (HomologicalComplex.homologyMap ((𝔫.op (f.comp (Sh.lim B)) ⊥ (T a)).app ((𝔫.sharp y).obj W)) n).hom hh = b.f (c a) • hh

set_option maxHeartbeats 1000000 in
theorem family_closed {E : PField p} (B : EveryFieldAutomorphy.Dom E) [Algebra ℤ_[p] B]
    {y : Sh.Datum D.N (StageRingProduct (TruncatedStageRing B)) S} {u : ℕ} {W : Tower D.N 𝔫.K (TruncatedStageRing B)} (h : 𝔫.IsFin y u W) (ok : y.Ok)
    {ι : Type} (T : ι → 𝔫.Ops D.N S (TruncatedStageRing B))
    (comm : ∀ a a', ArtinAllFields.OperatorCalculus.Htpy ((𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y).obj W) ≫ (𝔫.op (Sh.lim B) ⊥ (T a')).app ((𝔫.sharp y).obj W))
      ((𝔫.op (Sh.lim B) ⊥ (T a')).app ((𝔫.sharp y).obj W) ≫ (𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y).obj W)))
    (c : ι → B) (Z : B.Pt → Prop) (hZ : B.Dense Z)
    (hocc : ∀ b, Z b → ∃ f : ArtinAllFields.Pat.OO B →+* PadicAlgCl p, (∀ a, f (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b.f a) ∧ EigenvaluesOccurAt y W T c b f)
    (b : B.Pt) (f : ArtinAllFields.Pat.OO B →+* PadicAlgCl p) (hf : ∀ a, f (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b.f a) : EigenvaluesOccurAt y W T c b f :=
  FamilyClosed.main B h ok T comm c Z hZ hocc b f hf

end ArtinAllFieldsProofs.InducedTowerSupport
