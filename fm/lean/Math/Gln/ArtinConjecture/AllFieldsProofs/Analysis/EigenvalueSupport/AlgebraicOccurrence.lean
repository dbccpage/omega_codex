import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyClosed
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.ClosedPsi
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} {V : An.Block D 𝔫} {S : D.K.Lev}

theorem occurs_iff_occursAt_algebraic {δ : EveryFieldAutomorphy.Chars D (PadicAlgCl p)} {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)}
    {η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p} (L : V.Lift S δ ρ η)
    (π : ∀ (R : Type) [CommRing R], (L.B →+* R) → RepCochainComplex R (ArtinAllFields.Cx.GA 𝔫.K D.N))
    (c : {v : D.K.Prime // v ∉ S.primes} × ℕ → L.B)
    (hc : ∀ a, L.b.f (c a) = (ρ (ArtinAllFields.Gal.frob a.1.1)).charpolyRev.coeff a.2) :
    L.HeckePolynomialsOccur π ↔ EigenvaluesOccurAt L.y.st ((𝔫.blkWild L.y.st V.blk).obj fun i => π (TruncatedStageRing L.B i.1) (algebraMap _ _))
      (fun a => 𝔫.hecke D.N S (TruncatedStageRing L.B) a.1.1 a.2) c L.b L.f := by
  unfold Lift.HeckePolynomialsOccur EigenvaluesOccurAt
  simp only [Prod.forall, Subtype.forall, hc]

end ArtinAllFieldsProofs.InducedTowerSupport.ClosedPsi
