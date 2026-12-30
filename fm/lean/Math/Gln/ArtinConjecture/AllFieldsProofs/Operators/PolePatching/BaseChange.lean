import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.FarOperators
import Gln.ArtinConjecture.AllFieldsProofs.Operators.StageBaseChange.Charts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.FiniteTypeTowerStage
open CategoryTheory MonoidalCategory ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
open IsLocalRing

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Num F} {S : F.Lev} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] {y : Datum N (StageRingProduct (TruncatedStageRing Λ)) S} {V : Tower N D.K (TruncatedStageRing Λ)}

theorem isLev_lev (ok : y.Ok) (m : ℕ) : IsLev p (D.lev S m) := D.isLev S m

theorem stage_over (ok : y.Ok) (tw : IsTower (wild p _) V) (i : StageIndex₂) (hc : IsChart p (fun v : Tame S => D.gen v i.2) (y.at_ i).poly (nilradical _)) {R' : Type} [CommRing R'] [IsSt p R'] (φ : TruncatedStageRing Λ i.1 →+* R')
    {V' : RepCochainComplex R' (GA D.K N)} (b : ComplexBaseChangeData φ (V i) V') {A : Set (Pos D.K)} (hA : A = ∅ ∨ A = .univ) :
    ∃ (M' : Rep.{0} R' (GA D.K N)) (U' : Tame S × Fin N → (M' ⟶ M')) (c' : ∀ a a', NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R' (GA D.K N))).map (U' a)) (ComplexShape.up ℤ) ≫
        NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R' (GA D.K N))).map (U' a')) (ComplexShape.up ℤ) =
      NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R' (GA D.K N))).map (U' a')) (ComplexShape.up ℤ) ≫
        NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R' (GA D.K N))).map (U' a)) (ComplexShape.up ℤ))
      (s' : Tame S × Fin N → R') (top : ℤ), IsMod (D.lev S i.2 \ wild p _) M' ∧
      PatchedBaseChange.IsOver φ top ((tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) A)).obj ((D.sharp y).obj V i))
        ((tot (chains D.X (D.lev S i.2) (idRel N R' (D.lev S i.2)) A)).obj (kos.obj ((Kos.ofNat (Φ := onComplexes (tensorRight M'))
          (fun a => NatTrans.mapHomologicalComplex ((tensoringRight _).map (U' a)) _) c' s').obj V')))
        (fun T : Oper N (TruncatedStageRing Λ i.1) D.X (D.lev S i.2) => (totMap (T.nat (idRel N _ (D.lev S i.2)) A)).app ((D.sharp y).obj V i))
        (fun T => (totMap ((T.push φ (D.lev S i.2)).nat (idRel N R' (D.lev S i.2)) A)).app _) :=
  ArtinAllFieldsProofs.StageOverChart.stage_over_chart ok tw i hc φ b hA

end ArtinAllFieldsProofs.FiniteTypeTowerStage
