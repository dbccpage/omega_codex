import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.LimitSide
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthArgument.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LiftingStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForthAssembly

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections CountableModels FamilyLimitIsomorphism GeneralFamilyTypeFiniteness CurveSequenceStatements PointSequenceExtension ModelClosureEmbedding PlacesOverModel BackAndForthLimit

def UltralimitHypotheses : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    Uncountable (UP U (kS F)) ∧
    ∀ (n : ℕ) (s : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n) (D : GeneralUltralimitData F U fun i => (s i).i),
      FramedObjectHypotheses (A := D.As) F.l F.m F.b (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL
        (mk U fun i => F.ze (s i).i) (fun a => D.pl (PS F s hs a))

def C1All : Prop :=
  ∀ (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F] [Algebra k1 KK]
    [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F] [IsScalarTower k1 KK F]
    [IsScalarTower k1 F1 F], C1 k1 KK F1 F

theorem placeGroupsOverClosure_of_countableModelAscent (hLim : LimitIsomorphismProperties.LimitDataExist) (hC : CountableModels.MarkedPlacesAuxiliaryStatement) (hG2 : BackAndForthGame.SecondAuxiliaryStatement₂)
    (hM1 : ConstantExtensionModels.ConstantExtensionRestrictionIso) (hM2 : CountableModels.AuxiliaryStatementFifteen)
    (hL : ∀ (p l m b n s : ℕ) (Q : Type) [Group Q], @LimitIsomorphismExists p l m b n s Q _)
    (_hK1 : ∀ (p l m b n s : ℕ) (Q : Type) [Group Q], @FirstAuxiliaryGroupStatement p l m b n s Q _)
    (hK2 : ∀ (p l m b n s : ℕ) (Q : Type) [Group Q], @SecondAuxiliaryProposition p l m b n s Q _)
    (hR : ∀ (p l m b n s : ℕ) (Q : Type) [Group Q], @TransportAuxiliaryStatement p l m b n s Q _)
    (hUp : TypePersistsUnramified.CountableModelAscent) (hC1 : C1All) (hside : UltralimitHypotheses) : AuxiliaryStatementSeventeen := by
  intro F hF U hU n s t hs ht hrel
  have hFam : FamHyp F := hF.1
  have : CharP F.k F.p := hFam.2.1
  have hlp : F.l ≠ F.p := by
    intro h
    apply hFam.2.2.2.2.1
    rw [h]
    exact CharP.cast_eq_zero _ _
  obtain ⟨hunc, hDs⟩ := hside F hF U hU
  obtain ⟨D⟩ := hLim F hF U hU (fun i => (s i).i)
  obtain ⟨D'⟩ := hLim F hF U hU (fun i => (t i).i)
  have hD := hDs n s hs D
  have hD' := hDs n t ht D'
  obtain ⟨cl, hclc, hcl⟩ := hC (UP U (kS F)) D.Sf hD.1 hD.2.1
    (labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a)))
    ((Set.finite_range _).union (Set.finite_range _)) {mk U fun i => F.ze (s i).i}
    (Set.countable_singleton _)
  obtain ⟨cl', hclc', hcl'⟩ := hC (UP U (kS F)) D'.Sf hD'.1 hD'.2.1
    (labelledPlaces (fun c => D'.pl (GeneralLabelSequence F _ c)) (fun a => D'.pl (PS F t ht a)))
    ((Set.finite_range _).union (Set.finite_range _)) {mk U fun i => F.ze (t i).i}
    (Set.countable_singleton _)
  obtain ⟨z, z', hzi, hzi', hzn, hzn', hzc, hzc', hsame⟩ :=
    hG2 F hF U hU n s t hs ht hrel D D' cl cl' hclc hclc'
  obtain ⟨k1, F1, _, _, _, _, _, _, _, _, hmod, hcnt, hY, hoff⟩ := hcl z hzi hzn hzc
  obtain ⟨k1', F1', _, _, _, _, _, _, _, _, hmod', hcnt', hY', hoff'⟩ := hcl' z' hzi' hzn' hzc'
  have hC1s := hC1 k1 (UP U (kS F)) F1 D.Sf hmod
  have hC1t := hC1 k1' (UP U (kS F)) F1' D'.Sf hmod'
  let Md := mkMod hD.2.2.1 hmod hcnt hC1s.1
  let Md' := mkMod hD'.2.2.1 hmod' hcnt' hC1t.1
  obtain ⟨S1, P1, ze1, z1, rh, hS1, hP1, hze1, hRC, hDH, hch, hz1i, hz1n, hcov, hsm⟩ :=
    side hM1 hM2 F hF U n s hs D hunc hD z hzi hzn Md hC1s.2
      (fun x V hV => mkMod_e hD.2.2.1 hmod hcnt hC1s.1 x V hV) (hY (Set.mem_singleton _)) hoff
  obtain ⟨S1', P1', ze1', z1', rh', hS1', hP1', hze1', hRC', hDH', hch', hz1i', hz1n', hcov',
      hsm'⟩ :=
    side hM1 hM2 F hF U n t ht D' hunc hD' z' hzi' hzn' Md' hC1t.2
      (fun x V hV => mkMod_e hD'.2.2.1 hmod' hcnt' hC1t.1 x V hV) (hY' (Set.mem_singleton _))
      hoff'
  let c1 : Curve F.p F.l F.m F.b F.n n F.Q :=
    { k := Md.k1, L := Md.L1, A := Md.A1, S := S1, nu := D.nuL.comp rh.symm.toMonoidHom,
      ze := ze1, P := P1, hyp := ⟨hDH 0, hch, hF.2⟩ }
  let c1' : Curve F.p F.l F.m F.b F.n n F.Q :=
    { k := Md'.k1, L := Md'.L1, A := Md'.A1, S := S1', nu := D'.nuL.comp rh'.symm.toMonoidHom,
      ze := ze1', P := P1', hyp := ⟨hDH' 0, hch', hF.2⟩ }
  have symmS : ∀ X Y : Dat F.Q, Same X Y → Same Y X := fun X Y h =>
    (SameDataEquivalence.same_equiv (fun b : Bool => if b then X else Y)).symm (x := true) (y := false) h
  have transS : ∀ X Y Z : Dat F.Q, Same X Y → Same Y Z → Same X Z := fun X Y Z h1 h2 =>
    (SameDataEquivalence.same_equiv (fun k : Fin 3 => ![X, Y, Z] k)).trans (x := 0) (y := 1) (z := 2) h1 h2
  have hSN : ∀ N, Same (addedPointsDatum c1 z1 N N) (addedPointsDatum c1' z1' N N) := fun N =>
    transS _ _ _ (transS _ _ _ (symmS _ _ (hsm N N)) (hsame N N)) (hsm' N N)
  have hn1 : NewSeq c1 z1 := ⟨hz1i, hz1n⟩
  have hn1' : NewSeq c1' z1' := ⟨hz1i', hz1n'⟩
  obtain ⟨al, hcmp⟩ := hL F.p F.l F.m F.b F.n n F.Q c1 c1' z1 z1' hn1 hcov hn1' hcov' hSN
  have hpair := hK2 F.p F.l F.m F.b F.n n F.Q c1 c1' z1 z1' al hn1 hcov hn1' hcov' hcmp hlp
  obtain ⟨th, hth⟩ := geometricTowerReconstruction_holds F.p F.l _ _ _ _ _ _ al hpair
  obtain ⟨thK, thL, thA, htr⟩ :=
    hR F.p F.l F.m F.b F.n n F.Q c1 c1' z1 z1' al th hn1 hcov hn1' hcov' hcmp hth
  exact hUp F hF U hU n s t hs ht D D' Md Md' S1 P1 ze1 S1' P1' ze1' rh rh' thK thL thA hS1 hP1
    hS1' hP1' hze1 hze1' hRC hRC' htr

end BackAndForthAssembly
end G
end PadicSections
