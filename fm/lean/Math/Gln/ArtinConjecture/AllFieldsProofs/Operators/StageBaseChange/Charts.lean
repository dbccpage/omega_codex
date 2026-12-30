import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison.KoszulTensor
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StageOverChart
open CategoryTheory MonoidalCategory ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
open IsLocalRing

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Num F} {S : F.Lev} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] {y : Datum N (StageRingProduct (TruncatedStageRing Λ)) S} {V : Tower N D.K (TruncatedStageRing Λ)}

omit [Fact p.Prime] in
theorem isChart_map {K R R' ι : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {g : ι → Gen K} {η : ι → Polynomial R}
    {I : Ideal R} (h : IsChart p g η I) (φ : R →+* R') : IsChart p g (fun j => (η j).map φ) (I.map φ) := by
  refine ⟨h.inj, h.valid, ?_, fun j k => ?_, fun j => ?_⟩
  · simpa using Ideal.mem_map_of_mem φ h.p_mem
  · rw [Polynomial.coeff_map]; exact Ideal.mem_map_of_mem φ (h.coeff j k)
  · rw [← Ideal.map_pow, h.deep j, Ideal.map_bot]

theorem tensNat_comm {R G : Type} [CommRing R] [Group G] {M : Rep.{0} R G} (U U' : M ⟶ M) (c : U ≫ U' = U' ≫ U) :
    NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R G)).map U) (ComplexShape.up ℤ) ≫
        NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R G)).map U') (ComplexShape.up ℤ) =
      NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R G)).map U') (ComplexShape.up ℤ) ≫
        NatTrans.mapHomologicalComplex ((tensoringRight (Rep.{0} R G)).map U) (ComplexShape.up ℤ) := by
  refine NatTrans.ext (funext fun W => HomologicalComplex.hom_ext _ _ fun k => ?_)
  exact (MonoidalCategory.whiskerLeft_comp (W.X k) U U').symm.trans
    ((congrArg _ c).trans (MonoidalCategory.whiskerLeft_comp (W.X k) U' U))

omit [Fact p.Prime] in
theorem commOr_of {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {ι : Type} {V : 𝒞} (U : ι → (V ⟶ V)) (h : ∀ a b, U a ≫ U b = U b ≫ U a) :
    commOr U = U := by
  unfold commOr; rw [if_pos h]

omit [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] in
theorem stage_over_chart (ok : y.Ok) (tw : IsTower (wild p _) V) (i : StageIndex₂)
    (hc : IsChart p (fun v : Tame S => D.gen v i.2) (y.at_ i).poly (nilradical _))
    {R' : Type} [CommRing R'] [IsSt p R'] (φ : TruncatedStageRing Λ i.1 →+* R')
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
        (fun T => (totMap ((T.push φ (D.lev S i.2)).nat (idRel N R' (D.lev S i.2)) A)).app _) := by
  have : IsSt p (TruncatedStageRing Λ i.1) := ok.ring i.1
  have odd : p ≠ 2 := D.X.odd
  have hc' := isChart_map hc φ
  obtain ⟨w, wbc, -, wT⟩ := hc.bc (N := N) odd φ (η' := fun v => ((y.at_ i).poly v).map φ) fun _ => rfl
  let U' : Tame S × Fin N → (chart p N (fun v : Tame S => D.gen v i.2) (fun v => ((y.at_ i).poly v).map φ) ⟶ _) :=
    fun a => chartT p N _ _ a.1 a.2
  have c' := fun a a' => tensNat_comm (U' a) (U' a') (hc'.comm odd a.1 a'.1 a.2 a'.2)
  obtain ⟨top, htop⟩ := tw.within
  refine ⟨_, U', c', fun a => φ (y.s a.1 a.2 i), top, ?_, ?_⟩
  · rw [Num.lev_diff D S i.2]; exact hc'.isMod odd
  have symMod_eq (a) : D.symMod y i a = chartT p N (fun v : Tame S => D.gen v i.2) (y.at_ i).poly a.1 a.2 :=
    congrFun (commOr_of (V := D.chartMod y i) (fun a : Tame S × Fin N => chartT p N (fun v : Tame S => D.gen v i.2) (y.at_ i).poly a.1 a.2)
      fun a b => hc.comm (N := N) odd a.1 b.1 a.2 b.2) a
  obtain ⟨cT, hcT⟩ := PatchedBaseChange.baseChange_tensor₂ b w wbc
  have hZ (a : Tame S × Fin N) : An.KosBC.Comm cT cT (((Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i)).obj (V i)).U a)
      (((Kos.ofNat (Φ := onComplexes (tensorRight _)) (fun a => NatTrans.mapHomologicalComplex ((tensoringRight _).map (U' a)) _) c'
        (fun a => φ (y.s a.1 a.2 i))).obj V').U a) := by
    refine PatchedBaseChange.comm_sub (hcT _ _ fun x => ?_) _
    rw [symMod_eq]; exact wT a.1 a.2 x
  obtain ⟨bK⟩ := PatchedBaseChange.nonempty_baseChange_kos (Z := (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i)).obj (V i))
    (Z' := (Kos.ofNat (Φ := onComplexes (tensorRight _)) (fun a => NatTrans.mapHomologicalComplex ((tensoringRight _).map (U' a)) _) c'
      (fun a => φ (y.s a.1 a.2 i))).obj V') cT hZ
  have hb : PatchedBaseChange.Below (D.lev S i.2) top ((Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i)).obj (V i)).C := by
    refine ⟨fun a => ChartFlagComparison.isAt_tensor (ChartFlagComparison.isAt_of (ChartFlagComparison.isMod_mono (tw.mod i a) (D.isLev S i.2).wild))
      (ChartFlagComparison.isAt_of (ChartFlagComparison.isMod_mono (hc.isMod odd) ?_)), fun a l => ?_⟩
    · rintro _ ⟨v, rfl⟩; exact ⟨v.1.1, v.1.2, rfl⟩
    · show Limits.IsZero ((tensorRight (D.chartMod y i)).obj ((V i).X a))
      exact Functor.map_isZero _ (htop i a (by omega))
  have hbK := hb.cones Finset.univ.toList
  have ov := PatchedBaseChange.isOver_tot (ι := Empty) D.X hA ExactFreeChains.off_id ExactFreeChains.off_id (fun b m => m.2 ▸ isUnit_one) bK
    (fun a => PatchedBaseChange.isInducedBaseChange_idRel (bK.η a) (bK.bc a) (hbK.1 a)) hbK.2 Empty.elim Empty.elim (fun a => a.elim)
  exact ⟨ov.1, ov.2.imp fun m hm => ⟨hm.1, fun T => hm.2 (Sum.inl T)⟩⟩

end ArtinAllFieldsProofs.StageOverChart
