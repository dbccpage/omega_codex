import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectBaseChange
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace SG.PELObjectExtension
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.GoodReductionCriterion₂
export _root_.UnitaryShimuraModels.GoodReductionCriterion₂ (bcP isBaseChange_pullback_fst ext_act ext_pt finComb_eq kernelTrivial_pb level lIso_pb_descend geomFibreH0Finrank_tensorPower thetaTypeLocally_tensorPower closedImmersionBySections_tensorPower)
open AbS UnitaryShimuraModels.Cl AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
section
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {g : ℕ} {Y : AbS O g} {X : AbS K g} {q : X.A ⟶ Y.A} (hb : IsBC (algebraMap O K) Y X q)
end

theorem exists_extension_over_valuationRing₂ {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (u : NaiveModuliObject₃ i K) (Y : AbS O D.g) (q : u.X.A ⟶ Y.A) (hn : IsUnit (i.n : O))
    (ht : IsUnit (i.t : O)) (hb : IsBC (algebraMap O K) Y u.X q) (M₀ : u.X.A.Modules) (h₀ : Inv M₀)
    (hK : KernelTrivial u.X.f u.X.L M₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : K →+* Ω)
    (hp : 0 < Scheme.Modules.geomFibreH0Finrank u.X.f M₀ Ω s) (e : Nonempty (u.u.pol ≅ tp M₀ i.t)) :
    ∃ (v : NaiveModuliObject₃ i O) (q' : u.X.A ⟶ v.X.A), v.IsNaiveObjectBaseChange₃ (algebraMap O K) u q' := by
  obtain ⟨M, hM, ⟨ε⟩⟩ := AbelianSchemePropertyBundle.exists_isInvertible_pullback_iso_of_isDiscreteValuationRing O K
    Y.f Y.bundle u.X.f q hb.pb M₀ h₀
  have hKY : KernelTrivial Y.f Y.L M := by
    refine Y.bundle.kernelTrivial_of_kernelTrivial_baseChange_field_of_isLocalRing Y.L M hM K ?_
    have hb' := isBaseChange_pullback_fst Y (algebraMap O K)
    let w := hb.pb.lift _ _ hb'.pb.w
    have hw : w ≫ q = pullback.fst _ _ := hb.pb.lift_fst _ _ _
    have hb2 : IsBC (RingHom.id K) u.X (bcP Y (algebraMap O K)) w := hb.cancel (by rw [hw]; exact hb')
      (by rw [AbS.specMap_id₁₀, Category.comp_id]; exact hb.pb.lift_snd _ _ _)
    exact kernelTrivial_of_iso K _ _ _ _ ((Scheme.Modules.pullback w).mapIso ε.symm ≪≫
      (Scheme.Modules.pullbackComp w q).app M ≪≫ (Scheme.Modules.pullbackCongr hw).app M) (kernelTrivial_pb hb2 h₀ hK)
  have hpY : Pos Y M := fun k' _ _ sk =>
    Y.bundle.geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain Y.L M hM Ω (s.comp (algebraMap O K))
      (s.injective.comp (IsFractionRing.injective O K)) (by
        rwa [← Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ Y.f u.X.f q hb.pb M M₀ ε Ω s]) k' sk
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have eL : Nonempty (pb q (tp M i.t) ≅ u.u.pol) := (cl_eq (h := invertible_pullback _ (invertible_tensorPower hM _)) (h' := hL)).1 (by
    rw [(cl_eq (h := hL) (h' := invertible_tensorPower h₀ _)).2 e, cl_pullback₂ _ (invertible_tensorPower hM _), cl_tensorPower hM, cl_tensorPower h₀, map_nsmul,
      ← (cl_eq (h := invertible_pullback q hM) (h' := h₀)).2 ⟨ε⟩, cl_pullback₂ _ hM])
  obtain ⟨ι, hι⟩ := ext_act hb u.ι
  obtain ⟨π, hπ⟩ := ext_pt hb
  have hπi : Function.Injective π := fun x y h => Subtype.ext (hb.pb.hom_ext (by rw [hπ, hπ, h]) (x.2.trans y.2.symm))
  let P₀ : Fin (2 * D.g) → u.X.Pt (𝟙 _) := u.u.P
  have hP : ∀ j, i.n • π (P₀ j) = 0 := fun j => by
    rw [← map_nsmul, show i.n • P₀ j = 0 from u.u.P_torsion j, map_zero]
  have hlev := level Y i.n hn (fun j => π (P₀ j)) hP fun c c' h => by
    refine u.u.P_indep Ω s c c' ?_
    let r : u.X.Pt (𝟙 _) →+ u.X.Pt (spm s) := Pt.res u.X (spm s) (Category.comp_id _)
    have h' : ∑ j, (c j : ℕ) • P₀ j = ∑ j, (c' j : ℕ) • P₀ j := hπi (by simpa only [map_sum, map_nsmul] using h)
    refine (finComb_eq u.X _ (fun j => r (P₀ j)) _).trans (Eq.trans ?_ (finComb_eq u.X _ (fun j => r (P₀ j)) _).symm)
    have := congrArg r h'
    simp only [map_sum, map_nsmul] at this
    exact this
  let U : PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n O :=
    { A := Y.A, f := Y.f, L := Y.L, comm := Y.comm, bundle := Y.bundle, dim_fibre := Y.dim
      P := fun j => π (P₀ j), P_torsion := hP
      P_indep := fun k' _ _ sk _ _ h => (hlev k' sk).1 h
      P_span := fun k' _ _ sk Q hQ => (hlev k' sk).2 Q hQ
      pol := tp M i.t, pol_isInvertible := invertible_tensorPower hM _
      pol_veryAmple := closedImmersionBySections_tensorPower hM hKY hpY _ i.ht
      pol_finrank := fun k' _ _ sk => geomFibreH0Finrank_tensorPower hM hKY hpY _ (NeZero.pos _) k' sk }
  have hneg : negMor u.X.f u.X.L ≫ q = q ≫ negMor Y.f Y.L := by
    let β := Obj.pu hb u.X.f _ hb.pb.w.symm
    let r : Y.Pt Y.f →+ Y.Pt (q ≫ Y.f) := Pt.res Y q rfl
    have : β (idPt u.X.f) = r (idPt Y.f) := Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact congrArg Subtype.val ((map_neg β _).trans ((congrArg Neg.neg this).trans (map_neg r _).symm))
  have hsym : IsSymmetric Y.f Y.L (tp M i.t) := by
    have := lIso_pb_descend hb hneg ((Category.id_comp q).trans (Category.comp_id q).symm) (invertible_tensorPower hM i.t) hL eL
      ((LocIsoOnBase.equivalence _).trans u.nrm.1 (LevelStructurePoints.locIso _ ((Scheme.Modules.pullbackId _).app _).symm))
    exact (LocIsoOnBase.equivalence _).trans this (LevelStructurePoints.locIso _ ((Scheme.Modules.pullbackId _).app _))
  refine ⟨{ u := U
            theta := thetaTypeLocally_tensorPower U M hM hKY i.hn hn ht rfl hsym
            ι := ι
            nrm := ⟨hsym, lIso_pb_descend hb (hι _) (hι _) (invertible_tensorPower hM i.t) hL eL u.nrm.2⟩
            ros := RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing O K
              Y.f Y.L Y.comm Y.bundle u.X.f u.X.L q hb.pb hb.add _ _ _ _ hι star _ (invertible_tensorPower hM _) _ eL u.ros
            Q := fun r => π (u.Q r)
            Q_tors := fun r => (map_nsmul π _ _).symm.trans (by rw [u.Q_tors, map_zero]; rfl) },
    q, hb, hι, eL, fun j => hπ _, fun r => hπ _⟩

theorem exact_root {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (u : NaiveModuliObject₃ i Ω) (K : KEq u.X u.u.pol i.t) :
    ∃ M : u.X.A.Modules, Inv M ∧ KernelTrivial u.X.f u.X.L M ∧ Pos u.X M ∧ Nonempty (u.u.pol ≅ tp M i.t) := by
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have ht : 0 < i.t := NeZero.pos _
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bcEx_holds Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bcEx_holds) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => (Nat.succ_pos _).trans_eq (u.u.pol_finrank k' sk).symm
  exact ⟨M, hM, LevelStructurePoints.ktriv K1, (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp,
    (locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))⟩

theorem extObj (ob : ObjectBaseChangeCompatibility) : ExtObj := by
  intro k _ _ D i O _ _ _ _ K _ _ _ u Y gY hn ht hb hK
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  let Ω := AlgebraicClosure K
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  obtain ⟨w, gw, hw⟩ := (ob k D K Ω (algebraMap K Ω)).1 i u
  have hLw : Inv (A := w.X.A) w.u.pol := w.u.pol_isInvertible
  obtain ⟨M, hM, hMK, hMp, eM⟩ := exact_root w (Obj.kEq_of_isBC_of_lIso hw.1 hL hLw (locIso_of_iso _ hw.2.2.1) hK)
  haveI := u.X.bundle.proper
  let c := hw.1.pb.isoPullback
  obtain ⟨F, hF, N, hN, hcomp⟩ :=
    Scheme.Modules.exists_intermediateField_isInvertible_nonempty_pullback_iso_of_isAlgebraic K Ω u.X.f
      (pb c.inv M) (invertible_pullback _ hM)
  obtain ⟨u', g₁, hu'⟩ := (ob k D K F (algebraMap K F)).1 i u
  have hL' : Inv (A := u'.X.A) u'.u.pol := u'.u.pol_isInvertible
  let c' := hu'.1.pb.isoPullback
  have hs : spm (algebraMap K Ω) = spm (algebraMap F Ω) ≫ spm (algebraMap K F) := by
    rw [← AbS.specMap_comp₂₈, ← IsScalarTower.algebraMap_eq]
  let a : w.X.A ⟶ u'.X.A := hu'.1.pb.lift gw (w.X.f ≫ spm (algebraMap F Ω)) (by rw [hw.1.pb.w, hs, Category.assoc])
  have a1 : a ≫ g₁ = gw := hu'.1.pb.lift_fst _ _ _
  have a2 : a ≫ u'.X.f = _ := hu'.1.pb.lift_snd _ _ _
  have ha : IsBC (algebraMap F Ω) u'.X w.X a :=
    hu'.1.cancel (by rw [a1, ← IsScalarTower.algebraMap_eq]; exact hw.1) a2
  have eN := hcomp (c.inv ≫ a ≫ c'.hom)
    (by rw [Category.assoc, Category.assoc, hu'.1.pb.isoPullback_hom_fst, a1, hw.1.pb.isoPullback_inv_fst])
    (by rw [Category.assoc, Category.assoc, hu'.1.pb.isoPullback_hom_snd, a2, hw.1.pb.isoPullback_inv_snd_assoc])
  have h₀ : Inv (pb c'.hom N) := invertible_pullback _ hN
  have e1 : pbc a (cl _ h₀) = cl M hM := by
    have := congrArg (pbc c.hom) ((cl_eq (h := invertible_pullback _ hN) (h' := invertible_pullback _ hM)).2 eN)
    rwa [cl_pullback₂ _ hN, cl_pullback₂ _ hM, picPullback_comp, picPullback_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id, picPullback_id, ← picPullback_comp] at this
  obtain ⟨ε⟩ := (cl_eq (h := invertible_pullback a h₀) (h' := hM)).1 e1
  have eL : Nonempty (u'.u.pol ≅ tp (pb c'.hom N) i.t) := by
    refine (locIsoOnBase_iff_nonempty_iso_of_field u'.X.f _ _).1
      (LocIsoOnBase.of_pullback_of_isPullback_of_injective _ (algebraMap F Ω).injective u'.X.L u'.X.bundle _ _ hL'
        (invertible_tensorPower h₀ _) a ha.pb (locIso_of_iso _ ((cl_eq (h := invertible_pullback _ hL') (h' := invertible_pullback _ (invertible_tensorPower h₀ _))).1 ?_)))
    rw [cl_pullback₂ _ hL', cl_pullback₂ _ (invertible_tensorPower h₀ _), cl_tensorPower h₀, map_nsmul, e1, ← cl_tensorPower hM _ (invertible_tensorPower hM _),
      ← (cl_eq (h := hLw) (h' := invertible_tensorPower hM _)).2 eM, ← (cl_eq (h := invertible_pullback _ hL) (h' := hLw)).2 hw.2.2.1,
      ← (cl_eq (h := invertible_pullback _ hL) (h' := hL')).2 hu'.2.2.1, cl_pullback₂ _ hL, cl_pullback₂ _ hL, picPullback_comp, a1]
  letI : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨O', _, _, _, _, _, _, _, hloc, -⟩ :=
    IsDiscreteValuationRing.exists_isDiscreteValuationRing_isFractionRing_faithfullyFlat_of_finiteDimensional O K F
  have hc : (algebraMap K F).comp (algebraMap O K) = (algebraMap O' F).comp (algebraMap O O') :=
    IsScalarTower.algebraMap_eq O O' F
  obtain ⟨Y', gY', hY'⟩ := bcEx_holds O O' (algebraMap O O') _ Y
  have hb2 := hb.comp hu'.1
  rw [hc] at hb2
  let q : u'.X.A ⟶ Y'.A := hY'.pb.lift (g₁ ≫ gY) (u'.X.f ≫ spm (algebraMap O' F))
    (by rw [hb2.pb.w, AbS.specMap_comp₂₈, Category.assoc])
  have hq : IsBC (algebraMap O' F) Y' u'.X q :=
    hY'.cancel (by rw [show q ≫ gY' = _ from hY'.pb.lift_fst _ _ _]; exact hb2) (hY'.pb.lift_snd _ _ _)
  obtain ⟨v, g₂, hv⟩ := exists_extension_over_valuationRing₂ u' Y' q (by simpa using hn.map (algebraMap O O'))
    (by simpa using ht.map (algebraMap O O')) hq _ h₀
    (kernelTrivial_of_kernelTrivial_pullback_of_isPullback_of_field F Ω _ _ _ w.X.L a ha.pb ha.add _ h₀
      (kernelTrivial_of_iso Ω _ _ _ _ ε.symm hMK)) (algebraMap F Ω) (by
        have := hMp Ω (RingHom.id Ω)
        rwa [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ u'.X.f w.X.f a ha.pb _ M ε Ω (RingHom.id Ω),
          RingHom.id_comp] at this) eL
  exact ⟨O', F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap O O', hloc, algebraMap K F, v, u', g₁, g₂, hc, hu', hv⟩
end PELObjectExtension
theorem objectExtension_of_objectBaseChange (ob : ObjectBaseChangeCompatibility) : ExtObj := PELObjectExtension.extObj ob
end SG

end
end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (bcEx_holds bcHom_holds GoodRed)
theorem objectExtension_holds₂ : ExtObj := objectExtension_of_objectBaseChange (objectBaseChange_of_baseChange bcEx_holds bcHom_holds)
end SG

end
end MiddleDegreeVanishing
