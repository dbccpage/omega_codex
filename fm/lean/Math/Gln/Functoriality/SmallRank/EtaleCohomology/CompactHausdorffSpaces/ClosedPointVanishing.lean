import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermSpectrum
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.LocalizationProetale
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.LocalSheets
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace VanishingOnBasicOpen
open GermRingSpectrum GermRingHenselian
variable {Λ : Type} [CommRing Λ] {R : Type} [CommRing R] {X : SmallScheme₂}
theorem res_cart_act_eq_cart_act₂ (K : D Λ X) {S S' : SmallScheme₂} (a : S ⟶ X) (b : S' ⟶ S) (a' : S' ⟶ X) (h : b ≫ a = a') {n : ℤ}
    (c : EtaleHypercohomology K n) : PullbackHypercohomologyAlong.res ((DerivedArrowOver.cartesianArrow a K).act c n) b a' h = (DerivedArrowOver.cartesianArrow a' K).act c n := by
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act _ _ c h (by simp) (by simp) (by simp : (0 : ℤ) + 0 = 0), DerivedArrowOver.tr_comp_cart_eq_cart]
abbrev Fd (M : Submonoid R) : SubmonoidDvdIndex M ⥤ Over (Sp R) := Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M)
abbrev AwayOverCone (M : Submonoid R) : Cone (Fd M) :=
  Over.liftCone (AwaySpecDiagram M) (AwaySpecStructureMap M) (AwaySpecCone M) (specMapOfRingHom₂ (algebraMap R (Localization M))) (awaySpecCone_comp_structureMap M)
def LocalizationConeIsLimit (M : Submonoid R) : IsLimit (AwayOverCone M) := Over.isLimitLiftCone _ _ _ _ (awaySpecCone_comp_structureMap M) (AwaySpecConeIsLimit M)
instance AwayOverDiagram_quasiSeparated (M : Submonoid R) (j : SubmonoidDvdIndex M) : IsQuasiCompactSeparated ((Fd M).obj j).left :=
  (⟨inferInstanceAs (CompactSpace (Sp (AwayLocalization j))), inferInstanceAs ((Sp (AwayLocalization j)).IsSeparated)⟩ : IsQuasiCompactSeparated (Sp (AwayLocalization j)))
instance Fd_aff (M : Submonoid R) {i j : SubmonoidDvdIndex M} (a : i ⟶ j) : IsAffineHom ((Fd M).map a).left :=
  inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (awayTransition (leOfHom a)))))
theorem loc_kill (M : Submonoid R) (K : D Λ (Sp R)) (hK : Bdd K) (n : ℤ) (c : EtaleHypercohomology K n)
    (h : (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap R (Localization M))) K).act c n = 0) :
    ∃ a ∈ M, (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap R (Localization.Away a))) K).act c n = 0 := by
  let i₀ : SubmonoidDvdIndex M := SubmonoidDvdIndex.one
  let y₁ : PullbackHypercohomologyAlong K ((Fd M).obj i₀).hom n := (DerivedArrowOver.cartesianArrow ((Fd M).obj i₀).hom K).act c n
  obtain ⟨j, a, hj⟩ := lim_inj (Fd M) (AwayOverCone M) (LocalizationConeIsLimit M) K hK n i₀ y₁
    ((res_cart_act_eq_cart_act₂ K _ _ _ _ c).trans h)
  exact ⟨j.v, j.mem, (res_cart_act_eq_cart_act₂ K _ _ _ _ c).symm.trans hj⟩
theorem kill_near {B : Type} [TopologicalSpace B] [CHaus B] (t : B) (L : D Λ (SpecContinuousFunctions B)) (hL : Bdd L) (n : ℤ)
    (c : EtaleHypercohomology L n) (h : (DerivedArrowOver.cartesianArrow (evalPoint t) L).act c n = 0) :
    ∃ f : C(B, ℂ), f t ≠ 0 ∧ (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap C(B, ℂ) (Localization.Away f))) L).act c n = 0 := by
  have := gm_sh t
  have hA : AcycMap Λ (pt t) := acycMap_sh (gm t) (rho t)
  have hN : Bdd ((derivedEtalePullback Λ (lc t)).obj L) := (DerivedArrowOver.cart_isCartesianOfDegree (lc t) L).bdd hL
  have hT : (DerivedArrowOver.tr L (pt t) (lc t) (evalPoint t) (pt_lc t)).Acyc := hA.acyc (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) hN
  have h0 : (DerivedArrowOver.cartesianArrow (lc t) L).act c n = 0 := by
    apply (hT n n (by simp)).1
    refine ((res_cart_act_eq_cart_act₂ L (lc t) (pt t) (evalPoint t) (pt_lc t) c).trans h).trans ?_
    exact (DerivedArrowOver.act_zero _ (by simp)).symm
  obtain ⟨a, ha, hk⟩ := loc_kill (RingHom.ker (ev0 t)).primeCompl L hL n c h0
  exact ⟨a, fun h => ha (by simpa [RingHom.mem_ker] using h), hk⟩
end VanishingOnBasicOpen
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open CompactQuotientSpace VanishingOnBasicOpen
namespace CohomologyAction
variable {Λ : Type} [CommRing Λ] {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {J : D Λ W} {K : D Λ X} {L : D Λ Y}
theorem act_act_eq_comp_act₂ {n : ℤ} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (c : EtaleHypercohomology L n) {ef : W ⟶ Y} (h : e ≫ f = ef) :
    α.act (φ.act c n) n = (α.comp φ ef 0).act c n :=
  DerivedArrowOver.act_act α φ c h (zero_add n) (zero_add n) (add_zero 0)
end CohomologyAction
open CohomologyAction
variable (Λ : Type) [CommRing Λ]
theorem cohomologyTautness_of_stalkAcyclic (hPB : PushforwardStalkAcyclic Λ) : CohomologyTautness Λ := by
  intro T Y _ _ _ _ ι K n c hι hK hc
  have hA : IsClosed (Set.range ι) := (isCompact_range ι.continuous).isClosed
  have : CHaus (CollapseQuotient (Set.range ι)) := compactHausdorff_collapseQuotient hA
  let q : C(T, CollapseQuotient (Set.range ι)) := qc hA
  let z : CollapseQuotient (Set.range ι) := OnePoint.infty
  have hq : ∀ t, q t = z ↔ t ∈ Set.range ι := fun t => qf_eq_infty_iff t
  obtain ⟨m, hm⟩ := id hK
  obtain ⟨L, a, -, ha⟩ := DerivedArrowOver.exists_push (Λ := Λ) (spc q) K m
  have hL : Bdd L := ha.bdd hK
  obtain ⟨c', rfl⟩ := (ha.acyc n n (by simp)).2 c
  have hr : Set.range ι = q ⁻¹' {z} := by ext t; exact (hq t).symm
  have hsq := FibreSquareComparison.fib_sq q z ι hr
  obtain ⟨b, hb⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (evalPoint z) L).bij (specStructureMap Y) (specStructureMap Y ≫ evalPoint z) rfl 0 0 (by simp)
    ((derivedEtalePullback Λ (spc ι)).obj K)).2 ((DerivedArrowOver.cartesianArrow (spc ι) K).comp a (specStructureMap Y ≫ evalPoint z) 0 hsq)
  have hbA : b.Acyc := hPB _ T q 0 K L a hK ha z Y ι hι hr hsq b hb
  have h1 : (DerivedArrowOver.cartesianArrow (evalPoint z) L).act c' n = 0 := by
    apply (hbA n n (by simp)).1
    simp only at hb
    show b.act _ n = b.act 0 n
    rw [DerivedArrowOver.act_zero b (zero_add n), act_act_eq_comp_act₂ b _ c' rfl, hb, ← act_act_eq_comp_act₂ _ a c' hsq]
    exact hc
  obtain ⟨f, hf, hk⟩ := kill_near z L hL n c' h1
  refine ⟨q ⁻¹' {x | f x ≠ 0}, ?_, ?_, ?_⟩
  · exact (isOpen_ne_fun f.continuous continuous_const).preimage q.continuous
  · rintro _ ⟨y, rfl⟩
    change f (q (ι y)) ≠ 0
    rw [(hq _).2 ⟨y, rfl⟩]; exact hf
  · intro W _ _ ψ hψ
    let g : C(CollapseQuotient (Set.range ι), ℂ) →+* C(W, ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ (q.comp ψ)).toRingHom
    have hu : IsUnit (g f) := by
      rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro w
      exact hψ ⟨w, rfl⟩
    have hw : specMapOfRingHom₂ (IsLocalization.Away.lift f hu) ≫ specMapOfRingHom₂ (algebraMap _ (Localization.Away f)) = spc (q.comp ψ) := by
      unfold spc specMapOfRingHom₂
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
    have h2 : (DerivedArrowOver.cartesianArrow (spc (q.comp ψ)) L).act c' n = 0 := by
      rw [← res_cart_act_eq_cart_act₂ L _ _ _ hw c', hk]
      exact DerivedArrowOver.act_zero _ (by simp)
    have hg : spc ψ ≫ spc q = spc (q.comp ψ) := spc_comp_spc ψ q
    obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (spc (q.comp ψ)) L).bij (𝟙 _) (spc (q.comp ψ)) (by simp) 0 0 (by simp)
      ((derivedEtalePullback Λ (spc ψ)).obj K)).2 ((DerivedArrowOver.cartesianArrow (spc ψ) K).comp a (spc (q.comp ψ)) 0 hg)
    simp only at hβ
    show (DerivedArrowOver.cartesianArrow (spc ψ) K).act (a.act c' n) n = 0
    rw [act_act_eq_comp_act₂ _ a c' hg, ← hβ, ← act_act_eq_comp_act₂ β _ c' (Category.id_comp _), h2]
    exact DerivedArrowOver.act_zero _ (zero_add n)
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ConstantClassLocalData
open PullbackLongExactSequence CocycleLiftOnBasicOpens VanishingOnBasicOpen
variable {Λ : Type} [CommRing Λ] {S V V' : SmallScheme₂}
section val
variable (M : ModuleCat.{0} Λ)
abbrev ConstantSheafComplex₂ (X : SmallScheme₂) : D Λ X := (singleTerm₂ Λ X).obj ((cst Λ X).obj M)
def sectionValueEquiv (a : V ⟶ S) : PullbackHypercohomology (ConstantSheafComplex₂ M S) a 0 ≃+ LocallyConstant V M :=
  (AddEquiv.ofBijective (ofPullbackHypercohomology (DerivedArrowOver.cst a M) 0) (ofPullbackHypercohomology_bijective (DerivedArrowOver.cst_isCartesianOfDegree M))).trans (lcEquiv V M).toAddEquiv
theorem lfw_trw (b : V' ⟶ V) (a : V ⟶ S) (a' : V' ⟶ S) (h : b ≫ a = a') (y) :
    ofPullbackHypercohomology (DerivedArrowOver.cst a' M) 0 (trw _ b a a' h 0 y) = (DerivedArrowOver.cst b M).aw 0 0 (by simp) (ofPullbackHypercohomology (DerivedArrowOver.cst a M) 0 y) := by
  have key : (lft (DerivedArrowOver.cst a' M)).comp (DerivedArrowOver.tr (ConstantSheafComplex₂ M S) b a a' h) b 0 = (DerivedArrowOver.cst b M).comp (lft (DerivedArrowOver.cst a M)) b 0 := by
    apply comp_cartesian_cancel₂ h
    rw [DerivedArrowOver.comp_assoc _ _ _ _ h _ _ (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, lft_comp_cart,
      DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id b) (Category.id_comp a) h (add_zero 0) (add_zero 0) (add_zero 0), lft_comp_cart, DerivedArrowOver.cst_comp]
  exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.id_comp _) _ _ (zero_add 0)).trans (by
    rw [key]; exact (DerivedArrowOver.aw_aw_eq_comp_aw _ _ y (Category.comp_id _) _ _ (add_zero 0)).symm)
theorem sectionValueEquiv_trw (b : V' ⟶ V) (a : V ⟶ S) (a' : V' ⟶ S) (h : b ≫ a = a') (y) (x : V') :
    sectionValueEquiv M a' (trw _ b a a' h 0 y) x = sectionValueEquiv M a y (b x) := by
  show lcEquiv V' M (ofPullbackHypercohomology (DerivedArrowOver.cst a' M) 0 (trw _ b a a' h 0 y)) x = lcEquiv V M (ofPullbackHypercohomology (DerivedArrowOver.cst a M) 0 y) (b x)
  rw [lfw_trw]
  exact lcEquiv_act b M _ x
end val
section nat
variable {K₁ K₂ K₃ : D Λ S} (R : Tri K₁ K₂ K₃) (b : V' ⟶ V) (a : V ⟶ S) (a' : V' ⟶ S) (h : b ≫ a = a')
theorem nat_a (y) : trw K₂ b a a' h 0 (pa R a y) = pa R a' (trw K₁ b a a' h 0 y) :=
  transition_pullAlong R.a a a (Category.comp_id _) b a' a' (Category.comp_id _) h h (by simp) y
theorem nat_b (y) : trw K₃ b a a' h 0 (pb' R a y) = pb' R a' (trw K₂ b a a' h 0 y) :=
  transition_pullAlong R.b a a (Category.comp_id _) b a' a' (Category.comp_id _) h h (by simp) y
end nat
theorem exists_tri (F : Sh Λ S) (c : EtaleHypercohomology ((singleTerm₂ Λ S).obj F) 1) :
    ∃ (I Q : Sh Λ S) (R : Tri ((singleTerm₂ Λ S).obj F) ((singleTerm₂ Λ S).obj I) ((singleTerm₂ Λ S).obj Q)) (q : HypercohomologySynonym ((singleTerm₂ Λ S).obj Q) 0),
      R.c.aw 0 1 (by simp) q = c := by
  let R := Tri.ofSES (injective_cokernel_shortExact F)
  have h0 : R.a.act c 1 = 0 := (subsingleton_HH_single_of_injective _ 1 (by simp)).elim _ _
  obtain ⟨q, hq⟩ := (R.hypercohomology_exact_first 0 1 (by simp) c).1 h0
  exact ⟨_, _, R, q, hq⟩
theorem isLE_single_zero (F : Sh Λ S) : ((singleTerm₂ Λ S).obj F).IsLE 0 :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Sh Λ S) 0).obj F).IsLE 0)
theorem isGE_single_zero (F : Sh Λ S) : ((singleTerm₂ Λ S).obj F).IsGE 0 :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Sh Λ S) 0).obj F).IsGE 0)
section data
variable {T : Type} [TopologicalSpace T] [CHaus T] {M : ModuleCat.{0} Λ} {I Q : Sh Λ (SpecContinuousFunctions T)}
  (R : Tri (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) ((singleTerm₂ Λ _).obj I) ((singleTerm₂ Λ _).obj Q)) (q : HypercohomologySynonym ((singleTerm₂ Λ _).obj Q) 0)
theorem loc_lift (c : EtaleHypercohomology (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) 1) (hc : R.c.aw 0 1 (by simp) q = c) (t : T) :
    ∃ f : C(T, ℂ), f t ≠ 0 ∧ ∃ s : PullbackHypercohomology ((singleTerm₂ Λ _).obj I) (mq f) 0, pb' R (mq f) s = toPullbackHypercohomology _ (mq f) 0 q := by
  have : (ConstantSheafComplex₂ M (SpecContinuousFunctions T)).IsLE 0 := isLE_single_zero _
  have hs : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint t)).obj (ConstantSheafComplex₂ M (SpecContinuousFunctions T))) 1) := (isLE_iff_hypercohomology _ 0).1 inferInstance 1 (by simp)
  obtain ⟨f, hf, hk⟩ := kill_near t (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) (bounded_single₂ _) 1 c (hs.elim _ _)
  have e : pc R (mq f) (toPullbackHypercohomology _ (mq f) 0 q) = 0 := by
    refine (pullAlong_canonical R.c (mq f) (mq f) (Category.comp_id _) (by simp) q).trans ?_
    rw [hc]
    exact hk
  obtain ⟨s, hs'⟩ := ex3 R (mq f) _ e
  exact ⟨f, hf, s, hs'⟩
structure Dat where
  ι : Type
  fin : Finite ι
  f : ι → C(T, ℂ)
  cov : ∀ t, ∃ i, f i t ≠ 0
  s : ∀ i, PullbackHypercohomology ((singleTerm₂ Λ _).obj I) (mq (f i)) 0
  hs : ∀ i, pb' R (mq (f i)) (s i) = toPullbackHypercohomology _ (mq (f i)) 0 q
  w : ∀ i j, PullbackHypercohomology (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) (mq (f i * f j)) 0
  hw : ∀ i j, pa R _ (w i j) = trw _ (il (f i) (f j)) _ _ (il_comp_mq _ _) 0 (s i) - trw _ (ir (f i) (f j)) _ _ (ir_comp_mq _ _) 0 (s j)
theorem exists_dat (c : EtaleHypercohomology (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) 1) (hc : R.c.aw 0 1 (by simp) q = c) : Nonempty (Dat R q) := by
  choose f hf s hs using loc_lift R q c hc
  obtain ⟨F, hF⟩ := isCompact_univ.elim_nhds_subcover (fun t => {x | f t x ≠ 0}) (fun t _ =>
    (isOpen_ne_fun (f t).continuous continuous_const).mem_nhds (hf t))
  have hcov : ∀ x : T, ∃ i : F, f i.1 x ≠ 0 := fun x => by
    have := hF.2 (Set.mem_univ x)
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, hx⟩ := this
    exact ⟨⟨i, hi⟩, hx⟩
  have hd : ∀ i j : F, pb' R _ (trw _ (il (f i.1) (f j.1)) _ _ (il_comp_mq _ _) 0 (s i.1) -
      trw _ (ir (f i.1) (f j.1)) _ _ (ir_comp_mq _ _) 0 (s j.1)) = 0 := fun i j => by
    rw [map_sub, ← nat_b, ← nat_b, hs, hs, transition_canonical, transition_canonical, sub_self]
  choose w hw using fun i j => ex2 R _ _ (hd i j)
  exact ⟨⟨F, inferInstance, fun i => f i.1, hcov, fun i => s i.1, fun i => hs i.1, w, hw⟩⟩
end data
end ConstantClassLocalData
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CocycleOfClass
open PullbackLongExactSequence CocycleLiftOnBasicOpens ConstantClassLocalData
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T] {M : ModuleCat.{0} Λ} {I Q : Sh Λ (SpecContinuousFunctions T)}
  {R : Tri (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) ((singleTerm₂ Λ _).obj I) ((singleTerm₂ Λ _).obj Q)} {q : HypercohomologySynonym ((singleTerm₂ Λ _).obj Q) 0} (d : Dat R q)
def CoverOpenSet (i : d.ι) : Set T := {t | d.f i t ≠ 0}
theorem isOpen_coverOpenSet (i : d.ι) : IsOpen (CoverOpenSet d i) := isOpen_ne_fun (d.f i).continuous continuous_const
open Classical in
def zf (i j : d.ι) (t : T) : M := if h : (d.f i * d.f j) t ≠ 0 then sectionValueEquiv M (mq _) (d.w i j) (pe _ t h) else 0
theorem mul_ne {i j : d.ι} {t : T} (hi : t ∈ CoverOpenSet d i) (hj : t ∈ CoverOpenSet d j) : (d.f i * d.f j) t ≠ 0 := mul_ne_zero hi hj
theorem zf_eq_valE_of_ne_zero (i j : d.ι) (t : T) (h : (d.f i * d.f j) t ≠ 0) : zf d i j t = sectionValueEquiv M (mq _) (d.w i j) (pe _ t h) := dif_pos h
theorem isLocallyConstant_zf (i j : d.ι) : IsLocallyConstant fun t : (CoverOpenSet d i ∩ CoverOpenSet d j : Set T) => zf d i j t := by
  have hU : ∀ t ∈ CoverOpenSet d i ∩ CoverOpenSet d j, (d.f i * d.f j) t ≠ 0 := fun t ht => mul_ne d ht.1 ht.2
  have e : (fun t : (CoverOpenSet d i ∩ CoverOpenSet d j : Set T) => zf d i j t) =
      (sectionValueEquiv M (mq _) (d.w i j)) ∘ (fun t : (CoverOpenSet d i ∩ CoverOpenSet d j : Set T) => pe _ t.1 (hU _ t.2)) :=
    funext fun t => zf_eq_valE_of_ne_zero d i j t.1 (hU _ t.2)
  rw [e]
  exact (sectionValueEquiv M (mq _) (d.w i j)).isLocallyConstant.comp_continuous (continuous_localizedEvalPrime _ hU)
theorem ee_comp_il (f g : C(T, ℂ)) (t : T) (h : (f * g) t ≠ 0) (h₁ : f t ≠ 0) : ee (f * g) t h ≫ il f g = ee f t h₁ :=
  basicOpenScheme_hom_ext _ (by rw [Category.assoc, il_comp_mq, ee_comp_mq, ee_comp_mq])
theorem ee_comp_ir (f g : C(T, ℂ)) (t : T) (h : (f * g) t ≠ 0) (h₁ : g t ≠ 0) : ee (f * g) t h ≫ ir f g = ee g t h₁ :=
  basicOpenScheme_hom_ext _ (by rw [Category.assoc, ir_comp_mq, ee_comp_mq, ee_comp_mq])
abbrev sg (i : d.ι) (t : T) (h : d.f i t ≠ 0) : PullbackHypercohomology ((singleTerm₂ Λ _).obj I) (evalPoint t) 0 :=
  trw _ (ee _ t h) (mq _) (evalPoint t) (ee_comp_mq _ t h) 0 (d.s i)
abbrev wt (i j : d.ι) (t : T) (h : (d.f i * d.f j) t ≠ 0) : PullbackHypercohomology (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) (evalPoint t) 0 :=
  trw _ (ee _ t h) (mq _) (evalPoint t) (ee_comp_mq _ t h) 0 (d.w i j)
theorem pa_wt_eq_sub (i j : d.ι) (t : T) (hi : t ∈ CoverOpenSet d i) (hj : t ∈ CoverOpenSet d j) :
    pa R (evalPoint t) (wt d i j t (mul_ne d hi hj)) = sg d i t hi - sg d j t hj := by
  rw [← nat_a, d.hw, map_sub, transition_transition _ _ _ _ _ _ _ _ _ (ee_comp_il _ _ t _ hi) (ee_comp_mq _ t hi),
    transition_transition _ _ _ _ _ _ _ _ _ (ee_comp_ir _ _ t _ hj) (ee_comp_mq _ t hj)]
theorem zf_eq_valE_wt (i j : d.ι) (t : T) (h : (d.f i * d.f j) t ≠ 0) :
    zf d i j t = sectionValueEquiv M (evalPoint t) (wt d i j t h) (IsLocalRing.closedPoint ℂ) :=
  (zf_eq_valE_of_ne_zero d i j t h).trans (sectionValueEquiv_trw M _ _ _ _ _ _).symm
theorem zf_cocycle (i j k : d.ι) (t : T) (hi : t ∈ CoverOpenSet d i) (hj : t ∈ CoverOpenSet d j) (hk : t ∈ CoverOpenSet d k) :
    zf d i j t + zf d j k t = zf d i k t := by
  have := isGE_single_zero Q
  have hs : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj Q)) (-1)) := sub_of_isGE _ (-1) 0 (by simp)
  have h0 : wt d i j t (mul_ne d hi hj) + wt d j k t (mul_ne d hj hk) - wt d i k t (mul_ne d hi hk) = 0 := by
    apply eq_zero_of_pa_eq_zero R (evalPoint t) hs
    rw [map_sub, map_add, pa_wt_eq_sub d i j t hi hj, pa_wt_eq_sub d j k t hj hk, pa_wt_eq_sub d i k t hi hk]
    abel
  rw [zf_eq_valE_wt d i j t (mul_ne d hi hj), zf_eq_valE_wt d j k t (mul_ne d hj hk), zf_eq_valE_wt d i k t (mul_ne d hi hk)]
  have e := congrArg (sectionValueEquiv M (evalPoint t)) (sub_eq_zero.1 h0)
  rw [map_add] at e
  exact DFunLike.congr_fun e _
end CocycleOfClass
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CoverFunctionFamily
variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] [CHaus T'] {ι M : Type}
abbrev ps (φ : C(T', T)) : C(T, ℂ) →+* C(T', ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ φ).toRingHom
theorem ps_apply (φ : C(T', T)) (f : C(T, ℂ)) (y : T') : ps φ f y = f (φ y) := rfl
theorem exists_fam (f : ι → C(T, ℂ)) (cov : ∀ t, ∃ i, f i t ≠ 0) (φ : C(T', T)) (b : ι → T' → M)
    (hb : ∀ i, IsLocallyConstant fun t : (φ ⁻¹' {t | f i t ≠ 0} : Set T') => b i t) :
    ∃ (L : Type) (_ : Finite L) (h k : L → C(T', ℂ)) (i : L → ι) (m : L → M),
      (∀ l, h l = ps φ (f (i l)) * k l) ∧ (∀ y, ∃ l, h l y ≠ 0) ∧ ∀ l y, h l y ≠ 0 → b (i l) y = m l := by
  choose ix hix using fun x => cov (φ x)
  have hO (i : ι) : IsOpen (φ ⁻¹' {t | f i t ≠ 0} : Set T') :=
    (isOpen_ne_fun (f i).continuous continuous_const).preimage φ.continuous
  have hk : ∀ x : T', ∃ k : C(T', ℂ), k x ≠ 0 ∧ ∀ y, k y ≠ 0 → ps φ (f (ix x)) y ≠ 0 → b (ix x) y = b (ix x) x := by
    intro x
    let O : Set T' := φ ⁻¹' {t | f (ix x) t ≠ 0}
    let g : O → M := fun t => b (ix x) t
    have hg : IsLocallyConstant g := hb (ix x)
    let N : Set T' := Subtype.val '' (g ⁻¹' {b (ix x) x})
    have hN : IsOpen N := (hO (ix x)).isOpenMap_subtype_val _ (hg _)
    have hxN : x ∈ N := ⟨⟨x, hix x⟩, rfl, rfl⟩
    obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hN.isClosed_compl (isClosed_singleton (x := x))
      (Set.disjoint_singleton_right.2 fun h => h hxN)
    refine ⟨⟨fun y => (u y : ℂ), Complex.continuous_ofReal.comp u.continuous⟩, ?_, fun y hy hf => ?_⟩
    · simp [hu1 (Set.mem_singleton x)]
    · by_cases hyN : y ∈ N
      · obtain ⟨⟨y', hy'⟩, e, rfl⟩ := hyN
        exact e
      · exact absurd (by simp [hu0 hyN]) hy
  choose k hk0 hk1 using hk
  let h : T' → C(T', ℂ) := fun x => ps φ (f (ix x)) * k x
  have hh : ∀ x, h x x ≠ 0 := fun x => mul_ne_zero (hix x) (hk0 x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | h x y ≠ 0}) (fun x _ =>
    (isOpen_ne_fun (h x).continuous continuous_const).mem_nhds (hh x))
  refine ⟨F, inferInstance, fun l => h l.1, fun l => k l.1, fun l => ix l.1, fun l => b (ix l.1) l.1, fun l => rfl, fun y => ?_,
    fun l y hy => ?_⟩
  · have := hF.2 (Set.mem_univ y)
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, hx⟩ := this
    exact ⟨⟨i, hi⟩, hx⟩
  · exact hk1 l.1 y (right_ne_zero_of_mul hy) (left_ne_zero_of_mul hy)
theorem exists_not_mem {L : Type} [Finite L] (h : L → C(T', ℂ)) (hc : ∀ y, ∃ l, h l y ≠ 0) (p : Ideal C(T', ℂ))
    (hp : p.IsPrime) : ∃ l, h l ∉ p := by
  by_contra hn
  push Not at hn
  have := Fintype.ofFinite L
  let g : C(T', ℂ) := ∑ l, star (h l) * h l
  have hg : g ∈ p := p.sum_mem fun l _ => p.mul_mem_left _ (hn l)
  have hu : IsUnit g := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    intro y
    obtain ⟨l, hl⟩ := hc y
    have e : g y = ((∑ l, ‖h l y‖ ^ 2 : ℝ) : ℂ) := by
      simp only [g, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [e, Complex.ofReal_ne_zero]
    exact (Finset.sum_pos' (fun _ _ => by positivity) ⟨l, Finset.mem_univ _, by have := norm_pos_iff.2 hl; positivity⟩).ne'
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hg hu)
end CoverFunctionFamily
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CoboundaryClassVanishing
open PullbackLongExactSequence CocycleLiftOnBasicOpens ConstantClassLocalData CocycleOfClass CoverFunctionFamily
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  {M : ModuleCat.{0} Λ} {I Q : Sh Λ (SpecContinuousFunctions T)}
  {R : Tri (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) ((singleTerm₂ Λ _).obj I) ((singleTerm₂ Λ _).obj Q)} {q : HypercohomologySynonym ((singleTerm₂ Λ _).obj Q) 0} (d : Dat R q) (φ : C(T', T))
abbrev gb (h : C(T', ℂ)) : C(T, ℂ) →+* Localization.Away h := (al h).comp (ps φ)
abbrev ab (h : C(T', ℂ)) : BasicOpenScheme h ⟶ SpecContinuousFunctions T := mq h ≫ spc φ
theorem ab_eq (h : C(T', ℂ)) : ab φ h = specMapOfRingHom₂ (gb φ h) := specMap_comp_specMap₁₁ (ps φ) (al h)
theorem isUnit_gb (H h k : C(T', ℂ)) (f : C(T, ℂ)) (u : IsUnit (al H h)) (e : h = ps φ f * k) : IsUnit (gb φ H f) := by
  have e2 : al H h = gb φ H f * al H k := (congrArg (al H) e).trans (map_mul _ _ _)
  rw [e2] at u
  exact isUnit_of_mul_isUnit_left u
theorem self_unit (h : C(T', ℂ)) : IsUnit (al h h) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h
def ll {h k : C(T', ℂ)} {f : C(T, ℂ)} (e : h = ps φ f * k) : BasicOpenScheme h ⟶ BasicOpenScheme f := lf f (gb φ h) (isUnit_gb φ h h k f (self_unit h) e)
theorem ll_comp_mq {h k : C(T', ℂ)} {f : C(T, ℂ)} (e : h = ps φ f * k) : ll φ e ≫ mq f = ab φ h :=
  (lf_comp_mq _ _ _).trans (ab_eq φ h).symm
def cn (h : C(T', ℂ)) (m : M) : PullbackHypercohomology (ConstantSheafComplex₂ M (SpecContinuousFunctions T)) (ab φ h) 0 := (sectionValueEquiv M (ab φ h)).symm (LocallyConstant.const _ m)
theorem sectionValueEquiv_const (h : C(T', ℂ)) (m : M) (x : BasicOpenScheme h) : sectionValueEquiv M (ab φ h) (cn φ h m) x = m := by
  unfold cn
  rw [AddEquiv.apply_symm_apply]
  rfl
def CorrectedLift (i : d.ι) {h k : C(T', ℂ)} (e : h = ps φ (d.f i) * k) (m : M) : PullbackHypercohomology ((singleTerm₂ Λ _).obj I) (ab φ h) 0 :=
  trw _ (ll φ e) (mq _) (ab φ h) (ll_comp_mq φ e) 0 (d.s i) - pa R _ (cn φ h m)
theorem pullback_Xf_eq_caw (i : d.ι) {h k : C(T', ℂ)} (e : h = ps φ (d.f i) * k) (m : M) :
    pb' R (ab φ h) (CorrectedLift d φ i e m) = toPullbackHypercohomology _ (ab φ h) 0 q := by
  unfold CorrectedLift
  rw [map_sub, ← nat_b, d.hs, transition_canonical, ba, sub_zero]
theorem il_comp_ab (h h' : C(T', ℂ)) : il h h' ≫ ab φ h = ab φ (h * h') := by
  rw [← Category.assoc, il_comp_mq]
theorem ir_comp_ab (h h' : C(T', ℂ)) : ir h h' ≫ ab φ h' = ab φ (h * h') := by
  rw [← Category.assoc, ir_comp_mq]
section core
variable {h h' k k' : C(T', ℂ)} {f f' : C(T, ℂ)} (e : h = ps φ f * k) (e' : h' = ps φ f' * k')
include e e' in
theorem prod_unit : IsUnit (gb φ (h * h') (f * f')) := by
  rw [map_mul]
  exact (isUnit_gb φ _ h k f (unit_l h h') e).mul (isUnit_gb φ _ h' k' f' (unit_r h h') e')
def ep : BasicOpenScheme (h * h') ⟶ BasicOpenScheme (f * f') := lf (f * f') (gb φ (h * h')) (prod_unit φ e e')
theorem ep_comp_mq : ep φ e e' ≫ mq (f * f') = ab φ (h * h') := (lf_comp_mq _ _ _).trans (ab_eq φ _).symm
theorem il_comp_ll : il h h' ≫ ll φ e = ep φ e e' ≫ il f f' :=
  basicOpenScheme_hom_ext _ (by rw [Category.assoc, ll_comp_mq, il_comp_ab, Category.assoc, il_comp_mq, ep_comp_mq])
theorem ir_comp_ll : ir h h' ≫ ll φ e' = ep φ e e' ≫ ir f f' :=
  basicOpenScheme_hom_ext _ (by rw [Category.assoc, ll_comp_mq, ir_comp_ab, Category.assoc, ir_comp_mq, ep_comp_mq])
theorem ep_apply_pe (y : T') (hy : (h * h') y ≠ 0) (hφ : (f * f') (φ y) ≠ 0) :
    ep φ e e' (show BasicOpenScheme (h * h') from pe (h * h') y hy) = pe (f * f') (φ y) hφ := by
  have : ee (h * h') y hy ≫ ep φ e e' = ee (f * f') (φ y) hφ :=
    basicOpenScheme_hom_ext _ (by rw [Category.assoc, ep_comp_mq, ← Category.assoc, ee_comp_mq, ee_comp_mq, evc_comp_spc])
  exact congrArg (fun g : Sp ℂ ⟶ _ => g (IsLocalRing.closedPoint ℂ)) this
end core
section pair
variable {h h' k k' : C(T', ℂ)} {i j : d.ι} (e : h = ps φ (d.f i) * k) (e' : h' = ps φ (d.f j) * k') (m m' : M)
theorem inner_zero (hval : ∀ y, (h * h') y ≠ 0 → zf d i j (φ y) = m - m') :
    trw _ (ep φ e e') (mq _) (ab φ (h * h')) (ep_comp_mq φ e e') 0 (d.w i j) -
      trw _ (il h h') (ab φ h) (ab φ (h * h')) (il_comp_ab φ h h') 0 (cn φ h m) +
      trw _ (ir h h') (ab φ h') (ab φ (h * h')) (ir_comp_ab φ h h') 0 (cn φ h' m') = 0 := by
  apply (sectionValueEquiv M (ab φ (h * h'))).injective
  rw [map_zero]
  refine lc_zero _ _ fun y hy => ?_
  have hh : h y ≠ 0 := left_ne_zero_of_mul hy
  have hh' : h' y ≠ 0 := right_ne_zero_of_mul hy
  rw [e] at hh
  rw [e'] at hh'
  have hi : φ y ∈ CoverOpenSet d i := left_ne_zero_of_mul hh
  have hj : φ y ∈ CoverOpenSet d j := left_ne_zero_of_mul hh'
  have hφ := mul_ne d hi hj
  have a1 : sectionValueEquiv M _ (trw _ (ep φ e e') (mq _) (ab φ (h * h')) (ep_comp_mq φ e e') 0 (d.w i j)) (pe _ y hy) = m - m' :=
    (sectionValueEquiv_trw M _ _ _ _ _ _).trans ((congrArg _ (ep_apply_pe φ e e' y hy hφ)).trans ((zf_eq_valE_of_ne_zero d i j _ hφ).symm.trans (hval y hy)))
  have a2 : sectionValueEquiv M _ (trw _ (il h h') (ab φ h) (ab φ (h * h')) (il_comp_ab φ h h') 0 (cn φ h m)) (pe _ y hy) = m :=
    (sectionValueEquiv_trw M _ _ _ _ _ _).trans (sectionValueEquiv_const φ h m _)
  have a3 : sectionValueEquiv M _ (trw _ (ir h h') (ab φ h') (ab φ (h * h')) (ir_comp_ab φ h h') 0 (cn φ h' m')) (pe _ y hy) = m' :=
    (sectionValueEquiv_trw M _ _ _ _ _ _).trans (sectionValueEquiv_const φ h' m' _)
  have key : ∀ A B C : M, A = m - m' → B = m → C = m' → A - B + C = 0 := fun A B C h1 h2 h3 => by
    rw [h1, h2, h3]; abel
  rw [map_add, map_sub]
  exact key _ _ _ a1 a2 a3
theorem core (hval : ∀ y, (h * h') y ≠ 0 → zf d i j (φ y) = m - m') :
    trw _ (il h h') (ab φ h) (ab φ (h * h')) (il_comp_ab φ h h') 0 (CorrectedLift d φ i e m) =
      trw _ (ir h h') (ab φ h') (ab φ (h * h')) (ir_comp_ab φ h h') 0 (CorrectedLift d φ j e' m') := by
  have h0 := congrArg (pa R (ab φ (h * h'))) (inner_zero d φ e e' m m' hval)
  rw [map_add, map_sub, ← nat_a, ← nat_a, ← nat_a, d.hw, map_sub, map_zero] at h0
  have H1 : (il h h' ≫ ll φ e) ≫ mq (d.f i) = ab φ (h * h') := by rw [Category.assoc, ll_comp_mq, il_comp_ab]
  have H2 : (ir h h' ≫ ll φ e') ≫ mq (d.f j) = ab φ (h * h') := by rw [Category.assoc, ll_comp_mq, ir_comp_ab]
  have A1 := (transition_transition _ (il h h') (ll φ e) _ _ _ (ll_comp_mq φ e) (il_comp_ab φ h h') _ rfl H1 (d.s i)).trans
    (transition_transition _ (ep φ e e') (il _ _) _ _ _ (il_comp_mq _ _) (ep_comp_mq φ e e') _ (il_comp_ll φ e e').symm H1 (d.s i)).symm
  have A2 := (transition_transition _ (ir h h') (ll φ e') _ _ _ (ll_comp_mq φ e') (ir_comp_ab φ h h') _ rfl H2 (d.s j)).trans
    (transition_transition _ (ep φ e e') (ir _ _) _ _ _ (ir_comp_mq _ _) (ep_comp_mq φ e e') _ (ir_comp_ll φ e e').symm H2 (d.s j)).symm
  unfold CorrectedLift
  rw [map_sub, map_sub, A1, A2, ← sub_eq_zero, ← h0]
  abel
end pair
theorem kill (b : d.ι → T' → M) (hb : ∀ i, IsLocallyConstant fun t : (φ ⁻¹' CoverOpenSet d i : Set T') => b i t)
    (hz : ∀ i j t, φ t ∈ CoverOpenSet d i → φ t ∈ CoverOpenSet d j → zf d i j (φ t) = b i t - b j t) :
    ∃ X : PullbackHypercohomology ((singleTerm₂ Λ _).obj I) (spc φ) 0, pb' R (spc φ) X = toPullbackHypercohomology _ (spc φ) 0 q := by
  obtain ⟨L, _, h, k, i, m, he, hc, hm⟩ := exists_fam d.f d.cov φ b hb
  have hv : ∀ y : SpecContinuousFunctions T', ∃ l, y ∈ Set.range (mq (h l)) := fun y => by
    obtain ⟨l, hl⟩ := exists_not_mem h hc (show PrimeSpectrum _ from y).asIdeal (show PrimeSpectrum _ from y).isPrime
    exact ⟨l, (mem_range (h l) y).2 hl⟩
  have hn (l : L) {y : T'} (hy : h l y ≠ 0) : φ y ∈ CoverOpenSet d (i l) := by
    rw [he l] at hy
    exact left_ne_zero_of_mul hy
  obtain ⟨X, hX⟩ := glue I (spc φ) (fun l => mq (h l)) hv (fun l => CorrectedLift d φ (i l) (he l) (m l)) (fun l l' Z p p' s e1 e2 e => by
    obtain ⟨w, w1, w2⟩ := exists_lift (p ≫ mq (h l)) (h l) (h l') p p' rfl e.symm
    have C := core d φ (he l) (he l') (m l) (m l') fun y hy => by
      have hy1 : h l y ≠ 0 := left_ne_zero_of_mul hy
      have hy2 : h l' y ≠ 0 := right_ne_zero_of_mul hy
      rw [hz _ _ y (hn l hy1) (hn l' hy2), hm l y hy1, hm l' y hy2]
    have hs : w ≫ ab φ (h l * h l') = s := by
      rw [← il_comp_ab, ← Category.assoc, w1]; exact e1
    refine (transition_transition _ w (il _ _) _ _ _ (il_comp_ab φ _ _) hs _ w1 e1 _).symm.trans (Eq.trans (congrArg _ C)
      (transition_transition _ w (ir _ _) _ _ _ (ir_comp_ab φ _ _) hs _ w2 e2 _)))
  refine ⟨X, sep Q (spc φ) (fun l => mq (h l)) hv _ _ fun l => ?_⟩
  rw [nat_b, hX, transition_canonical]
  exact pullback_Xf_eq_caw d φ (i l) (he l) (m l)
end CoboundaryClassVanishing
open PullbackLongExactSequence ConstantClassLocalData CocycleOfClass CoboundaryClassVanishing
variable (Λ : Type) [CommRing Λ]
theorem constantCoeffHOne_holds : ConstantCoeffHOne Λ := by
  intro T _ _ M c
  obtain ⟨I, Q, R, q, hq⟩ := exists_tri _ c
  obtain ⟨d⟩ := exists_dat R q c hq
  refine ⟨d.ι, d.fin, CoverOpenSet d, zf d, isOpen_coverOpenSet d, d.cov, isLocallyConstant_zf d, fun i j k t hi hj hk => zf_cocycle d i j k t hi hj hk, ?_⟩
  intro T' _ _ φ b hb hz
  obtain ⟨X, hX⟩ := kill d φ b hb hz
  have h1 : toPullbackHypercohomology _ (spc φ) 1 c = 0 := by
    have e := pullAlong_canonical R.c (spc φ) (spc φ) (Category.comp_id _) (show (1 : ℤ) + 0 = 1 by simp) q
    rw [hq] at e
    refine e.symm.trans ?_
    rw [← hX]
    exact cb R _ X
  have h2 := liftAlong_canonical (DerivedArrowOver.cst (spc φ) M) c
  rw [h1, map_zero] at h2
  exact h2.symm
end UniformisedCohomology
end
end
