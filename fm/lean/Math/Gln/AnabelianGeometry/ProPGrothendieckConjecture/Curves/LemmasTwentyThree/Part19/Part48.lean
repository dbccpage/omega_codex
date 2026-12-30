import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.AlgebraicClosureDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MulAction ProPGrothendieck.SenTheoryCharts Filter Topology
theorem rootFixedByCentralMaps_of_lu (_ : CurveTowers.T.K.SmoothLayersFormModPower) : RootFixedByCentralMaps := by
  intro p hp Y T v D ζ U x na vc _ sm W _ _ B C y _ _ ⟨c1, c2, c3⟩ N md fl xN iv
  choose! g hg using (CurveTowers.T.B.inertialCentralizerLemma_holds p Y T N md ∅).1
  obtain ⟨⟨B₀, n1⟩, n2, n3⟩ := md
  have j := (algebraMap (Qb p) T.KK).injective
  have : CharZero T.KK := charZero_of_injective_algebraMap j
  have : IsGalois N T.KK := ⟨⟩
  have so := fun z : T.KK => stabilizer_isOpen_of_isIntegral (K := N) z
  obtain ⟨r, e⟩ : ∃ r : (T.KK ≃ₐ[N] T.KK) →* padicAbsGaloisGroup p, ∀ s c, algebraMap _ _ (r s c) = s (algebraMap _ _ c) := by
    let _ : Algebra ℚ_[p] T.KK := ((algebraMap (Qb p) _).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
    have : IsScalarTower ℚ_[p] (Qb p) T.KK := .of_algebraMap_eq fun _ => rfl
    exact ⟨(AlgEquiv.restrictNormalHom (Qb p)).comp (.mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) fun c => s.commutes ⟨_, n1.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩) fun _ _ => rfl), fun s c => AlgEquiv.restrictNormal_commutes ..⟩
  have rc := MarkedExtensions₂.B.kf_cont r fun c => by convert so (algebraMap _ _ c) using 1; exact Set.ext fun s => j.eq_iff.symm.trans (by rw [e]; rfl)
  let q : Y.Q →* T.KK ≃ₐ[N] T.KK := .mk' (fun d => .ofRingEquiv (f := T.af d) fun a => (tower_mem_fixedField_top_iff T a).1 (n2.le (IntermediateField.subset_adjoin _ _ a.2)) d) fun a b => AlgEquiv.ext fun z => DFunLike.congr_fun (map_mul T.af a b) z
  have ri : ∀ s ∈ Subgroup.centralizer (Set.range q), r s = 1 → s = 1 := fun s m o => by
    obtain ⟨d, rfl⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨q.range, (isCompact_range (MarkedExtensions₂.B.kf_cont q T.lin.2)).isClosed⟩).le (show s ∈ _ from fun z => (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField
      s.toRingEquiv.toRingHom (.id _)).toIntermediateField fun c => (e s c).symm.trans (by rw [o]; rfl))).2 (fun a u => s.commutes ⟨a, u⟩) (n2.ge ((tower_mem_fixedField_top_iff T _).2 fun d => z.2 ⟨_, d, rfl⟩)))
    rw [show d = 1 from Y.sf.2.1.le (Subgroup.mem_center_iff.2 fun a => T.inj (RingEquiv.ext fun z => by rw [map_mul, map_mul]; exact DFunLike.congr_fun (m _ ⟨a, rfl⟩) z)), map_one]
  obtain ⟨O, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((((Set.isClosed_centralizer (Set.range q)).sdiff (so y)).isCompact.image rc).isClosed.isOpen_compl) fun ⟨s, a, b⟩ => a.2 (ri s a.1 b ▸ one_mem _)
  let G := (CurveTowers.T.B.InertialCentralizer T N ∅).comap (MulSemiringAction.toRingAut (T.KK ≃ₐ[N] T.KK) T.KK)
  have cm : ∀ s ∈ G, ∀ d z, T.af d (s z) = s (T.af d z) := fun s m d => DFunLike.congr_fun (m.1 _ ⟨d, rfl⟩)
  have fy : ∀ s ∈ G ⊓ O.toSubgroup.comap r, s • y = y := fun s m => by_contra fun n => o m.2 ⟨s, ⟨by rintro _ ⟨d, rfl⟩; exact AlgEquiv.ext (cm s m.1 d), n⟩, rfl⟩
  have := (O.toSubgroup.comap r).quotient_finite_of_isOpen (O.isOpen.preimage rc)
  have : (O.toSubgroup.comap r).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (G ⧸ (O.toSubgroup.comap r).subgroupOf G)
  have y1 : v y ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) (NeZero.ne (p ^ C))).1 (by rw [← map_pow, ← sub_add_cancel (y ^ _) x]; exact (na ..).trans (max_le c3.le sm.1.2.1))
  have lt : ∀ s ∈ G, v (s y - y) < 1 := fun s m => ProPGrothendieck.CurveTowers.T.L.abv_sub_lt_one_of_prime_pow_sub_lt_one na vc ((iv _ m y).trans_le y1) y1 (n := C) (by
    rw [← sub_add_sub_cancel _ x, ← map_pow]
    exact (na ..).trans_lt (max_lt (by rw [← show s x = x from s.commutes ⟨x, xN⟩, ← map_sub]; exact (iv _ m _).trans_lt c3) (by rwa [v.map_sub])))
  obtain ⟨M, m1, m2⟩ := (((eventually_all.2 fun i : G ⧸ (O.toSubgroup.comap r).subgroupOf G => (continuous_mul_const (v (i.out.1 y - y))).continuousAt.eventually_lt_const (u := 1) ((one_mul _).trans_lt (lt _ i.out.2))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
  obtain ⟨a, a1, a2⟩ := gba_holds p Y.odd (G.map r) O.toSubgroup O.toOpenSubgroup M (by
    rintro _ ⟨s, m, rfl⟩
    exact ⟨(mem_padicInertiaSubgroup_iff _).2 fun c l => j ((hg _ m c).1.symm.trans (e s c).symm) ▸ (hg _ m c).2 l, (MarkedSurfaceGroups.cyclotomicCharacter_eq_one_iff (r s).toRingEquiv).2 fun k z u => j ((e s z).trans (fl _ (fun d => (m.1 _ ⟨d, rfl⟩).symm) _ k (by rw [← map_pow, u, map_one])))⟩) inf_le_right m2
  have t := congrArg (algebraMap _ T.KK) ((relativeGroupTrace_eq_sum (isCosetRepSystem_comp (H := G.map r) (N := O.toSubgroup) r (H' := G) (N' := O.toSubgroup.comap r) (fun s m => ⟨s, m, rfl⟩) (fun _ _ => .rfl) (by rintro _ ⟨s, m, rfl⟩; exact ⟨s, m, by simp⟩) (isCosetRepSystem_out G _)) a1.1).symm.trans a1.2)
  have z : v (relativeGroupTrace G (O.toSubgroup.comap r) (algebraMap _ _ a * y) - y) < 1 := by
    rw [relativeGroupTrace_eq_sum_quotient, ← congrArg (_ - ·) (one_mul y), ← map_one (algebraMap (Qb p) T.KK), ← t, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (v · < 1) (fun _ _ a b => (na ..).trans_lt (max_lt a b)) (by simp) fun i _ => lt_of_le_of_lt ?_ (m1 i)
    rw [AlgEquiv.smul_def, map_mul, ← e, Function.comp, AlgEquiv.smul_def, ← mul_sub, map_mul, vc, isom_bar]
    exact mul_le_mul_of_nonneg_right a2 (v.nonneg _)
  refine ⟨relativeGroupTrace G (O.toSubgroup.comap r) (algebraMap _ _ a * y), ⟨c1, relativeGroupTrace_induction (· ∈ fx (Qb p) T.af B) (zero_mem _) (fun _ _ => add_mem) fun s m => IntermediateField.subset_adjoin _ _ fun d u =>
    (cm s m d _).trans (congrArg s ((tower_mem_fixedField_iff T _ _).1 (mul_mem (IntermediateField.algebraMap_mem ..) c2) d u)), ?_⟩, fun σ m => smul_relativeGroupTrace (H := G) (N := O.toSubgroup.comap r) (x := algebraMap _ T.KK a * y) (t := .ofRingEquiv (f := σ) fun a => m.2 ⟨a, .inl (.inl a.2)⟩) (fun s u => by
      rw [smul_mul', fy s u, AlgEquiv.smul_def, ← e]; exact congrArg (algebraMap _ _ · * y) (a1.1 _ ⟨⟨s, u.1, rfl⟩, u.2⟩)) m⟩
  generalize relativeGroupTrace G _ (_ : T.KK) = w at z
  have w1 : v w ≤ 1 := sub_add_cancel w y ▸ (na ..).trans (max_le z.le y1)
  rw [← sub_add_sub_cancel _ (y ^ p ^ C), ← (Commute.all w y).geom_sum₂_mul]
  refine (na ..).trans_lt (max_lt ?_ c3)
  rw [map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right (Finset.sum_induction _ (v · ≤ 1) (fun _ _ a b => (na ..).trans (max_le a b)) (by simp) fun i _ => by
    rw [map_mul, map_pow, map_pow]; exact mul_le_one₀ (pow_le_one₀ (v.nonneg _) w1) (by positivity) (pow_le_one₀ (v.nonneg _) y1)) (v.nonneg _) z
end ProPGrothendieck.CurveTowers.W
