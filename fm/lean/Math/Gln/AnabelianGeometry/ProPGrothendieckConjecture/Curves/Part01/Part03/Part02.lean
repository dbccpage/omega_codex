import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open AbsoluteGrothendieck IntermediateField
theorem two_le_genus_and_exists_surface_action {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {M : IntermediateField (PadicAlgCl p) Ω} (hC : Cv M ∅) (p2 : p ≠ 2) : ∃ g, IsFunctionFieldOfGenus (PadicAlgCl p) M g ∧
    (¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M ∅ p → 2 ≤ g) ∧ (2 ≤ g → ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (h : Ge M →* Y.Q), Y.g = g ∧ HyperbolicCurves.IsProPCurveGroup p ∅ h) := by
  have : IsAlgClosed (algebraicClosure (PadicAlgCl p) Ω) := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have ι' : Nonempty (algebraicClosure (PadicAlgCl p) Ω →+* PadicAlgCl p) := ⟨(IsAlgClosed.lift : _ →ₐ[PadicAlgCl p] PadicAlgCl p).toRingHom⟩
  obtain ⟨⟨g, gn⟩, ha, -, -, ψ, S, -, c1, -, s1, s2⟩ := geometricGroup_comparison p _ Ω M ∅ hC
  refine ⟨g, AbsoluteGenusZero.gn_of_gn_algebraicClosure M gn, fun n => by_contra fun o => n ?_, fun o => let ⟨Y, h, a, b⟩ := SurfaceActionWeightCriterion.exists_su_surjective_ker_eq_nu M p p2 o ι' hC gn; ⟨Y, h, a, hC, b⟩⟩
  obtain ⟨_, _, _, rfl⟩ := gn
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V o => (s1 V).1 o
  have := cof_cl _ Ω ha
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p (algebraicClosure (PadicAlgCl p) Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) Ω ∅
  obtain ⟨α, β, c, w⟩ := pk p _ _ Ω E _ ∅ ι' hπ
  refine Subgroup.commutator_le.2 fun a _ b _ => ?_
  obtain ⟨a, rfl⟩ := ψ.surjective a
  obtain ⟨b, rfl⟩ := ψ.surjective b
  rw [← map_commutatorElement]
  refine (s2 _).2 ((hπ.2.2 _).1 ?_)
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.2 (comm_of_genus_le_one_of_punctures_trivial (hP E π hπ).1 w (by omega) (fun c => c.elim0) _ _)
theorem two_le_genus_layer_and_six_le_of_not_isCyclic {p : ℕ} [hp : Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {M L : IntermediateField (PadicAlgCl p) Ω}
    [Algebra.IsAlgebraic M Ω] {h : Ge M →* Q} (hs : Function.Surjective h) (p2 : p ≠ 2) {S : OpenNormalSubgroup Q} (l : M ≤ L) (e : ∀ u : Ge M, h u ∈ S ↔ ∀ z ∈ L, u.1 z = z) (mL : ∀ z, z ∈ L ↔ ∀ u, h u ∈ S → u.1 z = z)
    {g n i : ℕ} (gM : IsFunctionFieldOfGenus (PadicAlgCl p) M g) (gL : IsFunctionFieldOfGenus (PadicAlgCl p) L n) (g2 : 2 ≤ g) (hi : Nat.card (Q ⧸ S.toSubgroup) = p ^ i) : 2 ≤ n ∧ (¬ IsCyclic (Q ⧸ S.toSubgroup) → 6 ≤ n ∧ IntermediateFieldCondition p L) := by
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨a₀, ha₀⟩ := exists_action_restrict_intermediateField ((MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω).comp (Ge M).subtype) L fun d z m => (mL _).2 fun u n => by
    have := (mL z).1 m (d⁻¹ * u * d) (by rw [map_mul, map_mul, map_inv]; exact S.isNormal'.conj_mem' _ n (h d))
    exact d.1.symm_apply_eq.1 this
  replace ha₀ : ∀ d z, (a₀ d z).1 = d.1 z := ha₀
  let π := (QuotientGroup.mk' S.toSubgroup).comp h
  have πs : Function.Surjective π := (QuotientGroup.mk'_surjective _).comp hs
  have πk : ∀ u, π u = 1 ↔ a₀ u = 1 := fun u => (QuotientGroup.eq_one_iff _).trans ((e u).trans ⟨fun m => RingEquiv.ext fun z => Subtype.ext ((ha₀ u z).trans (m z z.2)),
    fun m z w => (ha₀ u ⟨z, w⟩).symm.trans (by rw [m]; rfl)⟩)
  obtain ⟨af, ha⟩ : ∃ af : Q ⧸ S.toSubgroup →* RingAut L, ∀ u, af (π u) = a₀ u := ⟨π.liftOfSurjective πs ⟨a₀, fun u => (πk u).1⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  have ai : Function.Injective af := (injective_iff_map_eq_one _).2 (πs.forall.2 fun u m => (πk u).2 (ha u ▸ m))
  have ac : ∀ d c, af d (algebraMap (PadicAlgCl p) L c) = algebraMap _ L c := πs.forall.2 fun u c => Subtype.ext (by rw [ha, ha₀]; exact (u.1.restrictScalars _).commutes c)
  have := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
  have mf : ∀ z, z ∈ fx (PadicAlgCl p) af ⊤ ↔ z.1 ∈ M := fun z => by
    rw [mem_fixedField_top_iff_forall af ac, πs.forall]
    refine ⟨fun m => ?_, fun m u => Subtype.ext (by rw [ha, ha₀]; exact u.1.commutes ⟨_, m⟩)⟩
    obtain ⟨y, w⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) z.1).2 fun s => (ha₀ ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩ z).symm.trans (by rw [← ha, m])
    exact w ▸ y.2
  let φ : M →+* fx (PadicAlgCl p) af ⊤ := (inclusion l).toRingHom.codRestrict _ fun z => (mf _).2 z.2
  have f3 := (TowerLevels₃.fx_holds₂ _ L _ af n g ai ac gL (TowerLevels₃.genus_transport_constants (.refl _) (RingEquiv.ofBijective φ ⟨φ.injective, fun z => ⟨⟨z.1.1, (mf _).1 z.2⟩, rfl⟩⟩) (fun _ => rfl) gM)).2.2
  have f4 := Nat.mul_le_mul_left (Nat.card (Q ⧸ S.toSubgroup)) (show 4 ≤ 2 * g by omega)
  have f5 : 0 < Nat.card (Q ⧸ S.toSubgroup) := Nat.card_pos
  refine ⟨by omega, fun nc => ⟨?_, fun t ht => nc ?_⟩⟩
  · have p3 : 3 ≤ p := by have := hp.out.two_le; omega
    obtain _ | _ | i := i
    · have := (Nat.card_eq_one_iff_unique.1 hi).1
      exact absurd isCyclic_of_subsingleton nc
    · exact absurd (isCyclic_of_prime_card (hi.trans (pow_one p))) nc
    · have : 3 ^ 2 ≤ p ^ (i + 1 + 1) := (Nat.pow_le_pow_left p3 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
  · exact isCyclic_of_double_cover af ai ac p2 (.of_card hi) gL (by omega) t ht
theorem eq_one_of_mem_primeSetResidualKernel {p : ℕ} [hp : Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {y : Y.Q} (w : y ∈ primeSetResidualKernel {p} {1}) : y = 1 := by
  by_contra o
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ({y}ᶜ : Set Y.Q)) isOpen_compl_singleton fun e => o (Set.mem_singleton_iff.1 e).symm
  obtain ⟨b, hb⟩ := Y.pro N.toOpenSubgroup
  exact hN (Subgroup.mem_sInf.1 w N.toSubgroup ⟨inferInstance, N.isOpen, fun q u v => (Nat.prime_dvd_prime_iff_eq u hp.1).1 (u.dvd_of_dvd_pow (hb ▸ v)), Set.singleton_subset_iff.2 N.toSubgroup.one_mem⟩) rfl
set_option maxHeartbeats 600000 in
theorem cuspFillingLemma_holds : CuspFillingLemma := by
  rintro p hp Ω Q _ _ _ _ _ _ _ _ M C r x h _ p2 fe ⟨v, hc, hs, hk, -, rfl⟩ na S
  have := v.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have o : IsOpen (S.toSubgroup.comap h : Set (Ge M)) := S.isOpen.preimage hc
  let W : ClosedSubgroup (Ω ≃ₐ[M] Ω) := ⟨(S.toSubgroup.comap h).comap ((MonoidHom.id _).codRestrict _ AbsoluteGenusZero.algEquiv_mem_geometricGroup),
    (Subgroup.isClosed_of_isOpen _ o).preimage (continuous_id.subtype_mk AbsoluteGenusZero.algEquiv_mem_geometricGroup)⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (fixedField W.1).restrictScalars (PadicAlgCl p) := ⟨_, rfl⟩
  have e : ∀ u : Ge M, h u ∈ S ↔ ∀ z ∈ L, u.1 z = z := fun u => hL ▸
    (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) u.1).symm.trans (mem_fixingSubgroup_iff _ _)
  have l : M ≤ L := fun x m => hL ▸ (fixedField W.1).algebraMap_mem ⟨x, m⟩
  have mL : ∀ z, z ∈ L ↔ ∀ u, h u ∈ S → u.1 z = z := fun z => ⟨fun m u n => (e u).1 n z m, fun m => hL ▸ fun s => m ⟨s.1, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩ s.2⟩
  have cv := AbsoluteGenusZero.cv_of_isOpen_fixing v l (by convert o using 1; exact Set.ext fun u => (e u).symm)
  clear hL
  have := cv.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨j, jc, je, jr⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have r1 : ∀ s, h.comp j s ∈ S.toSubgroup := fun s => (e _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)
  have r2 : ∀ u, h u ∈ S → u ∈ j.range := fun s m => jr s ((e s).1 m)
  have jo : IsOpen (j.range : Set (Ge M)) := Subgroup.isOpen_mono (H₁ := S.toSubgroup.comap h) r2 o
  obtain ⟨g, gM, g2, -⟩ := two_le_genus_and_exists_surface_action (M := M) ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, Set.finite_empty⟩ p2
  obtain ⟨n, gL, -, hY⟩ := two_le_genus_and_exists_surface_action cv p2
  replace g2 := g2 na
  obtain ⟨i, hi⟩ := fe.1 S.toOpenSubgroup
  obtain ⟨n2, gn⟩ := two_le_genus_layer_and_six_le_of_not_isCyclic hs p2 l e mL gM gL g2 hi
  obtain ⟨Y, k, rfl, G⟩ := hY n2
  have kk : ∀ t, k t = 1 ↔ t ∈ primeSetResidualKernel {p} (klJ L ∅) := fun t => by rw [← klP, ← G.2.2.2]; rfl
  let h' := (h.comp j).codRestrict _ r1
  have c' : Continuous h' := (hc.comp jc).subtype_mk _
  have s' : Function.Surjective h' := fun y => by
    obtain ⟨u, w⟩ := hs y
    obtain ⟨t, rfl⟩ := r2 u (w ▸ y.2)
    exact ⟨t, Subtype.ext w⟩
  rw [klE] at hk
  obtain ⟨q, qc, hq⟩ := CurveSurfaceGroup.as_lift h' k c' s' G.2.1 fun t m => (kk t).2 (klB j jc ji jo (fun u m => r2 u (by rw [show h u = 1 from hk.ge m]; exact one_mem _)) (fun _ u g => klS g.1 rfl u)
    (fun t ⟨V, a, _, b⟩ => ⟨V, a, id, fun x m => je t x ▸ b x m⟩) le_rfl (hk.le (congrArg Subtype.val m)))
  refine ⟨⟨S, Y, q, qc, fun y => let ⟨t, w⟩ := G.2.2.1 y; ⟨_, (hq t).trans w⟩, Subgroup.ext (s'.forall.2 fun t => ⟨fun m => ?_, fun m => ?_⟩)⟩, L, k, rfl, mL, G, fun u t m w => ?_, gn⟩
  · refine klA (J' := klJ L ∅) h' c' ?_ ((kk t).1 ((hq t).symm.trans m))
    rintro s ⟨V, a, _, b⟩
    exact Set.mem_sUnion.2 ⟨_, ⟨V, a, rfl⟩, j s, fun x m => (je s x).symm ▸ b x m, rfl⟩
  · have w := klA (J := {1}) q qc (by
      rintro y ⟨_, ⟨V, a, rfl⟩, u, b, w⟩
      obtain ⟨s, rfl⟩ := r2 u (w ▸ y.2)
      rw [← show h' s = y from Subtype.ext w]
      exact (hq s).trans ((kk s).2 (Subgroup.mem_sInf.2 fun U m => m.2.2.2 ⟨V, a, id, fun x m => je s x ▸ b x m⟩))) m
    exact eq_one_of_mem_primeSetResidualKernel Y w
  · have z : u = j t := Subtype.ext (AlgEquiv.ext fun z => (w z).trans (je t z).symm)
    exact (congrArg q (Subtype.ext (congrArg h z))).trans (hq t)
end ProPGrothendieck.CurveTowers.A
