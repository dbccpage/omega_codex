import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.InducedGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q] {A : Cu X Q} {M : IntermediateField (Qb p) X.Ω}
theorem exists_continuous_hom_lift_conj (pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {C} {k : ProPGrothendieck.Ge M →* P} (g : IsProPCurveGroup p C k) {τ : X.Au} (h : ∀ s ∈ X.PointwiseFixingSubgroup M, τ⁻¹ * s * τ ∈ A.J)
    (nc : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∉ C → ∀ (s : X.Au) (u : ProPGrothendieck.Ge M), (∀ x, s x = u.1 x) → s • V = V → k u = 1 → A.π (τ⁻¹ * s * τ) = 1) :
    ∃ ψ : P →* Q, Continuous ψ ∧ ∀ (s : X.Au) (u : ProPGrothendieck.Ge M), (∀ x, s x = u.1 x) → ψ (k u) = A.π (τ⁻¹ * s * τ) := by
  have := g.1.2.2.2.1
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  have mJ : ∀ u, ι u ∈ X.PointwiseFixingSubgroup M := fun u => mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩)
  let k' : ProPGrothendieck.Ge M →* Q := MonoidHom.mk' (fun u => A.π (τ⁻¹ * ι u * τ)) fun a b => by
    rw [← A.mp.mul _ (h _ (mJ a)) _ (h _ (mJ b)), map_mul]; congr 1; group
  have c : Continuous k' := continuous_of_continuousAt_one k' (by
    rw [ContinuousAt, map_one]
    exact (tendsto_nhds_of_tendsto_nhdsWithin (co_tend A.mp ⊤)).comp (Tendsto.comp (g := fun s => τ⁻¹ * s * τ) (y := automorphismGermFilter X) (fun _ o => f3_gm o τ) tι))
  obtain ⟨ψ, c1, c2⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker g k' c fun u hu => by
    by_contra n
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := k' u)) (Ne.symm n)
    obtain ⟨e, he⟩ := pro N.toOpenSubgroup
    refine hN (Subgroup.mem_sInf.1 hu (N.toSubgroup.comap k') ⟨N.isNormal'.comap k', N.isOpen.preimage c,
      by rw [Subgroup.index_comap]; exact exists_eq_pow_of_dvd_prime_pow Fact.out (he ▸ N.toSubgroup.relIndex_dvd_index_of_normal _), fun V v o s hs => ?_⟩) rfl
    have v' := Pl_Qb_iff_Pl_padic.1 v
    have ie : ι s • V = V := smul_valuationSubring_eq_iff₂.2 fun y => by rw [show ι s y = s.1 y from hι s y]; exact ((inertia_iff_decomposition v' _).1 hs y).symm
    have : k' s = 1 := nc V v' o _ s (hι s) ie (g.2.2.2.ge (Subgroup.mem_sInf.2 fun U w => w.2.2.2 V v o s hs))
    exact Subgroup.mem_comap.2 (this ▸ one_mem _)
  exact ⟨ψ, c1, fun s u a => by rw [c2, show s = ι u from AlgEquiv.ext fun x => (a x).trans (hι u x).symm]; rfl⟩
theorem exists_groupMap_of_curve_map (pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {A₀ : Cu X P} (tg : A₀.IsProPGroupOfCurve₂) {τ : X.Au} (h : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J)
    (nc : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ A₀.J, s • V = V → A₀.π s = 1 → A.π (τ⁻¹ * s * τ) = 1) :
    ∃ (ψ : P →* Q) (A₁ : Cu X Q), Continuous ψ ∧ A₁.IsComposedWith A₀ ψ ∧ ∀ s ∈ A₀.J, ψ (A₀.π s) = A.π (τ⁻¹ * s * τ) := by
  obtain ⟨M, C, k, g, eJ, id⟩ := tg
  obtain ⟨ψ, c1, c2⟩ := exists_continuous_hom_lift_conj pro g (eJ ▸ h) fun V v _ s u a e o => by
    have m : s ∈ A₀.J := eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (a x).trans (u.1.commutes ⟨x, m⟩)
    obtain ⟨u', a', b⟩ := id s m
    exact nc V v s m e (by rw [← b, show u' = u from Subtype.ext (AlgEquiv.ext fun x => (a' x).symm.trans (a x)), o])
  refine ⟨ψ, ⟨_, _, _, ψ ∘ A₀.π, A₀.mp.rc, A₀.mp.ft, A₀.mp.ne, fun s a s' b => ?_, fun N => A₀.mp.con (N.comap ψ c1), fun V v s a b => ?_⟩, c1, ⟨rfl, rfl, rfl, rfl⟩, fun s m => ?_⟩
  · simp only [Function.comp, A₀.mp.mul s a s' b, map_mul]
  · simp only [Function.comp, A₀.mp.ur V v s a b, map_one]
  · obtain ⟨u, a, b⟩ := id s m
    rw [← b, c2 s u a]
theorem finite_places_over_values_and_infinity (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (jl : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (jg : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M)) {B : Set (Qb p)} (f : B.Finite) :
    ∃ C : Set (ValuationSubring M), C.Finite ∧ ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∉ C → V ∈ X.PP t Bᶜ := by
  obtain ⟨R, -, fR, hR⟩ := exists_finite_place_representatives hp ht jl jg f
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  refine ⟨_, (fR.union fR').image fun V : X.ValuationRings => V.comap (algebraMap M _), fun V v n => ?_⟩
  have k : ∀ W ∈ R ∪ R', ∀ s ∈ X.PointwiseFixingSubgroup M, s • W ≠ V := fun W w s m e => n ⟨W, w, ValuationSubring.ext _ _ fun x => by
    rw [← e]
    change x.1 ∈ W ↔ x.1 ∈ s • W
    rw [← apply_mem_smul_valuationSubring_iff (s := s), mem_Fx_iff_forall_apply_eq.1 m _ x.2]⟩
  have tV : t ∈ V := by_contra fun o => by
    obtain ⟨W, w, s, m, e⟩ := hR' V ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v o⟩
    exact k W (.inr w) s m e
  refine ⟨v, tV, fun o => ?_⟩
  obtain ⟨W, w, s, m, e⟩ := hR V ⟨v, tV, o⟩
  exact k W (.inl w) s m e
theorem z5c_holds : Z5C := by
  classical
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj P _ _ _ _ _ _ A₀ y u t0 fr₀ uq τ cτ h
  have on := (galoisActionAndLayers_holds p X hp _ A₀ t0).1
  obtain ⟨M, -, -, ⟨⟨fg, hd, ac, ha, -⟩, -⟩, eJ, -⟩ := t0
  obtain ⟨t₀, B₀, J, π, mp⟩ := A₀
  obtain rfl : J = _ := eJ
  have gm := homomorphismSpace_gm_of_rc mp.rc
  have cs : ∀ a, τ (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 cτ _ ⟨a, rfl⟩
  have tw : Transcendental (Qb p) (τ A.t) := fun q => by
    obtain ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 q
    exact A.mp.rc.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, τ.injective ((cs a).trans e)⟩)
  obtain ⟨C, fC, hC⟩ := finite_places_over_values_and_infinity hp mp.rc.1 (re_le mp.rc mp.ft) gm mp.rc.2.1
  obtain ⟨D, fD, hD⟩ := finite_places_over_values_and_infinity hp tw (fun s m => mem_Fx_insert_Cs_iff.2 ⟨τ.symm_apply_eq.1 (mem_Fx_iff_forall_apply_eq.1 (A.mp.ft (h s m)) _ rfl), fun a => mem_Fx_iff_forall_apply_eq.1 (mp.rc.2.2.1 m) _ ⟨a, rfl⟩⟩) gm A.mp.rc.2.1
  obtain ⟨R, _, _, _, _, k, g⟩ := exists_isProPCurveGroup (p := p) (M := M) ⟨fg, hd, ac, ha, fC.union fD⟩
  obtain ⟨q1, q2, -⟩ := compact_totallyDisconnected_proP_of_qt M (C := C ∪ D) (p := p) (h := k) ⟨g.2.1, g.2.2.1, g.2.2.2.ge, g.2.2.2 ▸ normal_map_Nu ..⟩
  have mJ : ∀ {s : X.Au} {u : ProPGrothendieck.Ge M}, (∀ x, s x = u.1 x) → s ∈ X.PointwiseFixingSubgroup M := fun {s u} a => mem_Fx_iff_forall_apply_eq.2 fun x m => (a x).trans (u.1.commutes ⟨x, m⟩)
  obtain ⟨φ, cφ, hφ⟩ := exists_continuous_hom_lift_conj (A := ⟨t₀, B₀, _, π, mp⟩) fr₀.2.1 g (τ := 1) (by simp) fun V v n s u a e _ => by
    simpa using mp.ur V (hC V v fun o => n (.inl o)) s (mJ a) e
  simp only [inv_one, one_mul, mul_one] at hφ
  obtain ⟨ψ, cψ, hψ⟩ := exists_continuous_hom_lift_conj fr.2.1 g h fun V v n s u a e _ => by
    have w := hD V v fun o => n (.inr o)
    obtain ⟨W, rfl⟩ : ∃ W, τ • W = V := ⟨_, smul_inv_smul τ _⟩
    have v' : IsPlaceTrivialOnConstants ℚ_[p] W := by simpa using Pl_smul_valuationSubring v τ⁻¹
    have tW : A.t ∈ W := apply_mem_smul_valuationSubring_iff.1 w.2.1
    exact A.mp.ur W ⟨v', tW, ev_smul_apply_of_fixes_c v' cs tW ▸ w.2.2⟩ _ (h s (mJ a)) (by rw [mul_smul, mul_smul, e, inv_smul_smul])
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (by rw [hd]; exact one_ne_zero) : Algebra.Transcendental (Qb p) M).transcendental
  have tM : t₀ ∈ M := (forall_fx_apply_eq_iff_mem ev_holds₂ hp (fun a => ht (IntermediateField.isAlgebraic_iff.2 a)) t.2 t₀).1 fun s m => mem_Fx_iff_forall_apply_eq.1 (mp.ft m) _ rfl
  have ev := (eventually_all_finite (fC.union fD)).2 fun d _ => eventually_cofinite_comap_ne tM d
  let ι : X.PointwiseFixingSubgroup M ≃* ProPGrothendieck.Ge M := (algEquivMulEquivFixing X M).symm.trans (geometricGroupEquiv₂ M)
  have su : ∀ q, ∃ a, φ a = q := fun q => by
    obtain ⟨s, m, e⟩ := on q
    exact ⟨_, (hφ s (ι ⟨s, m⟩) fun _ => rfl).trans e⟩
  obtain ⟨ρ, hr, hr'⟩ : ∃ r : X.Au → R, (∀ s m, r s = k (ι ⟨s, m⟩)) ∧ π = φ ∘ r := by
    refine ⟨fun s => if m : s ∈ X.PointwiseFixingSubgroup M then k (ι ⟨s, m⟩) else (su (π s)).choose, fun s m => dif_pos m, funext fun s => ?_⟩
    by_cases m : s ∈ X.PointwiseFixingSubgroup M
    · rw [Function.comp, dif_pos m, hφ s _ fun _ => rfl]
    · rw [Function.comp, dif_neg m, (su _).choose_spec]
  have fB := mp.rc.2.1.union (mem_cofinite.1 ev)
  have mp' := (Cu.enlargeMarkedValues ⟨t₀, B₀, _, π, mp⟩ _ Set.subset_union_left fB).mp
  refine ⟨_, Set.subset_union_left, fB, R, _, _, inferInstance, q1, inferInstance, q2, ⟨_, _, _, ρ, mp'.rc, mp'.ft, mp'.ne, fun s a s' a' => ?_, fun N => ?_, fun V v s m b => ?_⟩, φ, ψ,
    ⟨M, _, k, g, rfl, fun s m => ⟨ι ⟨s, m⟩, fun _ => rfl, (hr s m).symm⟩⟩, ⟨rfl, rfl, rfl, hr'⟩, cφ, cψ, fun s m => ?_⟩
  · rw [hr s a, hr s' a', hr _ (mul_mem a a'), ← map_mul, ← map_mul]; rfl
  · obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | k (geometricGroupEquiv₂ M γ) ∈ N}).1 ((N.isOpen.preimage (g.2.1.comp (continuous_geometricGroupEquiv M))).mem_nhds (by simp))
    refine gm_imp (gm_and_homomorphismSpace gm (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s => (Fx_le_Fx_of_subset Set.subset_union_left ·)⟩) fun s m => ?_
    rw [hr s m.1]
    exact hT ((algEquivMulEquivFixing X M).symm ⟨s, m.1⟩) (mem_Fx_iff_forall_apply_eq.1 m.2)
  · have : ι ⟨s, m⟩ ∈ k.ker := g.2.2.2 ▸ Subgroup.mem_sInf.2 fun N hN => hN.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v.1) (fun h => not_not.1 (fun o => v.2.2 (.inr o)) _ h V ⟨v.1, v.2.1, rfl⟩ rfl) _
      ((inertia_iff_decomposition v.1 _).2 fun z => (smul_valuationSubring_eq_iff₂.1 b z).symm)
    exact (hr s m).trans this
  · exact ((congrArg ψ (hr s m)).trans (hψ s _ fun _ => rfl)).symm
end ProPGrothendieck.HyperbolicCurves
