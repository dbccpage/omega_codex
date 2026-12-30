import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PointClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_covering_curve_same_parameter (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) {B : Set (Qb p)} (fB : B.Finite) {R : X.Au → Prop} (hR : AutomorphismCondition X R) :
    ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P) (_ : CompactSpace P) (_ : T2Space P) (_ : TotallyDisconnectedSpace P) (A : Cu X P),
      A.IsProPGroupOfCurve₂ ∧ A.t = t ∧ B ⊆ A.B ∧ ∀ s ∈ A.J, R s := by
  classical
  obtain ⟨S₀, f₀, hR⟩ := hR
  obtain ⟨S, hS⟩ := (f₀.insert t).exists_finset_coe
  generalize hM : adjoin (Qb p) (S : Set X.Ω) = M
  have sM : insert t S₀ ⊆ M := hS ▸ hM ▸ subset_adjoin _ _
  have tM : t ∈ M := sM (Set.mem_insert _ _)
  have ha := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim M tM ht).2
  have cv : Cv M ∅ := ⟨⟨S, hM⟩, (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim M tM ht).1, eq_bot_of_isAlgClosed_of_isAlgebraic _, ha, Set.finite_empty⟩
  obtain ⟨Q, _, _, _, _, k, G⟩ := exists_isProPCurveGroup (p := p) cv
  obtain ⟨-, c, o, e⟩ := id G
  obtain ⟨q1, q2, -⟩ := compact_totallyDisconnected_proP_of_qt M (C := ∅) (p := p) (h := k) ⟨c, o, e.ge, e ▸ normal_map_Nu ..⟩
  have fx : ∀ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃, (∀ f ∈ S, s f = f) → s ∈ X.PointwiseFixingSubgroup M := fun s a b => mem_Fx_iff_forall_apply_eq.2 fun z m => by
    rw [← hM] at m
    induction m using adjoin_induction with
    | mem z m => exact b z m
    | algebraMap z => exact mem_Fx_iff_forall_apply_eq.1 a _ ⟨z, rfl⟩
    | add _ _ _ _ u v => rw [map_add, u, v]
    | inv _ _ u => rw [map_inv₀, u]
    | mul _ _ _ _ u v => rw [map_mul, u, v]
  have gm : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M) := gm_mem_fx_of_fg cv.1
  have cM : X.ConstantField₃ ⊆ M := fun _ ⟨z, a⟩ => a ▸ M.algebraMap_mem z
  have ev := (((eventually_all_finset S).2 fun f _ => eventually_cofinite_stabilizer_fixes₂ ev_holds₂ hp ht f).and fB.eventually_cofinite_notMem).and (eventually_cofinite_ne 0)
  let ψ : X.PointwiseFixingSubgroup M ≃* ProPGrothendieck.Ge M := (algEquivMulEquivFixing X M).symm.trans (geometricGroupEquiv₂ M)
  obtain ⟨r, hr⟩ : ∃ r : X.Au → Q, ∀ s m, r s = k (ψ ⟨s, m⟩) := ⟨fun s => if m : s ∈ X.PointwiseFixingSubgroup M then k (ψ ⟨s, m⟩) else 1, fun s m => dif_pos m⟩
  refine ⟨Q, _, _, inferInstance, q1, inferInstance, q2, ⟨t, _, X.PointwiseFixingSubgroup M, r, ⟨ht, ev, Fx_le_Fx_of_subset cM, rfl, fun _ _ _ _ => (mul_one _).symm,
    fun _ _ => gm.imp fun _ a => ⟨a.1, fun s m => ⟨a.2 s m, nofun⟩⟩, fun V v s a b => ⟨fx s (Fx_le_Fx_of_subset (Set.subset_insert _ _) a) fun f l => (not_not.1 v.2.2).1.1 f l V ⟨v.1, v.2.1, rfl⟩ s a b, rfl⟩⟩,
    Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 tM), ⟨0, fun a => a.2 rfl⟩, fun s a s' a' => ?_, fun N => ?_, fun V v s m b => ?_⟩,
    ⟨M, ∅, k, G, rfl, fun s m => ⟨ψ ⟨s, m⟩, fun _ => rfl, (hr s m).symm⟩⟩, rfl, fun z m a => a.1.2 m,
    fun s m => hR s (Fx_le_Fx_of_subset (Set.union_subset ((Set.subset_insert _ _).trans sM) cM) m)⟩
  · rw [hr s a, hr s' a', hr _ (mul_mem a a'), ← map_mul, ← map_mul]; rfl
  · obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | k (geometricGroupEquiv₂ M γ) ∈ N}).1 ((N.isOpen.preimage (c.comp (continuous_geometricGroupEquiv M))).mem_nhds (by simp))
    refine gm_imp (gm_and_homomorphismSpace gm (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s => (Fx_le_Fx_of_subset Set.subset_union_left ·)⟩) fun s m => ?_
    rw [hr s m.1]
    exact hT ((algEquivMulEquivFixing X M).symm ⟨s, m.1⟩) (mem_Fx_iff_forall_apply_eq.1 m.2)
  · have : ψ ⟨s, m⟩ ∈ k.ker := e ▸ Subgroup.mem_sInf.2 fun N hN => hN.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v.1) id _
      ((inertia_iff_decomposition v.1 _).2 fun z => (smul_valuationSubring_eq_iff₂.1 b z).symm)
    exact (hr s m).trans this
variable {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup P] [T2Space P] [CompactSpace P] [TotallyDisconnectedSpace P]
  [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {A : Cu X Q} {A₀ : Cu X P} {τ : X.Au}
theorem exists_pullback_weight_one (hp : p ≠ 2) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (t0 : A₀.IsProPGroupOfCurve₂) (cτ : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (h : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J) :
    ∃ ψ : P → Q, (∀ s ∈ A₀.J, ψ (A₀.π s) = A.π (τ⁻¹ * s * τ)) ∧ ∀ l, A.HasWeight₂ ⊤ 1 l → A₀.HasWeight₂ ⊤ 1 (l ∘ ψ) := by
  obtain ⟨M, C, k, g, eJ, id⟩ := id t0
  obtain ⟨M', C', k₁, g', -⟩ := _root_.id tg
  have := g.1.2.2.2.1
  have := g'.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  have mJ : ∀ u, ι u ∈ A₀.J := fun u => eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩)
  let k' : ProPGrothendieck.Ge M →* Q := MonoidHom.mk' (fun u => A.π (τ⁻¹ * ι u * τ)) fun a b => by
    rw [← A.mp.mul _ (h _ (mJ a)) _ (h _ (mJ b)), map_mul]; congr 1; group
  have c : Continuous k' := continuous_of_continuousAt_one k' (by
    rw [ContinuousAt, map_one]
    exact (tendsto_nhds_of_tendsto_nhdsWithin (co_tend A.mp ⊤)).comp (Tendsto.comp (g := fun s => τ⁻¹ * s * τ) (y := automorphismGermFilter X) (fun _ o => f3_gm o τ) tι))
  obtain ⟨ψ, c1, c2⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker g k' c fun u hu => by
    by_contra n
    obtain ⟨N, nN, oN, ⟨e, he⟩, hN⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M' (qt_of_gh g') _ (isOpen_compl_singleton (x := k' u)) (Ne.symm n)
    refine hN (Subgroup.mem_sInf.1 hu (N.comap k') ⟨nN.comap k', oN.preimage c,
      by rw [Subgroup.index_comap]; exact exists_eq_pow_of_dvd_prime_pow Fact.out (he ▸ N.relIndex_dvd_index_of_normal _), fun V v _ s hs => ?_⟩) rfl
    have v' := Pl_Qb_iff_Pl_padic.1 v
    have ie : ι s • V = V := smul_valuationSubring_eq_iff₂.2 fun y => by rw [show ι s y = s.1 y from hι s y]; exact ((inertia_iff_decomposition v' _).1 hs y).symm
    have : k' s = 1 := by_contra fun q => nc _ ⟨Pl_smul_valuationSubring v' τ⁻¹, _, h _ (mJ s), by rw [mul_smul, smul_inv_smul, mul_smul, ie], q⟩
    exact Subgroup.mem_comap.2 (this ▸ one_mem _)
  have e : ∀ s ∈ A₀.J, ψ (A₀.π s) = A.π (τ⁻¹ * s * τ) := fun s m => by
    obtain ⟨u, a, b⟩ := id s m
    rw [← b, c2, show s = ι u from AlgEquiv.ext fun x => (a x).trans (hι u x).symm]; rfl
  refine ⟨ψ, e, fun l w => ⟨⟨continuousOn_const, w.1.2.1.comp c1.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by simp [trivial_cocycle_map_mul w.1]⟩,
    nearOne_mono (eventually_near_one_conj (nearOne_and w.2 ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1) τ⁻¹) fun s ⟨a, κ, b, _⟩ μ d u _ => ?_⟩⟩
  obtain ⟨g, m, rfl⟩ := (galoisActionAndLayers_holds p X hp _ A₀ t0).1 u
  have := a κ b (ψ (A₀.π g)) trivial
  rw [show X.χ _ = X.χ s by simp, show X.res _ = X.res s by simp [res_eq_one_iff_fixes_Cs.2 cτ]] at this
  refine Eq.trans (congrArg l ?_) this
  rw [← (d.2 g m).2.2, e g m, ← (b.2 _ (h g m)).2.2, e _ (d.2 g m).1]
  congr 1; group
omit [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem hom_eq_zero_of_vanishing_near_one (tg : A.IsProPGroupOfCurve₂) {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (h : AutomorphismCondition X fun s => l (A.π s) = 0) : l = 0 := by
  obtain ⟨M, C, k, g, eJ, id⟩ := tg
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  let φ : ProPGrothendieck.Ge M →* Multiplicative ℂ_[p] := .mk' (fun x => .ofAdd (l (k x))) fun a b => by rw [map_mul, trivial_cocycle_map_mul z trivial trivial]; rfl
  have o : IsOpen (φ.ker : Set (ProPGrothendieck.Ge M)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) ((tι.eventually (gm_iff_eventually_germFilter.1 h)).mono fun u a => by
    obtain ⟨v, b, c⟩ := id (ι u) (eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩))
    rw [← c, ← show u = v from Subtype.ext (AlgEquiv.ext fun x => (hι u x).symm.trans (b x))] at a
    exact a)
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := φ.ker.finiteIndex_of_finite_quotient
  funext q
  obtain ⟨u, rfl⟩ := g.2.2.1 q
  have y := φ.mem_ker.1 (φ.ker.pow_index_mem u)
  rw [map_pow] at y
  exact (nsmul_eq_zero_iff_right Subgroup.FiniteIndex.index_ne_zero).1 (congrArg Multiplicative.toAdd y)
end ProPGrothendieck.HyperbolicCurves
