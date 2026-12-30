import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.TateEstimate
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
open Tilt Ann
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J : Ivl} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) {U : Subgroup (Weil p)}

theorem inertiaTwist_eq_of_mem_coset {x} (h : x ∈ CyclotomicKernelInvariants J ρ U) {a b : inertia K} (k : a.1⁻¹ * b.1 ∈ cycKer p ⊓ U) : twI J ρ b x = twI J ρ a x := by
  rw [← mul_inv_cancel_left a b, inertiaTwist_mul, h (a⁻¹ * b) k]

theorem exists_tr [U.Normal] (op : IsOpen (U : Set (Weil p))) (le : I ≤ J) (sm : ‖(p : R)‖ * cst p J < 1) :
    ∃ (T : CyclotomicKernelInvariants J ρ U →L[R] D J ρ) (S : D J ρ →L[R] CyclotomicKernelInvariants J ρ U) (T' : (n → Ann p R I) →L[R] n → Ann p R I), (∀ x, T (S x) = x) ∧
      (∀ x, T' (vectorRestrictCLM p R n le x.1) = vectorRestrictCLM p R n le (T x).1) ∧
      ∀ γ : inertia K, γ.1 ∈ U → ∀ x ∈ CyclotomicKernelInvariants J ρ U, T' (vectorRestrictCLM p R n le (twI J ρ γ x)) = twI I ρ γ (T' (vectorRestrictCLM p R n le x)) := by
  obtain ⟨ι, _, s, y, sc, y1, y2, y3, perm⟩ : ∃ (ι : Type) (_ : Fintype ι) (s : ι → inertia K) (y : Cfl p), (∀ q, cyc (s q).1 = 1) ∧ ‖y‖ ≤ (rho p)⁻¹ ∧
      (∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → g.1 • y = y) ∧ ∑ q, (s q).1 • y = 1 ∧
      ∀ g : inertia K, cyc g.1 = 1 → ∃ π : ι ≃ ι, ∀ q, (s (π q)).1⁻¹ * (g * s q).1 ∈ cycKer p ⊓ U := by
    obtain ⟨H, hH⟩ : ∃ H : Subgroup (Weil p), ∀ g, g ∈ H ↔ g ∈ cycKer p ∧ g ∈ inertia K := ⟨cycKer p ⊓ inertia K, fun _ => Iff.rfl⟩
    have : CompactSpace H := isCompact_iff_compactSpace.1 (by
      rw [show (H : Set (Weil p)) = ↑(cycKer p) ∩ ↑(inertia K) from Set.ext hH]; exact isCompact_cycKer.inter_right isClosed_inertia)
    let V := U.subgroupOf H
    have o : IsOpen (V : Set H) := op.preimage continuous_subtype_val
    have : Fintype (H ⧸ V) := @Fintype.ofFinite _ (V.quotient_finite_of_isOpen o)
    obtain ⟨y, a, b⟩ := exists_trace (fun g h => ((hH g).1 h).1) o (one_lt_rho_inv (p := p))
    refine ⟨H ⧸ V, this, fun q => ⟨q.out.1, ((hH _).1 q.out.2).2⟩, y (1 : H), fun q => ((hH _).1 q.out.2).1.2, (b _).1, fun g hg => ?_, by
      simpa only [← (b _).2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq'] using a, fun g hg => ?_⟩
    · exact ((b _).2 ⟨g, (hH _).2 ⟨hg.1, g.2⟩⟩).symm.trans (congrArg y (QuotientGroup.eq.2 (by simpa [V, Subgroup.mem_subgroupOf] using hg.2)))
    · let h : H := ⟨g, (hH _).2 ⟨⟨g.2.2, hg⟩, g.2⟩⟩
      exact ⟨MulAction.toPerm h, fun q => ⟨((hH _).1 ((h • q).out⁻¹ * (h * q.out)).2).1,
        QuotientGroup.eq (s := V) |>.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out V h q).symm)⟩⟩
  obtain ⟨T, eT⟩ : ∃ T : CyclotomicKernelInvariants J ρ U →L[R] D J ρ, ∀ x, (T x).1 = ∑ q, twI J ρ (s q) x.1 := by
    refine ⟨((∑ q, twI J ρ (s q)) ∘L (CyclotomicKernelInvariants J ρ U).subtypeL).codRestrict _ fun x g hg => ?_, fun x => ContinuousLinearMap.sum_apply .univ (fun q => twI J ρ (s q)) x.1⟩
    obtain ⟨π, h⟩ := perm g hg
    simpa [inertiaTwist_mul] using Fintype.sum_equiv π _ (fun q => twI J ρ (s q) x.1) fun q => inertiaTwist_eq_of_mem_coset ρ x.2 (h q)
  obtain ⟨S, eS⟩ : ∃ S : D J ρ →L[R] CyclotomicKernelInvariants J ρ U, ∀ x, (S x).1 = tch R J y • x.1 :=
    ⟨(tch R J y • (D J ρ).subtypeL).codRestrict _ fun x g hg => by simp [inertiaTwist_smul, annulusAction_teichmuller hg.1.1, y2 g hg, x.2 g hg.1.2], fun _ => rfl⟩
  obtain ⟨G, hG, -⟩ := neumann (T ∘L S) sm fun x => by
    have := carry_sum (R := R) .univ (fun q => (s q).1 • y) (one_pos.trans (one_lt_cst p J)).le fun q _ => gw_le_cst_of_norm_le (by rwa [norm_smul_zero (deg_inertia _)])
    grw [← this]
    refine ueq (y := (T (S x)).1 - x.1) (norm_smul_le _ x.1) ?_
    simp only [eT, eS, inertiaTwist_smul, annulusAction_teichmuller (deg_inertia _), fun q => x.2 (s q) (sc q), y3, map_one, sub_smul, one_smul, Finset.sum_smul]
  refine ⟨T, S ∘L G, ∑ q, twI I ρ (s q), hG, by simp [eT, vectorRestrictCLM_inertiaTwist], fun γ h x hx => ?_⟩
  simp only [ContinuousLinearMap.sum_apply, map_sum, ← vectorRestrictCLM_inertiaTwist, ← inertiaTwist_mul]
  exact Finset.sum_congr rfl fun q _ => congrArg _ (inertiaTwist_eq_of_mem_coset ρ hx (a := s q * γ) (b := γ * s q) (comm_mem h (s q).1)).symm

variable [FiniteDimensional ℚ_[p] K]

theorem fredholmU (γ : inertia K) (hγ : ¬IsOfFinOrder (cyc γ.1)) : ∃ (s : ℝ) (U : Subgroup (Weil p)), U.Normal ∧ IsOpen (U : Set (Weil p)) ∧
    ∀ (J J' : Ivl) (le : J ≤ J'), J'.snd ≤ s → ‖(p : R)‖ * cst p J' < 1 ∧ ∃ (m : ℕ) (H C : (n → Ann p R J) →L[R] CyclotomicKernelInvariants J ρ U), (γ ^ m).1 ∈ U ∧
    (∃ F G : CyclotomicKernelInvariants J ρ U →L[R] CyclotomicKernelInvariants J ρ U, (∀ x, twI J ρ (γ ^ m) (H (F x)) - H (F x) + C (F x) = x) ∧ ∀ x : CyclotomicKernelInvariants J ρ U, G (H (twI J ρ (γ ^ m) x - x) + C x) = x) ∧
    (∀ I (i : Inner I J), vectorRestrictCLM p R n i.le ∘L (CyclotomicKernelInvariants J ρ U).subtypeL ∘L C ∈ cpt R _ _) ∧ (Inner J J' → C ∘L vectorRestrictCLM p R n le ∈ cpt R _ _) := by
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  obtain ⟨η, ep, e1⟩ := exists_between hR.norm_p
  have e0 := (norm_nonneg _).trans_lt ep
  have : ∀ᶠ g : weil K in 𝓝 1, ∀ i j, ‖(ρ g - (1 : R) • 1 : Matrix n n R) i j‖ ≤ η := eventually_all.2 fun i => eventually_all.2 fun j =>
    (((ρ.continuous.sub continuous_const).matrix_elem i j).norm.tendsto' 1 0 (by simp)).eventually (ge_mem_nhds e0)
  obtain ⟨t, ht, near⟩ := (mem_nhds_subtype (weil K : Set (Weil p)) _ _).1 this
  obtain ⟨U, no, op, sub, -⟩ := exists_normal (inter_mem ht (inertia_mem_nhds (K := K)))
  obtain ⟨s, hs⟩ := eventually_atTop.1 (show ∀ᶠ s : ℝᵒᵈ in atTop, ((rho p)⁻¹ ^ (p : ℝ) ^ OrderDual.ofDual s) ^ 7 * η < 1 from
    (((((Real.continuous_const_rpow (inv_pos.2 (rho_pos (p := p))).ne').pow 7).mul_const η).tendsto' 0 η (by simp)).comp
      (tendsto_rpow_atBot_of_base_gt_one _ (one_lt_p (p := p)))).eventually (gt_mem_nhds e1))
  refine ⟨s, U, no, op, fun J J' le h => ?_⟩
  have c1 := (one_lt_cst p J').le
  have sm : ‖(p : R)‖ * cst p J' < 1 := lt_of_le_of_lt (b := cst p J' ^ 7 * η) (by grw [← le_self_pow₀ c1 (by decide), ep, mul_comm]) (hs (.toDual J'.snd) h)
  obtain ⟨δ, d0, hd⟩ := Metric.eventually_nhds_iff.1 (((continuous_gaussWeight (p := p) (J := J)).tendsto' 0 0 gaussWeight_zero).eventually (ge_mem_nhds e0))
  simp only [dist_zero_right] at hd
  obtain ⟨c⟩ := nonempty_chart op
  obtain ⟨_, -, -, a, m, m0, b⟩ := exists_normal (c.eventually_close z op d0)
  have cl : c.Close z δ (γ ^ m).1 := a (b γ.1 γ.2.2)
  have S : Small J z η (γ ^ m).1 (1 : R) := ⟨e0, ep.le, cl.deg, fun e => hγ (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, by simpa using e⟩), cl.lt,
    fun y h => hd (cl.zeta y h), by simpa using hR.norm_le 1, by simp⟩
  obtain ⟨_, _, P⟩ := S.exists_isSubgroupParametrix le sm cl hd
  obtain ⟨H, C, r, -, k⟩ := P.exact ρ (U.isClosed_of_isOpen op) (fun _ h => (sub h).2) e0 (fun g h => near (a := ofI g) (sub h.2).1)
    (near (a := ofI (γ ^ m)) (sub cl.mem).1) S.le (hs (.toDual J.snd) (le.2.trans h)) cl.mem
  exact ⟨sm, m, H, C, cl.mem, r, k⟩

omit [FiniteDimensional ℚ_[p] K] in
variable (J) in
theorem exists_geom (γ : inertia K) (m : ℕ) : ∃ N : (n → Ann p R J) →L[R] n → Ann p R J, (∀ x ∈ D J ρ, N x ∈ D J ρ) ∧
    (∀ x, twI J ρ γ (N x) - N x = twI J ρ (γ ^ m) x - x) ∧ ∀ x, N (twI J ρ γ x - x) = twI J ρ (γ ^ m) x - x := by
  use ∑ i ∈ Finset.range m, twI J ρ (γ ^ i)
  have e (x) := Finset.sum_range_sub (fun i => twI J ρ (γ ^ i) x) m
  simp only [pow_zero, inertiaTwist_one] at e
  simp only [ContinuousLinearMap.sum_apply, map_sum, map_sub, ← inertiaTwist_mul, ← pow_succ, ← pow_succ', ← Finset.sum_sub_distrib]
  exact ⟨fun x h => sum_mem fun _ _ => inertiaTwist_mem_invariants ρ _ h, e, e⟩

theorem fredholm (γ : inertia K) (hγ : ¬IsOfFinOrder (cyc γ.1)) : ∃ s : ℝ, ∀ (I J : Ivl) (i : Inner I J), J.snd ≤ s →
    (∃ h : D J ρ →L[R] D I ρ, ∃ k ∈ cpt R (D J ρ) (D I ρ), ∀ x, twI I ρ γ (h x).1 - (h x).1 + (k x).1 = vectorRestrictCLM p R n i.le x.1) ∧
    ∃ h : (n → Ann p R J) →L[R] D I ρ, ∃ k ∈ cpt R (D J ρ) (D I ρ), ∀ x : D J ρ, (h (twI J ρ γ x.1 - x.1)).1 + (k x).1 = vectorRestrictCLM p R n i.le x.1 := by
  have := isTate p R
  obtain ⟨s, U, no, op, key⟩ := fredholmU ρ γ hγ
  refine ⟨s, fun I J i hs => ?_⟩
  obtain ⟨P, hP⟩ := exists_proj_invariants I ρ
  constructor
  · obtain ⟨sm, m, H, C, mem, ⟨F, -, e, -⟩, c, -⟩ := key J J le_rfl hs
    obtain ⟨T, S, T', ts, t1, t2⟩ := exists_tr ρ op i.le sm
    obtain ⟨N, n1, n2, -⟩ := exists_geom I ρ γ m
    have m (x : CyclotomicKernelInvariants J ρ U) : T' (vectorRestrictCLM p R n i.le x.1) ∈ D I ρ := t1 x ▸ vectorRestrictCLM_mem_invariants ρ _ (T x).2
    refine ⟨P ∘L N ∘L T' ∘L vectorRestrictCLM p R n i.le ∘L (CyclotomicKernelInvariants J ρ U).subtypeL ∘L H ∘L (CyclotomicKernelInvariants J ρ U).subtypeL ∘L F ∘L S, _,
      comp_cpt (P ∘L T') (cpt_comp (c I i) ((CyclotomicKernelInvariants J ρ U).subtypeL ∘L F ∘L S)), fun x => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [hP _ (n1 _ (m _)), hP _ (m _), n2, ← t2 _ mem _ (H _).2, ← T'.map_sub, ← T'.map_add, ← (vectorRestrictCLM p R n i.le).map_sub, ← (vectorRestrictCLM p R n i.le).map_add, e, t1, ts]
  · obtain ⟨-, m, H, C, -, ⟨-, G, -, e⟩, -, c⟩ := key I J i.le hs
    obtain ⟨N, -, -, n3⟩ := exists_geom J ρ γ m
    refine ⟨P ∘L (CyclotomicKernelInvariants I ρ U).subtypeL ∘L G ∘L H ∘L vectorRestrictCLM p R n i.le ∘L N, _,
      comp_cpt (P ∘L (CyclotomicKernelInvariants I ρ U).subtypeL ∘L G) (cpt_comp (c i) (D J ρ).subtypeL), fun x => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have m := vectorRestrictCLM_mem_invariants ρ i.le x.2
    rw [n3, (vectorRestrictCLM p R n i.le).map_sub, vectorRestrictCLM_inertiaTwist, ← Submodule.coe_add, ← P.map_add, ← Submodule.coe_add, ← G.map_add, e ⟨_, D_le ρ m⟩]
    exact hP _ m

end ArtinSoluble.L.Blk.Tate
