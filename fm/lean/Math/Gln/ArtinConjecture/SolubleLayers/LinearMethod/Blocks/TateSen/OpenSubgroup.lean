import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.ApproximateInverse
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
open Tilt Ann
variable {p : ℕ} [hp : Fact p.Prime] {I J J' : Ivl} {z : P.Roots p} {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R] {η δ t : ℝ}
  {U : Subgroup (Weil p)} {γ : Weil p} {ϑ : R}

structure Chart (U : Subgroup (Weil p)) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  s : ι → Weil p
  o : ι
  e : ι → Cfl p
  f : ι → ι → Cfl p
  s_mem : ∀ q, s q ∈ cycKer p
  s_o : s o ∈ U
  e_le : ∀ i, ‖e i‖ ≤ (rho p)⁻¹
  f_le : ∀ i q, ‖f i q‖ ≤ (rho p)⁻¹
  e_fix : ∀ i, ∀ g ∈ cycKer p ⊓ U, g • e i = e i
  perm : ∀ g ∈ cycKer p, ∃ π : ι ≃ ι, ∀ q, (s (π q))⁻¹ * (g * s q) ∈ U ∧ ∀ i, f i (π q) = g • f i q
  dual : ∀ q, ∑ i, e i * f i q = if o = q then 1 else 0

attribute [instance] Chart.fin Chart.dec

theorem nonempty_chart (h : IsOpen (U : Set (Weil p))) : Nonempty (Chart U) := by
  classical
  let V := U.subgroupOf (cycKer p)
  have o : IsOpen (V : Set (cycKer p)) := h.preimage continuous_subtype_val
  have : Fintype (cycKer p ⧸ V) := @Fintype.ofFinite _ (V.quotient_finite_of_isOpen o)
  obtain ⟨e, f, ef, k⟩ := exists_galois_basis le_rfl o (one_lt_rho_inv (p := p))
  refine ⟨cycKer p ⧸ V, fun q => q.out.1, (1 : cycKer p), e (1 : cycKer p), f, fun q => q.out.2, ?_, fun _ => (k _ _).1, fun _ _ => (k _ _).2.1,
    fun i g hg => ?_, fun g hg => ⟨MulAction.toPerm (⟨g, hg⟩ : cycKer p), fun q => ⟨?_, fun i => ((k q i).2.2 ⟨g, hg⟩).2⟩⟩,
    fun q => by rw [← Matrix.mul_apply, ef, Matrix.one_apply]⟩
  · have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : cycKer p) : cycKer p ⧸ V)).symm
    rwa [inv_one, one_mul] at this
  · exact ((k _ i).2.2 ⟨g, hg.1⟩).1.symm.trans (congrArg (e · i) (QuotientGroup.eq.2 (by simpa [V, Subgroup.mem_subgroupOf] using hg.2)))
  · exact QuotientGroup.eq (s := V) |>.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out V (⟨g, hg⟩ : cycKer p) q).symm)

namespace Chart
variable (c : Chart U)

variable (z δ γ) in
structure Close : Prop where
  deg : deg γ = 0
  mem : γ ∈ U
  lt : ‖(cyc γ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖
  zeta : ∀ y, ‖y‖ ≤ ‖(cyc γ : ℤ_[p]) - 1‖ → ‖(zeta z y - 1) / pi z‖ < δ
  e : ∀ i, ‖γ • c.e i - c.e i‖ < δ
  f : ∀ i q, ‖γ • c.f i q - c.f i q‖ < δ
  comm : ∀ q, (γ * c.s q)⁻¹ * (c.s q * γ) ∈ U

variable (z) in
theorem eventually_close (h : IsOpen (U : Set (Weil p))) (d0 : 0 < δ) : ∀ᶠ γ in 𝓝 1, c.Close z δ γ := by
  have t : Tendsto (fun γ : Weil p => ‖(cyc γ : ℤ_[p]) - 1‖) (𝓝 1) (𝓝 0) :=
    ((Units.continuous_val.comp continuous_cyc).sub continuous_const).norm.tendsto' _ _ (by simp)
  obtain ⟨d, d1, hd⟩ := Metric.tendsto_nhds_nhds.1 ((tendsto_zeta z).div_const (pi z)) δ d0
  simp only [zero_div, dist_zero_right] at hd
  filter_upwards [eventually_deg, h.mem_nhds U.one_mem, t.eventually (gt_mem_nhds (norm_pos_iff.2 (NeZero.ne (p : ℤ_[p])))), t.eventually (gt_mem_nhds d1),
    eventually_all.2 fun i => eventually_smul (c.e i) d0, eventually_all.2 fun i => eventually_all.2 fun q => eventually_smul (c.f i q) d0,
    eventually_all.2 fun q => (Continuous.tendsto' (f := fun γ => (γ * c.s q)⁻¹ * (c.s q * γ)) (by fun_prop) 1 1 (by simp)).eventually_mem (h.mem_nhds U.one_mem)]
    with γ a1 a2 a3 a4 a5 a6 a7
  exact ⟨a1, a2, a3, fun y h => hd (h.trans_lt a4), a5, a6, a7⟩

irreducible_def F (i : c.ι) : Ann p R J →L[R] Ann p R J := ∑ q, tch R J (c.f i q) • annulusActionCLM (c.s q)

theorem F_apply (i) (x : Ann p R J) : c.F i x = ∑ q, tch R J (c.f i q) * ia (c.s q) x := by simp [F_def]

theorem ne (i) : ‖tch R J (c.e i)‖ ≤ cst p J := (norm_teichmuller_le_gw _).trans (gw_le_cst_of_norm_le (c.e_le i))
theorem nf (i q) : ‖tch R J (c.f i q)‖ ≤ cst p J := (norm_teichmuller_le_gw _).trans (gw_le_cst_of_norm_le (c.f_le i q))

variable {x : Ann p R J} (xt : ‖x‖ ≤ t) (hx : ∀ g ∈ cycKer p ⊓ U, ‖ia g x - x‖ ≤ η * t) (ep : ‖(p : R)‖ ≤ η)

include xt in
theorem F_le (i) : ‖c.F i x‖ ≤ cst p J * t := by
  have := one_lt_cst p J; have := (norm_nonneg _).trans xt
  rw [F_apply]; exact norm_sum_le_of_forall_le₄ fun q => norm_mul_le_of_le (c.nf i q) ((norm_annulusAction_le _ _).trans xt)

include hx in
theorem coset {a b : Weil p} (d : deg a = 0) (h : a⁻¹ * b ∈ cycKer p ⊓ U) : ‖ia b x - ia a x‖ ≤ η * t :=
  ueq ((norm_annulusAction_le a _).trans (hx _ h)) (by rw [map_sub, ← annulusAction_mul d (mem_cycKer.1 h.1).1, mul_inv_cancel_left])

include hx in
theorem F_fix (i) (g) (hg : g ∈ cycKer p) : ‖ia g (c.F i x) - c.F i x‖ ≤ η * (cst p J * t) := by
  have := one_lt_cst p J; have := (norm_nonneg _).trans (hx 1 (one_mem _))
  obtain ⟨π, h⟩ := c.perm g hg
  rw [F_apply, map_sum, ← π.sum_comp fun q => tch R J (c.f i q) * ia (c.s q) x, ← Finset.sum_sub_distrib, mul_left_comm]
  refine norm_sum_le_of_forall_le₄ fun q => ?_
  rw [map_mul, annulusAction_teichmuller hg.1, ← (h q).2, ← mul_sub, ← annulusAction_mul hg.1 (c.s_mem q).1]
  exact norm_mul_le_of_le (c.nf _ _) (coset hx (c.s_mem _).1 ⟨(cycKer p).mul_mem (inv_mem (c.s_mem _)) (mul_mem hg (c.s_mem q)), (h q).1⟩)

include xt hx ep in
theorem F_sum : ‖∑ i, tch R J (c.e i) * c.F i x - x‖ ≤ cst p J ^ 2 * η * t := by
  have c1 := one_lt_cst p J; have := (norm_nonneg _).trans xt; have := (norm_nonneg _).trans ep
  refine tri (∑ q, tch R J (∑ i, c.e i * c.f i q) * ia (c.s q) x) ?_ ?_
  · simp only [F_apply, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le₄ fun q => ?_
    rw [← Finset.sum_mul, ← sub_mul]
    refine norm_mul_le_of_le ((carry_sum (M := cst p J ^ 2) _ _ (by positivity) fun i _ => ?_).trans (by grw [ep, mul_comm])) ((norm_annulusAction_le _ _).trans xt)
    exact (gw_mul_le_mul _ _).trans (sq (cst p J) ▸ mul_le_mul (gw_le_cst_of_norm_le (c.e_le i)) (gw_le_cst_of_norm_le (c.f_le i q)) (gaussWeight_nonneg₂ _) (by positivity))
  · grw [← c1]
    simpa [c.dual, apply_ite (tch (p := p) R J)] using hx _ ⟨c.s_mem _, c.s_o⟩

variable {c} (cl : c.Close z δ γ) (sm : ∀ y : Cfl p, ‖y‖ < δ → gw J y ≤ η)
include cl sm

include ep in
theorem Close.move {y : Cfl p} (h : ‖y‖ ≤ (rho p)⁻¹) (k : ‖γ • y - y‖ < δ) : ‖ia γ (tch R J y) - tch R J y‖ ≤ cst p J * η := by
  have c1 := one_lt_cst p J; have := (norm_nonneg _).trans ep
  rw [annulusAction_teichmuller cl.deg]
  exact (norm_teichmuller_sub_le _ _).trans (max_le (by grw [sm _ k, ← c1, one_mul]) (by grw [gw_le_cst_of_norm_le h, ep, mul_comm]))

include xt hx ep in
theorem Close.F_comm (i) : ‖c.F i (ia γ x) - ia γ (c.F i x)‖ ≤ cst p J * (η * t) := by
  have c1 := one_lt_cst p J; have := (norm_nonneg _).trans xt; have := (norm_nonneg _).trans ep
  rw [F_apply, F_apply, map_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le₄ fun q => ?_
  obtain ⟨a, b⟩ := mem_cycKer.1 (c.s_mem q)
  rw [map_mul, ← annulusAction_mul a cl.deg, ← annulusAction_mul cl.deg a]
  exact ueq (usub (norm_mul_le_of_le (c.nf i q) (coset hx (by simp [a, cl.deg]) ⟨mem_cycKer.2 (by simp [a, b]), cl.comm q⟩))
    ((norm_mul_le_of_le (cl.move ep sm (c.f_le i q) (cl.f i q)) ((norm_annulusAction_le (γ * c.s q) x).trans xt)).trans_eq (by ring))) (by ring)

end Chart

variable (U z η γ ϑ) in
structure IsSubgroupParametrix (le : J ≤ J') (h k : Ann p R J →L[R] Ann p R J) : Prop where
  h_le : ∀ x, ‖h x‖ ≤ cst p J ^ 5 * ‖x‖
  h_fix : ∀ x, ∀ g ∈ cycKer p ⊓ U, ia g (h x) = h x
  k_fix : ∀ x, ∀ g ∈ cycKer p ⊓ U, ia g (k x) = k x
  inv : ∀ x t, ‖x‖ ≤ t → (∀ g ∈ cycKer p ⊓ U, ‖ia g x - x‖ ≤ η * t) →
    ‖ϑ • ia γ (h x) - h x + k x - x‖ ≤ cst p J ^ 7 * η * t ∧ ‖h (ia γ x) - ia γ (h x)‖ ≤ cst p J ^ 7 * η * t
  zero : Low J z ϑ → k = 0
  left : ∀ I (i : Inner I J), annulusRestrictCLM p R i.le ∘L k ∈ cpt R _ _
  right : Inner J J' → k ∘L annulusRestrictCLM p R le ∈ cpt R _ _

theorem Small.exists_isSubgroupParametrix (S : Small J z η γ ϑ) (le : J ≤ J') (h' : ‖(p : R)‖ * cst p J' < 1) {c : Chart U} (cl : c.Close z δ γ)
    (sm : ∀ y : Cfl p, ‖y‖ < δ → gw J y ≤ η) : ∃ h k, IsSubgroupParametrix z η U γ ϑ le h k := by
  obtain ⟨h, k, P⟩ := S.exists_par le h'
  have c1 := (one_lt_cst p J).le; have e0 := S.pos; have := isTate p R
  have op (h : Ann p R J →L[R] Ann p R J) : ∃ H : Ann p R J →L[R] Ann p R J, ∀ x, H x = ∑ i, tch R J (c.e i) * h (c.F i x) :=
    ⟨∑ i, tch R J (c.e i) • h ∘L c.F i, by simp⟩
  obtain ⟨H, eH⟩ := op h
  obtain ⟨K, eK⟩ := op k
  have hb {x : Ann p R J} {t} (xt : ‖x‖ ≤ t) (i) : ‖h (c.F i x)‖ ≤ cst p J ^ 4 * t := by grw [P.h_le, c.F_le xt]; apply le_of_eq; ring
  refine ⟨H, K, fun x => ?_, fun x g hg => ?_, fun x g hg => ?_, fun x t xt hx => ?_, fun l => by ext; simp [eK, P.zero l], fun I i => ?_, fun i => ?_⟩
  · rw [eH]; exact norm_sum_le_of_forall_le₄ fun i => (norm_mul_le_of_le (c.ne i) (hb le_rfl i)).trans_eq (by ring)
  · simp only [eH, map_sum, map_mul, annulusAction_teichmuller hg.1.1, c.e_fix _ g hg, P.h_fix _ g hg.1]
  · simp only [eK, map_sum, map_mul, annulusAction_teichmuller hg.1.1, c.e_fix _ g hg, P.k_fix _ g hg.1]
  · have := (norm_nonneg _).trans xt
    have up : cst p J ^ 5 * η * t ≤ cst p J ^ 7 * η * t := by gcongr; decide
    have m (i) := ((norm_mul_le_of_le (cl.move S.prime sm (c.e_le i) (cl.e i)) ((norm_annulusAction_le γ _).trans (hb xt i))).trans_eq (by ring)).trans up
    constructor
    · refine tri _ ?_ ((c.F_sum xt hx S.prime).trans (by gcongr; decide))
      simp only [eH, eK, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact norm_sum_le_of_forall_le₄ fun i => ueq (norm_add_le_of_le_of_le₃ (umul ((norm_algebraMap_le ϑ).trans S.le) (m i))
        ((norm_mul_le_of_le (c.ne i) (P.inv _ _ (c.F_le xt i) (c.F_fix hx i))).trans_eq (by ring))) (by simp only [map_mul, Algebra.smul_def]; ring)
    · simp only [eH, map_sum, ← Finset.sum_sub_distrib]
      refine norm_sum_le_of_forall_le₄ fun i => ueq (usub (norm_add_le_of_le_of_le₃ (x := tch R J (c.e i) * h (c.F i (ia γ x) - ia γ (c.F i x))) ?_
        ((norm_mul_le_of_le (c.ne i) (P.comm _ _ (c.F_le xt i) (c.F_fix hx i))).trans_eq (by ring))) (m i)) (by simp only [map_mul, map_sub]; ring)
      grw [norm_mul_le, c.ne, P.h_le, cl.F_comm xt hx S.prime sm, ← up]; apply le_of_eq; ring
  · exact cpt_congr (sum_mem (t := .univ) fun j _ => comp_cpt (tch R I (c.e j) • ContinuousLinearMap.id R (Ann p R I)) (cpt_comp (P.left I i) (c.F j))) (by simp [eK])
  · refine cpt_congr (sum_mem (t := .univ) fun j _ => comp_cpt (tch R J (c.e j) • ContinuousLinearMap.id R (Ann p R J)) (cpt_comp (P.right i) (c.F j))) fun x => ?_
    have e (j) : res le (c.F j x) = c.F j (res le x) := by simp only [Chart.F_apply, map_sum, map_mul, res_annulusTeichmuller, res_annulusAction]
    simp [eK, e]

end ArtinSoluble.L.Blk.Tate
