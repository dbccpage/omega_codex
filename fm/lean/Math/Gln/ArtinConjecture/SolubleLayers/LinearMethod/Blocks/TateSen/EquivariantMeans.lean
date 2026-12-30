import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.HaarMeans
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.BanachModules
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk
open Tilt
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R] {J J' : Ivl} {c : ℝ}

theorem Tilt.tri {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] {x z : V} (y : V) (h : ‖x - y‖ ≤ c) (k : ‖y - z‖ ≤ c) : ‖x - z‖ ≤ c :=
  sub_add_sub_cancel x y z ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem gw_mul_le_mul (x y : Cfl p) : gw J (x * y) ≤ gw J x * gw J y := by
  simp only [gw, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  apply max_le <;> gcongr <;> simp

variable (p J) in
theorem exists_gaussWeight_le_mul {κ : ℝ} (h : 1 < κ) : ∃ c, 1 < c ∧ ∀ x y : Cfl p, ‖x‖ ≤ c * ‖y‖ → gw J x ≤ κ * gw J y := by
  have k0 := one_pos.trans h
  have c1 := Real.one_lt_rpow h (inv_pos.2 (rad_pos (p := p) J.snd))
  refine ⟨_, c1, fun x y e => ?_⟩
  rw [← one_mul (gw J x), mul_gaussWeight_le_iff zero_le_one]
  intro s hs
  grw [one_mul, e, Real.mul_rpow (by positivity) (by positivity), Real.rpow_le_rpow_of_exponent_le c1.le (rad_le (p := p) hs.2),
    Real.rpow_inv_rpow k0.le (rad_pos _).ne', le_gaussWeight hs]

namespace Ann

theorem norm_teichmuller_sub_le (x y : Cfl p) : ‖tch R J x - tch R J y‖ ≤ max (gw J (x - y)) (‖(p : R)‖ * gw J y) := by
  rw [show tch R J x - tch R J y = tch R J (x - y) - (tch R J (x - y) + tch R J y - tch R J (x - y + y)) by rw [sub_add_cancel]; ring]
  refine (norm_sub_le_max_ultrametric₃ _ _).trans (max_le (le_max_of_le_left (norm_teichmuller_le_gw _)) (le_max_iff.2 ((le_total ‖y‖ ‖x - y‖).imp (fun h => ?_) fun h => carry_add h le_rfl)))
  exact (carry_add le_rfl h).trans (mul_le_of_le_one_left (gaussWeight_nonneg₂ _) hR.norm_p.le)

irreducible_def ia (w : Weil p) : Ann p R J →ₐ[R] Ann p R J := if h : deg w = 0 then act h else .id _ _

variable {v w : Weil p}
theorem annulusAction_eq_of_deg_zero (h : deg w = 0) : ia (R := R) (J := J) w = act h := by rw [ia_def, dif_pos h]
theorem norm_annulusAction_le (w : Weil p) (x : Ann p R J) : ‖ia w x‖ ≤ ‖x‖ := by
  rw [ia_def]; split_ifs; exacts [norm_mor_le .., le_rfl]
@[fun_prop] theorem continuous_annulusAction (w : Weil p) : Continuous (ia (R := R) (J := J) w) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x => by simpa using norm_annulusAction_le w x
theorem annulusAction_teichmuller (h : deg w = 0) (y : Cfl p) : ia w (tch R J y) = tch R J (w • y) := by rw [annulusAction_eq_of_deg_zero h, act_annulusTeichmuller]
@[simp] theorem annulusAction_one (x : Ann p R J) : ia 1 x = x := by rw [annulusAction_eq_of_deg_zero deg_one]; simp only [act, mor_one]
theorem annulusAction_mul (k : deg v = 0) (h : deg w = 0) (x : Ann p R J) : ia (v * w) x = ia v (ia w x) := by
  rw [annulusAction_eq_of_deg_zero k, annulusAction_eq_of_deg_zero h, annulusAction_eq_of_deg_zero (by simp [h, k])]; simp only [act, mor_mor]
theorem res_annulusAction (h : J' ≤ J) (w : Weil p) (x : Ann p R J) : res h (ia w x) = ia w (res h x) := by
  simp only [ia_def]; split_ifs
  · simp only [act, res, mor_mor, mul_one, one_mul]
  · rfl

def annulusActionCLM (w : Weil p) : Ann p R J →L[R] Ann p R J := ⟨(ia w).toLinearMap, continuous_annulusAction w⟩
@[simp] theorem annulusActionCLM_apply (w : Weil p) (x : Ann p R J) : annulusActionCLM w x = ia w x := rfl

theorem eventually_norm_annulusAction_sub_lt (x : Ann p R J) {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ w : Weil p in 𝓝 1, ‖ia w x - x‖ < ε := by
  have one : Tendsto (fun u : Cfl p => tch R J u) (𝓝 1) (𝓝 1) := by
    obtain ⟨θ, t0, t1⟩ := exists_between hR.norm_p
    have tp := (norm_nonneg _).trans_lt t0
    have k (n : ℕ) : ∃ d > 0, ∀ u : Cfl p, ‖u - 1‖ < d → ‖tch R J u - 1‖ ≤ θ ^ (n + 1) := by
      induction n with
      | zero =>
        obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 (((continuous_gaussWeight (p := p) (J := J)).tendsto' 0 0 gaussWeight_zero).eventually (ge_mem_nhds tp))
        exact ⟨d, d0, fun u h => (norm_teichmuller_sub_le (R := R) (J := J) u 1).trans' (by simp) |>.trans (by simpa using ⟨hd (by simpa), t0.le⟩)⟩
      | succ n ih =>
        obtain ⟨d, d0, hd⟩ := ih
        refine ⟨d ^ p, by positivity, fun u h => ?_⟩
        obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u hp.out.pos
        have b := hd u (lt_of_pow_lt_pow_left₀ p d0.le (by rwa [← norm_pow, sub_pow_char, one_pow]))
        have b1 := b.trans (pow_le_of_le_one tp.le t1.le n.succ_ne_zero)
        rw [map_pow]
        generalize tch R J u = a at b b1
        have g (i : ℕ) : ‖a ^ i - 1‖ ≤ θ := by
          induction i with
          | zero => simpa using tp.le
          | succ i ih =>
            refine tri a ?_ b1
            simpa [sub_mul, pow_succ] using norm_mul_le_of_le ih (tri (z := 0) 1 (b1.trans t1.le) (by simpa using norm_one_le))
        rw [← mul_geom_sum, pow_succ]
        refine norm_mul_le_of_le b (le_trans (by simp) (tri (x := ∑ i ∈ Finset.range p, a ^ i) (z := 0) (algebraMap R (Ann p R J) p) ?_ ?_))
        · simpa using IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range p) tp.le fun i _ => g i
        · rw [sub_zero, norm_algebraMap]; exact t0.le
    refine Metric.tendsto_nhds_nhds.2 fun ε e0 => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 t1
    simp only [dist_eq_norm]
    exact (k n).imp fun d h => ⟨h.1, fun u hu => ((h.2 u hu).trans (pow_le_pow_of_le_one tp.le t1.le n.le_succ)).trans_lt hn⟩
  have t (y : basis p) : Tendsto (fun w : Weil p => ia w (tch R J y.1)) (𝓝 1) (𝓝 (tch R J y.1)) := by
    have y0 := norm_pos_iff.1 (basis_pos y)
    have := (one.comp (Continuous.tendsto' (f := fun w : Weil p => (w • y.1) / y.1) (by fun_prop) 1 1 (by simp [y0]))).mul_const (tch R J y.1)
    rw [one_mul] at this
    exact this.congr' (eventually_deg.mono fun w h => by simp only [Function.comp, annulusAction_teichmuller h, ← map_mul, div_mul_cancel₀ _ y0])
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 (hasSum_coef x) ε e0).exists
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_finsetSum s fun y _ => (t y).const_smul (coef y x)) ε e0] with w hw
  simp only [← map_smul (ia w), ← map_sum (ia w)] at hw
  rw [← dist_eq_norm]
  refine (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt ?_ ((IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt hw hs)))
  rw [dist_eq_norm', ← map_sub]
  exact (norm_annulusAction_le _ _).trans_lt (by rwa [← dist_eq_norm])

theorem continuous_ia₂ {X : Type} [TopologicalSpace X] {g : X → Weil p} {f : X → Ann p R J} (d : ∀ x, deg (g x) = 0) (hg : Continuous g)
    (hf : Continuous f) : Continuous fun x => ia (g x) (f x) := Metric.continuous_iff'.2 fun a ε e0 => by
  filter_upwards [Metric.continuous_iff'.1 hf a ε e0,
    (Continuous.tendsto' (f := fun x => (g a)⁻¹ * g x) (by fun_prop) a 1 (by simp)).eventually (eventually_norm_annulusAction_sub_lt (f a) e0)] with x h k
  refine (IsUltrametricDist.dist_triangle_max _ (ia (g x) (f a)) _).trans_lt (max_lt ?_ ?_) <;> rw [dist_eq_norm] at h ⊢
  · rw [← map_sub]; exact (norm_annulusAction_le _ _).trans_lt h
  · have := (norm_annulusAction_le (g a) _).trans_lt k
    rwa [map_sub, ← annulusAction_mul (d a) (by simp [d]), mul_inv_cancel_left] at this

end Ann

namespace Tate
open Ann
open scoped Classical
variable {H : Subgroup (Weil p)} (hH : H ≤ cycKer p)

theorem fibre_smul {G B : Type} [Group G] [AddCommMonoid B] {V W : Subgroup G} [Fintype (G ⧸ W)] (h : W ≤ V) (z : G ⧸ W → B) (g : G) (q) :
    ∑ r with Subgroup.quotientMapOfLE h r = g • q, z r = ∑ r with Subgroup.quotientMapOfLE h r = q, z (g • r) :=
  (Finset.sum_equiv (MulAction.toPerm g) (by simp [Haar.map_smul_quot]) (by simp)).symm

include hH

theorem step_tilt (V W : Subgroup H) [Fintype (H ⧸ W)] (h : W ≤ V) (o : IsOpen (W : Set H)) (c : ℝ) (c1 : 1 < c) :
    ∃ z : H ⧸ W → Cfl p, (∀ r, ‖z r‖ ≤ c) ∧ (∀ (g : H) r, z (g • r) = g.1 • z r) ∧ ∀ q, ∑ r with Subgroup.quotientMapOfLE h r = q, z r = 1 := by
  have : Fintype (H ⧸ V) := .ofSurjective (Subgroup.quotientMapOfLE h) fun q => QuotientGroup.induction_on q fun g => ⟨g, rfl⟩
  obtain ⟨y, y1, y2⟩ := exists_trace hH o c1
  let s (q) := ∑ r with Subgroup.quotientMapOfLE h r = q, y r
  have s1 (g : H) (q) : s (g • q) = g.1 • s q := by simp only [s, fibre_smul, (y2 _).2, Finset.smul_sum]
  have s0 (q) : s q ≠ 0 := fun e => one_ne_zero (y1.symm.trans ((Finset.sum_fiberwise _ (Subgroup.quotientMapOfLE h) y).symm.trans
    (Finset.sum_eq_zero fun r _ => show s r = 0 by obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H q r; rw [s1, e, smul_zero])))
  let z (r) := y r / s (Subgroup.quotientMapOfLE h r)
  obtain ⟨M, hM⟩ := (Set.finite_range fun r => ‖z r‖).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M c1
  choose t ht using fun r => pow_surj n (z r)
  refine ⟨t, fun r => le_of_pow_le_pow_left₀ (NeZero.ne (p ^ n)) (by linarith) ?_, fun g r => (pow_inj n).1 ?_, fun q => (pow_inj n).1 ?_⟩
  · rw [← norm_pow, ht]; exact (hM ⟨r, rfl⟩).trans (hn.le.trans (pow_le_pow_right₀ c1.le (self_le_prime_pow n)))
  · simp only [← smul_pow', ht, z, (y2 _).2, Haar.map_smul_quot, s1, smul_div₀']
  · rw [sum_pow_char_pow, one_pow, ← div_self (s0 q), Finset.sum_div]
    exact Finset.sum_congr rfl fun r hr => by rw [ht, ← (Finset.mem_filter.1 hr).2]

theorem exists_opens : ∃ U : ℕ → Subgroup H, (∀ k, IsOpen (U k : Set H)) ∧ ∀ g, (∀ k, g ∈ U k) → g = 1 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Qp p)
  refine ⟨fun k => (MulAction.stabilizer (PadicAbsoluteGaloisGroup₂ p) (d k)).comap (gal.toMonoidHom.comp H.subtype),
    fun k => (stabilizer_isOpen_of_isIntegral (d k)).preimage (gal.continuous.comp continuous_subtype_val), fun g h => ?_⟩
  have : gal g.1 = 1 := DFunLike.coe_injective (hd.equalizer (isometry_gal _).continuous (isometry_gal _).continuous (funext h))
  exact Subtype.ext (Subtype.ext (Prod.ext this (hH g.2).1))

variable [CompactSpace H]

theorem haar_tilt (c1 : 1 < c) : Nonempty (Haar (fun (g : H) (x : Cfl p) => g.1 • x) c) :=
  let ⟨U, a, b⟩ := exists_opens hH
  Haar.nonempty U a b norm_one.le (fun _ => smul_one _) (fun _ => smul_mul' _) (step_tilt hH) c1

variable (R J) in
theorem haar (c1 : 1 < c) : Nonempty (Haar (fun (g : H) (x : Ann p R J) => ia g.1 x) c) := by
  obtain ⟨U, a, b⟩ := exists_opens hH
  refine Haar.nonempty U a b norm_one_le (fun _ => map_one _) (fun _ => map_mul _) (fun V W _ h o c c1 => ?_) c1
  obtain ⟨κ, k1, k2, k3⟩ := ((eventually_le_nhds c1).and
    (((continuous_const_mul ‖(p : R)‖).tendsto' 1 _ (mul_one _)).eventually (gt_mem_nhds hR.norm_p))).exists_gt
  obtain ⟨d, d1, hd⟩ := exists_gaussWeight_le_mul p J k1
  obtain ⟨z, z1, z2, z3⟩ := step_tilt hH V W h o d d1
  have g (r) : gw J (z r) ≤ κ := by simpa using hd (z r) 1 (by simpa using z1 r)
  let s (q) := ∑ r with Subgroup.quotientMapOfLE h r = q, tch R J (z r)
  have s1 (g : H) (q) : s (g • q) = ia g.1 (s q) := by simp only [s, fibre_smul, z2, map_sum, annulusAction_teichmuller (hH g.2).1]
  choose t t1 t2 using fun q => exists_inv (b := s q) (one_mul 1) (by
    have := carry_sum (R := R) {r | Subgroup.quotientMapOfLE h r = q} z (by linarith) fun r _ => g r
    rw [z3, map_one] at this
    exact ((mul_le_of_le_one_left (norm_nonneg _) norm_one_le).trans this).trans_lt k3)
  refine ⟨fun r => t (Subgroup.quotientMapOfLE h r) * tch R J (z r), fun r => ?_, fun g r => ?_, fun q => ?_⟩
  · grw [norm_mul_le, t2, norm_one_le, one_mul, norm_teichmuller_le_gw, g, k2]
  · simp only [map_mul, z2, annulusAction_teichmuller (hH g.2).1, Haar.map_smul_quot]
    exact congrArg (· * _) (left_inv_eq_right_inv (t1 _) (by rw [s1, ← map_mul, mul_comm, t1, map_one]))
  · rw [← t1 q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => by rw [← (Finset.mem_filter.1 hr).2]

theorem mem_closure_of_fixed (S : Submodule R (Ann p R J)) (fix : ∀ s ∈ S, ∀ g ∈ H, ia g s = s) {θ : ℝ} (t1 : θ < 1)
    (h : ∀ y : Cfl p, (∀ g ∈ H, g • y = y) → ∃ s ∈ S, ‖tch R J y - s‖ ≤ θ * gw J y) {x : Ann p R J} (hx : ∀ g ∈ H, ia g x = x) :
    x ∈ S.topologicalClosure := by
  obtain ⟨τ, ta, t1⟩ := exists_between (max_lt t1 hR.norm_p)
  obtain ⟨ta, tb⟩ := max_lt_iff.1 ta
  have t0 := (norm_nonneg _).trans_lt tb
  obtain ⟨κ, k1, k3⟩ := (((continuous_const_mul τ).tendsto' 1 _ (mul_one _)).eventually (gt_mem_nhds t1)).exists_gt
  have k0 := one_pos.trans k1
  obtain ⟨d, d1, hd⟩ := exists_gaussWeight_le_mul p J k1
  obtain ⟨μ⟩ := haar_tilt hH d1
  have dg (g : H) : deg g.1 = 0 := (hH g.2).1
  let T (k) : Ann p R J →L[R] Ann p R J := ∑ q, tch R J (μ.y k q) • annulusActionCLM q.out.1
  have Ta (k z) : T k z = ∑ q, tch R J (μ.y k q) * ia q.out.1 z := by simp [T]
  clear_value T
  have g (k q) : gw J (μ.y k q) ≤ κ := by simpa using hd (μ.y k q) 1 (by simpa using μ.norm_le k q)
  have Tb (k z) : ‖T k z‖ ≤ κ * ‖z‖ := Ta k z ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ =>
    norm_mul_le_of_le ((norm_teichmuller_le_gw _).trans (g k q)) (norm_annulusAction_le _ _)
  have Ty (y : basis p) : ∃ s ∈ S, ∀ᶠ k in atTop, ‖T k (tch R J y.1) - s‖ ≤ τ * (κ * gw J y.1) := by
    have y0 := gaussWeight_pos (J := J) (basis_pos y)
    have c : Continuous fun g : H => g.1 • y.1 := by fun_prop
    have b := hd _ _ (μ.norm_mean_le c fun g => (norm_smul_zero (dg g) y.1).le)
    obtain ⟨s, s1, s2⟩ := h (μ.mean fun g : H => g.1 • y.1) fun g hg =>
      μ.mean_act c (DistribSMul.toAddMonoidHom (Cfl p) g) (Tilt.continuous_act g) ⟨g, hg⟩ (smul_mul' g) fun v => mul_smul g v.1 _
    refine ⟨s, s1, ?_⟩
    filter_upwards [(((continuous_gaussWeight (J := J)).tendsto' 0 0 gaussWeight_zero).comp (tendsto_sub_nhds_zero_iff.2 (μ.tendsto_mean c))).eventually
      (ge_mem_nhds (show 0 < τ * (κ * gw J y.1) by positivity))] with k hk
    refine tri _ ?_ (tri _ ((norm_teichmuller_sub_le _ _).trans (max_le hk (by gcongr; exact gaussWeight_nonneg₂ _))) (s2.trans (by gcongr; exact gaussWeight_nonneg₂ _)))
    simp only [Ta, annulusAction_teichmuller (dg _), ← map_mul, smul_eq_mul]
    refine (carry_sum _ _ (M := κ * gw J y.1) (by positivity) fun q _ => hd _ _ ?_).trans (by gcongr)
    grw [norm_mul, norm_smul_zero (dg _), μ.norm_le]
  choose s s1 s2 using Ty
  have one (x : Ann p R J) (hx : ∀ g ∈ H, ia g x = x) : ∃ s ∈ S, ‖x - s‖ ≤ τ * κ * ‖x‖ := by
    obtain rfl | x0 := eq_or_ne x 0
    · exact ⟨0, by simp⟩
    obtain ⟨t, ht⟩ := (Metric.tendsto_nhds.1 (hasSum_coef x) _ (mul_pos t0 (norm_pos_iff.2 x0))).exists
    obtain ⟨k, hk⟩ := (t.eventually_all.2 fun y _ => s2 y).exists
    refine ⟨∑ y ∈ t, coef y x • s y, sum_mem fun y _ => S.smul_mem _ (s1 y), tri (T k x) ?_ (tri (T k (∑ y ∈ t, coef y x • tch R J y.1)) ?_ ?_)⟩
    · have := carry_sum (R := R) .univ _ k0.le fun q _ => g k q
      rw [μ.sum_one, map_one] at this
      simp only [Ta, hx _ (Subtype.prop _), ← Finset.sum_mul]
      grw [norm_sub_rev, ← sub_one_mul, norm_mul_le, this, tb]
    · grw [← map_sub, Tb, ← dist_eq_norm', ht]; apply le_of_eq; ring
    · rw [map_sum, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y hy => ?_
      grw [map_smul, ← smul_sub, norm_smul_le, hk y hy, ← coef_le y x]; apply le_of_eq; ring
  have it (n : ℕ) : ∃ s ∈ S, ‖x - s‖ ≤ (τ * κ) ^ n * ‖x‖ := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, a1, a2⟩ := ih
      obtain ⟨b, b1, b2⟩ := one (x - a) fun g hg => by rw [map_sub, hx g hg, fix a a1 g hg]
      exact ⟨_, add_mem a1 b1, by grw [← sub_sub, b2, a2]; apply le_of_eq; ring⟩
  choose a a1 a2 using it
  exact mem_closure_of_tendsto (f := a) (b := atTop) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_sub_rev _ _).trans_le (a2 n)) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) k3).mul_const ‖x‖))) (.of_forall a1)

end Tate
end ArtinSoluble.L.Blk
