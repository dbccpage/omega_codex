import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusMaps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.WittCoordinates
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk
open Tilt
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [NormedCommRing R] [Algebra (Unr p) R] {J J' : Ivl} {M : ℝ}

def gw (J : Ivl) (y : Cfl p) : ℝ := max (‖y‖ ^ (p : ℝ) ^ J.fst) (‖y‖ ^ (p : ℝ) ^ J.snd)

theorem Tilt.rad_pos (s : ℝ) : 0 < (p : ℝ) ^ s := Real.rpow_pos_of_pos p_pos s
theorem Tilt.rad_le {s t : ℝ} (h : s ≤ t) : (p : ℝ) ^ s ≤ p ^ t := Real.rpow_le_rpow_of_exponent_le one_lt_p.le h
@[simp] theorem gw_pure_eq_rpow (s : ℝ) (y : Cfl p) : gw (.pure s) y = ‖y‖ ^ (p : ℝ) ^ s := max_self _
@[simp] theorem gw_one_eq_one : gw J (1 : Cfl p) = 1 := by simp [gw]
@[simp] theorem gaussWeight_zero : gw J (0 : Cfl p) = 0 := by simp [gw, (rad_pos (p := p) _).ne']
theorem gaussWeight_nonneg₂ (y : Cfl p) : 0 ≤ gw J y := by unfold gw; positivity
theorem gaussWeight_pos {y : Cfl p} (h : 0 < ‖y‖) : 0 < gw J y := by unfold gw; positivity
theorem gaussWeight_mono {x y : Cfl p} (h : ‖x‖ ≤ ‖y‖) : gw J x ≤ gw J y := by unfold gw; gcongr
theorem continuous_gaussWeight : Continuous (gw (p := p) J) :=
  (continuous_norm.rpow_const fun _ => .inr (rad_pos _).le).max (continuous_norm.rpow_const fun _ => .inr (rad_pos _).le)

theorem gw_eq_of_norm_le_one {y : Cfl p} (h : ‖y‖ ≤ 1) : gw J y = ‖y‖ ^ (p : ℝ) ^ J.fst :=
  max_eq_left (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h (rad_pos _).le (rad_le J.2))
theorem gw_eq_of_one_le_norm {y : Cfl p} (h : 1 ≤ ‖y‖) : gw J y = ‖y‖ ^ (p : ℝ) ^ J.snd :=
  max_eq_right (Real.rpow_le_rpow_of_exponent_le h (rad_le J.2))

theorem le_gaussWeight {s : ℝ} (h : s ∈ J) (y : Cfl p) : ‖y‖ ^ (p : ℝ) ^ s ≤ gw J y := le_max_iff.2 <| (le_total ‖y‖ 1).imp
  (fun k => Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) k (rad_pos _).le (rad_le h.1))
  fun k => Real.rpow_le_rpow_of_exponent_le k (rad_le h.2)

theorem mul_gaussWeight_le_iff {a : ℝ} (h : 0 ≤ a) {y : Cfl p} : a * gw J y ≤ M ↔ ∀ s ∈ J, a * ‖y‖ ^ (p : ℝ) ^ s ≤ M :=
  ⟨fun k _ hs => (mul_le_mul_of_nonneg_left (le_gaussWeight hs y) h).trans k,
    fun k => (mul_max_of_nonneg _ _ h).trans_le (max_le (k _ ⟨le_rfl, J.2⟩) (k _ ⟨J.2, le_rfl⟩))⟩

namespace Ann
variable (R J)
def wb : BoundedDigitWittVectors p →+* Ann p R J := (of J).comp (Pre.inr R)
def tch : Cfl p →* Ann p R J := (wb R J).toMonoidHom.comp BoundedDigitWittVectors.tch
variable {R J}

@[simp] theorem wb_teichmuller (y : Cfl p) : wb R J (BoundedDigitWittVectors.tch y) = tch R J y := rfl
@[simp] theorem annulusTeichmuller_zero : tch R J (0 : Cfl p) = 0 := by
  rw [← wb_teichmuller, show BoundedDigitWittVectors.tch (0 : Cfl p) = 0 from Subtype.ext (WittVector.teichmuller_zero p), map_zero]
unseal Per.tch in
@[simp] theorem _root_.ArtinSoluble.L.Blk.Per.period_res_teichmuller (y : Cfl p) : Per.res J (Per.tch R y) = tch R J y := Per.res_of J (Pre.inr R (BoundedDigitWittVectors.tch y))
unseal Per.inf in
theorem _root_.ArtinSoluble.L.Blk.Per.res_inf (a : Ainf p) : Per.res J (Per.inf R a) = wb R J (BoundedDigitWittVectors.inf a) := Per.res_of J (Pre.inr R (BoundedDigitWittVectors.inf a))
@[simp] theorem mor_ofWitt (w : Weil p) (h : ∀ s ∈ J', s + deg w ∈ J) (z : BoundedDigitWittVectors p) : mor w h (wb R J z) = wb R J' (BoundedDigitWittVectors.act w z) :=
  (mor_of w h _).trans (congrArg (of J') (Pre.mor_inr ..))
@[simp] theorem mor_teichmuller (w : Weil p) (h : ∀ s ∈ J', s + deg w ∈ J) (y : Cfl p) : mor w h (tch R J y) = tch R J' (w • y) := by
  rw [← wb_teichmuller, mor_ofWitt, BoundedDigitWittVectors.act_teichmuller, wb_teichmuller]
@[simp] theorem res_annulusTeichmuller (h : J' ≤ J) (y : Cfl p) : res h (tch R J y) = tch R J' y := by rw [res, mor_teichmuller, one_smul]
@[simp] theorem res_ofWitt (h : J' ≤ J) (z : BoundedDigitWittVectors p) : res h (wb R J z) = wb R J' z := by rw [res, mor_ofWitt, BoundedDigitWittVectors.act_one]
@[simp] theorem act_annulusTeichmuller {w : Weil p} (h : deg w = 0) (y : Cfl p) : act h (tch R J y) = tch R J (w • y) := mor_teichmuller ..

theorem of_mon (x : R) (y : Cfl p) (a : Ainf p) : of J (Pre.mon x y a) = x • wb R J (BoundedDigitWittVectors.tch y * BoundedDigitWittVectors.inf a) := by
  rw [Pre.mon, map_mul, Algebra.smul_def]; rfl

theorem wb_inf_lift (u : Unr p) : wb R J (BoundedDigitWittVectors.inf (lift u)) = algebraMap R _ (algebraMap _ _ u) := by
  have := (Pre.IsSumOfBoundedTerms.rel (p := p) (R := R) (J := J) (M := 0) (Ideal.subset_span ⟨u, _, lifts u, rfl⟩)).size_le le_rfl
  rw [← norm_of, norm_le_zero_iff, map_sub, sub_eq_zero] at this
  exact this.symm

variable [hR : Coef p R]

theorem norm_ofWitt_le_gaussWeight {y : Cfl p} {z : BoundedDigitWittVectors p} (h : z ∈ fil y) : ‖wb R J z‖ ≤ gw J y := by
  obtain ⟨a, e⟩ := mem_fil.1 h
  rw [← e, ← one_smul R (wb R J _), ← of_mon, norm_of]
  exact (Pre.IsSumOfBoundedTerms.mon _ _ _ ((mul_gaussWeight_le_iff (norm_nonneg _)).1 (mul_le_of_le_one_left (gaussWeight_nonneg₂ y) (by simpa using hR.norm_le 1)))).size_le (gaussWeight_nonneg₂ y)

theorem norm_teichmuller_le_gw (y : Cfl p) : ‖tch R J y‖ ≤ gw J y := norm_ofWitt_le_gaussWeight (teichmuller_mem_fil_of_norm_le le_rfl)
theorem norm_one_le : ‖(1 : Ann p R J)‖ ≤ 1 := by simpa using norm_teichmuller_le_gw (p := p) (R := R) (J := J) 1
theorem norm_inf_le (a : Ainf p) : ‖wb R J (BoundedDigitWittVectors.inf a)‖ ≤ 1 := (norm_ofWitt_le_gaussWeight (y := 1) (mem_fil.2 ⟨a, by simp⟩)).trans_eq gw_one_eq_one

theorem carry {y : Cfl p} {z : BoundedDigitWittVectors p} (h : z ∈ fil y) : ‖wb R J z - tch R J (red z)‖ ≤ ‖(p : R)‖ * gw J y := by
  obtain ⟨w, a, b⟩ := fil_div (sub_mem h (teichmuller_mem_fil_of_norm_le (norm_red h))) (by simp)
  rw [← wb_teichmuller, ← map_sub, b, map_mul, map_natCast, ← map_natCast (algebraMap R (Ann p R J))]
  exact norm_mul_le_of_le (norm_algebraMap_le _) (norm_ofWitt_le_gaussWeight a)

theorem carry_sum {ι : Type} (s : Finset ι) (x : ι → Cfl p) (M0 : 0 ≤ M) (h : ∀ i ∈ s, gw J (x i) ≤ M) :
    ‖∑ i ∈ s, tch R J (x i) - tch R J (∑ i ∈ s, x i)‖ ≤ ‖(p : R)‖ * M := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp; positivity
  obtain ⟨i, a, b⟩ := s.exists_max_image (fun i => ‖x i‖) ne
  have := carry (R := R) (J := J) (sum_mem fun j hj => teichmuller_mem_fil_of_norm_le (b j hj))
  simp only [map_sum, wb_teichmuller, red_teichmuller₂] at this
  grw [this, h i a]

theorem carry_add {x x' y : Cfl p} (h : ‖x‖ ≤ ‖y‖) (k : ‖x'‖ ≤ ‖y‖) : ‖tch R J x + tch R J x' - tch R J (x + x')‖ ≤ ‖(p : R)‖ * gw J y := by
  simpa only [map_add, wb_teichmuller, red_teichmuller₂] using carry (R := R) (J := J) (add_mem (teichmuller_mem_fil_of_norm_le h) (teichmuller_mem_fil_of_norm_le k))

theorem carry_sub {x x' y : Cfl p} (h : ‖x‖ ≤ ‖y‖) (k : ‖x'‖ ≤ ‖y‖) : ‖tch R J x - tch R J x' - tch R J (x - x')‖ ≤ ‖(p : R)‖ * gw J y := by
  simpa only [map_sub, wb_teichmuller, red_teichmuller₂] using carry (R := R) (J := J) (sub_mem (teichmuller_mem_fil_of_norm_le h) (teichmuller_mem_fil_of_norm_le k))

variable (R) in
theorem exists_teichmuller_eq_algebraMap {c : Cfl p} (h : c ∈ algClosurePrimeField p) : ∃ a : R, ‖a‖ ≤ 1 ∧ ∀ J, tch R J c = algebraMap R _ a :=
  (exists_resid ⟨c, h⟩).elim fun u e => ⟨_, hR.norm_le u, fun J => by rw [← wb_inf_lift, e.2, wb_teichmuller]⟩

theorem dense_span : Dense (Submodule.span R (Set.range fun y : basis p => tch R J y.1) : Set (Ann p R J)) := fun x => by
  set V := Submodule.span R (Set.range fun y : basis p => tch R J y.1)
  refine (dense p R J).induction_on (p := (· ∈ V.topologicalClosure)) x isClosed_closure fun u => ?_
  induction u using Pre.ind with
  | add u v a b => rw [map_add]; exact add_mem a b
  | mon r y a =>
    rw [of_mon]
    refine Submodule.smul_mem _ _ ((Metric.mem_closure_iff (s := (V : Set (Ann p R J)))).2 fun ε e0 => ?_)
    obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 (((continuous_gaussWeight (p := p) (J := J)).tendsto' 0 0 gaussWeight_zero).eventually (gt_mem_nhds e0))
    obtain ⟨t, t0, t1⟩ := exists_small (p := p) d0
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hR.norm_p).mul_const (gw J y)).eventually
      (gt_mem_nhds ((zero_mul _).trans_lt e0))).exists
    obtain ⟨c, w, w1, w2⟩ := comb_span n (mem_fil (x := y).2 ⟨a, rfl⟩) t0
    generalize BoundedDigitWittVectors.tch y * BoundedDigitWittVectors.inf a = z at w2
    refine ⟨wb R J (comb c), ?_, ?_⟩
    · rw [comb_apply, map_finsuppSum]
      refine V.sum_mem fun y _ => ?_
      simp only [map_mul, wb_inf_lift, ← Algebra.smul_def]
      exact V.smul_mem _ (Submodule.subset_span ⟨y, rfl⟩)
    · rw [dist_eq_norm, show wb R J z - wb R J (comb c) = algebraMap R (Ann p R J) p ^ n * wb R J w - wb R J (comb c + (p : BoundedDigitWittVectors p) ^ n * w - z) by
        simp only [map_sub, map_add, map_mul, map_pow, map_natCast]; ring]
      refine (norm_sub_le_max_ultrametric₃ _ _).trans_lt (max_lt (lt_of_le_of_lt ?_ hn) ((norm_ofWitt_le_gaussWeight w2).trans_lt (hd (by simpa using t1))))
      grw [norm_pow_mul_le, norm_algebraMap_le, norm_ofWitt_le_gaussWeight w1]

theorem clm_ext {V : Type} [AddCommGroup V] [Module R V] [TopologicalSpace V] [T2Space V] (f g : Ann p R J →ₗ[R] V) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ y : basis p, f (tch R J y.1) = g (tch R J y.1)) (x) : f x = g x :=
  DFunLike.congr_fun (ContinuousLinearMap.ext_on (f := ⟨f, hf⟩) (g := ⟨g, hg⟩) dense_span (Set.forall_mem_range.2 h)) x

unseal Ann Ann.of in
theorem exists_addLift {B : Type} [NormedAddCommGroup B] [CompleteSpace B] (G : Pre p R →+ B) (bd : ∀ u, ‖G u‖ ≤ M * Pre.size J u) :
    ∃ F : Ann p R J →+ B, (∀ u, F (of J u) = G u) ∧ Continuous F := by
  let G' : PreAnn p R J →+ B := G
  have hc : Continuous G' := AddMonoidHomClass.continuous_of_bound G' M bd
  with_unfolding_all exact ⟨G'.extension hc, fun u => G'.extension_coe hc u, G'.continuous_extension hc⟩

open Classical in
theorem exists_coef (y : basis p) : ∃ F : Ann p R J →L[R] R, (∀ x, ‖F x‖ * gw J y.1 ≤ ‖x‖) ∧ (∀ z, ‖F (wb R J z)‖ ≤ 1) ∧
    (∀ x, ‖x‖ < ‖y.1‖ → ∀ z ∈ fil x, F (wb R J z) = 0) ∧ ∀ z : basis p, F (tch R J z.1) = if z = y then 1 else 0 := by
  have := hR.complete; have := hR.ultra
  have g0 := gaussWeight_pos (J := J) (basis_pos y)
  obtain ⟨Λ, l1, l2, l3, l4⟩ := exists_wittCoeff R y
  obtain ⟨G, hG⟩ : ∃ G : Pre p R →+ R, ∀ x z, G (Pre.inl p x * Pre.inr R z) = x * Λ z := by
    let G := TensorProduct.lift ((LinearMap.mul ℤ R).compl₂ Λ.toIntLinearMap)
    exact ⟨G.toAddMonoidHom, fun x z => (congrArg G (Algebra.TensorProduct.tmul_mul_tmul (R := ℤ) x 1 1 z)).trans (by simp [G])⟩
  have hG' (x z r y a) : G (Pre.mon r y a * (Pre.inl p x * Pre.inr R z)) = x * r * Λ (z * (BoundedDigitWittVectors.tch y * BoundedDigitWittVectors.inf a)) := by
    rw [← hG, Pre.mon]; congr 1; simp only [map_mul]; ring
  have lin (x u) : G (u * Pre.inl p x) = x * G u := by
    induction u using Pre.ind with
    | add u v a b => simp only [add_mul, map_add, a, b, mul_add]
    | mon r y a => simpa only [map_one, mul_one, one_mul, mul_assoc x, ← hG r, Pre.mon] using hG' x 1 r y a
  have rel : ∀ z ∈ Pre.rel p R, ∀ v, G (v * z) = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => simp [mul_add, a, b]
    | smul c _ _ a => simp [← mul_assoc, a]
    | mem z h =>
      obtain ⟨u, _, l, rfl⟩ := h
      intro v
      rw [← lifts_iff.1 l, mul_sub, map_sub, lin, sub_eq_zero]
      induction v using Pre.ind with
      | add u v a b => simp only [add_mul, map_add, a, b, mul_add]
      | mon r y a =>
        have := hG' 1 (BoundedDigitWittVectors.inf (lift u)) r y a
        rw [map_one, one_mul, l1] at this
        rw [this, Pre.mon, hG]; ring
  have bd (u : Pre p R) : ‖G u‖ ≤ (gw J y.1)⁻¹ * Pre.size J u := by
    rw [le_inv_mul_iff₀' g0]
    refine le_of_forall_gt_imp_ge_of_dense fun M hM => ?_
    have M0 := (Pre.size_nonneg J u).trans hM.le
    replace hM := Pre.le_of_size_lt hM
    induction hM with
    | @rel z h => rwa [← one_mul z, rel _ h, norm_zero, zero_mul]
    | add _ _ a b => grw [map_add, IsUltrametricDist.norm_add_le_max, max_mul_of_nonneg _ _ g0.le, a, b, max_self]
    | mon r x a h =>
      rw [Pre.mon, hG]
      rcases lt_or_ge ‖x‖ ‖y.1‖ with k | k
      · simpa [l3 x k _ (mem_fil.2 ⟨a, rfl⟩)]
      · grw [norm_mul_le, l2, mul_one, gaussWeight_mono k]; exact (mul_gaussWeight_le_iff (norm_nonneg _)).2 h
  obtain ⟨F, e, c⟩ := exists_addLift G bd
  have ew (z) : F (wb R J z) = Λ z := (e _).trans (by simpa using hG 1 z)
  have sm (a : R) (x) : F (a • x) = a * F x := (dense p R J).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => by
    rw [e, ← lin, ← e, map_mul, mul_comm, Algebra.smul_def]; rfl
  have b (x) : ‖F x‖ * gw J y.1 ≤ ‖x‖ := (dense p R J).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => by
    rw [e, norm_of, ← le_inv_mul_iff₀' g0]; exact bd u
  refine ⟨⟨⟨⟨F, F.map_add⟩, sm⟩, c⟩, b, fun z => (congrArg norm (ew z)).trans_le (l2 z), fun x h z k => (ew z).trans (l3 x h z k),
    fun z => (ew (BoundedDigitWittVectors.tch z.1)).trans ?_⟩
  simpa [comb_single, Finsupp.single_apply] using l4 (.single z 1)

def coef (y : basis p) : Ann p R J →L[R] R := (exists_coef y).choose

theorem coef_le (y : basis p) (x : Ann p R J) : ‖coef y x‖ * gw J y.1 ≤ ‖x‖ := (exists_coef y).choose_spec.1 x
theorem norm_coef_ofWitt_le_one (y : basis p) (z : BoundedDigitWittVectors p) : ‖coef y (wb R J z)‖ ≤ 1 := (exists_coef y).choose_spec.2.1 z
theorem coef_fil {y : basis p} {x : Cfl p} (h : ‖x‖ < ‖y.1‖) {z : BoundedDigitWittVectors p} (k : z ∈ fil x) : coef y (wb R J z) = 0 :=
  (exists_coef y).choose_spec.2.2.1 x h z k
open Classical in
theorem coef_teichmuller (y z : basis p) : coef y (tch R J z.1) = if z = y then 1 else 0 := (exists_coef y).choose_spec.2.2.2 z

@[simp] theorem coef_algebraMap (a : R) : coef 1 (algebraMap R (Ann p R J) a) = a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← map_one (tch (p := p) R J), ← basis_one, coef_teichmuller]; simp

@[simp] theorem coef_res (h : J' ≤ J) (y : basis p) (x : Ann p R J) : coef y (res h x) = coef y x :=
  clm_ext ((coef y).1 ∘ₗ (res h).toLinearMap) (coef y).1 ((coef y).2.comp (continuous_res h)) (coef y).2 (by simp [coef_teichmuller]) x

theorem coef_of_hasSum {c : basis p → R} {x : Ann p R J} (h : HasSum (fun y => c y • tch R J y.1) x) (y : basis p) : coef y x = c y :=
  (((coef y).hasSum h).unique (hasSum_single y fun z k => by simp [coef_teichmuller, k])).trans (by simp [coef_teichmuller])

theorem norm_smul_teichmuller_le_gw (a : R) (y : Cfl p) : ‖a • tch R J y‖ ≤ ‖a‖ * gw J y := by grw [norm_smul_le, norm_teichmuller_le_gw]

theorem exists_finite_near (x : Ann p R J) {ε : ℝ} (e0 : 0 < ε) : ∃ (z : Ann p R J) (s : Finset (basis p)), ‖x - z‖ < ε ∧
    (∀ y ∉ s, coef y z = 0) ∧ HasSum (fun y => coef y z • tch R J y.1) z := by
  obtain ⟨z, a, b⟩ := dense_span.exists_dist_lt x e0
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 a
  have : HasSum (fun y => c y • tch R J y.1) z := e ▸ hasSum_sum_of_ne_finset_zero fun y h => by rw [Finsupp.notMem_support_iff.1 h, zero_smul]
  exact ⟨z, c.support, by rwa [← dist_eq_norm], by simp [coef_of_hasSum this], by simpa only [coef_of_hasSum this]⟩

theorem tendsto_coef (x : Ann p R J) : Tendsto (fun y => ‖coef y x‖ * gw J y.1) cofinite (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h => .of_forall fun y => h.trans_le (mul_nonneg (norm_nonneg _) (gaussWeight_nonneg₂ _)), fun ε e0 => ?_⟩
  obtain ⟨z, s, a, b, -⟩ := exists_finite_near x e0
  exact s.eventually_cofinite_notMem.mono fun y h => by simpa [b y h] using (coef_le y _).trans_lt a

theorem hasSum_coef (x : Ann p R J) : HasSum (fun y => coef y x • tch R J y.1) x := Metric.tendsto_nhds.2 fun ε e0 => by
  obtain ⟨z, s, a, b, c⟩ := exists_finite_near x e0
  filter_upwards [eventually_ge_atTop s] with t ht
  have e := c.unique (hasSum_sum_of_ne_finset_zero (s := t) fun y h => by rw [b y fun k => h (ht k), zero_smul])
  rw [dist_eq_norm, show ∑ y ∈ t, coef y x • tch R J y.1 - x = ∑ y ∈ t, coef y (x - z) • tch R J y.1 - (x - z) by
    simp only [map_sub, sub_smul, Finset.sum_sub_distrib, ← e]; abel]
  exact ((norm_sub_le_max_ultrametric₃ _ _).trans (max_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun y _ =>
    (norm_smul_teichmuller_le_gw _ _).trans (coef_le y _)) le_rfl)).trans_lt a

theorem norm_le_iff {x : Ann p R J} : ‖x‖ ≤ M ↔ ∀ y, ‖coef y x‖ * gw J y.1 ≤ M :=
  ⟨fun h y => (coef_le y x).trans h, fun h => (hasSum_coef x).tsum_eq ▸
    IsUltrametricDist.norm_tsum_le_of_forall_le fun y => (norm_smul_teichmuller_le_gw _ _).trans (h y)⟩

theorem coef_ext {x z : Ann p R J} (h : ∀ y, coef y x = coef y z) : x = z := (hasSum_coef x).unique (by simpa only [h] using hasSum_coef z)

theorem exists_of_coef (c : basis p → R) (h : Tendsto (fun y => ‖c y‖ * gw J y.1) cofinite (𝓝 0)) : ∃ x : Ann p R J, ∀ y, coef y x = c y :=
  ⟨_, coef_of_hasSum (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun y => norm_smul_teichmuller_le_gw (J := J) (c y) y.1) h)).hasSum⟩

theorem res_injective (h : J' ≤ J) : Function.Injective (res (p := p) (R := R) h) := fun x z e =>
  coef_ext fun y => by rw [← coef_res h, e, coef_res]

@[simp] theorem norm_algebraMap (a : R) : ‖algebraMap R (Ann p R J) a‖ = ‖a‖ :=
  (norm_algebraMap_le a).antisymm (by simpa using coef_le 1 (algebraMap R (Ann p R J) a))

theorem exists_clm {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [CompleteSpace V] [Module R V] [IsBoundedSMul R V]
    (v : basis p → V) (h : ∀ y, ‖v y‖ ≤ M * gw J y.1) : ∃ F : Ann p R J →L[R] V, (∀ y, F (tch R J y.1) = v y) ∧ ∀ x, ‖F x‖ ≤ M * ‖x‖ := by
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (h 1)
  have b (x : Ann p R J) (y) : ‖coef y x • v y‖ ≤ M * (‖coef y x‖ * gw J y.1) := by grw [norm_smul_le, h, mul_left_comm]
  choose F hF using fun x => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (b x) (by simpa using (tendsto_coef x).const_mul M))
  have bd (x) : ‖F x‖ ≤ M * ‖x‖ := (hF x).tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun y => by grw [b, coef_le]
  let G : Ann p R J →ₗ[R] V := ⟨⟨F, fun x z => (hF _).unique (by simpa only [map_add, add_smul] using (hF x).add (hF z))⟩,
    fun a x => (hF _).unique (by simpa only [map_smul, smul_assoc, RingHom.id_apply] using (hF x).const_smul a)⟩
  exact ⟨⟨G, AddMonoidHomClass.continuous_of_bound G M bd⟩,
    fun y => ((hF _).unique (hasSum_single y fun z k => by simp [coef_teichmuller, k.symm])).trans (by simp [coef_teichmuller]), bd⟩

theorem pure_le {s : ℝ} (h : s ∈ J) : .pure s ≤ J := h

theorem norm_eq_max (x : Ann p R J) :
    ‖x‖ = max ‖res (pure_le (s := J.fst) ⟨le_rfl, J.2⟩) x‖ ‖res (pure_le (s := J.snd) ⟨J.2, le_rfl⟩) x‖ := eq_of_forall_ge_iff fun M => by
  simp only [max_le_iff, norm_le_iff, coef_res, gw_pure_eq_rpow]
  simp only [gw, mul_max_of_nonneg _ _ (norm_nonneg _), max_le_iff, forall_and]

theorem norm_le_of_circles {x : Ann p R J} (h : ∀ s (hs : s ∈ J), ‖res (pure_le hs) x‖ ≤ M) : ‖x‖ ≤ M :=
  (norm_eq_max x).trans_le (max_le (h J.fst ⟨le_rfl, J.2⟩) (h J.snd ⟨J.2, le_rfl⟩))

theorem norm_teichmuller_mul {s : ℝ} (y : Cfl p) (x : Ann p R (.pure s)) : ‖tch R _ y * x‖ = ‖y‖ ^ (p : ℝ) ^ s * ‖x‖ := by
  have k (y : Cfl p) (x : Ann p R (.pure s)) : ‖tch R _ y * x‖ ≤ ‖y‖ ^ (p : ℝ) ^ s * ‖x‖ :=
    norm_mul_le_of_le ((norm_teichmuller_le_gw y).trans_eq (gw_pure_eq_rpow s y)) le_rfl
  rcases eq_or_ne y 0 with rfl | y0
  · simp [(rad_pos (p := p) s).ne']
  refine (k y x).antisymm ?_
  have := k y⁻¹ (tch R _ y * x)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ y0, map_one, one_mul, norm_inv, Real.inv_rpow (norm_nonneg _),
    le_inv_mul_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 y0) _)] at this

theorem orthogonal {s : ℝ} {ι : Type} (t : Finset ι) (x : ι → Cfl p) (b : ι → Ann p R (.pure s)) (inj : Set.InjOn (‖x ·‖) t)
    (h : ∀ i ∈ t, ‖b i - tch R _ (x i)‖ < ‖x i‖ ^ (p : ℝ) ^ s) (c : ι → R) {k : ι} (hk : k ∈ t) :
    ‖c k‖ * ‖x k‖ ^ (p : ℝ) ^ s ≤ ‖∑ i ∈ t, c i • b i‖ := by
  classical
  have := hR.ultra
  obtain ⟨i, hi, mx⟩ := t.exists_max_image (fun i => ‖c i‖ * ‖x i‖ ^ (p : ℝ) ^ s) ⟨k, hk⟩
  refine (mx k hk).trans (not_lt.1 fun lt => ?_)
  have w0 := (norm_nonneg _).trans_lt (h i hi)
  have m0 := (norm_nonneg _).trans_lt lt
  have c0 : 0 < ‖c i‖ := pos_of_mul_pos_left m0 w0.le
  have x0 : x i ≠ 0 := fun e => by simp [e, (rad_pos (p := p) s).ne'] at w0
  let F : Ann p R (.pure s) →ₗ[R] R := (coef 1).1 ∘ₗ .mulLeft R (tch R _ (x i)⁻¹)
  let B := (IsUltrametricDist.ball_openAddSubgroup R c0).1
  have mB {a : R} : a ∈ B ↔ ‖a‖ < ‖c i‖ := mem_ball_zero_iff
  have F1 {z} (h : ‖z‖ < ‖c i‖ * ‖x i‖ ^ (p : ℝ) ^ s) : F z ∈ B := by
    have := coef_le 1 (tch R _ (x i)⁻¹ * z)
    rw [basis_one, gw_one_eq_one, mul_one, norm_teichmuller_mul, norm_inv, Real.inv_rpow (norm_nonneg _)] at this
    exact mB.2 (this.trans_lt ((inv_mul_lt_iff₀' w0).2 h))
  have F2 (y) : F (tch R _ y) = coef 1 (wb R (.pure s) (BoundedDigitWittVectors.tch ((x i)⁻¹ * y))) := by rw [wb_teichmuller, map_mul]; rfl
  have key {j} (hj : j ∈ t) {a : ℝ} (h : a < ‖x j‖ ^ (p : ℝ) ^ s) : ‖c j‖ * a < ‖c i‖ * ‖x i‖ ^ (p : ℝ) ^ s := by
    rcases (norm_nonneg (c j)).eq_or_lt with e | e
    · rwa [← e, zero_mul]
    · exact (mul_lt_mul_of_pos_left h e).trans_le (mx j hj)
  have m := sub_mem (F1 lt) (sum_mem fun j hj => F1 ((norm_smul_le _ _).trans_lt (key hj (h j hj))))
  simp only [map_sum, ← Finset.sum_sub_distrib, smul_sub, map_sub, sub_sub_cancel, map_smul, F2] at m
  rw [← Finset.add_sum_erase _ _ hi, B.add_mem_cancel_right, inv_mul_cancel₀ x0, map_one, map_one, ← map_one (algebraMap R (Ann p R _)),
    coef_algebraMap, smul_eq_mul, mul_one] at m
  · exact (mB.1 m).false
  refine sum_mem fun j hj => ?_
  obtain ⟨ne, hj⟩ := Finset.mem_erase.1 hj
  rcases (inj.ne hj hi ne).lt_or_gt with l | l
  · rw [coef_fil (x := (x i)⁻¹ * x j) (by simpa using (inv_mul_lt_one₀ (norm_pos_iff.2 x0)).2 l) (teichmuller_mem_fil_of_norm_le le_rfl), smul_zero]
    exact zero_mem _
  · refine mB.2 (lt_of_le_of_lt ?_ (lt_of_mul_lt_mul_right (key hj (Real.rpow_lt_rpow (norm_nonneg _) l (rad_pos s))) w0.le))
    grw [norm_smul_le, norm_coef_ofWitt_le_one, mul_one]

end Ann
end ArtinSoluble.L.Blk
