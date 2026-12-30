import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.NoCentralZero

noncomputable section

namespace FormsAsCovers.Cover.Link
open FormsAsCovers.Graph (RankOne)
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph.Base FormsAsCovers.Powers.Bands Filter Topology MeasureTheory Real
open GaussianFoundations.Zeros (flowTestFunctions URep Spectrum)
open Complex (I)
open scoped ContDiff Classical

variable {Z : GaussianFoundations.Flow} {S : Subgroup Z} {f g : ℝ → ℝ} {T T' : Set ℝ}

theorem lift_mono (l : f ≤ g) : lift S f ≤ lift S g := fun u => by simp only [lift_apply]; split; exacts [l _, le_rfl]

theorem lift_nonneg (l : 0 ≤ f) : 0 ≤ lift S f := by simpa using lift_mono (S := S) l

namespace IsHalf
variable (h : IsHalf S)
include h

theorem lift_real (σ) : lift S f (Z.real (-σ)) = f σ := by simp [lift_apply, real_mem h.1]

theorem lift_mul (u t) : lift S f (u * Z.real t) = lift S (f <| · - t) u := by
  simp only [lift_apply, mul_mem_cancel_right (real_mem h.1 t), Flow.pos_mul, Z.pos_real, neg_add']

theorem slide_lift (x) : slide x (lift S f) = lift S fun σ => exp (-x / 2) * f (σ + x) := by ext u; rw [slide_apply, h.lift_mul]; simp [lift_apply]

theorem continuous_lift (c : Continuous f) : Continuous (lift S f) :=
  Continuous.if (p := (· ∈ S)) (fun _ m => (h.1.frontier_eq.le m).elim) (by fun_prop) continuous_const

theorem lift_mem (d : ContDiff ℝ ∞ f) (k : HasCompactSupport f) : lift S f ∈ flowTestFunctions Z :=
  indicator_mem_test_functions (a := fun t => f (-t)) h.1 h.2 (d.comp contDiff_neg) (k.comp_homeomorph (.neg ℝ))

end IsHalf

def Sparse (T : Set ℝ) : Prop :=
  0 ∉ T ∧ ∀ ε > 0, ∃ (s : Finset ℝ) (h : ℕ → ℝ), Summable (h · ^ 2) ∧ ∑' n, h n ^ 2 ≤ ε ∧ ∀ t ∈ T, t ∉ s → ∃ n, cos (t * h n) = 0

theorem Sparse.union (a : Sparse T) (b : Sparse T') : Sparse (T ∪ T') := ⟨by simp [a.1, b.1], fun ε p => by
  obtain ⟨⟨s, h, x, l, k⟩, s', h', x', l', k'⟩ := And.intro (a.2 _ (half_pos p)) (b.2 _ (half_pos p))
  have sum := Equiv.natSumNatEquivNat.symm.hasSum_iff.2 (HasSum.sum (f := (Sum.elim h h' · ^ 2)) x.hasSum x'.hasSum)
  refine ⟨s ∪ s', Sum.elim h h' ∘ Equiv.natSumNatEquivNat.symm, sum.summable, sum.tsum_eq.trans_le (by linarith), fun t m n => ?_⟩
  rw [Finset.mem_union, not_or] at n
  exact (Equiv.natSumNatEquivNat.symm.surjective.exists (p := fun i => cos (t * Sum.elim h h' i) = 0)).1 (Sum.exists.2 (m.imp (k t · n.1) (k' t · n.2)))⟩

theorem exists_comb (d : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (p : 0 ≤ f) (s : Finset ℝ) : ∃ g, f ≤ g ∧ ∀ ⦃Z : GaussianFoundations.Flow⦄ ⦃S : Subgroup Z⦄, IsHalf S →
    lift S g ∈ flowTestFunctions Z ∧ ∀ (σ : URep Z), ∀ t ∈ s, t ≠ 0 → σ.hat (1 / 2 + t * I) (lift S g) = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨f, le_rfl, fun _ _ h => ⟨h.lift_mem d k, by simp⟩⟩
  | cons u s _ ih =>
    obtain ⟨g, l, ih⟩ := ih
    refine ⟨g + fun σ => exp (-(π / u) / 2) * g (σ + π / u), le_add_of_le_of_nonneg l fun _ => mul_nonneg (exp_pos _).le (p.trans l _), fun Z S h => ?_⟩
    obtain ⟨b, zero⟩ := ih h
    rw [map_add, ← h.slide_lift]
    refine ⟨add_mem b (slide_mem b _), fun σ t m ne => ?_⟩
    rw [σ.hat_add _ (Zeros.flowTestFunctions.isBdd b) (Zeros.flowTestFunctions.isBdd (slide_mem b _)), hat_slide b]
    obtain rfl | e := Finset.mem_cons.1 m
    · simp [mul_div_cancel₀ _ ne]
    · rw [zero σ t e ne]; simp

theorem exists_spreads (h n) (f) : ∃ g, ∀ ⦃Z : GaussianFoundations.Flow⦄ ⦃S : Subgroup Z⦄, IsHalf S → spreads h n (lift S f) = lift S g := by
  induction n generalizing f with
  | zero => exact ⟨f, fun _ _ _ => rfl⟩
  | succ n ih =>
    refine (ih ((2⁻¹ : ℝ) • ((fun σ => exp (-h n / 2) * f (σ + h n)) + fun σ => exp (- -h n / 2) * f (σ + -h n)))).imp fun g e Z S s => ?_
    rw [← e s, map_smul (lift S), map_add (lift S), ← s.slide_lift, ← s.slide_lift]; rfl

def Sees {L : Lin} [World L] (C : Rules.Square L Z) [C.Wide] (S : Subgroup Z) (T : Set ℝ) : Prop := IsHalf S ∧ ∃ M : Spectrum Z, M.Gives C.energy ∧
  ∀ (σ : URep Z) (t : ℝ), σ.Irreducible → M.m σ.char t ≠ 0 → t ∉ T → ∀ f, σ.hat (1 / 2 + t * I) (lift S f) = 0

theorem Sparse.exists_positive (a : Sparse T) : ∃ b, Fast b ∧ 0 ≤ b ∧ 0 < b 0 ∧
    ∀ ⦃L : Lin⦄ [World L] ⦃Z⦄ ⦃C : Rules.Square L Z⦄ [C.Wide] ⦃S T'⦄, Sees C S T' → T' ⊆ T → IsQuick C (lift S b) := by
  let f : ContDiffBump (0 : ℝ) := default
  have top : IsHalf (⊤ : Subgroup Flow.line) := ⟨isClopen_univ, by simp⟩
  have q := top.lift_mem f.contDiff f.hasCompactSupport
  obtain ⟨K, curveThetaIntegral⟩ := exists_curveThetaIntegral q 0
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt one_pos K
  obtain ⟨s, h, sum, small, kill⟩ := a.2 _ (lt_min one_pos d)
  obtain ⟨one, small⟩ := le_min_iff.1 small
  obtain ⟨g, le, comb⟩ := exists_comb f.contDiff f.hasCompactSupport f.nonneg' s
  have pos : 0 ≤ g := le_trans f.nonneg' le
  choose G eq using fun n => exists_spreads h n g
  obtain ⟨θ, cont, lim, -⟩ := exists_limit sum one (comb top).1
  refine ⟨fun σ => θ (Flow.line.real (-σ)), ⟨by fun_prop, fun c => (decay_limit sum one (comb top).1 lim (1 / 2 - c)).imp fun M b t => by simpa using b (Flow.line.real (-t))⟩,
    fun σ => ge_of_tendsto' (lim _) (spreads_nonneg (lift_nonneg pos) h · _), ?_, fun L _ Z C _ S T' ⟨half, M, gives, zero⟩ sub => ?_⟩
  · obtain ⟨φ, -, lim', near⟩ := exists_limit sum one q
    refine lt_of_lt_of_le ?_ (le_of_tendsto_of_tendsto' (lim' 1) (lim _) fun n => by
      simpa using spreads_nonneg (sub_nonneg.2 (lift_mono (S := (⊤ : Subgroup Flow.line)) le)) h n 1)
    have := near curveThetaIntegral 0 (Flow.line.real (-0))
    simp only [spreads, Module.End.one_apply, Pi.sub_apply, top.lift_real, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)] at this
    simp at this ⊢; linarith [abs_le.1 this, mul_le_mul_of_nonneg_left small curveThetaIntegral.nonneg]
  obtain ⟨φ, theta, t⟩ := exists_theta_limit gives sum one (comb half).1 (lift_nonneg pos) fun σ t i n =>
    if m : t ∈ T' then (em (t ∈ s)).imp ((comb half).2 σ t · fun z => a.1 (z ▸ sub m)) (kill t (sub m)) else .inl (zero σ t i n m g)
  convert (⟨theta, decay_limit sum one (comb half).1 t⟩ : IsQuick C φ) using 1
  refine funext fun u => tendsto_nhds_unique ?_ (t u)
  have := lim (Flow.line.real (- -Z.pos u))
  simp only [eq _ top, top.lift_real] at this
  simp only [eq _ half, lift_apply]
  split; exacts [this, tendsto_const_nhds]

theorem _root_.FormsAsCovers.Graph.Base.Fast.add (a : Fast f) (b : Fast g) : Fast fun σ => f σ + g σ := ⟨a.1.add b.1, fun c =>
  let ⟨A, x⟩ := a.2 c; let ⟨B, y⟩ := b.2 c; ⟨A + B, fun t => by grw [abs_add_le, x, y, add_mul]⟩⟩

theorem _root_.FormsAsCovers.Graph.Base.Fast.mul (a : Fast f) (r : ℝ) : Fast fun σ => r * f σ := ⟨a.1.const_mul r, fun c =>
  let ⟨A, x⟩ := a.2 c; ⟨|r| * A, fun t => by grw [abs_mul, x, mul_assoc]⟩⟩

theorem _root_.FormsAsCovers.Graph.Base.Fast.move (a : Fast f) (r : ℝ) : Fast fun σ => f (σ - r) := ⟨a.1.comp (by fun_prop), fun c =>
  let ⟨A, x⟩ := a.2 c; ⟨A / exp (c * r), fun t => (x _).trans_eq (by rw [mul_sub, exp_sub]; ring)⟩⟩

def ripple (ℓ : ℝ) (f : ℝ → ℝ) (r σ : ℝ) : ℝ := exp ℓ * f (σ - (r + ℓ + ℓ)) + f (σ - r) + -(1 + exp ℓ) * f (σ - (r + ℓ))

section
variable {L : Lin} [World L] {C : Rules.Square L Z} [C.Wide] (h : IsHalf S) (k : IsTheta C (lift S f))
include h

theorem IsHalf.lift_move (r) : lift S (f <| · - r) = Z.shift (Z.real r)⁻¹ (lift S f) := by ext u; rw [← h.lift_mul, Flow.shift, inv_inv]

include k

theorem IsHalf.isTheta_move (r) : IsTheta C (lift S (f <| · - r)) := by
  convert (k.slide (-r)).smul (exp_pos (-(r / 2))).le using 1
  rw [h.slide_lift, ← map_smul]; congr 1; ext σ; simp [← mul_assoc, ← exp_add, sub_eq_add_neg]

theorem IsHalf.ripple_mem (ℓ r) : lift S (ripple ℓ f r) ∈ balanced C := by
  have t := h.isTheta_move k
  refine ⟨_, _, ⟨((t (r + ℓ + ℓ)).smul (exp_pos ℓ).le).add (t r), (t (r + ℓ)).smul (t := 1 + exp ℓ) (by positivity), ?_⟩, ?_⟩
  · simp only [degrees_add ((t (r + ℓ + ℓ)).smul (exp_pos ℓ).le).integrable (t r).integrable]
    simp only [h.lift_move, Rules.mass_smul, Rules.comass_smul, Rules.mass_shift, Rules.comass_shift, Flow.exp, Flow.pos_inv, Z.pos_real, exp_neg, exp_add]
    constructor <;> field_simp <;> ring
  ext u; by_cases m : u ∈ S <;> simp [lift_apply, m, ripple]; ring

end

variable {L L' L₀ : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] [World L₀] [Sheaves L₀] [Places L₀] {Y : GaussianFoundations.Flow}
  {N : Integers.Cover (thetaCode L) Z} {M : Integers.Cover (thetaCode L) Y} {n : ℕ} [HasField n] [Graph.IsGauss (Fld n)]

theorem exists_sees (le : legField L n ≤ N.field) (R : Realisation N L') (lie : Z.Lie) : ∃ T, Sparse T ∧ Sees R.curve.square (fixing le) T := by
  obtain ⟨S, gives, a, b⟩ := exists_spectrum le R lie
  refine ⟨{t | ∃ χ ∈ ({1, ⇑(isHalf le).sign} : Finset (Z → ℂ)), S.m χ t ≠ 0}, ⟨by simp [a, b], fun ε p => ?_⟩, isHalf le, S, gives, fun σ t i ne out =>
    (isHalf le).hat_lift i (fun e => out ⟨_, by simp [e], ne⟩) (fun e => out ⟨_, by simp [e], ne⟩) _⟩
  obtain ⟨s, h, x, y, k⟩ := exists_steps S {1, ⇑(isHalf le).sign} p
  exact ⟨s, h, x, y, fun t ⟨χ, m, ne⟩ out => k χ m t out ne⟩

theorem exists_profile [RankOne n] [NeZero n] (le : legField L n ≤ N.field) (R : Realisation N L') (lie : Z.Lie) (le₀ : legField L n ≤ M.field)
    (R₀ : Realisation M L₀) (lie₀ : Y.Lie) : ∃ Θ, Fast Θ ∧ (∀ σ, 0 < Θ σ) ∧ IsTheta R.curve.square (lift (fixing le) Θ) ∧
      IsTheta R₀.curve.square (lift (fixing le₀) Θ) ∧ ∃ F G, IsBalanced (n := n) F G ∧ ∀ σ O, Graph.GraphBandOrders.theta F σ O = Θ σ := by
  obtain ⟨⟨T, x, sees⟩, T', y, sees'⟩ := And.intro (exists_sees le R lie) (exists_sees le₀ R₀ lie₀)
  obtain ⟨b, quick, nonneg, zero, theta⟩ := (x.union y).exists_positive
  obtain ⟨_, s, e⟩ := exists_seed n
  have fast : Fast (Graph.GraphBandOrders.profile n) := ⟨(Graph.GraphBandOrders.decays_profile n 0).choose_spec.continuous, by simpa only [e, Graph.GraphBandOrders.theta_seed] using s.decay⟩
  have pos := Graph.GraphBandOrders.profile_pos (d := n) (by have := gauss_cases n; rw [field_degree_eq] at this; omega)
  obtain ⟨F, G, pair, prof⟩ := quick.exists_balanced s
  simp only [e, Graph.GraphBandOrders.theta_seed] at prof
  generalize Graph.GraphBandOrders.profile n = Φ at fast pos prof
  have c := quick.1; have c' := fast.1
  have int (σ) : Integrable fun t => Φ t * b (σ - t) := (show Integrable Φ by simpa using fast.integrable 0).mul_bdd (g := fun t => b (σ - t)) (by fun_prop)
    (.of_forall fun _ => (show ∃ C, ∀ t, ‖b t‖ ≤ C by simpa using quick.2 0).choose_spec _)
  have key {L : Lin} [World L] {Z} {C : Rules.Square L Z} [C.Wide] {S} (h : IsHalf S) (q : IsQuick C (lift S b)) : IsTheta C (lift S fun σ => ∫ t, Φ t * b (σ - t)) := by
    convert (matched_smear (pos · |>.le) fast.integrable q q ⟨q.1, q.1, rfl, rfl⟩).1 using 1
    ext u; simp only [smear, h.lift_mul]; by_cases m : u ∈ S <;> simp [lift_apply, m]
  have k := key sees.1 (theta sees Set.subset_union_left)
  refine ⟨_, ⟨(k.continuous.comp (f := fun σ => Z.real (-σ)) (by fun_prop)).congr sees.1.lift_real, fun c => ?_⟩, fun σ => ?_, k,
    key sees'.1 (theta sees' Set.subset_union_right), F, G, pair, fun σ O => ?_⟩
  · obtain ⟨C, l⟩ := quick.2 c
    refine ⟨(∫ t, |Φ t| * exp (-c * t)) * C, fun σ => ?_⟩
    rw [mul_assoc, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (G := ℝ) ((fast.integrable_exp _).mul_const _) (.of_forall fun t => ?_)
    grw [norm_eq_abs, abs_mul, l, mul_assoc, mul_left_comm (exp _), ← exp_add]; exact le_of_eq (by ring_nf)
  · exact integral_pos_of_integrable_nonneg_nonzero (x := σ) (by fun_prop) (int σ) (fun t => mul_nonneg (pos t).le (nonneg _)) (by simp [(pos σ).ne', zero.ne'])
  rw [prof, ← integral_sub_left_eq_self _ volume σ]; simp [mul_comm]

end FormsAsCovers.Cover.Link
