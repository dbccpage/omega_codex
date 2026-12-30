import Gln.GaussianModel.AllRanks.Ample.Tail
import Gln.GaussianModel.AllRanks.Ample.Central
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Tube Real MeasureTheory Matrix
open scoped RealInnerProductSpace
variable {n j j' : ℕ}

section
variable {c : Chain n} {N : Window} {B : AtomicBall n N} {f : FramedBall n N j} {R D t t' ℓ : ℝ} {ξ : Euc (Fin n)}

theorem exists_addr_eq_len_le_of_le {f' : FramedBall n N j'} (m : t' ∈ c.times N.mod) (l : t ≤ t') (h : f.ball = c.ball N t) (h' : f'.ball = c.ball N t') (a) :
    ∃ b, (f'.addr b).1 = (f.addr a).1 ∧ len f' b ≤ len f a := by
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  obtain ⟨e, -, p, u, q⟩ := A.exists_embedding (c.isLowerSet_times _ l m) h
  obtain ⟨e', -, p', u', q'⟩ := A.exists_embedding m h'
  obtain ⟨b, k⟩ := (p' (e a)).2 fun s ne => ((p _).1 ⟨a, rfl⟩ s ne).trans l
  refine ⟨b, by rw [← u, ← u', k], ?_⟩
  have := c.z_nonneg
  simp only [len, ← u, ← u', ← q, ← q', k]; unfold Atoms.quad; split_ifs <;> gcongr

theorem exists_normal (h : ¬f.ball.Spans (N.den ^ 2 * ℓ)) : ∃ ξ : Euc (Fin n), ‖ξ‖ = 1 ∧ ∀ a, len f a ≤ ℓ → ⟪ξ, (f.addr a).1⟫ = 0 := by
  let s := (fun a => (f.addr a).1) '' {a | len f a ≤ ℓ}
  obtain ⟨ξ, m, ne⟩ := (Submodule.span ℝ s)ᗮ.ne_bot_iff.1 fun e => h <| by
    have := Submodule.exists_fun_fin_finrank_span_eq ℝ s
    rw [Submodule.orthogonal_eq_bot_iff.1 e, finrank_top, finrank_euclideanSpace_fin] at this
    obtain ⟨v, m, -, i⟩ := this
    choose a l e using m
    have inj (m) (k : mat a *ᵥ m = 0) : m = 0 := funext <| Fintype.linearIndependent_iff.1 (i.restrict_scalars' ℤ) m <| by
      have : (f.addr (∑ k, m k • a k)).1 = 0 := by rw [FramedBall.addr_fst, FramedBall.coord_eq_smul, fst_comb, k]; simp [← Pi.zero_def]
      simpa only [map_sum, map_zsmul, Prod.fst_sum, Prod.smul_fst, e] using this
    obtain rfl : j = n := f.rank_le.antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective (f := (mat a).mulVecLin) ((injective_iff_map_eq_zero _).2 inj))
    exact ⟨f, rfl, mat a, det_ne_zero_iff.2 inj, fun k => (Q_le_gram f _).trans ((den_mul_len f (a k)).ge.trans (mul_le_mul_of_nonneg_left (l k) (sq_nonneg _)))⟩
  exact ⟨_, norm_smul_inv_norm (𝕜 := ℝ) ne, fun a l => Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (s := s) ⟨a, l, rfl⟩) (Submodule.smul_mem _ _ m)⟩

theorem transverse {f : FramedBall n N n} (H : f.coords.HeightLE R) (l : R ≤ D) (d : (f.ball.move (D ^ (n + 3))).density ≤ D) (hξ : ‖ξ‖ = 1) :
    ∃ a, len f a ≤ 2 * R ^ 2 ∧ 1 ≤ n * (2 * D ^ (n + 2)) * N.den ^ 2 * ⟪ξ, (f.addr a).1⟫ ^ 2 := by
  have one := H.one_le.trans l
  have low (v) : v ⬝ᵥ v ≤ 2 * D ^ (n + 2) * ((f.g *ᵥ v) ⬝ᵥ (f.g *ᵥ v)) := by
    have v0 := dot_nonneg v
    have k := Coord.lower_of_density (f.move (D ^ (n + 3))).proper.posDef one (fun t => by
      have := dot_nonneg t
      grw [FramedBall.move, BallForms.coords_flow, H.toValid.flow_le (one_le_exp (by positivity)), H.upper, l])
      ((AtomicBall.le_density_ball _).trans (AtomicBall.move_ball f _ ▸ d)) v
    have q : quad f.q v ≤ D * (v ⬝ᵥ v) := by simpa using (H.mono l).q_le v
    have e : exp (-2 * D ^ (n + 3)) ≤ (2 * D ^ (n + 3))⁻¹ := by rw [neg_mul, exp_neg]; gcongr; linarith [add_one_le_exp (2 * D ^ (n + 3))]
    grw [BallForms.coords_Q, Q_le_gram, quad_gram_eq] at k
    simp only [FramedBall.move, BallForms.flow, quad_smul] at k
    grw [q, e, mul_add, show D ^ (n + 2) * ((2 * D ^ (n + 3))⁻¹ * (D * (v ⬝ᵥ v))) = v ⬝ᵥ v / 2 by field_simp; ring] at k
    linarith
  obtain ⟨v, e : f.g *ᵥ v = _⟩ := LinearMap.surjective_of_injective (f := f.g.mulVecLin) ((injective_iff_map_eq_zero _).2 fun v (e : _ *ᵥ v = 0) =>
    dotProduct_self_eq_zero.1 (le_antisymm (by simpa [e] using low v) (dot_nonneg v))) ξ.ofLp
  have k := dot_sq_le_dot (ξ.ofLp ᵥ* f.g) v
  have := dot_nonneg (ξ.ofLp ᵥ* f.g)
  grw [low v, ← dotProduct_mulVec _ _ v, e, ← norm_sq_eq_dot, hξ] at k
  have _ne : Nonempty (Fin n) := not_isEmpty_iff.1 fun _ => by simp [Subsingleton.elim ξ 0] at hξ
  obtain ⟨i, m⟩ := Finite.exists_max fun i => (ξ.ofLp ᵥ* f.g) i * (ξ.ofLp ᵥ* f.g) i
  refine ⟨(Pi.single i 1, 0), (len_le ..).trans (by rw [quad_gram_eq]; simpa using H.length_le (Pi.single i 1)), ?_⟩
  have e : (ξ.ofLp ᵥ* f.g) i = N.den * ⟪ξ, (f.addr (Pi.single i 1, 0)).1⟫ := by
    rw [FramedBall.addr_fst, FramedBall.coord_eq_smul, map_smul, real_inner_smul_right, mul_inv_cancel_left₀ (NeZero.ne _), inner_eq_dot]
    exact ((dotProduct_mulVec _ f.g (pt (Pi.single i 1))).trans (by simp)).symm
  grw [dotProduct, Finset.sum_le_sum fun j _ => m j, e] at k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k; linarith

def breadth (ℓ : ℝ) (g : Euc (Fin n) → ℝ) : AtomicBall n N → ℝ := thetaOf fun _ => trunc ℓ fun u _ _ => g u

theorem breadth_ball (g) : breadth ℓ g f.ball = ∑' a, hat (len f a / ℓ) * g (f.addr a).1 := rfl

theorem breadth_nonneg (ξ) (B : AtomicBall n N) : 0 ≤ breadth ℓ (⟪ξ, ·⟫ ^ 2) B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rw [breadth_ball]; exact tsum_nonneg fun _ => mul_nonneg (hat_nonneg _) (sq_nonneg _)

theorem breadth_eq (p : 0 < ℓ) (ξ : Euc (Fin n)) (B : AtomicBall n N) :
    breadth ℓ (⟪ξ, ·⟫ ^ 2) B = ∑ k : Fin n × Fin n, ξ k.1 * ξ k.2 * breadth ℓ (fun u => u k.1 * u k.2) B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simp only [breadth_ball, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun k _ => (finite_trunc p f _).mul_left _]
  simp only [inner_eq_dot, dotProduct, sq, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  exact tsum_congr fun _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem breadth_le (two : 2 ≤ R) (s : N.size ≤ R) (H : Moderate R B) (p : 0 < ℓ) (hξ : ‖ξ‖ = 1) :
    |breadth ℓ (⟪ξ, ·⟫ ^ 2) B| ≤ crowd n R * ((1 + 2 * ℓ) ^ (n + 2) * (2 * ℓ)) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  refine (sum_le_crowd (g := fun a => hat (len f a / ℓ) * ⟪ξ, (f.addr a).1⟫ ^ 2) two s H fun a => ?_).2
  by_cases e : hat (len f a / ℓ) = 0
  · simp [e]; positivity
  have := len_nonneg f a
  grw [abs_mul, abs_of_nonneg (hat_nonneg _), hat_le, abs_pow, abs_real_inner_le_norm, hξ, one_mul, one_mul,
    show ‖(f.addr a).1‖ ^ 2 ≤ len f a from le_add_of_nonneg_left (f.zero_le_quad _)]
  gcongr <;> exact (lt_of_hat p e).le

variable (n) in
def reach : ℕ := (AtomicBall.exists_shapeLE n).choose + 2

theorem Mid.heightLE (h : Mid R c N t) (s : (c.ball N t).Spans R) : (c.ball N t).HeightLE (R ^ reach n) :=
  (((AtomicBall.exists_shapeLE n).choose_spec N _ R h.two (.inl ⟨h.spaced, s⟩)).mono (pow_le h.two _ _ (Nat.le_add_right ..))).heightLE fun v => by
    rw [Entry.q'_ball]
    exact (quad_le_trace (blur_nonneg c t) v).trans (mul_le_mul_of_nonneg_right ((sqrt_le_iff.1 h.radius).2.trans (pow_le h.two _ _ (Nat.le_add_left ..))) (dot_nonneg v))
end

variable {ι P : Type} [Places n P]

structure Cutoff (R : ι → ℝ) (N : ι → Window) (m W w : ι → ℝ) (y : ι → P → ℝ) : Prop where
  bounded : Bounded R w
  two (i) : 2 ≤ w i
  size (i) : (N i).size ≤ w i
  ord : Ord R (fun _ => majorant) y
  mem {i p t} : t < y i p → t ∈ (chain p).times (N i).mod
  moderate {i p t} : t < y i p → Moderate (w i) ((chain p).ball (N i) t)
  radius {i p t} : t < y i p → spread (chain p) t ≤ W i
  late {i p t} : t ∈ (chain p).times (N i).mod → Moderate (m i) ((chain p).ball (N i) t) → t ≤ y i p

variable {S : Regime ι P} {N : ι → Window} {R m W w r ℓ : ι → ℝ} {y g : ι → P → ℝ}

theorem Cutoff.transverse (h : Cutoff R N m W w y) (hr : Bounded R r) : ∃ b : ι → ℝ, Bounded R b ∧ (∀ i, 0 ≤ b i) ∧ ∀ i p t, Mid (r i) (chain p) (N i) t →
    t + b i * z p < y i p → ∀ ℓ ≥ 2 * (r i ^ reach n) ^ 2, ∀ ξ : Euc (Fin n), ‖ξ‖ = 1 → ∀ t' ∈ Set.Ioo t (y i p), 1 ≤ b i * breadth ℓ (⟪ξ, ·⟫ ^ 2) ((chain p).ball (N i) t') := by
  obtain ⟨v, hv, v1, V⟩ := ((AuxOrderCondition.le hr).and (.le h.bounded)).out
  obtain ⟨D, hD, D1, K⟩ := ((AuxOrderCondition.le (hr.pow (reach n))).and (.le ((hv.pow n).mul (((hv.pow 5).pow (reach n)).pow n)))).out
  obtain ⟨b, hb, b1, B⟩ := (((AuxOrderCondition.le (hv.mul hv)).and (.le (hD.pow (n + 3)))).and (.le (b := fun i => n * (2 * D i ^ (n + 2)) * v i ^ 2) (by fun_prop))).out
  refine ⟨b, hb, fun i => zero_le_one.trans (b1 i), fun i p t c l ℓ hl ξ hξ t' m => ?_⟩
  have z0 := (chain p).z_nonneg
  have := c.two
  have := D1 i
  have := v1 i
  have := b1 i
  have c' := c.mono (V i).1
  have mod {a} (k : a ≤ b i) := And.intro (h.mem (i := i) (p := p) (t := t + z p * a) (by nlinarith))
    (moderate_mono (h.moderate (i := i) (p := p) (t := t + z p * a) (by nlinarith)) (by linarith [h.two i]) (V i).2)
  have s := c.late.resolve_right fun s => by
    have e : z p ≠ 0 := fun e => by norm_num [spread_of_sharp e] at s
    have k := (mod (B i).1.1).2.1
    rw [Entry.q'_ball, ← spread, spread_eq _ _ t, add_sub_cancel_left, mul_div_cancel_left₀ _ e] at k
    have := spread_nonneg (chain p) t
    grw [(V i).1] at s; grw [← add_one_le_exp] at k; nlinarith
  obtain ⟨f, e, H⟩ := c.heightLE s
  have le : t ≤ t + z p * D i ^ (n + 3) := le_add_of_nonneg_right (by positivity)
  obtain ⟨u, k⟩ := mod (B i).1.2
  obtain ⟨a, a1, a2⟩ := Inner.transverse H (K i).1 (by
    rw [e, move_ball_eq]
    exact (((c'.mid_pow_five_of_le_of_moderate le u k).heightLE (((precedes u le).spans s).mono ((V i).1.trans (le_pow c'.two 5)))).shapeLE.density_le ((h.size i).trans (V i).2)).trans (K i).2) hξ
  obtain ⟨j, f', e'⟩ := ((chain p).ball (N i) t').exists_frame
  obtain ⟨a', x, l⟩ := exists_addr_eq_len_le_of_le (h.mem m.2) m.1.le e e' a
  grw [c'.den, (B i).2] at a2
  grw [← e', breadth_ball, ← (finite_trunc (lt_of_lt_of_le (by positivity) hl) f' _).le_tsum a' fun _ _ => mul_nonneg (hat_nonneg _) (sq_nonneg _),
    hat_div_one (len_nonneg ..) (by linarith), x, one_mul]
  exact a2

theorem Recorded.exists_window (H : Recorded S N (fun i => 2 * ℓ i) y) (h : Cutoff S.R N m W w y) (F : S.Fibre z) (hr : Bounded S.R r) (hl : Bounded S.R ℓ)
    (l1 : ∀ i, 1 ≤ ℓ i) (large : ∀ i, 2 * (r i ^ reach n) ^ 2 ≤ ℓ i) (hg : S.Thin g) (g0 : ∀ i p, 0 < g i p)
    (thin : ∀ i p, ¬((chain p).ball (N i) (y i p - g i p)).Spans ((N i).den ^ 2 * (2 * ℓ i))) :
    ∃ V, S.Mem V ∧ (∀ i p, 0 ≤ V i p) ∧ ∀ i p t, Mid (r i) (chain p) (N i) t → y i p - t ≤ V i p := by
  have _ne : NeZero n := ⟨(chain (Divisors.nonempty P).some).dim_ne_zero⟩
  have l0 (i) := one_pos.trans_le (l1 i)
  have K {ω} (hω : SmoothAddr S.R ω) (e : ∀ i, ω i 0 = 0) : (∀ i p, IntegrableOn (fun t => breadth (ℓ i) (ω i) ((chain p).ball (N i) t)) (Set.Iic (y i p))) ∧
      S.Regular fun i p => ∫ t in Set.Iic (y i p), breadth (ℓ i) (ω i) ((chain p).ball (N i) t) := by
    obtain ⟨u, hu, -, k⟩ := H.half (F := fun i _ => trunc (ℓ i) fun u _ _ => ω i u) (fun _ => hω.trunc (.inv_of_le one_pos l1)) fun i _ _ _ _ k => lt_of_hat (l0 i) (left_ne_zero_of_mul k)
    have z (i) : trunc (ℓ i) (fun u _ _ => ω i u) 0 0 0 = 0 := by simp [trunc, e]
    simp only [z, sub_zero] at k
    exact ⟨fun i p => (k i p).1, hu.congr fun i p => (k i p).2.symm⟩
  have U (k : ι → Fin n × Fin n) := K (ω := fun i u => u (k i).1 * u (k i).2) (fun _ _ _ _ _ _ _ a => (Alg.Mem.select a.addr fun i => (k i).1).mul (.select a.addr fun i => (k i).2)) (by simp)
  let G (i) (ξ : Metric.sphere (0 : Euc (Fin n)) 1) (p : P) (t) := breadth (ℓ i) (⟪ξ.1, ·⟫ ^ 2) ((chain p).ball (N i) t)
  have I (i ξ p) : IntegrableOn (G i ξ p) (Set.Iic (y i p)) := by
    simpa only [G, breadth_eq (l0 i), IntegrableOn] using integrable_finsetSum .univ fun k _ => ((U fun _ => k).1 i p).const_mul (ξ.1 k.1 * ξ.1 k.2)
  have split (i ξ p) {t} (l : t ≤ y i p) := intervalIntegral.integral_Iic_sub_Iic ((I i ξ p).mono_set (Set.Iic_subset_Iic.2 l)) (I i ξ p)
  have pos (i ξ p t) : 0 ≤ ∫ t in Set.Iic t, G i ξ p t := integral_nonneg fun _ => breadth_nonneg ..
  have _ne : Nonempty (Metric.sphere (0 : Euc (Fin n)) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have L (i p) := isGLB_ciInf ⟨0, Set.forall_mem_range.2 (pos i · p (y i p))⟩
  have up : S.Up fun i p => -⨅ ξ, ∫ t in Set.Iic (y i p), G i ξ p t := by
    refine ((Regime.UpAll.sum (F := fun i (k : Fin n × Fin n) (ξ : Metric.sphere (0 : Euc (Fin n)) 1) p =>
      ξ.1 k.1 * ξ.1 k.2 * -∫ t in Set.Iic (y i p), breadth (ℓ i) (fun u => u k.1 * u k.2) ((chain p).ball (N i) t)) (.const _) fun k =>
      (U k).2.neg.all (.const 1) fun i ξ => ?_).congr (G := fun i ξ p => -∫ t in Set.Iic (y i p), G i ξ p t) fun i ξ p => ?_).isLUB fun i p => by
      simpa only [Set.neg_range] using (L i p).neg
    · have k (j) : |ξ.1 j| ≤ 1 := (PiLp.norm_apply_le ξ.1 j).trans (by simp)
      grw [abs_mul, k, k, one_mul]
    · simp only [G, breadth_eq (l0 i)]
      rw [integral_finsetSum _ fun k _ => ((U fun _ => k).1 i p).const_mul _]; simp [integral_const_mul]
  have hw := h.bounded
  obtain ⟨b, hb, b0, B⟩ := h.transverse hr
  have low (i p) := Real.iInf_nonneg (pos i · p (y i p))
  refine ⟨_, ((up.mem ((hg.smul (b := fun i => crowd n (w i) * ((1 + 2 * ℓ i) ^ (n + 2) * (2 * ℓ i))) (by fun_prop)).le fun i p => ?_)).neg.add F.mem).smul hb,
    fun i p => mul_nonneg (b0 i) (by linarith [low i p, F.nonneg p]), fun i p t c => ?_⟩
  · have lt := sub_lt_self (y i p) (g0 i p)
    obtain ⟨j, f, e⟩ := ((chain p).ball (N i) (y i p - g i p)).exists_frame
    obtain ⟨ξ, hξ, k⟩ := exists_normal (e ▸ thin i p)
    have s := split i ⟨ξ, by simpa⟩ p lt.le
    rw [setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic (y i p - g i p)), sub_zero] at s
    · rw [abs_neg, abs_of_nonneg (low i p)]
      exact ((L i p).1 ⟨_, s⟩).trans ((le_abs_self _).trans ((abs_integral_le lt.le fun t m => breadth_le (h.two i) (h.size i) (h.moderate m.2) (l0 i) hξ).trans_eq (by rw [sub_sub_cancel])))
    intro t l
    obtain ⟨j, f', e'⟩ := ((chain p).ball (N i) t).exists_frame
    simp only [G, ← e', breadth_ball]
    refine (tsum_congr fun a => mul_eq_zero.2 (or_iff_not_imp_left.2 fun ne => ?_)).trans tsum_zero
    obtain ⟨b, u, v⟩ := exists_addr_eq_len_le_of_le (h.mem lt) l e' e a
    rw [← u, k b (v.trans (lt_of_hat (l0 i) ne).le)]; simp
  have z0 := mul_nonneg (b0 i) (F.nonneg p)
  rcases le_or_gt (y i p) (t + b i * z p) with l | l
  · linarith [mul_nonneg (b0 i) (low i p)]
  rw [neg_neg, mul_add, mul_iInf_of_nonneg (b0 i)]
  have le : t ≤ y i p := by linarith
  refine le_add_of_le_of_nonneg (le_ciInf fun ξ => ?_) z0
  have := intervalIntegral.integral_mono_on_of_le_Ioo le intervalIntegrable_const
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le le).2 ((I i ξ p).mono_set Set.Ioc_subset_Iic_self)).const_mul (b i)) (B i p t c l _ (large i) ξ (by simp))
  rw [intervalIntegral.integral_const_mul, ← split i ξ p le, integral_one] at this
  linarith [mul_nonneg (b0 i) (pos i ξ p t)]
end Grand.Ample.Inner
