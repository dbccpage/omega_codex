import Gln.GaussianModel.AllRanks.Ample.Scales
import Gln.GaussianModel.AllRanks.Ample.Mass
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.Integrals
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real MeasureTheory
open Set hiding Bounded
open scoped SchwartzMap
variable {n C : ℕ}

section
variable {c : Chain n} {M M' : ℕ} [NeZero M] [NeZero M'] {g g' : ℝ → ℝ} {a T τ : ℝ}

theorem hasTotal_of_ne (h : HasTotal g a T) (τ) (e : ∀ t ≠ τ, g t = g' t) : HasTotal g' a T :=
  have k : (fun t => g t - a * (Iic 0).indicator 1 t) =ᵐ[volume] fun t => g' t - a * (Iic 0).indicator 1 t := (Measure.ae_ne volume τ).mono fun t l => by simp only [e t l]
  ⟨h.1.congr k, (integral_congr_ae k).symm.trans h.2⟩

theorem hasTotal_Iic (i : IntegrableOn (fun t => g t - a) (Iic τ)) : HasTotal ((Iic τ).indicator g) a (a * τ + ∫ t in Iic τ, g t - a) :=
  (((hasTotal_step τ).mul a).add (hasTotal_integral (i.integrable_indicator measurableSet_Iic))).congr
    (fun t => by by_cases l : t ≤ τ <;> simp [l]) (by simp) (by rw [integral_indicator measurableSet_Iic])

theorem hasTotal_of_timeChange (h : HasTotal ((c.times M').indicator fun t => c.speed M' M t * g (c.modulusChangeTime M' M t)) a T) : HasTotal ((c.times M).indicator g) a T := by
  obtain ⟨τ, m⟩ := c.nonempty_times M'
  obtain ⟨i, e⟩ := c.modulusChangeTime_eq_integral M' M m
  let f (t) := g t - a * (Iic (c.modulusChangeTime M' M τ)).indicator 1 t
  obtain ⟨u, v⟩ : HasTotal ((c.times M').indicator fun t => c.speed M' M t * f (c.modulusChangeTime M' M t)) 0 (T - a * c.modulusChangeTime M' M τ) :=
    (h.sub ((hasTotal_Iic i).mul a)).congr (fun t => by
      by_cases k : t ∈ c.times M'
      · by_cases l : t ≤ τ <;> simp [f, k, l, (c.strictMonoOn_timeChange M' M).le_iff_le k m]; ring
      · simp [k, show ¬t ≤ τ from fun l => k (c.isLowerSet_times _ l m)]) (by simp) (by rw [e, one_mul])
  simp only [zero_mul, sub_zero] at u v
  rw [integrable_indicator_iff (c.isOpen_times _).measurableSet, ← c.integrableOn_times_iff] at u
  rw [integral_indicator (c.isOpen_times _).measurableSet, ← c.integral_times, ← integral_indicator (c.isOpen_times _).measurableSet] at v
  refine ((hasTotal_integral (u.integrable_indicator (c.isOpen_times _).measurableSet)).add ((hasTotal_step (c.modulusChangeTime M' M τ)).mul a)).congr (fun t => ?_) (by simp) (by linarith)
  by_cases k : t ∈ c.times M
  · simp [f, k]
  · simp [k, show ¬t ≤ _ from fun l => k (c.isLowerSet_times _ l (c.timeChange_mem_times M' M m))]

theorem exists_measurable_timeChange (c : Chain n) (M M' : ℕ) [NeZero M] [NeZero M'] : ∃ f : ℝ → ℝ, Measurable f ∧ ∀ t ∈ c.times M, f t = c.modulusChangeTime M M' t := by
  obtain ⟨f, m, e⟩ := (MeasurableEmbedding.subtype_coe (c.isOpen_times M).measurableSet).exists_measurable_extend
    (have := (c.isLowerSet_times M).ordConnected; (c.strictMonoOn_timeChange M M').monotoneOn.monotone.measurable) fun _ => inferInstance
  exact ⟨f, m, fun t k => congrFun e ⟨t, k⟩⟩
end

variable {ι P : Type} [Places n P] {R ε m W w ℓ η a r ρ b : ι → ℝ} {N N' : ι → Window} {y V : ι → P → ℝ} {F : ∀ i, (N i).Cell n → Profile n}
  {χ : ∀ i, AtomicBall n (N i) → ℝ}

def Tail (C : ℕ) (W ℓ η : ℝ) (F : Profile n) : Prop :=
  ∀ u b q, 0 ≤ b → q.PosSemidef → √q.trace ≤ W → ℓ ≤ b + ‖u‖ ^ 2 → (1 + (b + ‖u‖ ^ 2)) ^ (n + 2 * C + 4) * |F u b q| ≤ η

theorem Cutoff.transfer (h : Cutoff R N' m W w y) (E : ∀ p : P, Estimates (chain p) C (majorant p)) (fine : ∀ i, Finer (N i) (N' i)) (hF : SmoothCells R F)
    (l1 : ∀ i, 1 ≤ ℓ i) (η0 : ∀ i, 0 ≤ η i) (tail : ∀ i a, Tail C (W i) (ℓ i) (η i) (F i a)) : ∃ b : ι → ℝ, Bounded R b ∧
    ∀ i p (ξ ξ' : ℝ → ℝ) {M a T}, Measurable ξ' → (∀ t < y i p, ξ ((chain p).modulusChangeTime (N' i).mod (N i).mod t) = ξ' t ∧ |ξ' t| ≤ M) →
      (∀ t ∈ (chain p).times (N' i).mod, y i p < t → ξ ((chain p).modulusChangeTime (N' i).mod (N i).mod t) = 0) →
      HasTotal ((Iic (y i p)).indicator fun t => ξ' t * thetaOf (fun a => trunc (ℓ i) (F i ((fine i).cell a))) ((chain p).ball (N' i) t)) a T →
      ∃ e, HasTotal (((chain p).times (N i).mod).indicator fun t => ξ t * thetaOf (F i) ((chain p).ball (N i) t)) a (T + e) ∧ |e| ≤ M * b i * (η i * majorant p) := by
  have hw := h.bounded
  refine ⟨fun i => crowd n (w i) * (5 * (w i ^ (C + 1)) ^ 2) * π, by fun_prop, fun i p ξ ξ' M a T meas u v H => ?_⟩
  have s : SmoothCells R fun i a => F i ((fine i).cell a) := fun a => hF fun i => (fine i).cell (a i)
  have s' : SmoothCells R fun i a => trunc (ℓ i) (F i ((fine i).cell a)) := fun a => (s a).trunc (.inv_of_le one_pos l1)
  have M0 := (abs_nonneg _).trans (u _ (sub_one_lt _)).2
  obtain ⟨I, l⟩ := integral_le_of_cauchy (majorant_pos p) (K := M * (crowd n (w i) * (5 * (w i ^ (C + 1)) ^ 2 * η i)))
    (m := (meas.fun_mul ((measurable_ball (s.measurable i) (chain p)).fun_sub (measurable_ball (s'.measurable i) (chain p)))).indicator (measurableSet_Iio (a := y i p))) fun t => by
    by_cases l : t < y i p
    · rw [indicator_of_mem (mem_Iio.2 l), indicator_of_mem (h.mem l), indicator_of_mem (h.mem l), abs_mul, mul_assoc M]
      exact mul_le_mul (u t l).2 (tail_le (E p) (h.two i) (h.size i) (h.mem l) (h.moderate l) (one_pos.trans_le (l1 i)) (η0 i)
        fun a u b k => tail i _ u b _ k (blur_nonneg ..) (h.radius l)) (abs_nonneg _) M0
    · have := h.two i
      have := η0 i
      rw [indicator_of_notMem (mem_Iio.not.2 l), abs_zero]; positivity
  refine ⟨_, hasTotal_of_timeChange (M' := (N' i).mod) (hasTotal_of_ne ((H.add (hasTotal_integral I)).congr (fun _ => rfl) (add_zero a) rfl) (y i p) fun t ne => ?_), l.trans_eq (by ring)⟩
  rcases ne.lt_or_gt with l | l
  · obtain ⟨j, f, e, e'⟩ := (fine i).exists_frame (h.mem l)
    have : thetaOf (fun a => F i ((fine i).cell a)) f.ball = _ * thetaOf (F i) ((fine i).frame f).ball := (fine i).theta f fun x b => F i x.2 x.1 b f.q'
    simp only [indicator_of_mem, mem_Iio, mem_Iic, l, l.le, h.mem l, (u t l).1, (fine i).speed (h.mem l), ← e, ← e', this, AtomicBall.tors_ball]; ring
  · by_cases k : t ∈ (chain p).times (N' i).mod <;> simp [k, l, l.le, v]

structure Integrates (χ : ∀ i, AtomicBall n (N i) → ℝ) (F : ∀ i, (N i).Cell n → Profile n) (N' : ι → Window) (ε b : ι → ℝ) (y V e u : ι → P → ℝ) : Prop where
  total (i p) : (∀ t ≤ y i p - V i p, χ i ((chain p).ball (N i) ((chain p).modulusChangeTime (N' i).mod (N i).mod t)) = χ i 0) →
    Converges (chain p) (N i) (fun B => χ i B * thetaOf (F i) B) ∧ |u i p - (chain p).total (N i) fun B => χ i B * thetaOf (F i) B| ≤ b i * (ε i * majorant p)
  upto (i p) : ∀ t ∈ (chain p).times (N' i).mod, y i p - t ∈ Icc 0 (V i p) → ∃ T, |u i p - χ i 0 * T| ≤ b i * e i p ∧
    HasTotal ((Iic ((chain p).modulusChangeTime (N' i).mod (N i).mod t)).indicator fun t => thetaOf (F i) ((chain p).ball (N i) t)) (F i 0 0 0 0) T

theorem exists_core (T : Tolerance n R ε) (E : ∀ p : P, Estimates (chain p) C (majorant p)) (hχ : Basic R N χ) (N₀ : Window) {ψ : 𝓢(Euc (Fin n), ℝ)}
    (ψ0 : ∀ u, 0 ≤ ψ u) (ψ1 : 0 < ψ 0) (hr : Bounded R r) (hF : SmoothCells R F) (hρ : Bounded R ρ) (hb : Bounded R b)
    (decay : ∀ i a, Decay (n + 2 * C + 4) (ρ i) (b i * ε i) (F i a)) :
    ∃ (N' : ι → Window) (m W w ℓ : ι → ℝ) (y Ψ : ι → P → ℝ), (∀ i, Finer (N i) (N' i)) ∧ (∀ i, N₀.mod ∣ (N' i).mod) ∧ Cutoff R N' m W w y ∧ Averages R N' ψ m y Ψ ∧
      Bounded R ℓ ∧ (∀ i, r i ≤ m i ∧ r i ≤ ℓ i ∧ 1 ≤ ℓ i) ∧ ∀ g g0 hg, let S := T.thinStandardScales (g := g) g0 hg y Ψ
      Recorded S N' (fun i => 2 * ℓ i) y ∧ ∀ V, S.Mem V → (∀ i p, 0 < V i p) → ∃ u b, S.Regular u ∧ Ord R (fun _ => majorant) u ∧ Bounded R b ∧ Integrates χ F N' ε b y V S.e u := by
  obtain ⟨m₀, hm₀, m0, mod⟩ := hχ.moderate
  obtain ⟨m, hm, m1, ml⟩ := ((AuxOrderCondition.le hr).and ((AuxOrderCondition.le hm₀).and ((AuxOrderCondition.le hρ).and (.le hb)))).out
  obtain ⟨ℓ₀, hl₀, mem⟩ := weight_mem hχ.weight hχ.size
  obtain ⟨ℓ, hl, l1, ll⟩ := ((AuxOrderCondition.le hr).and ((AuxOrderCondition.le hl₀).and (.le (b := fun i => m i * (1 + m i * exp (4 * C + 18)) ^ 4) (by fun_prop)))).out
  obtain ⟨N', w, y, Ψ, fine, base, h, av, rec⟩ := exists_recorded T E hχ.size N₀ ψ0 ψ1 hm m1 ((Bounded.const 2).mul hl)
  refine ⟨N', m, _, w, ℓ, y, Ψ, fine, base, h, av, hl, fun i => ⟨(ml i).1, (ll i).1, l1 i⟩, fun g g0 hg => ⟨rec g g0 hg, fun V hV V0 => ?_⟩⟩
  let S := T.thinStandardScales g0 hg y Ψ
  obtain ⟨c, hc, transfer⟩ := h.transfer (η := fun i => m i * ε i) E fine hF l1 (fun i => by nlinarith [m1 i, T.pos i]) fun i a u b q b0 psd l k =>
    (decay i a u b q b0 psd (by have := m1 i; grw [(ml i).2.2.1, l, (ll i).2.2, k])).trans (mul_le_mul_of_nonneg_right (ml i).2.2.2 (T.pos i).le)
  have ha : Bounded R fun i => χ i 0 :=
    let ⟨_, _, _, h, e⟩ := weight_early hχ.weight (chain (Divisors.nonempty P).some).dim_ne_zero; h.congr fun i => (e i _ (early_zero _)).symm
  let Θ (i) (p : P) (t) := thetaOf (fun a => trunc (ℓ i) (F i ((fine i).cell a))) ((chain p).ball (N' i) t)
  have s : SmoothCells R fun i a => trunc (ℓ i) (F i ((fine i).cell a)) := fun a => (hF fun i => (fine i).cell (a i)).trunc (.inv_of_le one_pos l1)
  have supp (i a u b q) (k : trunc (ℓ i) (F i ((fine i).cell a)) u b q ≠ 0) := lt_of_hat (one_pos.trans_le (l1 i)) (left_ne_zero_of_mul k)
  have ex (i) (p : P) : ∃ ξ : ℝ → ℝ, Measurable ξ ∧ ∀ t < y i p, χ i ((chain p).ball (N i) ((chain p).modulusChangeTime (N' i).mod (N i).mod t)) = ξ t := by
    obtain ⟨f, m, e⟩ := exists_measurable_timeChange (chain p) (N' i).mod (N i).mod
    exact ⟨_, (measurable_ball (weight_measurable hχ.weight i) (chain p)).comp m, fun t l => by simp [e t (h.mem l), Chain.timeChange_mem_times _ _ _ (h.mem l)]⟩
  choose ξ meas eξ using ex
  obtain ⟨A, record, I⟩ := (rec g g0 hg).alg hV fun i p => (V0 i p).le
  have Aξ : A.Mem fun i x => ξ i x.1 (y i x.1 + x.2) := (mem fine (record.mono fun i => by linarith [(ll i).2.1, l1 i])
    fun i x m => (fine i).exists_frame (h.mem (add_lt_of_neg_right _ m.2))).congr fun i x m => eξ _ _ _ (add_lt_of_neg_right _ m.2)
  have AΘ : A.Mem fun i x => Θ i x.1 (y i x.1 + x.2) := record.theta s supp
  let G (i p t) := (ξ i p t - χ i 0) * ((chain p).times (N' i).mod).indicator (Θ i p) t
  have AG : A.Mem fun i x => G i x.1 (y i x.1 + x.2) := (Aξ.sub (.const ha)).mul (AΘ.congr fun i x m => (indicator_of_mem (h.mem (add_lt_of_neg_right _ m.2)) _).symm)
  have mG (i p) : Measurable (G i p) := ((meas i p).sub_const _).mul (measurable_ball (s.measurable i) _)
  have hG : S.Mem fun i p => ∫ t in y i p - V i p..y i p, G i p t := (I _ AG fun i p => (mG i p).comp (measurable_const_add (y i p))).congr fun i p => by
    simpa only [add_zero, ← sub_eq_add_neg] using intervalIntegral.integral_comp_add_left (a := -V i p) (b := 0) (G i p) (y i p)
  obtain ⟨u, hu, ou, U⟩ := (rec g g0 hg).half s supp
  have zero (i) : trunc (ℓ i) (F i ((fine i).cell 0)) 0 0 0 = F i 0 0 0 0 := by simp [trunc]
  simp only [zero] at U
  have h0 : Bounded R fun i => F i 0 0 0 0 := by
    obtain ⟨b, hb, -, k⟩ := (hF 0 (u := 0) (q := 0) ⟨fun _ => A.zero, A.zero, fun _ _ => A.zero, fun _ _ _ => le_rfl, fun _ _ _ => .zero⟩).bdd.out
    obtain ⟨p⟩ := Divisors.nonempty P
    exact hb.of_abs_le fun i => k i (p, -V i p / 2) ⟨by dsimp only; linarith [V0 i p], by dsimp only; linarith [V0 i p]⟩
  obtain ⟨M, hM, M1, K⟩ := (((Aξ.bdd.and (AΘ.sub (.const h0)).bdd).and (AG.bdd.and (.le ha.abs))).and (.le h0.abs)).out
  choose K K' using K
  have win {i p t} (m : t ∈ Ioo (y i p - V i p) (y i p)) : |ξ i p t| ≤ M i ∧ |Θ i p t - F i 0 0 0 0| ≤ M i ∧ |G i p t - 0| ≤ M i := by
    have k : (p, t - y i p) ∈ window V i := ⟨by dsimp only; linarith [m.1], sub_neg.2 m.2⟩
    simpa only [add_sub_cancel, sub_zero] using And.intro ((K i).1.1 _ k) (And.intro ((K i).1.2 _ k) ((K i).2.1 _ k))
  have small := ((Ord.refl (R := R) S.εh_nonneg).smul hm).smul (hM.mul hc)
  obtain ⟨b, hb, -, B⟩ := (small.and ((hG.2.abs.add (((hV.2.add hV.2).smul hM).smul hM)).add ((S.thin_of_small small).smul hM))).out
  refine ⟨_, b, ((((rec g g0 hg).regular.smul h0).add hu).smul ha).add hG.1, (((h.ord.smul h0).add ou).smul ha).add (hG.2.trans S.e_le), hb, fun i p e => ?_, fun i p t k l => ?_⟩
  · have le := sub_le_self (y i p) (V0 i p).le
    obtain ⟨d, H, l⟩ := transfer i p (fun t => χ i ((chain p).ball (N i) t)) (ξ i p) (M := M i) (meas i p)
      (fun t l => ⟨eξ i p t l, (le_or_gt t _).elim (fun k => by rw [← eξ i p t l, e t k]; exact (K i).2.2) fun k => (win ⟨k, l⟩).1⟩)
      (fun t k l => of_not_not fun ne => l.not_ge (h.late k (moderate_mono (((fine i).moderate_iff k (m0 i)).1 (mod i _ ne)) (m0 i) (ml i).2.1)))
      (hasTotal_of_ne (((hasTotal_Iic (U i p).1).mul (χ i 0)).add (hasTotal_integral
        ((intervalIntegrable_of_le le (mG i p) fun t m => (win m).2.2).1.integrable_indicator measurableSet_Ioc))) (y i p) fun t ne => by
        rcases ne.lt_or_gt with l | l
        swap; · simp [l.not_ge]
        rcases le_or_gt t (y i p - V i p) with k | k
        · simp [l.le, k.not_gt, ← eξ i p t l, e t k]
        · simp [l.le, k, G, Θ, h.mem l]; ring)
    rw [(U i p).2, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le le] at H
    have z (t : ℝ) : (Iic 0).indicator (fun _ => χ i 0 * thetaOf (F i) 0) t = (χ i 0 * F i 0 0 0 0 + 0) * (Iic 0).indicator 1 t := by
      by_cases l : t ≤ 0 <;> simp [l, thetaOf, theta_zero]
    simp only [Converges, Chain.total, z]
    exact ⟨H.1, by rw [H.2, sub_add_cancel_left, abs_neg]; linarith [(abs_le.1 ((B i).1 p)).2]⟩
  have le := sub_nonneg.1 l.1
  have mono {r} (m : r ∈ _) := ((chain p).strictMonoOn_timeChange (N' i).mod (N i).mod).le_iff_le m k
  have I := (U i p).1.mono_set (Iic_subset_Iic.2 le)
  obtain ⟨d, H, ld⟩ := transfer i p ((Iic ((chain p).modulusChangeTime (N' i).mod (N i).mod t)).indicator 1) ((Iic t).indicator 1) (M := M i) (measurable_one.indicator measurableSet_Iic)
    (fun r l => by by_cases k : r ≤ t <;> simp [mono (h.mem l), k] <;> linarith [M1 i]) (fun r m l => indicator_of_notMem (fun k => by linarith [(mono m).1 k]) _)
    ((hasTotal_Iic I).congr (fun r => by by_cases k : r ≤ t <;> [simp [k, k.trans le]; simp [indicator_apply, k]]) rfl rfl)
  refine ⟨_, le_trans ?_ ((le_abs_self _).trans ((B i).2 p)), H.congr (fun r => ?_) rfl rfl⟩
  · have x := abs_integral_le le fun r m => (win ⟨by linarith [m.1, l.2], m.2⟩).2.1
    rw [← intervalIntegral.integral_Iic_sub_Iic I (U i p).1, (U i p).2] at x
    have := M1 i
    calc _ = |(∫ t in y i p - V i p..y i p, G i p t) + χ i 0 * ((u i p - ∫ r in Iic t, Θ i p r - F i 0 0 0 0) + F i 0 0 0 0 * (y i p - t)) + χ i 0 * -d| := by
          congr 1; simp only [Θ]; ring
      _ ≤ _ := by
        have := l.1
        grw [abs_add_three, abs_mul, abs_mul, abs_neg, (K i).2.2, abs_add_le, x, abs_mul, abs_of_nonneg l.1, K' i, ld, l.2]; linarith
  · by_cases l : r ≤ (chain p).modulusChangeTime (N' i).mod (N i).mod t
    exacts [by simp [l, (chain p).isLowerSet_times _ l (Chain.timeChange_mem_times _ _ _ k)], by simp [l]]
end Grand.Ample.Inner
