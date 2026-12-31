import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.ExtensionFiltration
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Seesaw
open Shtuka₂ FiniteCoverTheory.Flags Filter Av Fibre

variable {I : Index} {G : Type} [Group G] [Finite G] {W : Ground G} {R A : FinAb I} {Ω Ω' : Space I}

structure Twisted (L : Laws W) (S : I → Finset ℕ) (A : FinAb I) where
  marks : Marks W A
  twist : Weights W I
  marked : marks.IsSupportedAtGoodPrimes L S
  zero : ∀ᶠ i in I.𝒰, ∀ v : ℕ × G, v.1 ∉ S i → twist.val i v = 0
  chart : ∀ᶠ i in I.𝒰, ∀ v, IsChartFlag W.toSystem (marks.flag i v)

theorem le_of_sq_lt {x : I → ℝ} {a η : I.K} (h : I.IsTameRepresentative (fun i => x i ^ 2 / I.U i) a) (pos : 0 < η) (lt : a < η ^ 2) :
    ∀ᶠ i in I.𝒰, x i ≤ η.out i * √(I.U i) := by
  filter_upwards [h.eventually_lt (η.is_out.pow 2) lt, η.out_pos pos] with i lt pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (I.U_pos i).le]
  exact ((div_lt_iff₀ (I.U_pos i)).1 lt).le

theorem pair_one {φ : Fibre I} {V : φ.Flag A} (h : V.IsState) (b : I.K) : V.pair (φ.one A b) = b * V.pair (φ.one A 1) := by
  simpa [V.pair_comm (φ.one A b)] using (Flag.isState_one 0).pair_add_one h b

namespace Twisted
variable {L : Laws W} {S : I → Finset ℕ} (C : Twisted L S A) (f : ∀ i, ℕ → R i →+ A i)

def flag (i : I) (v : ℕ × G) : W.Flag (A i) := (C.marks.flag i v + W.whole _ (C.twist.val i v))

theorem flag_eq : C.flag = fun i v => (C.marks.flag i v + ((C.twist.val i v : ℝ) • W.whole (A i) (- -1))) := by
  funext i v; simp [flag, W.dil_whole _ (C.twist.nonneg i v)]

theorem isTame : Heights.IsTame A.toSpace C.flag :=
  C.flag_eq ▸ C.marks.isTame.isTame_add (C.twist.isTame (Fibre.is_one I.is_one.neg))

theorem markedAt : ∀ᶠ i in I.𝒰, MarkedAt W.Split L.Good (S i) (C.flag i) := (C.marked.and C.zero).mono fun i h =>
  ⟨h.1.good, fun v k => by simp [flag, h.1.zero v k, h.2 v k], (C.isTame.isMarking i).unsplit⟩

theorem translateAverage_flag : ∀ᶠ i in I.𝒰, ∀ ξ σ, translateAverage (C.flag i) (Real.exp ξ) σ =
    (translateAverage (C.marks.flag i) (Real.exp ξ) σ + W.whole _ (mass (C.twist.val i))) :=
  C.chart.mono fun i h ξ => translateAverage_whole (C.marks.isMarking i) (C.twist.isMarking i) h (Real.exp_pos ξ)

theorem is_twist (φ : Fibre I) (Ω : Space I) : (φ.one Ω (-C.twist.total)).RepresentsFlag fun i => (φ.S i).whole _ (mass (C.twist.val i)) := by
  simpa only [neg_neg] using Fibre.is_one (φ := φ) (Ω := Ω) C.twist.is_total.neg

theorem av_flag_add_one_is_av : ((C.marks.av 0).flag + (W.generic I).one A (-C.twist.total)).RepresentsFlag fun i => av (C.flag i) :=
  ((C.marks.av_is_translateAverage 0).add (C.is_twist _ _)).congr (C.translateAverage_flag.mono fun i h => by simpa using (h 0 1).symm)

@[simps] def gated : Twisted L S (R.prod A) where
  marks := extend (C.twist.twist R) C.marks f
  twist := C.twist
  marked := (C.marked.and C.zero).mono fun i h =>
    ⟨h.1.good, fun v k => by simp [h.1.zero v k, h.2 v k], (Marks.isMarking _ i).unsplit⟩
  zero := C.zero
  chart := C.chart.mono fun i h v => by
    rw [extend_flag, twist_flag]; exact ((isChartFlag_whole _ _).oplus (h v)).move _

theorem flag_gated (i) : (C.gated f).flag i = W.gated (C.flag i) (f i ·.1) := funext fun v =>
  .trans (by simp [flag]) (gated_add_whole _ _ v).symm

theorem sheared_le {γ : ∀ i, Ω i → A i} {v : I → ℕ × G} {u η : I.K} (pos : 0 < η) (lt : 4 * (u * u * Ω.size) < η ^ 2)
    (h : ∀ ξ σ, Flag.Mor γ (Fibre.one _ Ω (C.twist.total - u)) (((C.marks.turn σ).av ξ).red (L.reduce v)).flag) :
    ∀ᶠ i in I.𝒰, ∀ ξ σ, (L.fibre (v i)).sheared (γ i) 0 ((L.red (v i)).flag (translateAverage (C.flag i) (Real.exp ξ) σ)) ≤ η.out i * √(I.U i) := by
  refine I.eventually_forall.2 fun ξ => eventually_all.2 fun σ => ?_
  have a := C.marks.av_turn_is_translateAverage ξ σ
  have r := State.is_red (L.reduce v) a
  have is : Flag.RepresentsFlag (_ + _) fun i => (L.red (v i)).flag (translateAverage (C.flag i) (Real.exp (ξ i)) σ) :=
    (r.add (C.is_twist _ _)).of_near <| by
      have e := (r.pair (C.is_twist _ _)).sub (a.pair (C.is_twist _ _))
      rw [pair_one (State.isState _), pair_one (State.isState _) (-_), ← mul_sub] at e
      erw [sub_eq_zero.2 (State.dim_red (L.reduce v)), mul_zero, Index.is_zero_iff] at e
      refine ((I.tame_const 2).mul_tiny e).of_le (C.translateAverage_flag.mono fun i k => ?_)
      have := I.U_pos i
      rw [abs_of_nonneg (by positivity), ← sub_div, ← mul_div_assoc, dist_comm]
      gcongr
      simpa [k] using (L.red (v i)).dist_flag_add_sq_le (translateAverage (C.marks.flag i) (Real.exp (ξ i)) σ) (W.whole _ (mass (C.twist.val i)))
  have m := (h ξ σ).sum (Flag.mor_one γ (le_refl (-C.twist.total)))
  rw [Flag.one_add_one, show C.twist.total - u + -C.twist.total = -u by ring] at m
  have w := Fibre.is_one (φ := L.place v) (Ω := Ω) u.is_out.neg
  have z := (Flag.is_zero (Ω := Ω)).oplus is
  refine le_of_sq_lt ((z.move (Ω' := Ω.prod A) fun i => gate (γ i)).representsFlag_sqDist z) pos (lt_of_le_of_lt ?_ lt)
  refine (Flag.sqDist_le_two_mul_add _ (Flag.oplus (Fibre.one _ Ω (-u)) ((((C.marks.turn σ).av ξ).red (L.reduce v)).flag +
    Fibre.one _ A (-C.twist.total))) _).trans ?_
  nth_rw 1 [← m]
  rw [Flag.sqDist_move]
  simp only [Flag.sqDist_oplus, Flag.sqDist_self]
  simp only [Flag.sqDist₂, Flag.pair_zero, Flag.zero_pair, Flag.pair_one]
  linarith

theorem exists_flag {Z : (W.generic I).State A} {e : I.K} (h : Z.StateTrueHeightLE 0 ((C.gated f).marks.loc 0 (.prod (C.twist.total • 1) Z) -
    C.twist.total * (C.twist.total * R.size) - Z.pair (C.marks.av 0) + e)) :
    ∃ z : ∀ i, W.Flag (A i), (Z.flag + (W.generic I).one A (-C.twist.total)).RepresentsFlag z ∧ ∃ r, I.IsTameRepresentative r e ∧
      ∀ᶠ i in I.𝒰, height (z i) ≠ ⊤ ∧ GaussianFoundations.Flag.mean (z i) = 0 ∧ GaussianFoundations.Flag.pair (z i) (av (C.flag i)) -
        (loc (W.gated (C.flag i) (f i ·.1)) (W.oplus 0 (z i)) - (height (z i)).toReal) ≤ r i * I.U i := by
  set D := C.twist.total
  have hD : 0 ≤ D := C.twist.total_nonneg
  set M := C.gated f
  set z := Z.flag + (W.generic I).one A (-D)
  set μ := (C.marks.av 0).flag + (W.generic I).one A (-D)
  set Y := State.prod (D • 1 : (W.generic I).State R) Z
  have hμ : μ.IsState := (State.isState _).add (Flag.isState_one _)
  have is {V : (W.generic I).Flag (R.prod A)} {y} (k : V.RepresentsFlag y) : I.IsTameRepresentative (fun i => loc (M.flag i) (y i) / I.U i) (V.loc 0 M.flag) := by
    simpa using k.loc M.isTame 0
  have h₁ : μ.pair ((W.generic I).one A (-D)) ≤ ((W.generic I).one (R.prod A) (-D)).loc 0 M.flag :=
    (C.av_flag_add_one_is_av.pair (C.is_twist _ _)).le (is (C.is_twist _ _)) <| C.chart.mono fun i k => by
      refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (pair_le_loc (M.isTame.isMarking i) _)) (I.U_pos i).le
      refine (pair_average_whole (C.isTame.isMarking i) (fun v => (k v).isChartFlag_add_whole _) _).trans (congrArg mass (funext fun v => ?_))
      rw [GaussianFoundations.Flag.pair_comm _ (M.flag i v), flag_gated]; exact (pair_gated_whole ..).symm
  have h₂ : M.marks.loc 0 Y + D * Y.flag.pair ((W.generic I).one _ (-1)) ≤ Y.flag.loc 0 M.flag := M.flag_eq ▸
    C.twist.loc_add_mul_pair_le_loc_add_smul M.marks.isTame M.marks.neutral (Fibre.is_one I.is_one.neg) fun _ => W.neutral_whole _
  have h₃ := Z.isState.pair_add_one hμ (-D)
  have h₄ : μ.pair Z.flag = (C.marks.av 0).pair Z + -D * Z.dim := (State.isState _).pair_add_one Z.isState (-D)
  rw [pair_one hμ] at h₁
  rw [Heights.pair_one, State.dim_prod, State.dim_smul hD, State.dim_one] at h₂
  rw [μ.pair_comm, State.pair_comm] at h₄
  have sum := Flag.FlagTrueHeightLE.add_loc (Y := Y.flag) ((State.ht_one.smul hD).prod h) ⟨_, _, C.is_twist _ _, I.is_zero, .of_forall fun i =>
    ⟨height_ne_top (W.neutral_whole _), by simp [height_neutral (W.neutral_whole _)]⟩⟩ M.isTame
  rw [show Y.flag + (W.generic I).one _ (-D) = Flag.oplus 0 z by
    rw [State.flag_prod, ← Flag.one_oplus_one, Flag.oplus_add_oplus, State.flag_smul_one hD]; simp [z]] at sum
  obtain ⟨H, le, y, t, hy, ht, k⟩ : ∃ H ≤ (Flag.oplus 0 z).loc 0 M.flag - z.pair μ + e, (Flag.oplus (Ω := R) 0 z).FlagTrueHeightLE 0 H :=
    ⟨_, by linarith, sum⟩
  have s := (hy.move (Ω' := A.prod R) fun _ => .prodComm _ _).slice
  rw [Flag.oplus_comm, Flag.slice_oplus] at s
  have low (i) := (W.height_slice (W.move (.prodComm _ _) (y i))).trans_eq (W.height_move _ _)
  obtain ⟨x, s, low⟩ : ∃ x : ∀ i, W.Flag (A i), z.RepresentsFlag x ∧ ∀ i, height (x i) ≤ height (y i) := ⟨_, s, low⟩
  have s' : z.RepresentsFlag fun i => GaussianFoundations.Flag.shift (x i) (-GaussianFoundations.Flag.mean (x i)) := s.of_near <| by
    have e (i t) : dist (x i) (GaussianFoundations.Flag.shift (x i) t) = |t| := by simpa using dist_shift_self (x i) 0 t
    simpa [Near, e] using s.tame.len
  refine ⟨_, s', _, (le_of_eq_of_le rfl (by linarith : z.pair μ - ((Flag.oplus 0 z).loc 0 M.flag - H) ≤ e) |> max_eq_right) ▸
    ((s'.pair C.av_flag_add_one_is_av).sub ((is (Flag.is_zero.oplus s')).sub ht)).max e.is_out, k.mono fun i k => ?_⟩
  have := (ENNReal.toReal_mono k.1 (low i)).trans k.2
  have U := I.U_pos i
  simp only [height_shift, Pi.zero_apply, Real.exp_zero, one_mul] at this ⊢
  refine ⟨ne_top_of_le_ne_top k.1 (low i), by simp [GaussianFoundations.Flag.mean_shift], ?_⟩
  grw [← le_max_left, this]
  simp [sub_mul, U.ne', M, flag_gated]

theorem is_energy {B : Marks W R} (e : ∀ i, Ω' i × Ω i ≃ R i) (a : ∀ i, ℕ → Ω' i → A i) (m : ∀ i, ℕ → Ω i → A i)
    (hB : ∀ i v, B.flag i v = ((C.twist.val i v : ℝ) • W.move (e i) (W.oplus 0 (W.whole _ (-1)))))
    (hf : ∀ᶠ i in I.𝒰, ∀ q x, f i q (e i x) = a i q x.1 + m i q x.2) :
    I.IsTameRepresentative (fun i => (‖av (W.gated (C.flag i) (m i ·.1))‖ ^ 2 - ‖av (C.flag i)‖ ^ 2) / I.U i)
      (((extend B C.marks f).av 0).pair ((extend B C.marks f).av 0) - (C.marks.av 0).pair (C.marks.av 0) -
        C.twist.total ^ 2 * Ω.size) := by
  let M (i v) := W.move (gate (m i v.1)) (W.oplus (W.whole (Ω i) (-C.twist.val i v)) (C.marks.flag i v))
  have hM (i) : IsMarking W.Split (M i) := isMarking_move ((C.twist.isMarking i).map₂ (C.marks.isMarking i)
    fun d y => W.oplus (W.whole (Ω i) (-d)) y) fun q => gate (m i q)
  let F (i) (y : W.Flag (Ω i × A i)) := W.move ((e i).prodCongr (.refl (A i))) (W.move (Equiv.prodAssoc ..).symm (W.oplus 0 y))
  have is : ((extend B C.marks f).av 0).RepresentsState fun i => av fun v => F i (M i v) := by
    refine (Marks.av_is_translateAverage _ 0).of_near (tiny_sq_le 2 (tiny_nonneg C.marks) (fun _ => dist_nonneg) (hf.mono fun i hf => ?_))
    have k := (hM i).map (F i) (by simp [F])
    simp only [Pi.zero_apply, Real.exp_zero, translateAverage_one, ← mass_const_mul]
    refine (dist_average_le₂ (Marks.isMarking _ i) k).trans (mass_le_mass ((Marks.isMarking _ i).supp_dist k)
      ((C.marks.isMarking i).toSupp.map (fun _ y => 2 * W.sheared (fun x => x) 0 y) (by simp [sheared_zero_zero])) fun v => ?_)
    simp only [F, M, extend_flag, hB]
    rw [← W.move_dil, Gate.move_gate_oplus_move, W.dist_move, ← Gate.move_gate_snd_oplus _ W.exact, W.dil_oplus, W.dil_whole _ (C.twist.nonneg i v),
      GaussianFoundations.Flag.smul_zero, mul_neg_one, dist_comm, dist_move_gate_eq_sheared]
    simp only [hf, add_sub_cancel_right]
    simpa using (W.sheared_fst (a i v.1) _ _ W.exact _).trans_le (sheared_whole_le W.exact _ 0 (C.marks.flag i v))
  refine ((is.size.sub (C.marks.av_is_translateAverage 0).size).sub ((C.twist.is_total.pow 2).mul Ω.is_size)).congr (C.chart.mono fun i k => ?_)
  have ch (v) : IsChartFlag W.toSystem (M i v) := ((isChartFlag_whole _ _).oplus (k v)).move _
  have p (b v) : GaussianFoundations.Flag.pair (M i v) (W.whole _ b) = GaussianFoundations.Flag.pair (C.marks.flag i v) (W.whole _ b) - C.twist.val i v * (b * Real.log (Nat.card (Ω i))) := by
    rw [← W.move_whole b (gate (m i v.1)), W.pair_move, ← W.oplus_whole, W.pair_oplus _ _ _ _ W.exact, W.pair_whole]
    simp only [System.len_whole]; ring
  have z := (hM i).map (W.oplus (0 : W.Flag (Ω' i)))
  rw [show W.gated (C.flag i) (m i ·.1) = fun v => (M i v + W.whole _ (C.twist.val i v)) from funext (gated_add_whole _ _)]
  unfold flag
  simp only [F, Pi.zero_apply, Real.exp_zero, translateAverage_one]
  rw [W.average_move _ (z.map (W.move _)), W.average_move _ z, W.average_oplus .zero (hM i), W.average_add_whole (hM i) (C.twist.isMarking i) ch,
    W.average_add_whole (C.marks.isMarking i) (C.twist.isMarking i) k, W.size_move, W.size_move, W.size_oplus_sq _ _ W.exact]
  simp only [GaussianFoundations.Flag.norm_add_sq, pair_average_whole (hM i) ch, pair_average_whole (C.marks.isMarking i) k, p, W.size_whole_sq]
  rw [mass_sub ((C.marks.isMarking i).toSupp.map fun _ y => GaussianFoundations.Flag.pair y _) ((C.twist.isMarking i).toSupp.map fun _ => (· * _)),
    mass_mul_const, Nat.card_prod, Nat.cast_mul, Real.log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne')]
  simp only [av_fun_zero, GaussianFoundations.Flag.norm_zero, GaussianFoundations.Flag.mean_zero]
  ring

end Twisted

theorem energy (L : Laws W) {p : ℕ} (good : L.Good p) : ∃ K κ : ℕ, ∀ {R A : FinAb I} {Ω : Space I} {S} {p₀ : I → ℕ}
    (C C' : Twisted L S A) (f : ∀ i, ℕ → R i →+ A i) (γ : ∀ i, Ω i → R i × A i) {Z : (W.generic I).State A} {ε D c u e E : I.K},
    (∀ᶠ i in I.𝒰, p₀ i = p) →
    (∀ᶠ i in I.𝒰, p ∉ S i ∧ (∀ q ∉ S i, f i q = 0) ∧ Real.log (I.U i) + ∑ q ∈ S i, Real.log q ≤ c.out i) →
    (∀ᶠ i in I.𝒰, ∀ v, f i v.1 = 0 ∨ W.sheared (fun x => x) 0 (C.marks.flag i v) ≤ 0) →
    (∀ s : I → ℝ, (∀ i, s i ∈ Set.Icc 1 2) →
      I.Tiny fun i => (mass fun v => W.sheared (fun x => x) ((s i : ℝ) • C'.flag i v) (C.flag i v)) ^ 2 / I.U i) →
    (∀ ξ σ, Flag.Mor (A := R.prod A) γ (Fibre.one _ Ω (C'.twist.total - u))
      ((((C'.gated f).marks.turn σ).av ξ).red (L.reduce fun i => (p₀ i, 1))).flag) →
    Z.StateTrueHeightLE 0 ((C.gated f).marks.loc 0 (.prod (C.twist.total • 1) Z) - C.twist.total * (C.twist.total * R.size) -
      Z.pair (C.marks.av 0) + e) →
    ε ∈ Set.Ioo 0 1 → 0 < D → 0 < c → e < ε * D ^ 2 → Z.flag.sqDist₂ (C.marks.av 0).flag < D ^ 2 →
    4 * (u * u * Ω.size) < (ε ^ κ * D / c) ^ 2 →
    I.IsTameRepresentative (fun i => (‖av (W.gated (C.flag i) fun v x => f i v.1 (γ i x).1)‖ ^ 2 - ‖av (C.flag i)‖ ^ 2) / I.U i) E →
    -(K * ε * D ^ 2) ≤ E := by
  obtain ⟨K, κ, main⟩ := seesaw L.toRules good
  refine ⟨K, κ + 1, ?_⟩
  intro R A Ω S p₀ C C' f γ Z ε D c u e E out primes graded lift vec ht hε hD hc small near level is
  set η := ε ^ (κ + 1) * D / c
  have ε₀ := hε.1
  have hη : 0 < η := by positivity
  obtain ⟨z, hz, r, hr, deg⟩ := C.exists_flag f ht
  have lift : ∀ᶠ i in I.𝒰, ∀ s : Set.Icc (1 : ℝ) 2,
      (mass fun v => W.sheared (fun x => x) ((s : ℝ) • C'.flag i v) (C.flag i v)) ≤ η.out i * √(I.U i) :=
    have : Nonempty (Set.Icc (1 : ℝ) 2) := ⟨1, by simp⟩
    I.eventually_forall.2 fun s => le_of_sq_lt (Index.is_zero_iff.2 (lift _ fun i => (s i).2)) hη (by positivity)
  have tame := (I.is_ofNat 2).add ((Heights.tame_root.1 (C'.gated f).isTame.size).is.div η.is_out hη.ne')
  have log := (I.is_one.add (tame.log (two_pos.trans_le ((I.is_ofNat 2).le tame ((η.out_pos hη).mono fun i k =>
    le_add_of_nonneg_right (div_nonneg (div_nonneg (mass_nonneg fun _ => GaussianFoundations.Flag.norm_nonneg _) (Real.sqrt_nonneg _)) k.le)))))).eventually_lt
      I.isTameRepresentative_logU (by
        generalize (2 + _ : I.K) = x
        linarith [show 2 * |x.log| ≤ I.logU from mod_cast x.mul_log_le_logU 2, le_abs_self x.log, I.large_logU.ofNat_le 3])
  refine (((I.is_natCast K).mul ε.is_out).mul (D.is_out.pow 2)).neg.le is ?_
  filter_upwards [out, primes, graded, lift, (C'.gated f).sheared_le hη level vec, deg, log, C.markedAt, C'.markedAt, C.chart, C'.chart,
    ε.out_pos hε.1, ε.is_out.eventually_lt I.is_one hε.2, η.out_pos hη, hr.eventually_lt (ε.is_out.mul (D.is_out.pow 2)) small,
    le_of_sq_lt (hz.representsFlag_sqDist C.av_flag_add_one_is_av) hD ((Flag.sqDist_add_le ..).trans_lt near),
    (c.is_out.mul η.is_out).eventually_lt ((ε.is_out.pow κ).mul D.is_out) (by
      rw [mul_div_cancel₀ _ hc.ne']; exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hε.1 hε.2 κ.lt_succ_self) hD)]
    with i out primes graded lift vec deg log m m' ch ch' ε₀ ε₁ hη small near level
  subst out
  have U := I.U_pos i
  have d := mass_nonneg (C.twist.nonneg i)
  have := main (f i) (γ i) (c := c.out i) (Δ := Nat.card G * mass (C.twist.val i) + 1) m m' primes.2.1
    (fun v => (ch v).isChartFlag_add_whole _) (fun v => (ch' v).isChartFlag_add_whole _) (by positivity) (fun v => (graded v).imp_right fun h => ?_)
    primes.1 ε₀ ε₁.le (by positivity) (by simp only [← mul_assoc]; gcongr) ?_ (fun s k => lift ⟨s, k⟩)
    (by simpa only [Twisted.flag_gated] using vec) deg.1 deg.2.1 near (deg.2.2.trans ?_)
  · rw [mul_pow, Real.sq_sqrt U.le] at this
    rw [le_div_iff₀ U]; linarith
  · have := W.sheared_add_add_le (fun x : A i => x) 0 (W.whole _ (Nat.card G * mass (C.twist.val i) + 1)) (C.marks.flag i v)
      (W.whole _ (C.twist.val i v)) W.exact
    rw [FiniteCoverTheory.Flags.flag_zero_add, W.sheared_whole _ (by linarith [le_card_mul_mass (C.twist.isMarking i).toSupp (C.twist.nonneg i) v])] at this
    exact this.trans (by linarith)
  · rw [Twisted.flag_gated, div_div, mul_comm] at log
    linarith [primes.2.2]
  · rw [mul_pow, Real.sq_sqrt U.le, ← mul_assoc]; gcongr

end FiniteCoverTheory.DivisibilityMarkings.Seesaw
