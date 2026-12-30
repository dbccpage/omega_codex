import Gln.GaussianModel.FiniteCovers.Rigidity.Coherence

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology

variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] (R : Digits L ℓ)

abbrev top (d n : ℕ) : L.SubspaceFlag := R.q (ones (digits d n (n + 1 : ℕ)))

omit [Fact ℓ.Prime] in
theorem norm_top (d n) : ‖top R d n‖ = √d := by simp [R.norm_ones]

variable {R} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} (T : SlidingFunctions.Tower D Z) (W : Loads Z ι)

theorem weigh_le_ae {f : ι → Z → ℝ} {a : ℝ} (z) (h : ∀ i, BddReal (f i))
    (l : ∀ᵐ ω ∂weights D, ∀ i ∈ W.index, W.κ i (T.θ ω * z⁻¹) ≠ 0 → f i (T.θ ω * z⁻¹) ≤ a) : T.weigh W z f ≤ T.burden W z * a := by
  rw [← T.weigh_const]
  refine Finset.sum_le_sum fun i m => integral_mono_ae (T.integrable_total ((W.confined i).mul (h i)) z)
    (T.integrable_total ((W.confined i).mul (.const a)) z) (l.mono fun ω l => ?_)
  by_cases e : W.κ i (T.θ ω * z⁻¹) = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (l i m e) (W.nonneg ..)

namespace Ladder
variable (M : Frame Z) (c : Entropy.Leads R) (μ : ι → ℕ) [NeZero N]

theorem pair_step (l : Fin M.D) (t z) {τ : Fin M.D → ℝ} {V ε : ℝ} (one : 1 ≤ V) (near : ‖Pi.single l ((ℓ : ℝ) ^ n) - τ‖ ≤ V)
    (rare : 6 * M.D * (ℓ * V) / ℓ ^ n ≤ ε) (null : ∀ᵐ ω ∂weights D, ∀ i ∈ W.index, W.κ i (T.θ ω * z⁻¹) ≠ 0 →
      ℓ ^ N * μ i * (2 * M.D * ‖M.row (T.θ ω * z⁻¹)‖ / ℓ ^ n + ℓ * ‖(M.val τ (T.θ ω * z⁻¹) : UnitAddCircle)‖) ≤ ε) :
    letI Y := T.mixed W (M.marks c μ N (n + 1) 0) t z
    pair Y (top R (l + 1) n) ≤ pair Y (top R l n) + T.burden W z * perturbationRadius c ε := by
  let u (x : State ℓ) : ℕ := x (digit 0 l n)
  have lt x : (u x : ℝ) ≤ ℓ := mod_cast (Fin.is_lt _).le
  let rest (x : State ℓ) := Function.update (part M.D n (n + 1) x) l 0
  have dep : DependsOn rest ((digits M.D n (n + 1)).erase (digit 0 l n)) := fun x y e => funext fun j => by
    rcases eq_or_ne j l with rfl | k
    · simp [rest]
    · simp [rest, k, part, num, Finset.Ico_add_one_right_eq_Icc, e (digit 0 j n) (by simp [Fin.val_inj, k])]
  have pl (r : Fin M.D → ℝ) : Plain fun x => ((r ⬝ᵥ rest x : ℝ) : UnitAddCircle) := Plain.map ⟨_, by simp, dep⟩ fun v => ((r ⬝ᵥ v : ℝ) : UnitAddCircle)
  have off {α : Type} {f : State ℓ → α} {S : Finset _} {d} (h : DependsOn f S) (s : S ⊆ digits d n (n + 1)) : (box ℓ M.D n).Off f :=
    ⟨S, fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 (s m); simp; omega, h⟩
  let m i ζ := mark c N (n + 1) (μ i) fun x => M.read n (μ i) ζ x + ↑(((μ i : ℝ) • M.row ζ) ⬝ᵥ rest x)
  have b i : BddFlags (m i) := by
    refine ⟨Continuous.stronglyMeasurable (continuous_iff_continuousAt.2 fun ζ => tendsto_mark c (fun _ => (M.plain_read ..).add (pl _))
      ((M.plain_read ..).add (pl _)) (e := fun y => M.D * ‖(μ i : ℝ) • M.row y - (μ i : ℝ) • M.row ζ‖ * ((ℓ : ℝ) ^ (n : ℤ) + (ℓ : ℝ) ^ (n + 1 : ℤ)))
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)) fun y x => (dist_coe_le (_ + _) (_ + _)).trans ?_), 1, fun _ => norm_mark_le ..⟩
    rw [← dotProduct_add, ← dotProduct_add, ← sub_dotProduct]; refine (abs_dot_le ..).trans ?_; gcongr
    refine norm_add_le_of_le (norm_part_le ..) (le_trans ((pi_norm_le_iff_of_nonneg (_root_.norm_nonneg _)).2 fun j => ?_) (norm_part_le M.D n _ x))
    rcases eq_or_ne j l with rfl | k
    · simp [rest]
    · simpa [rest, k] using norm_le_pi_norm (part M.D n (n + 1) x) j
  let γ := R.gate (nudge M.D n fun x => (u x : ℝ) • (Pi.single l ((ℓ : ℝ) ^ n) - τ))
  have b' := M.bddFlags_marks (N := N) (n := n + 1) c μ .zero
  have close : d2 (γ • T.mixed W m t z) (T.mixed W (M.marks c μ N (n + 1) 0) t z) ≤ T.burden W z * perturbationRadius c ε := by
    rw [← T.mixed_aut W b]
    refine (T.d2_mixed_le W (fun i => (b i).aut γ) t z b').trans (weigh_le_ae T W z (fun i => ((b i).aut γ).d2 (b' i)) (null.mono fun ω h i j k => ?_))
    replace h := h i j k; generalize T.θ ω * z⁻¹ = ζ at h
    refine d2_nudge c _ (off (S := {digit 0 l n}) (d := M.D) (fun x y e => by simp [u, e (digit 0 l n)]) (by simp))
      (by nlinarith [two_le_base (ℓ := ℓ)]) (fun x => by rw [_root_.norm_smul, Real.norm_natCast]; exact mul_le_mul (lt x) near (by simp) (by simp))
      (pl _) ((off dep (Finset.erase_subset ..)).comp fun v => ((((μ i : ℝ) • M.row ζ) ⬝ᵥ v : ℝ) : UnitAddCircle)) (M.plain .zero ..) rare
      fun x => le_trans ?_ h
    have e : vec M.D (n + 1) x = vec M.D n x + (u x : ℝ) • (Pi.single l ((ℓ : ℝ) ^ n) - τ) + rest x + (part M.D (-(n + 1)) (-n) x + (u x : ℝ) • τ) := by
      have : part M.D n (n + 1) x = rest x + (u x : ℝ) • Pi.single l ((ℓ : ℝ) ^ n) := funext fun j => by
        rcases eq_or_ne j l with rfl | k
        · simp [rest, part, num, u, Finset.Ico_add_one_right_eq_Icc]
        · simp [rest, k]
      rw [vec, Nat.cast_succ, ← part_add (b := -n) (by omega) (by omega), ← part_add (a := -n) (b := n) (by omega) (by omega), this]; module
    have a := (norm_coe_le _).trans ((abs_dot_le ((μ i : ℝ) • M.row ζ) _).trans (mul_le_mul_of_nonneg_left (norm_part_le M.D (-(n + 1)) (-n) x) (by positivity)))
    have a' : ‖((((μ i : ℝ) • M.row ζ) ⬝ᵥ (u x : ℝ) • τ : ℝ) : UnitAddCircle)‖ ≤ μ i * ℓ * ‖(M.val τ ζ : UnitAddCircle)‖ := by
      rw [show ((μ i : ℝ) • M.row ζ) ⬝ᵥ (u x : ℝ) • τ = (μ i * u x) • M.val τ ζ by simp [Frame.val]; ring, AddCircle.coe_nsmul]
      grw [norm_nsmul_le, Nat.cast_mul, lt x]
    rw [Frame.read, e, dotProduct_add _ (_ + rest x), dotProduct_add _ _ (rest x), dotProduct_add _ (part M.D (-(n + 1)) (-n) x)]
    simp only [Pi.zero_apply, _root_.add_zero, AddCircle.coe_add, dist_self_add_right]
    grw [_root_.norm_add_le, a, a']; simp only [_root_.norm_smul, Real.norm_natCast, zpow_neg, zpow_natCast]; exact le_of_eq (by ring)
  have fix d : γ • top R d n = top R d n := by
    rw [top, ← R.flag_digits, R.digits_lemma1 (reads_restrict _)]
    exact congrArg R.flag (funext fun x => (off (Finset.dependsOn_restrict _) (d := d) (by simp)).move ..)
  have split : top R (l + 1) n = top R l n + R.q (ones {digit 0 l n}) := by
    rw [← R.q_add, ← ones_union (by simp), top]; congr 2; ext j
    simp only [Finset.mem_union, mem_digits, Finset.mem_singleton]; grind
  have blind := (R.factors (disjoint_compl_left (a := {digit 0 l n}))).pair_add_left (z := T.mixed W m t z)
    ((liesOn_ones R (digits l n (n + 1 : ℕ))).mono (by simp)) ((liesOn_ones R {digit 0 l n}).mono (by simp))
    (T.on_mixed W b t z fun i _ ζ => liesOn_mark c (fun x y e => by
      rw [(M.dependsOn_read ..).mono (by simp) e, dep.mono (by simp) e]) (by simp))
  rw [← split, R.mean_q, zero_mul, pair_comm, pair_comm (R.q _), ← pair_aut γ, fix, ← pair_aut γ (T.mixed W m t z), fix] at blind
  have four := abs_pair_cross_le (γ • T.mixed W m t z) (T.mixed W (M.marks c μ N (n + 1) 0) t z) (top R (l + 1) n) (top R l n)
  rw [show d2 (top R (l + 1) n) (top R l n) = 1 by simp [split, d2_add_self, R.norm_ones]] at four
  linarith [neg_le_of_abs_le four]

end Ladder
end FiniteCoverTheory.Rigid
