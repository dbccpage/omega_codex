import Gln.GaussianModel.FiniteCovers.Rigidity.Persistence.Pushes

noncomputable section
namespace FiniteCoverTheory.Rigid.Persist
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real
open Integers (PrimePlace)
open scoped Matrix

theorem exists_small {E : Subfield ℝ} {g : ℝ} (m : g ∈ E) (h : IsIntegral ℤ g) : ∃ H ≥ 0, Small E H g := by
  obtain ⟨H, l⟩ := (((minpoly ℤ g).rootSet_finite ℂ).image (‖·‖)).bddAbove
  refine ⟨|H|, abs_nonneg H, m, h, fun σ => (l ⟨_, (minpoly.monic h).mem_rootSet.2 ?_, rfl⟩).trans (le_abs_self H)⟩
  exact (Polynomial.aeval_algHom_apply (σ.comp Complex.ofRealHom).toIntAlgHom g _).trans (by simp)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {E : Subfield ℝ} {ξ : ℕ → ℝ}
  {α ι : Type}

theorem exists_multiples {f : Z → ℝ} (h : IsIntegralIn T E f) (r : Tendsto ξ atTop atTop) (χ : ℕ → α → ℝ →+ UnitAddCircle) :
    ∃ (s : ℕ → α → ℝ) (C : ℝ), (∀ᶠ j in atTop, ∀ u, |s j u| ≤ exp (C * ξ j)) ∧ ∀ g ∈ E, IsIntegral ℤ g → ∀ B, ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ᵐ ω ∂weights D, |log ω.1 - ξ j| ≤ B → ∀ u, dist ((s j u * (g * f (T.θ ω)) : ℝ) : UnitAddCircle) (χ j u (g * f (T.θ ω))) ≤ ε := by
  obtain ⟨_, A, small⟩ := h
  obtain ⟨C, rep⟩ := exists_represent E
  obtain ⟨P, bad⟩ := ((eventually_cofinite.1 small).image fun p : Nat.Primes => log p).bddAbove
  choose! s size near using rep
  have t := tendsto_exp_atTop.comp (r.const_mul_atTop A.cast_add_one_pos)
  refine ⟨fun j u => s (exp ((A + 1) * ξ j)) (χ j u) 0, C * (A + 1), (t.eventually_ge_atTop 2).mono fun j l u => ?_, fun g m i B ε e => ?_⟩
  · simpa [mul_assoc, exp_nat_mul] using size _ l (χ j u) 0
  obtain ⟨H, _, k⟩ := exists_small m i
  filter_upwards [t.eventually_ge_atTop 2, t.eventually_ge_atTop ε⁻¹, r.eventually_gt_atTop (P + B), r.eventually_ge_atTop (H + A * B)] with j two big low high
  refine ae_weights.2 fun p => eventually_imp_distrib_left (p := |log p - ξ j| ≤ B) |>.2 fun a => ?_
  obtain ⟨a₁, a₂⟩ := abs_le.1 a
  filter_upwards [not_not.1 fun k => (bad ⟨p, k, rfl⟩).not_gt (by dsimp; linarith)] with v sm u
  refine (near _ two _ 0 _ ((k.mul sm).mono ?_)).trans (inv_le_of_inv_le₀ e big)
  calc _ ≤ exp H * exp (ξ j + B) ^ A := by gcongr; exacts [by linarith [add_one_le_exp H], le_exp_of_log_le (by linarith)]
    _ ≤ _ := by rw [← exp_nat_mul, ← exp_add]; exact exp_le_exp.2 (by linarith)

variable {ℓ N : ℕ} [Fact ℓ.Prime] [NeZero N] {R : Digits L ℓ} {M : Frame Z} (c : Entropy.Leads R) {W : Loads Z ι} {μ : ι → ℕ} {κ : Z → ℝ}

variable (N) in
theorem exists_pushes {x} {n : ℕ → ℕ} {B b : ℝ} {t : α → ℝ} {U : Controls ℓ → α} (h : IsIntegralIn T E (M.val x)) (s : Separate W μ κ) (k : Continuous κ)
    (sup : ∀ ζ, κ ζ ≠ 0 → |Z.pos ζ| ≤ B) (r : Tendsto ξ atTop atTop) (high : ∀ G, Tendsto (fun j => exp (G * ξ j) / (ℓ : ℝ) ^ n j) atTop (𝓝 0))
    (σ : ℕ → ℝ →+ ℝ) (f : Finitary U) (p : 0 < b) (le : ∀ u, |t u| ≤ b) :
    ∃ S : ℕ → α → ℝ, ∀ g ∈ E, IsIntegral ℤ g → ∀ (d Φ : ℝ) (Q : ℕ → PrimePlace L → Prop) (K : ℕ), ∀ η > 0, ∀ ε > 0,
      ∑ i ∈ W.index, perturbationRadius c (ℓ ^ N * μ i * (2 * (b * η))) ≤ ε → (Rarely D (ξ · - d) (B + 1) fun j ω => Q j ω ∧ η < |σ j (g * M.val x (T.θ ω)) - Φ|) →
        ∀ᶠ j in atTop, ∀ z, |Z.pos z - (ξ j - d)| ≤ 1 → (∀ ω, κ (T.θ ω * z⁻¹) ≠ 0 → Q j ω) → ∀ v : α → Fin M.D → ℤ,
          (∀ u l, |v u l - ℓ ^ n j * (S j u * (g • M.ρ z *ᵥ x) l)| ≤ K) →
            d2 (R.gate (push M.D (n j) fun y => v (U (y ∘ .inr))) • T.mixed W (M.marks c μ N (n j) 0) 0 z)
              (T.mixed W (M.marks c μ N (n j) fun i _ u => μ i • ((t (U u) * Φ : ℝ) : UnitAddCircle)) 0 z) ≤ 5 * ε := by
  obtain ⟨S, C, size, near⟩ := exists_multiples h r fun j u => (QuotientAddGroup.mk' _).comp (t u • σ j)
  refine ⟨S, fun g m i d Φ Q K η q ε e small rare => ?_⟩
  refine (eventually_push (ξ := (ξ · - d)) (n := n) (y := fun j u => S j (U u) • g • x) (Q := Q) (C := C + 1) M c T K s k sup
    (tendsto_atTop_add_const_right _ _ r) (fun G => ?_) (f.map fun u => ((t u * Φ : ℝ) : UnitAddCircle)) ?_ ?_ e small).mono
      fun j h z a b v l => h z a b (fun u => v (U u)) (f.map v) fun u i => by simpa [Matrix.mulVec_smul] using l (U u) i
  · simpa [mul_sub, exp_sub, div_right_comm] using (high G).div_const (exp (G * d))
  · filter_upwards [size, r.eventually_ge_atTop (‖g • x‖ + (C + 1) * d)] with j size l u
    calc _ ≤ exp (C * ξ j) * exp ‖g • x‖ := by rw [_root_.norm_smul]; gcongr; exacts [size _, by linarith [add_one_le_exp ‖g • x‖]]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  refine tendsto_nhds_bot_mono rare ((near g m i (B + 1 + |d|) _ (mul_pos p q)).mono fun j h => measure_mono_ae (h.mono fun ω h ⟨a, o, u, l⟩ => ⟨a, o, ?_⟩))
  contrapose! l
  rw [M.val_smul, M.val_smul, two_mul]
  refine (dist_triangle _ _ _).trans (add_le_add (h (by clear * - a; grind) (U u)) ((dist_coe_le (t (U u) * _) _).trans ?_))
  rw [← mul_sub, abs_mul]; exact mul_le_mul (le _) l (abs_nonneg _) p.le

omit [NeZero N] in
theorem rampDist_push_sum {d n : ℕ} {U : Controls ℓ → α} (f : Finitary U) (v : ι → α → Fin d → ℤ) (s : Finset ι) (p a) (y : L.SubspaceFlag) :
    rampDist p a y (R.gate (push d n fun x l => ∑ i ∈ s, v i (U (x ∘ .inr)) l) • y) ≤
      ∑ i ∈ s, rampDist p a y (R.gate (push d n fun x => v i (U (x ∘ .inr))) • y) := by
  classical
  induction s using Finset.induction with
  | empty => simp [push, show (box ℓ d n).move (fun _ _ => 0) = 1 from Boxes.Register.move_zero]
  | insert i s m ih =>
    have e := Boxes.Register.move_add (off_box (d := d) (n := n) (f.map fun u l => (v i u l : ZMod (ℓ ^ (2 * n)))))
      (off_box (f.map fun u l => ((∑ i ∈ s, v i u l : ℤ) : ZMod (ℓ ^ (2 * n)))))
    simp only [Finset.sum_insert m, push, Int.cast_add, Pi.add_def] at e ih ⊢
    rw [e, map_mul, mul_smul]; exact (rampDist_triangle ..).trans (add_le_add le_rfl ((rampDist_aut ..).trans_le ih))

end FiniteCoverTheory.Rigid.Persist
