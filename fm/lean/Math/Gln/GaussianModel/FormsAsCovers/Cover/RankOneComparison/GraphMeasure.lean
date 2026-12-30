import Mathlib.Analysis.Convex.Cone.Extension
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.LaplaceUniqueness
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.ThetaProfileDensity

noncomputable section

namespace FormsAsCovers.Cover.Link
open GaussianFoundations Real MeasureTheory Filter Topology FormsAsCovers.Powers.Bands
open FormsAsCovers.Graph.Base (Fast)

variable {Z : GaussianFoundations.Flow} {S : Subgroup Z} {𝓔 : Submodule ℝ (Z → ℝ)} {Θ g : ℝ → ℝ}

variable (Z) in
def slow (K : ℝ) (u : Z) : ℝ := exp (-Z.pos u / 2 - K * |Z.pos u|)

section
variable {L : Lin} [World L] {C : Rules.Square L Z} [C.Wide]

theorem isTheta_tsum {f : ℤ → Z → ℝ} {u : ℤ → ℝ} (h : ∀ k, IsTheta C (f k)) (s : Summable u) (l : ∀ k z, ‖f k z‖ ≤ u k) (t : Summable fun k => size (f k)) :
    IsTheta C fun z => ∑' k, f k z := by
  have sum (z) := s.of_norm_bounded (l · z)
  have c := continuous_tsum (fun k => (h k).continuous) s l
  have int : Integrable (fun z => ∑' k, f k z) (both Z) := ⟨c.aestronglyMeasurable, (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt <| by
    rw [lintegral_tsum fun k => (h k).integrable.1.enorm]
    simp only [← ofReal_integral_norm_eq_lintegral_enorm (h _).integrable]; exact t.tsum_ofReal_lt_top⟩
  refine ⟨fun z => tsum_nonneg fun k => (h k).nonneg z, c, int, fun ε p => ?_⟩
  obtain ⟨T, small⟩ := ((hasSum_integral_of_summable_integral_norm (h · |>.integrable) t).eventually_const_le (sub_lt_self _ (half_pos p))).exists
  have part : IsTheta C (∑ k ∈ T, f k) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun k _ => h k
  obtain ⟨ψ, fin, e, d⟩ := part.near _ (half_pos p)
  have le := size_add_le (int.sub part.integrable) (part.integrable.sub (integrable_open fin.isOpen))
  have : size ((fun z => ∑' k, f k z) - ∑ k ∈ T, f k) = _ := (integral_congr_ae (.of_forall fun z => abs_of_nonneg (by
    simpa using (sum z).sum_le_tsum T fun k _ => (h k).nonneg z))).trans (integral_sub' int part.integrable)
  simp only [Finset.sum_apply, integral_finsetSum T fun k _ => (h k).integrable] at this
  rw [sub_add_sub_cancel] at le
  exact ⟨ψ, fin, by linarith, by linarith⟩

theorem exists_slow [Zeros.Riemann] {M : Zeros.Spectrum Z} (G : M.Gives C.energy) : ∃ Ω, IsTheta C Ω ∧ slow Z (3 / 4) ≤ Ω := by
  obtain ⟨A, θ, -, K, theta, -, lim, h, -⟩ := Period.Delay.exists_large G 0 (exp 1)
  have b := Period.Delay.bound_limit lim fun n => (h n).2.2.1 (1 / 2) (by norm_num)
  have sum {c : ℝ} (l : |c| ≤ 1 / 2) : Summable fun j : ℤ => exp (-(3 / 4) * |(j : ℝ)|) * exp (c * j) := by
    have geo : Summable fun j : ℕ => exp (j * -(1 / 4)) := summable_exp_nat_mul_iff.2 (by simp)
    refine .of_nat_of_neg ?_ ?_ <;> refine geo.of_nonneg_of_le (fun _ => by positivity) fun j => ?_ <;> simp [← exp_add] <;> nlinarith [abs_le.1 l, j.cast_nonneg (α := ℝ)]
  have t (j : ℤ) := (theta.slide j).smul (exp_pos (-(3 / 4) * |(j : ℝ)|)).le
  have l (j : ℤ) (z) : ‖(exp (-(3 / 4) * |(j : ℝ)|) • slide j θ) z‖ ≤ exp (-(3 / 4) * |(j : ℝ)|) * exp (-(1 / 2) * j) * K := by
    grw [Pi.smul_apply, smul_eq_mul, slide_apply, norm_eq_abs, abs_mul, abs_mul, b _]; simp; ring_nf; rfl
  have s := (sum (c := -(1 / 2)) (by norm_num)).mul_right K
  refine ⟨_, isTheta_tsum t s l ((((sum (c := -(1 / 2)) (by norm_num)).mul_right (Rules.mass θ)).add ((sum (c := 1 / 2) (by norm_num)).mul_right (Rules.comass θ))).congr
    fun j => ?_), fun u => le_trans ?_ ((s.of_norm_bounded (l · u)).le_tsum ⌊Z.pos u⌋ fun j _ => (t j).nonneg u)⟩
  · have e {A : Z → ℝ} (h : IsTheta C A) : size A = Rules.mass A + Rules.comass A := by
      simpa only [size, integral_both, one_add_mul, abs_of_nonneg (h.nonneg _)] using! integral_add (integrable_of_both h.integrable).1 (integrable_of_both h.integrable).2.1
    rw [e (t j), show 1 / 2 * (j : ℝ) = -j / 2 + j by ring, exp_add]
    simp only [slide_eq_shift, Rules.mass_smul, Rules.comass_smul, Rules.mass_shift, Rules.comass_shift, Z.exp_real]; ring_nf
  have lo := Int.floor_le (Z.pos u); have hi := Int.lt_floor_add_one (Z.pos u)
  generalize ⌊Z.pos u⌋ = j at lo hi
  grw [Pi.smul_apply, smul_eq_mul, slide_apply, ← ge_of_tendsto' (lim _) fun n => (h n).2.2.2 _ (by constructor <;> simp <;> linarith), ← exp_add, ← exp_add, slow, exp_le_exp]
  grind only [abs, max_def]

end

theorem exists_extension (ℓ : (Z → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ θ ∈ 𝓔, 0 ≤ θ → 0 ≤ ℓ θ) :
    ∃ τ : (Z → ℝ) →ₗ[ℝ] ℝ, (∀ θ ∈ 𝓔, τ θ = ℓ θ) ∧ ∀ {f θ}, θ ∈ 𝓔 → 0 ≤ f → f ≤ θ → 0 ≤ τ f := by
  let V : Submodule ℝ (Z → ℝ) :=
    { carrier := {f | (∃ θ ∈ 𝓔, θ ≤ f) ∧ ∃ θ ∈ 𝓔, f ≤ θ}
      zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
      add_mem' := fun ⟨⟨_, a, p⟩, _, b, q⟩ ⟨⟨_, c, r⟩, _, d, s⟩ => ⟨⟨_, add_mem a c, add_le_add p r⟩, _, add_mem b d, add_le_add q s⟩
      smul_mem' := fun c _ ⟨⟨_, a, p⟩, _, b, q⟩ => (le_total 0 c).elim
        (fun l => ⟨⟨_, 𝓔.smul_mem c a, smul_le_smul_of_nonneg_left p l⟩, _, 𝓔.smul_mem c b, smul_le_smul_of_nonneg_left q l⟩)
        fun l => ⟨⟨_, 𝓔.smul_mem c b, smul_le_smul_of_nonpos_left q l⟩, _, 𝓔.smul_mem c a, smul_le_smul_of_nonpos_left p l⟩ }
  have mem {θ} (m : θ ∈ 𝓔) : θ ∈ V := ⟨⟨_, m, le_rfl⟩, _, m, le_rfl⟩
  obtain ⟨g, eq, nonneg⟩ := riesz_extension (E := V) ((PointedCone.positive ℝ (Z → ℝ)).comap V.subtype) ((ℓ ∘ₗ V.subtype).toPMap (𝓔.comap V.subtype))
    (fun θ p => pos _ θ.2 p) fun ⟨f, ⟨θ, m, l⟩, _⟩ => ⟨⟨⟨-θ, mem (neg_mem m)⟩, (neg_mem m : -θ ∈ 𝓔)⟩, show 0 ≤ -θ + f by simpa⟩
  obtain ⟨τ, rfl⟩ := g.exists_extend
  exact ⟨τ, fun θ m => eq ⟨⟨θ, mem m⟩, m⟩, fun m p l => nonneg ⟨_, ⟨0, zero_mem _, p⟩, _, m, l⟩ p⟩

theorem eq_of_recurrence {x y : ℤ → ℝ} {s C : ℝ} (p : 0 < s) (x0 : ∀ k, 0 ≤ x k) (y0 : ∀ k, 0 ≤ y k) (le : ∀ k, y k ≤ C * exp (-(s / 2) * k))
    (e : ∀ k, exp s * (x (k + 1 + 1) - y (k + 1 + 1)) + (x k - y k) = (1 + exp s) * (x (k + 1) - y (k + 1)))
    (far : ∀ ε > 0, (∃ k, x k ≤ ε) ∧ ∃ k, x k ≤ ε * exp (-s * k)) : x 0 = y 0 := by
  have ne : exp s - 1 ≠ 0 := by simp [sub_eq_zero, p.ne']
  obtain ⟨A, B, eq⟩ : ∃ A B, ∀ k, x k = y k + A + B * exp (-s * k) := by
    have const {f : ℤ → ℝ} (h : Function.Periodic f 1) (k) : f k = f 0 := by simpa using h.int_mul_eq k
    obtain ⟨A, a⟩ : ∃ A, ∀ k, exp s * (x (k + 1) - y (k + 1)) - (x k - y k) = (exp s - 1) * A :=
      ⟨_, fun k => (const (f := fun k => exp s * (x (k + 1) - y (k + 1)) - (x k - y k)) (fun k => by linarith [e k]) k).trans (mul_div_cancel₀ _ ne).symm⟩
    refine ⟨A, x 0 - y 0 - A, fun k => ?_⟩
    have := const (f := fun k => exp (s * k) * (x k - y k - A)) (fun k => by simp only [Int.cast_add, Int.cast_one, mul_add_one, exp_add]; linear_combination exp (s * k) * a k) k
    simp only [Int.cast_zero, mul_zero, exp_zero, one_mul] at this
    rw [← this, neg_mul, exp_neg]; field_simp; ring
  have t (C B) := (tendsto_tail (half_pos p) C).add (tendsto_tail p B)
  have a : -A ≤ 0 + 0 := ge_of_tendsto' (t C B) fun k => by have := le k; have e := eq k; push_cast at this e; linarith [x0 k]
  have b : -B ≤ 0 + 0 := ge_of_tendsto' (t C A) fun k => by
    have := mul_nonneg (x0 (-k)) (exp_pos (-s * k)).le
    grw [eq, le, add_mul, add_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add] at this
    push_cast at this; ring_nf at this ⊢; rw [exp_zero] at this; linarith
  replace a : 0 ≤ A := by linarith
  replace b : 0 ≤ B := by linarith
  have a' : A ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε q => (far ε q).1.elim fun k l => by linarith [eq k, y0 k, mul_nonneg b (exp_pos (-s * k)).le]
  have b' : B ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε q => (far ε q).2.elim fun k l => le_of_mul_le_mul_right (by linarith [eq k, y0 k]) (exp_pos (-s * k))
  simpa [a'.antisymm a, b'.antisymm b] using eq 0

variable (S 𝓔 g) in
structure Spreads (τ : (Z → ℝ) →ₗ[ℝ] ℝ) : Prop where
  nonneg {f θ} : θ ∈ 𝓔 → 0 ≤ f → f ≤ θ → 0 ≤ τ f
  slow : ∃ Ω ∈ 𝓔, slow Z (3 / 4) ≤ Ω
  plain {W} : Falls (fun σ => exp (-σ / 2) * W σ) → τ (lift S W) = ∑' σ, g σ * W σ

theorem exists_functional (ℓ : (Z → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ θ ∈ 𝓔, 0 ≤ θ → 0 ≤ ℓ θ) (fast : Fast Θ) (p : ∀ σ, 0 < Θ σ) {s : ℝ} (s0 : 0 < s)
    (mem : ∀ (r : ℚ) (k : ℤ), lift S (Θ <| · - (r + k * s)) ∈ 𝓔) {Ω} (big : slow Z (3 / 4) ≤ Ω) (mem' : ∀ j : ℤ, Z.shift (Z.real j) Ω ∈ 𝓔)
    (far : ∀ ε > 0, (∃ j : ℤ, ℓ (Z.shift (Z.real j) Ω) ≤ ε) ∧ ∃ j : ℤ, ℓ (Z.shift (Z.real j) Ω) ≤ ε * exp j)
    (g0 : ∀ σ, 0 ≤ g σ) (sum : ∀ a, 0 < a → a < 1 → Summable fun σ => g σ * exp (a * σ))
    (e : ∀ (r : ℚ) (k : ℤ), ℓ (lift S (ripple s Θ (r + k * s))) = ∑' σ, g σ * ripple s Θ (r + k * s) σ) : ∃ τ, Spreads S 𝓔 g τ ∧ ∀ θ ∈ 𝓔, τ θ = ℓ θ := by
  obtain ⟨τ, eq, nonneg⟩ := exists_extension ℓ pos
  obtain ⟨⟨C, half⟩, M, decay⟩ := And.intro (fast.2 (1 / 2)) (fast.exists_le (3 / 4) (1 / 2))
  have M0 : 0 < M := pos_of_mul_pos_left (((p 0).trans_le (le_abs_self _)).trans_le (decay 0)) (exp_pos _).le
  have term (t σ) : ‖g σ * Θ (σ - t)‖ ≤ g σ * exp (1 / 2 * σ) * (C * exp (-t / 2)) := by
    have := g0 σ
    grw [norm_mul, norm_of_nonneg this, norm_eq_abs, half, mul_mul_mul_comm, ← exp_add]; ring_nf; rfl
  have mid (t) := (sum (1 / 2) (by simp) (by norm_num)).hasSum.mul_right (C * exp (-t / 2))
  have band (t) := ((mid t).summable.of_norm_bounded (term t)).hasSum
  have same (r : ℚ) : τ (lift S (Θ <| · - r)) = ∑' σ, g σ * Θ (σ - r) := by
    have near (j : ℤ) : ∃ k : ℤ, j ≤ -r + -s * k ∧ ℓ (lift S (Θ <| · - (r + k * s))) ≤ M * exp (2 * s) * ℓ (Z.shift (Z.real j) Ω) := by
      obtain ⟨k, ⟨lo, hi⟩, -⟩ := existsUnique_zsmul_near_of_pos' s0 (-j - r)
      rw [zsmul_eq_mul] at lo hi
      refine ⟨k, by linarith, ?_⟩
      simpa using pos _ (sub_mem (𝓔.smul_mem (M * exp (2 * s)) (mem' j)) (mem r k)) <| sub_nonneg.2 fun u => by
        grw [Pi.smul_apply, smul_eq_mul, Flow.shift, ← big _, lift_apply, slow]
        split; swap; positivity
        refine (le_of_abs_le (decay _)).trans ?_
        rw [mul_assoc M, ← exp_add]; gcongr _ * exp ?_
        simp only [Flow.pos_mul, Flow.pos_inv, Z.pos_real]; clear * - lo hi; grind only [abs, max_def]
    simpa using (eq _ (mem r 0)).trans <| eq_of_recurrence (x := fun k => ℓ (lift S (Θ <| · - (r + k * s)))) (y := fun k => ∑' σ, g σ * Θ (σ - (r + k * s)))
      (C := (∑' σ, g σ * exp (1 / 2 * σ)) * C * exp (-r / 2)) s0 (fun k => pos _ (mem r k) (lift_nonneg fun _ => (p _).le))
      (fun _ => tsum_nonneg fun σ => mul_nonneg (g0 σ) (p _).le)
      (fun k => (le_of_abs_le (tsum_of_norm_bounded (mid _) (term _))).trans_eq (by rw [mul_assoc _ (exp _), ← exp_add]; ring_nf))
      (fun k => by
        have a := (e r k).trans ((((band (r + k * s + s + s)).mul_left (exp s)).add (band (r + k * s))).add ((band (r + k * s + s)).mul_left (-(1 + exp s)))
          |>.congr_fun fun σ => by rw [ripple]; ring).tsum_eq
        rw [show ripple s Θ (r + k * s) = exp s • (Θ <| · - (r + k * s + s + s)) + (Θ <| · - (r + k * s)) + (-(1 + exp s)) • (Θ <| · - (r + k * s + s)) from rfl] at a
        simp only [map_add, map_smul, smul_eq_mul] at a
        simp only [Int.cast_add, Int.cast_one, add_one_mul, ← add_assoc]; linarith)
      fun ε q => by
        obtain ⟨⟨j, a⟩, i, b⟩ := And.intro (far (ε / (M * exp (2 * s))) (by positivity)).1 (far (ε / (M * exp (2 * s) * exp (-r))) (by positivity)).2
        refine ⟨(near j).imp fun k l => l.2.trans ((le_div_iff₀' (by positivity)).1 a), (near i).imp fun k l => l.2.trans ?_⟩
        grw [b, l.1, exp_add]; field_simp; rfl
  have inv (σ : ℝ) : exp (σ / 2) * exp (-σ / 2) = 1 := by rw [← exp_add]; simp [neg_div]
  have m : Ω ∈ 𝓔 := by simpa using mem' 0
  refine ⟨τ, ⟨nonneg, ⟨Ω, m, big⟩, fun {W} w => ?_⟩, eq⟩
  have := hasSum_of_translates (ν := τ ∘ₗ lift S ∘ₗ .mulLeft ℝ fun σ => exp (σ / 2)) (Θ := fun σ => exp (-σ / 2) * Θ σ) (g := fun σ => g σ * exp (σ / 2))
    (fun f M z l => nonneg (𝓔.smul_mem |M| m) (lift_nonneg fun σ => mul_nonneg (exp_pos _).le (z σ)) fun u => ?_)
    ⟨by have := fast.1; fun_prop, fun c => (fast.2 (c + 1 / 2)).imp fun C l t => by grw [abs_mul, abs_exp, l, mul_left_comm, ← exp_add]; ring_nf; rfl⟩
    (fun σ => mul_pos (exp_pos _) (p σ)) (fun σ => mul_nonneg (g0 σ) (exp_pos _).le) ?_ (fun r => ?_) w
  · simpa [Pi.mul_def, mul_assoc (g _), ← mul_assoc (exp _), inv] using this
  · grw [Pi.smul_apply, smul_eq_mul, ← big _, LinearMap.comp_apply, lift_apply, slow]
    split; swap; positivity
    grw [LinearMap.mulLeft_apply, Pi.mul_apply, l, mul_left_comm, ← exp_add, ← le_abs_self M, abs_neg]; ring_nf; rfl
  · filter_upwards [Ioo_mem_nhds (a := -(1 / 2)) (b := 1 / 2) (by simp) (by simp)] with c m
    exact (sum (1 / 2 + c) (by linarith [m.1]) (by linarith [m.2])).congr fun σ => by rw [mul_assoc, ← exp_add]; ring_nf
  have k (σ : ℝ) : exp (σ / 2) * (exp (-(σ - r) / 2) * Θ (σ - r)) = exp (r / 2) * Θ (σ - r) := by rw [← mul_assoc, ← exp_add]; ring_nf
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.mul_def, mul_assoc (g _), k, mul_left_comm (g _), tsum_mul_left, ← same]
  exact (τ ∘ₗ lift S).map_smul (exp (r / 2)) (Θ <| · - r)

end FormsAsCovers.Cover.Link
