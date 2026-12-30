import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.BaseChange
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.HallLittlewoodBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Asymptotics
open Ramified (Ultra)
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓡" => localRep G v

attribute [-simp] Ultra.alg_apply

def Slow : Prop := ∃ c ≥ 0, ∃ N : ℕ, ∀ μ, C.IsDominant μ → size 𝓛 𝓡 (X μ) ≤ c * (1 + ∑ i, μ i : ℤ) ^ N

variable {G v}

theorem IsForm.norm_sq {π : G.points K →* H ≃ₗᵢ[ℂ] H} {A B} (e : star (oper 𝓛 π A) = oper 𝓛 π B) (ξ) : ⟪ξ, limit 𝓛 π (B * A) ξ⟫_ℂ = ‖limit 𝓛 π A ξ‖ ^ 2 := by
  simp only [limit, map_mul, Module.End.mul_apply, ← e, ← inner_alg]; exact inner_self_eq_norm_sq_to_K _

theorem IsForm.small {ξ} (h : IsForm χ 𝓛 𝓡 ξ) (bound : G.HeckeBound) {ν} (d : C.IsDominant ν) :
    ∃ (s : Finset C.Weyl) (z : _ → ℂ), (∀ w ∈ s, ‖z w‖ ≤ 1) ∧ limit 𝓛 𝓡 (theta 𝓛 (∏ w ∈ s, (X ν - algebraMap ℂ _ (z w)))) ξ = 0 := by
  obtain ⟨Λ, formula, eq⟩ := exists_formula 𝓛
  obtain ⟨M, M0, tower⟩ := Steinberg.exists_tower G h.inSpec
  obtain ⟨N, bound⟩ := exists_size_le bound
  obtain ⟨p, k, -, -, prime, power⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  have two := NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨s, z, le, zero⟩ := exists_small (C := C) (χ := χ) (a := fun j => (eval (χ ^ (1 + M * j))).toLinearMap ∘ₗ Λ ((v.asIdeal.absNorm : ℂ)⁻¹ ^ (1 + M * j))) M0
    (Q := v.asIdeal.absNorm ^ (M * N)) (by positivity) (formula.mem _ _ (fun j => eval (χ ^ (1 + M * j))) (pow_mem_sums (.mk0 _ (inv_ne_zero (𝓛).q_ne)) M) fun p => poly_induction p
      (fun μ => by simpa using pow_mem_sums (char μ χ) M) (fun _ _ p q => by simpa only [map_add] using! sums.add_mem p q) fun c _ p => by simpa only [map_smul] using! sums.smul_mem p c)
    (fun j p t s => by simp [formula.mul _ _ s]) (fun μ d => by
      obtain ⟨c, bound⟩ := bound p prime μ d
      refine .of_bound (Fintype.card C.Weyl * (c * v.asIdeal.absNorm ^ N)) ?_
      filter_upwards [eventually_ne_atTop 0, ((tendsto_pow_atTop_atTop_of_one_lt two).comp
        (tendsto_atTop_mono (g := (1 + M * ·)) (fun j => le_add_left (Nat.le_mul_of_pos_left j M0.bot_lt)) tendsto_id)).eventually bound] with j ne ⟨r, bound⟩
      obtain ⟨F, _, _, w, e, le, mem⟩ := tower j ne r
      obtain ⟨t, s, f⟩ := exists_symm (setting G w) (theta _ (X μ))
      have := eq (setting G w) (X μ)
      rw [f, ← smul_mul_assoc, ← map_smul] at this
      rw [LinearMap.comp_apply, inv_pow, ← Nat.cast_pow, ← e, show Λ (w.asIdeal.absNorm : ℂ)⁻¹ (X μ) = _ from ((bernstein _).cancel this).symm, map_smul]
      exact (norm_mul_le_of_le (norm_sum_le_of_le _ fun _ _ => (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (setting G w).norm_lt.le))
        ((mem t s).trans (bound F w (w.isPrime.mem_of_pow_mem (k * (1 + M * j)) (by simpa [e, power, pow_mul] using w.asIdeal.absNorm_mem)) e le t s f))).trans_eq (by simp; ring)) d
  refine ⟨s, z, le, ?_⟩
  generalize ∏ w ∈ s, (X ν - algebraMap ℂ _ (z w)) = r at zero
  obtain ⟨B, adj⟩ := exists_star 𝓛 𝓡 (theta 𝓛 r)
  obtain ⟨b, left⟩ := exists_left 𝓛 B
  obtain ⟨t, s, e⟩ := exists_symm 𝓛 (theta 𝓛 (b * r))
  have := eq 𝓛 (b * r)
  rw [e, ← smul_mul_assoc, ← map_smul] at this
  replace zero : eval χ t = 0 := by
    simpa [show Λ (v.asIdeal.absNorm : ℂ)⁻¹ (b * r) = _ from ((bernstein _).cancel this).symm, poincare_ne C (𝓛).ne] using zero b
  simpa [zero, norm_sq adj] using h.inner (A := B * theta 𝓛 r) s (by simp only [← e, map_mul, ← mul_assoc, left])

theorem norm_pow_le {V J : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Poly ι →ₗ[ℂ] V) {x} {B : ℝ} (pos : 0 ≤ B) (le : ∀ p, ‖f (x * p)‖ ≤ B * ‖f p‖) {s : Finset J} {z : J → ℂ}
    (small : ∀ w ∈ s, ‖z w‖ ≤ 1) {p} (zero : f (p * ∏ w ∈ s, (x - algebraMap ℂ _ (z w))) = 0) (k : ℕ) : ‖f (x ^ k * p)‖ ≤ (1 + k * (B + 1)) ^ s.card * ‖f p‖ := by
  induction s using Finset.cons_induction generalizing p k with
  | empty =>
    rw [Finset.prod_empty, mul_one] at zero
    exact le_trans (b := 0) (Nat.rec (by simpa) (fun k ih => by grw [pow_succ', mul_assoc, le, ih, mul_zero]) k) (by positivity)
  | cons w s _ ih =>
    rw [Finset.forall_mem_cons] at small
    rw [Finset.prod_cons, ← mul_assoc] at zero
    induction k with
    | zero => simp
    | succ k h =>
      have : ‖f (p * (x - algebraMap ℂ _ (z w)))‖ ≤ (B + 1) * ‖f p‖ := by
        grw [mul_comm, sub_mul, ← Algebra.smul_def, map_sub, map_smul, norm_sub_le, norm_smul, le, small.1, add_mul]
      rw [show x ^ (k + 1) * p = z w • (x ^ k * p) + x ^ k * (p * (x - algebraMap ℂ _ (z w))) by rw [Algebra.smul_def]; ring]
      grw [map_add, map_smul, norm_add_le, norm_smul, small.1, h, ih small.2 zero, this, Finset.card_cons]
      calc _ = (1 + k * (B + 1)) ^ s.card * (1 + (k + 1 : ℕ) * (B + 1)) * ‖f p‖ := by push_cast; ring
        _ ≤ _ := by rw [pow_succ]; gcongr; omega

variable (v) in
theorem slow_of_bound (bound : G.HeckeBound) : Slow G v := by
  obtain ⟨ω, wall⟩ : ∃ ω : ι → ι → ℤ, ∀ i j, C.A j ⬝ᵥ ω i = if j = i then C.A.det else 0 :=
    ⟨fun i => C.A.adjugate *ᵥ Pi.single i 1, fun _ _ => by rw [Spectrum.Induce.dot_adjugate]; simp [Pi.single_apply]⟩
  have det := C.finite.det_pos
  obtain ⟨B, pos, le⟩ := ((((Set.finite_Icc 0 fun _ => C.A.det).preimage (mulVec_injective C).injOn).union (Set.finite_range ω)).image
    fun μ => ‖oper 𝓛 𝓡 (theta 𝓛 (X μ))‖).bddAbove.exists_ge 0
  refine ⟨B * (2 * (B + 1)) ^ (Fintype.card C.Weyl * Fintype.card ι), by positivity, Fintype.card C.Weyl * Fintype.card ι, fun μ d => not_lt.1 fun lt => ?_⟩
  rw [mul_assoc, ← mul_pow, pow_mul, Int.cast_add, Int.cast_one] at lt
  have sum := Int.cast_nonneg (R := ℝ) (sum_nonneg d)
  obtain ⟨A, adj⟩ := exists_star 𝓛 𝓡 (theta 𝓛 (X μ))
  obtain ⟨t, s, e⟩ := exists_symm 𝓛 (A * theta 𝓛 (X μ))
  obtain ⟨χ, ξ, h, lt, -⟩ := exists_form s (sq_nonneg _) ((pow_lt_pow_left₀ lt (by positivity) two_ne_zero).trans_eq (c := size 𝓛 𝓡 t) (by
    rw [sq, size, size, ← CStarRing.norm_star_mul_self, ← e]; simp only [map_mul, star_mul, star_st, adj, mul_assoc]))
  rw [← h.inner s e, IsForm.norm_sq adj, norm_pow, Complex.norm_real, norm_norm] at lt
  refine lt.not_ge (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  obtain ⟨f, val, mul⟩ := exists_orbit 𝓡 ξ
  replace le (μ m p) : ‖f (X μ * p)‖ ≤ B * ‖f p‖ := mul .. ▸ (norm_alg _ _).trans (mul_le_mul_of_nonneg_right (le _ ⟨μ, m, rfl⟩) (norm_nonneg _))
  choose k div using fun i => Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (d i) det.le)
  rw [← val, show X μ = X (μ - ∑ i, k i • ω i) * X (∑ i, k i • ω i) by rw [← X_add, sub_add_cancel], X_sum, ← Finset.card_univ (α := ι)]
  refine (le _ (.inl ?_) _).trans (mul_le_mul_of_nonneg_left ?_ pos)
  · have this (j) : C.A j ⬝ᵥ (μ - ∑ i, k i • ω i) = C.A j ⬝ᵥ μ % C.A.det := by
      simp only [dotProduct_sub, dotProduct_sum, dotProduct_smul, wall]; simp [Int.emod_def, div, mul_comm]
    exact ⟨fun j => (Int.emod_nonneg _ det.ne').trans (this j).ge, fun j => (this j).trans_le (Int.emod_lt_of_pos _ det).le⟩
  have few (i) : (k i : ℝ) ≤ 2 * (∑ i, μ i : ℤ) := by
    refine mod_cast show (k i : ℤ) ≤ 2 * ∑ i, μ i from (div i).ge.trans ((Int.ediv_le_self _ (d i)).trans (Finset.mul_sum _ μ 2 ▸ Finset.sum_le_sum fun j _ => ?_))
    exact mul_le_mul_of_nonneg_right ((eq_or_ne i j).elim (by simp +contextual) fun ne => (C.finite.offDiag_nonpos i j ne).trans zero_le_two) (nonneg_of_dominant d j)
  generalize ((∑ i, μ i : ℤ) : ℝ) = S at sum few
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, val, h.eigen fun _ => map_one _]; simp [h.norm]
  | cons i T _ ih =>
    obtain ⟨s, z, small, zero⟩ := h.small bound (ν := ω i) fun j => by rw [wall]; omega
    rw [Finset.prod_cons, Finset.card_cons, pow_succ', show X (k i • ω i) = X (ω i) ^ k i by simp [X]]
    refine (norm_pow_le f pos (le _ (.inr ⟨i, rfl⟩)) small (by rw [mul, val, zero, map_zero]) _).trans (mul_le_mul ?_ ih (norm_nonneg _) (by positivity))
    exact (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) s.card_le_univ).trans (pow_le_pow_left₀ (by positivity) (by nlinarith [few i]) _)

end ArthurParameters.Change.KatoIdentity.Sign
