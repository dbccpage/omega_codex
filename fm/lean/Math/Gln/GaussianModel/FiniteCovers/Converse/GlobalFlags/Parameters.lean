import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Rounding

noncomputable section
namespace FiniteCoverTheory.Converse.Global.Board
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (mass comass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Y : Flow} {w M : ℕ} {j R : ℝ}

structure Sized (B : Board L Y) (C : Motives.Curve D Y) (j R : ℝ) (M : ℕ) : Prop where
  big : (10000 : ℝ) ≤ M
  weighs : exists_weighs.choose ≤ M
  one_le : 1 ≤ B.β
  le_R : B.β * (B.b - B.a + 1) ≤ R
  R_le : R ≤ M
  N_le : B.N ≤ M
  thick : B.μ ∈ Icc ((M : ℝ)⁻¹ ^ 3) ((M : ℝ)⁻¹ ^ 2)
  pos : 0 ≤ j
  j_le : (5 * j) ^ 4 ≤ M
  le_exp : (M : ℝ) ^ 50 ≤ exp j
  cells : IsCells C.energy B.a B.b (2 * j) B.U
  good (p : Nat.Primes) : M < p → p ∈ C.good

namespace Sized
variable {B : Board L Y} {C : Motives.Curve D Y} (z : B.Sized C j R M) (h : B.Fits C)
include z

theorem top_mem : B.top ∈ Icc B.μ (R * B.μ) := by
  have := B.μ_pos
  rw [top, mul_right_comm]
  exact ⟨le_mul_of_one_le_left this.le (one_le_mul_of_one_le_of_one_le z.one_le B.one_le), by gcongr; linarith [z.le_R, z.one_le]⟩

theorem price_bandHeightBound_le_exp : B.price C ≤ exp B.b := by
  have ⟨⟨β0, μ0⟩, big⟩ := And.intro (And.intro B.β_pos B.μ_pos) z.big
  have a i : comass (B.ψ i) ≤ exp B.b * mass (B.ψ i) := by
    rw [mass, ← integral_const_mul]
    refine integral_mono ((B.isOpen_ψ i).profile.integrable_mul Y.continuous_exp) ((B.isOpen_ψ i).profile.integrable.const_mul _) fun y => ?_
    by_cases m : y ∈ B.U i
    exacts [mul_le_mul_of_nonneg_right (exp_le_exp.2 (B.subset i m).2.le) ((B.isOpen_ψ i).1 y), by simp [constIndicatorProfile, m]]
  have e i : C.energy (B.ψ i) = _ := (congrArg _ (slab_eq_smul_slab_one ..)).trans <|
    C.energy_const_smul (Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (B.isOpen i) ((B.subset i).trans (preimage_mono Ioo_subset_Icc_self))) μ0
  have b := ENNReal.toReal_le_of_le_ofReal (by positivity) z.cells.energy_le
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top z.cells.energy_le))] at b
  simp only [price, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), Finset.sum_add_distrib, ← Finset.mul_sum]
  have β : B.β ≤ M := by nlinarith [z.le_R, z.R_le, B.one_le]
  have k : (2 * j) ^ 4 ≤ M := le_trans (by have := z.pos; gcongr; norm_num) z.j_le
  grw [b, Finset.sum_le_sum fun i _ => a i, ← Finset.mul_sum, B.sum_mass, k]
  calc _ = (2 * B.top + 4 * B.β ^ 2 * B.μ ^ 2 * M) * exp B.b := by rw [top]; ring
    _ ≤ _ := by grw [z.top_mem.2, z.R_le, β, z.thick.2]; have : (0 : ℝ) < M := (by linarith); field_simp; linarith

theorem exists_flags {E : Widening L w} (s : E.Suits C) (on : ∀ i, (B.mark i).In (On E.W ·)) (sub : Subadditive C) :
    ∃ V₁ V : L.SubspaceFlag, (∀ y ∈ [V₁, V], y.LawSupportedIn (Icc (-R) R) ∧ -(10 * R / M) ≤ y.mean) ∧
      ∃ σ ≤ (M : ℝ)⁻¹, ∀ τ, h.IsStep E ((M ^ 10 : ℕ) : ℝ)⁻¹ (3 / M) (M ^ 8 * exp B.b) ((τ - σ) * B.μ) (V₁ τ) (V τ) := by
  have ⟨⟨t0, μ0⟩, big⟩ := And.intro (And.intro B.top_pos B.μ_pos) z.big
  have M0 : (0 : ℝ) < M := by linarith
  have R0 : 0 < R := pos_of_mul_pos_left (t0.trans_le z.top_mem.2) μ0.le
  obtain ⟨V₁, V, a, b⟩ := h.exists_flags (M := M) (η := 2 * B.top / (5 * M ^ 2)) (δ := ((M ^ 10 : ℕ) : ℝ)⁻¹) (θ := 3 / M) (H := M ^ 8 * exp B.b) s on sub
    (by grw [z.price_bandHeightBound_le_exp, z.N_le, ← z.top_mem.1, ← z.thick.1]; field_simp; nlinarith) (by positivity) (by exact_mod_cast (by linarith : (3 : ℝ) ≤ M))
    (by field_simp) (by push_cast; field_simp; grw [← z.top_mem.1, ← z.thick.1]; field_simp; grw [← big]; norm_num)
    (by grw [z.top_mem.2, z.R_le, z.thick.2]; field_simp; norm_num)
  refine ⟨B.μ⁻¹ • V₁, B.μ⁻¹ • V, (List.forall_mem_map (f := (B.μ⁻¹ • ·)) (l := [V₁, V])).2 fun y m => ⟨?_, ?_⟩, 2 * B.top / (5 * M ^ 2) / B.μ, ?_, fun τ => ?_⟩
  · rw [Flag.smul_eq _ (inv_pos.2 μ0).le]
    refine (a y m).1.comp _ measurableSet_Icc fun t m => ?_
    rw [mem_Icc, le_inv_mul_iff₀ μ0, inv_mul_le_iff₀ μ0]; constructor <;> linarith [m.1, m.2, z.top_mem.2]
  · grw [mean_smul _ (inv_pos.2 μ0).le, ← (a y m).2, mul_neg, neg_le_neg_iff, z.top_mem.2]
    calc _ = R * (6 / M + 4 * R * B.μ) := by field_simp; ring
      _ ≤ R * (6 / M + 4 * M * (M : ℝ)⁻¹ ^ 2) := by gcongr; exacts [z.R_le, z.thick.2]
      _ = _ := by field_simp; ring
  · grw [z.top_mem.2, z.R_le]; field_simp; norm_num
  simpa only [Flag.smul_apply _ (inv_pos.2 μ0), div_inv_eq_mul, sub_mul, div_mul_cancel₀ _ μ0.ne'] using b (τ * B.μ)

theorem beyond {u ξ : ℝ} (thin : u ≤ (M : ℝ)⁻¹ ^ 100) (high : M ^ 101 * exp B.b ≤ u * exp ξ) :
    h.Beyond (M ^ 10 : ℕ) (ξ - 1) (3 / ((M ^ 10 : ℕ) : ℝ) ^ 5) u := by
  have big := z.big
  have M0 : (0 : ℝ) < M := by linarith
  have u0 : 0 < u := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) high) (exp_pos _).le
  have le : (M : ℝ) < M ^ 10 := lt_self_pow₀ (by linarith) (by norm_num)
  replace high : ((M : ℝ) ^ 10) ^ 10 * exp B.b ≤ u * exp (ξ - 1) := by
    grw [exp_sub, ← mul_div_assoc, ← high, show exp 1 ≤ M by linarith [exp_one_lt_three]]; apply le_of_eq; field_simp
  replace thin : u ≤ ((M : ℝ) ^ 10)⁻¹ ^ 10 := thin.trans_eq (by ring)
  push_cast; generalize (M : ℝ) ^ 10 = Q at *
  have Q0 := M0.trans le
  have pow {n} (p : n ≠ 0) : Q ≤ Q ^ n := le_self_pow₀ (by linarith) p
  have far : Q ^ 20 ≤ exp (ξ - 1 - B.b) := by
    grw [thin] at high; rw [exp_sub _ B.b]; field_simp at high ⊢; exact high
  refine ⟨by linarith, by nlinarith [z.le_R, z.R_le, z.one_le, B.one_le], by field_simp; linarith [pow three_ne_zero], ⟨u0, thin⟩, ?_,
    fun p l => z.good p ?_, fun x l => (exists_weighs.choose_spec.2 B x _ (by positivity)).trans ?_⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by simp; ring)) (z.price_bandHeightBound_le_exp.trans ?_)
    grw [mul_assoc, ← high]; apply le_of_eq; field_simp
  · exact_mod_cast le.trans_le ((pow (by norm_num)).trans (far.trans ((le_log_iff_exp_le (mod_cast p.2.pos)).1 l)))
  have : exp (-(x - B.b) / 4) ≤ Q⁻¹ ^ 5 := le_of_pow_le_pow_left₀ four_ne_zero (by positivity) <| by
    rw [← exp_nat_mul, ← pow_mul, inv_pow]; grw [far, ← exp_neg]; gcongr; push_cast; linarith
  grw [z.weighs, this, le.le]; field_simp; nlinarith [pow two_ne_zero]

theorem exists_cylinder {T : SlidingFunctions.Frobenius D Z} {r : Onto Z Y} (frob : ∀ ω, C.frob ω = r (T.θ ω)) {I : Type} [Fintype I] {U : I → Set Y} {u ξ : ℝ}
    {m : Z → L.SubspaceFlag} {W} (on : ∀ i, (B.mark i).In (On W ·)) (n : 0 < w) (c : IsCells C.energy ξ (ξ + 1) (5 * j) U) (thin : u ≤ (M : ℝ)⁻¹ ^ 100)
    (high : M ^ 101 * exp B.b ≤ u * exp ξ) (mk : Marked m) : ∃ F : I → L.SubspaceFlag, (∀ g, (F g).In (On W ·) ∧ (F g).mean = 0 ∧ (F g).LawSupportedIn (Icc (-R) R)) ∧
      (∃ d : Z → ℝ, IntegrableOn d (SlidingFunctions.unitBand Z ξ) ∧ (∀ g z, r z ∈ U g → d2 (F g) (T.avg m (-log B.μ) z) ≤ d z) ∧
        ∫ z in SlidingFunctions.unitBand Z ξ, d z ≤ 4 * (∫ ζ, d2 (B.marking r ζ) (m ζ)) + (M : ℝ)⁻¹) ∧
      ∀ τ X, h.Near w ((M ^ 10 : ℕ) : ℝ)⁻¹ (3 / M) (τ * B.μ) X → ∑ g, w * exc X (C.K w (constIndicatorProfile u (U g)) ⊔ F g τ) ≤ 5 / M * u := by
  have ⟨big, β0⟩ := And.intro z.big B.β_pos
  have M0 : (0 : ℝ) < M := by linarith
  have far := z.beyond h thin high
  have le : (M : ℝ) ^ 2 ≤ (M ^ 10 : ℕ) := by push_cast; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have e : exp (-j) ≤ 1 / ((M ^ 10 : ℕ) : ℝ) ^ 5 := by grw [exp_neg, ← z.le_exp]; apply le_of_eq; push_cast; ring
  generalize M ^ 10 = Q at *
  have MQ : (M : ℝ) ≤ Q := by nlinarith
  have Q0 := M0.trans_le MQ
  obtain ⟨F, a, ⟨d, i, b, c⟩, k⟩ := h.exists_cylinder (θ := 3 / M) (v := 16 / Q ^ 5) frob on n (by positivity) c far
    (le_trans (exp_le_exp.2 (by linarith [z.pos])) e) 
    (by grw [z.j_le, ← le, sq]; gcongr; rw [← one_add_one_eq_two, exp_add]; nlinarith [exp_one_lt_three, exp_pos 1])
    ((B.volume_bad z.cells.1 (exp_pos _).le (by positivity) (by positivity)).trans (by
      have : exp (2 * (2 * j)) * exp (-(5 * j)) = exp (-j) := by rw [← exp_add]; ring_nf
      simp only [div_eq_mul_inv] at e ⊢; linarith)) mk
  refine ⟨F, fun g => ⟨(a g).1, (a g).2.1, (a g).2.2.mono (Icc_subset_Icc (neg_le_neg z.le_R) z.le_R)⟩, ⟨d, i, b, c.trans ?_⟩,
    fun τ X near => (k τ X near).trans (mul_le_mul_of_nonneg_right ?_ far.thin.1.le)⟩
  · have : 8 * B.β * (16 / Q ^ 5) + 2 * (3 / Q ^ 5) * (B.β * (4 * Q)) ≤ (M : ℝ)⁻¹ := by
      grw [MQ, show B.β ≤ Q by nlinarith [z.le_R, z.R_le, B.one_le]]; field_simp; nlinarith [show (Q : ℝ) ≤ Q ^ 2 by nlinarith]
    linarith
  have : (Q : ℝ)⁻¹ + Q ^ 2 * (4 * (16 / Q ^ 5)) ≤ 2 / M := by grw [MQ]; field_simp; nlinarith
  simp only [div_eq_mul_inv] at this ⊢; linarith

end Sized
end FiniteCoverTheory.Converse.Global.Board
