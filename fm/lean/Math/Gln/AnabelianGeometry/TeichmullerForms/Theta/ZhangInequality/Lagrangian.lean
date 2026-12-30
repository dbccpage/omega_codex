import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter Module Nil Siegel Topology

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  {δ : ℚ_[p]} {n : Type} [Fintype n] {ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]}

theorem exists_small (hδ : IsWeilUnit δ) : ∃ u v : ℕ → awayInt p, (∀ i, (u i).1 + (v i).1 * δ ≠ 0) ∧
    Tendsto (fun i => ((((u i).1 : ℝ), ((v i).1 : ℝ)), (u i).1 + (v i).1 * δ)) atTop (𝓝 0) := by
  obtain ⟨t, ht, h2, hq⟩ := hδ.quadratic
  have (i : ℕ) : ∃ a b : awayInt p, a.1 + b.1 * δ = δ ^ i ∧ a.1 ^ 2 + t * a.1 * b.1 + b.1 ^ 2 = 1 := by
    induction i with
    | zero => exact ⟨1, 0, by simp⟩
    | succ i ih =>
      obtain ⟨a, b, h, h'⟩ := ih
      exact ⟨-b, a + ⟨t, ht⟩ * b, by push_cast; linear_combination δ * h - b.1 * hq, by push_cast; linarith⟩
  choose a b hab h1 using this
  have bound {x y : ℚ} (h : x ^ 2 + t * x * y + y ^ 2 = 1) : ‖(x : ℝ)‖ ≤ √(4 / (4 - t ^ 2) : ℚ) := by
    refine Real.abs_le_sqrt (mod_cast (le_div_iff₀ ?_).2 ?_) <;> nlinarith [abs_lt.1 h2, sq_nonneg (t * x + 2 * y)]
  obtain ⟨c, -, φ, hφ, hc⟩ := (isCompact_closedBall (0 : ℝ × ℝ) _).tendsto_subseq
    (x := fun i => (((a i).1 : ℝ), ((b i).1 : ℝ)))
    fun i => mem_closedBall_zero_iff.2 (max_le (bound (h1 i)) (bound (y := a i) (by linarith [h1 i])))
  have e (i j) : (a i - a j).1 + (b i - b j).1 * δ = δ ^ i - δ ^ j := by
    push_cast
    linear_combination hab i - hab j
  refine ⟨fun i => a (φ (i + 1)) - a (φ i), fun i => b (φ (i + 1)) - b (φ i), fun i h => ?_, ?_⟩
  · rw [e, sub_eq_zero] at h
    exact (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 (by rintro rfl; simp at hq)) hδ.norm_lt_one
      (hφ i.lt_add_one)).ne (by simpa using congrArg norm h)
  · have := hc.prodMk_nhds ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hδ.norm_lt_one).comp hφ.tendsto_atTop)
    simp only [e]
    simpa using (this.comp (tendsto_add_atTop_nat 1)).sub this

theorem exists_eq_of_pairing (hι : IsLagrangian δ ι) {w} (hw : ∀ y, pairing w (ι y) = 0) : ∃ a, ι a = w := by
  classical
  let B : (n ⊕ n → ℚ_[p]) →ₗ[ℚ_[p]] Dual ℚ_[p] (n ⊕ n → ℚ_[p]) := ∑ i,
    ((LinearMap.mul _ _).compl₁₂ (.proj (.inl i)) (.proj (.inr i)) -
      (LinearMap.mul _ _).compl₁₂ (.proj (.inr i)) (.proj (.inl i)))
  have hB (x y) : B x y = pairing x y := by simp [B, pairing]
  have hi : Function.Injective B := fun x y h => funext fun i => by
    have := LinearMap.congr_fun h (Pi.single i.swap 1)
    cases i <;> simpa [hB, pairing, Pi.single_apply] using this
  have : (B ∘ₗ ι).range = ι.range.dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨y, rfl⟩; simp [hB, hι.pairing_eq]) ?_
    rw [LinearMap.finrank_range_of_inj (f := B ∘ₗ ι) (hi.comp hι.injective), eq_comm]
    simpa [LinearMap.finrank_range_of_inj hι.injective, hι.card_eq] using
      Subspace.finrank_add_finrank_dualAnnihilator_eq ι.range
  exact (this.ge (show B w ∈ _ by simpa [hB] using hw)).imp fun _ h => hi h

def Shrinks (ε : ℕ → ℚ_[p]) (Λ : Submodule ℚ (Dual ℚ_[p] U)) (ω : Curvature p U) : Prop :=
  ∀ ξ ∈ Λ, ∃ n, Tendsto n atTop (bohr Λ) ∧ ∀ j, contract (n j).2 ω = ε j • ξ

theorem Shrinks.add_self {ε Λ} {ω : Curvature p U} (h : Shrinks ε Λ ω) : Shrinks ε Λ (ω + ω) := fun ξ hξ =>
  (h _ (Λ.smul_mem (1 / 2) hξ)).imp fun n h =>
    ⟨h.1, fun j => by rw [map_add, h.2, ← smul_add, ← add_smul, add_halves, one_smul]⟩

variable (U) in
theorem exists_shrinks (hδ : IsWeilUnit δ) : ∃ ε : ℕ → ℚ_[p], (∀ j, ε j ≠ 0) ∧ ∀ (n : Type) [Fintype n]
    (ι : U →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]), IsLagrangian δ ι → Shrinks ε (coordSpan ι) (thetaCurvature ι) := by
  classical
  obtain ⟨u, v, h0, h⟩ := exists_small hδ
  choose i hi using fun j : ℕ => ((h.const_smul j.factorial).norm.eventually_le_const
    (u := (1 / (j + 1) : ℝ)) (by rw [smul_zero, norm_zero]; positivity)).exists
  have h := squeeze_zero_norm hi tendsto_one_div_add_atTop_nhds_zero_nat
  have hr (r : ℚ) : ∀ᶠ j : ℕ in atTop, r * j.factorial ∈ awayInt p := (eventually_ge_atTop r.den).mono fun j hj => by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial r.pos hj
    simpa [hk, ← mul_assoc] using intCast_mem (awayInt p) (r.num * k)
  refine ⟨fun j => j.factorial * ((u (i j)).1 + (v (i j)).1 * δ), by simp [h0, Nat.factorial_ne_zero],
    fun n _ ι hι ξ hξ => ?_⟩
  obtain ⟨γ, hγ : contract γ _ = _⟩ := (support_thetaCurvature hι.independent).ge hξ
  obtain ⟨γ', hγ' : contract γ' _ = _⟩ := (support_thetaCurvature hι.independent).ge (hι.smul_mem ξ hξ)
  obtain ⟨a, ha⟩ := exists_eq_of_pairing hι (w := fun k => γ' (.proj k ∘ₗ ι) - δ * γ (.proj k ∘ₗ ι)) fun y => by
    have : contract γ' (thetaCurvature ι) y - δ * contract γ (thetaCurvature ι) y = 0 := by simp [hγ, hγ']
    simp only [← this, thetaCurvature, map_sum, LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, pairing]
    exact Finset.sum_congr rfl fun k _ => by simp [Rat.smul_def]; ring
  refine ⟨fun j => ((j.factorial * (v (i j)).1 : ℚ_[p]) • a,
    (j.factorial * (u (i j)).1) • γ + (j.factorial * (v (i j)).1) • γ'), tendsto_bohr.2 fun η hη => ⟨?_, ?_⟩,
    fun j => by ext; simp [hγ, hγ', Rat.smul_def]; ring⟩
  · simpa using (h.fst_nhds.fst_nhds.mul_const (γ η : ℝ)).add (h.fst_nhds.snd_nhds.mul_const (γ' η : ℝ))
  have hηa : η a = γ' η - δ * γ η := by
    induction hη using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact congrFun ha k
    | zero => simp
    | add _ _ _ _ h h' => simp [h, h']; ring
    | smul _ _ _ h => simp [h, Rat.smul_def]; ring
  filter_upwards [hr (γ η), hr (γ' η), (h.snd_nhds.mul_const (-γ η : ℚ_[p])).norm.eventually_le_const (u := 1) (by simp)]
    with j h₁ h₂ h₃
  refine ⟨?_, (congrArg norm ?_).trans_le h₃⟩
  · simpa [mul_rotate (γ η), mul_rotate (γ' η)] using add_mem (mul_mem h₁ (u (i j)).2) (mul_mem h₂ (v (i j)).2)
  · simp [hηa]
    ring

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
