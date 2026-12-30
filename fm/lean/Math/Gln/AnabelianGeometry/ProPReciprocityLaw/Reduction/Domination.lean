import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Isotypic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Reduction.Fock
open Matrix Family Rosati
open Forms.Siegel.Theta (e_eq_one_iff)

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {g g' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {Ω' : Matrix (Fin g') (Fin g') ℂ} {B B' : Matrix (Fin (g + g)) (Fin (g + g)) ℚ} {f f' : (Fin (g + g) → ℝ) → ℂ}

theorem exists_nsmul_mulVec_eq {d d' : ℕ} (α : Matrix (Fin d') (Fin d) ℚ) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ n : Fin d → ℤ, ∃ m : Fin d' → ℤ, M • α *ᵥ (Int.cast ∘ n) = Int.cast ∘ m := by
  refine ⟨α.den, α.den_ne_zero, fun n => ⟨α.num *ᵥ n, funext fun i => ?_⟩⟩
  have (j : Fin d) : (α.num i j : ℚ) = α.den * α i j := by
    rw [← α.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 α.den_ne_zero)]
  simp [mulVec, dotProduct, this, Finset.mul_sum, mul_assoc]

variable (ι Ω B f) in
structure IsNormalised : Prop where
  mem : f ∈ sections Ω B
  isInvariant : ∃ N ≠ 0, IsInvariant B N f
  apply_zero : f 0 = 1
  norm_le : ∀ x, ‖ι (f (toReal x))‖ ≤ 1

namespace IsNormalised

theorem mul (h : IsNormalised ι Ω B f) (h' : IsNormalised ι Ω B' f') : IsNormalised ι Ω (B + B') (f * f') where
  mem := SetLike.mul_mem_graded h.mem h'.mem
  isInvariant := by
    obtain ⟨⟨N, hN, H⟩, N', hN', H'⟩ := And.intro h.isInvariant h'.isInvariant
    exact ⟨N * N', mul_ne_zero hN hN', fun n => by
      rw [weyl_mul, H.of_dvd (dvd_mul_right ..), H'.of_dvd (dvd_mul_left ..)]⟩
  apply_zero := by simp [h.apply_zero, h'.apply_zero]
  norm_le x := by grw [Pi.mul_apply, map_mul, norm_mul, h.norm_le, h'.norm_le, mul_one]

theorem pow (h : IsNormalised ι Ω B f) (k : ℕ) : IsNormalised ι Ω (k • B) (f ^ k) where
  mem := SetLike.pow_mem_graded k h.mem
  isInvariant := h.isInvariant.imp fun _ H => ⟨H.1, fun n => by rw [weyl_pow, H.2]⟩
  apply_zero := by simp [h.apply_zero]
  norm_le x := by grw [Pi.pow_apply, map_pow, norm_pow, h.norm_le, one_pow]

protected theorem pullback (h : IsNormalised ι Ω B f) {α} (hα : IsRationalHom Ω' Ω α) :
    IsNormalised ι Ω' (αᵀ * B * α) (pullback α f) where
  mem := pullback_mem_sections h.mem hα
  isInvariant := by
    obtain ⟨⟨N, hN, H⟩, M, hM, H'⟩ := And.intro h.isInvariant (exists_nsmul_mulVec_eq α)
    exact ⟨N * M, mul_ne_zero hN hM, H.pullback H'⟩
  apply_zero := by simp [pullback, h.apply_zero]
  norm_le x := by rw [pullback_toReal]; exact h.norm_le _

end IsNormalised

variable (ι) in
theorem exists_isNormalised (hP : Parallelogram) (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) :
    ∃ θ, IsNormalised ι Ω (riemannForm ℚ g) θ ∧ IsInvariant (riemannForm ℚ g) 2 θ ∧
      ∀ x, ‖ι (θ (toReal x))‖ ≤ Real.exp (-tropicalTheta ι Ω ((2 : ℚ) • x)) := by
  obtain ⟨flat, M, hM, H⟩ := hP p g ι Ω hp hΩ
  simp only [halfNorms_eq_range] at H
  obtain ⟨m, hm⟩ := (H 0).1
  simp only [zero_add, flat.map_zero, neg_zero, Real.exp_zero, mul_one] at hm
  let b := toReal ((2⁻¹ : ℚ) • Int.cast ∘ m)
  let θ := (theta Ω b)⁻¹ • weyl (riemannForm ℚ g) b (theta Ω)
  have hi : IsInvariant (riemannForm ℚ g) 2 θ := fun n => by
    rw [map_smul, ← intCast_comp_nsmul, weyl_intCast_weyl_theta, semicharacter_two_nsmul, intCast_comp_nsmul,
      mulVec_smul, dotProduct_smul, smul_dotProduct, riemannForm_intCast]
    simp [θ, b]
  have le (x) : ‖ι (θ (toReal x))‖ ≤ Real.exp (-tropicalTheta ι Ω ((2 : ℚ) • x)) := by
    simp only [θ, b, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, map_inv₀, norm_inv, hm, norm_map_weyl]
    exact (inv_mul_le_iff₀ hM).2 ((H _).2 ⟨m, by simp⟩)
  have hb : theta Ω b ≠ 0 := fun h => hM.ne' (by rw [← hm, h, map_zero, norm_zero])
  exact ⟨θ, ⟨Submodule.smul_mem _ _ (weyl_mem_sections (theta_mem_sections hΩ) _), ⟨2, two_ne_zero, hi⟩,
    by simp [θ, hb], fun x => (le x).trans (by simpa using flat.nonneg _)⟩, hi, le⟩

theorem norm_prod_sub_pow_lt {κ : Type} (s : Finset κ) {a : ℂ_[p]} {b : κ → ℂ_[p]} {r : ℝ} (hr : 0 < r)
    (ha : ‖a‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (h : ∀ i, ‖b i‖ < r) : ‖∏ i ∈ s, (a - b i) - a ^ s.card‖ < r := by
  have sub (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, show (a - b i) * ∏ i ∈ s, (a - b i) - a ^ (s.card + 1) =
      (a - b i) * (∏ i ∈ s, (a - b i) - a ^ s.card) - a ^ s.card * b i by ring]
    refine (sub _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) ((sub _ _).trans (max_le ha (hb i)))).trans_lt ih
    · exact (mul_le_of_le_one_left (norm_nonneg _) (by grw [norm_pow, ha, one_pow])).trans_lt (h i)

theorem weyl_two_nsmul_add (m n : Fin (g + g) → ℤ) :
    weyl (riemannForm ℚ g) (toReal (2 • Int.cast ∘ (m + n))) f =
      weyl (riemannForm ℚ g) (toReal (2 • Int.cast ∘ m)) (weyl (riemannForm ℚ g) (toReal (2 • Int.cast ∘ n)) f) := by
  rw [weyl_weyl, phase_toReal, mulVec_smul, dotProduct_smul, smul_dotProduct, riemannForm_intCast,
    e_eq_one_iff.2 ⟨2 * n ⬝ᵥ riemannForm ℤ g *ᵥ m, by simp⟩, one_smul, ← map_add toReal, ← smul_add]
  congr 4
  ext
  simp

theorem IsNormalised.exists_level_two {θ} (h : IsNormalised ι Ω (riemannForm ℚ g) f)
    (hθ : IsNormalised ι Ω (riemannForm ℚ g) θ) (hi : IsInvariant (riemannForm ℚ g) 2 θ) :
    ∃ D : ℕ, ∀ k ≥ D, ∃ F ∈ sections Ω (k • riemannForm ℚ g), IsInvariant (k • riemannForm ℚ g) 2 F ∧ F 0 = -1 ∧
      ∀ x, ∃ n : Fin (g + g) → ℤ, ‖ι (F (toReal x))‖ ≤ ‖ι (f (toReal (x + 2 • Int.cast ∘ n)))‖ := by
  obtain ⟨N, hN, H⟩ := h.isInvariant
  have : NeZero N := ⟨hN⟩
  let W (n : Fin (g + g) → ℤ) := weyl (riemannForm ℚ g) (toReal (2 • Int.cast ∘ n)) f
  let s : Finset (Fin (g + g) → ZMod N) := .univ
  refine ⟨s.card, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_smul]
  refine ⟨(∏ r ∈ s, (θ - W (ZMod.cast ∘ r)) - θ ^ s.card) * θ ^ k,
    SetLike.mul_mem_graded (sub_mem ?_ (hθ.pow _).mem) (hθ.pow k).mem, fun m => ?_, ?_, fun x => ?_⟩
  · rw [← Finset.sum_const]
    exact SetLike.prod_mem_graded _ _ _ fun r _ => sub_mem hθ.mem (weyl_mem_sections h.mem _)
  · simp only [weyl_mul, map_sub, weyl_prod, weyl_pow, hi m]
    congr 2
    refine Fintype.prod_equiv (.addLeft (Int.cast ∘ m)) _ _ fun r => congrArg (θ - ·) <|
      (weyl_two_nsmul_add _ _).symm.trans (apply_cast_add W (fun n m => ?_) m r)
    simp only [W]
    rw [weyl_two_nsmul_add, intCast_comp_nsmul, smul_smul, H.of_dvd (dvd_mul_left ..)]
  · simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Finset.prod_apply, hθ.apply_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [W, h.apply_zero])]
    simp
  · by_contra! lt
    refine (norm_prod_sub_pow_lt s (b := fun r => ι (W (ZMod.cast ∘ r) (toReal x)))
      ((norm_nonneg _).trans_lt (lt 0)) (hθ.norm_le x) (fun r => (norm_map_weyl ..).trans_le (h.norm_le _))
      fun r => (norm_map_weyl ..).trans_lt (lt _)).not_ge ?_
    grw [Pi.mul_apply, map_mul, norm_mul, (hθ.pow k).norm_le]
    simp

theorem IsNormalised.exists_exp_le (hP : Parallelogram) (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω)
    (h : IsNormalised ι Ω (riemannForm ℚ g) f) : ∃ M : ℕ, M ≠ 0 ∧ ∀ x, ∃ n : Fin (g + g) → ℤ,
      Real.exp (-tropicalTheta ι Ω x) ≤ ‖ι (f (toReal ((2 * M : ℚ)⁻¹ • (x + Int.cast ∘ n))))‖ := by
  have flat := (hP p g ι Ω hp hΩ).1
  obtain ⟨θ, hθ, hi, -⟩ := exists_isNormalised ι hP hp hΩ
  obtain ⟨D, H⟩ := h.exists_level_two hθ hi
  obtain ⟨F, hF, hi, h₀, H⟩ := H (2 ^ D * 2 ^ D) (D.lt_two_pow_self.le.trans (Nat.le_mul_self _))
  refine ⟨2 ^ D * 2 ^ D, by positivity, fun x => ?_⟩
  let α : Matrix (Fin (g + g)) (Fin (g + g)) ℚ := (2 ^ D : ℚ)⁻¹ • 1
  have hα : αᵀ * ((2 ^ D * 2 ^ D) • riemannForm ℚ g) * α = riemannForm ℚ g := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    simp [α, smul_smul]
  obtain ⟨l, hl⟩ := flat.exists_inv_two_pow D x
  set y := (2 ^ D : ℚ)⁻¹ • (x + Int.cast ∘ l)
  obtain ⟨m, hm⟩ := exists_exp_le_norm ι hP hp hΩ (q := 2 ^ D) (f := pullback α F) (by simp [norm_two_eq_one hp])
    (by rw [← hα]; exact pullback_mem_sections hF (IsRationalHom.one.smul _))
    (by rw [← hα]; exact hi.pullback fun n => ⟨n, by ext; simp [α, smul_mulVec]⟩) (by simp [pullback, h₀]) y
  rw [pullback_toReal] at hm
  obtain ⟨n, hn⟩ := (H _).imp fun _ => hm.trans
  refine ⟨fun i => l i + m i + 4 * 2 ^ D * 2 ^ D * n i, le_trans ?_ (hn.trans_eq ?_)⟩
  · rw [Real.exp_le_exp, neg_le_neg_iff, hl]
    exact le_mul_of_one_le_left (flat.nonneg _) (one_le_pow₀ (by norm_num))
  · refine congrArg (fun x => ‖ι (f (toReal x))‖) (funext fun i => ?_)
    simp [α, y, smul_mulVec]
    field_simp
    ring

end MainClauses.AnabelianReciprocity.ProP.Reduction.Fock
