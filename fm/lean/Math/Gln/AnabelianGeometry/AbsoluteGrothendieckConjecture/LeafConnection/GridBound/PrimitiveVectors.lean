import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.NearEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Basic

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder Filter Topology
noncomputable section

theorem r2_quot {K : Type} [NormedField K] [IsUltrametricDist K] {c b g k g1 k1 g2 k2 : K} {N D η μ : ℝ}
    (hN : 0 < N) (hη0 : 0 ≤ η) (hη : η < 1) (hc : ‖c‖ = 1) (hk : ‖k‖ = N) (hk2 : ‖k2‖ = N)
    (hg1 : ‖g1‖ ≤ D * N) (e1 : ‖g2 - g1‖ ≤ η * (D * N)) (e2 : ‖k2 - k1‖ ≤ η * N)
    (hE : ‖c * g1 * k - g * k1 + b * k * k1‖ ≤ μ * (N * N)) :
    ‖c * (g2 / k2) - g / k + b‖ ≤ max μ (η * D) := by
  have hk1 : ‖k1‖ = N := by
    have : k1 = k2 + -(k2 - k1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hk2]; nlinarith), norm_neg, hk2]
    exact max_eq_left (by nlinarith)
  have h0 : k ≠ 0 := by rw [← norm_ne_zero_iff, hk]; exact hN.ne'
  have h1 : k1 ≠ 0 := by rw [← norm_ne_zero_iff, hk1]; exact hN.ne'
  have h2 : k2 ≠ 0 := by rw [← norm_ne_zero_iff, hk2]; exact hN.ne'
  have e : c * (g2 / k2) - g / k + b = (c * g1 * k - g * k1 + b * k * k1) / (k * k1) +
      c * ((g2 - g1) * k1 + -(g1 * (k2 - k1))) / (k2 * k1) := by field_simp; ring
  have hNN : 0 < N * N := mul_pos hN hN
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_div, norm_mul, hk, hk1, div_le_iff₀ hNN]; exact hE
  · rw [norm_div, norm_mul, norm_mul, hc, hk1, hk2, one_mul, div_le_iff₀ hNN]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, hk1]; nlinarith
    · rw [norm_neg, norm_mul]
      calc _ ≤ (D * N) * (η * N) := mul_le_mul hg1 e2 (norm_nonneg _) ((norm_nonneg _).trans hg1)
        _ = _ := by ring

variable {p : ℕ} [Fact p.Prime]

theorem r2_prim {h : ℕ} (j : ℕ) : ∀ a : Fin h → ℤ_[p], a ∉ pA p h (j + 1) →
    ∃ v ≤ j, ∃ a0 : Fin h → ℤ_[p], a0 ∉ pA p h 1 ∧ a = (p : ℤ_[p]) ^ v • a0 := by
  induction j with
  | zero => exact fun a ha => ⟨0, le_rfl, a, ha, by simp⟩
  | succ j ih =>
    intro a ha
    by_cases h1 : a ∈ pA p h 1
    · choose b hb using h1
      obtain ⟨v, hv, a0, h0, e⟩ := ih b fun hb2 => ha fun l => by
        rw [hb l, pow_one, pow_succ']; exact mul_dvd_mul_left _ (hb2 l)
      refine ⟨v + 1, by omega, a0, h0, funext fun l => ?_⟩
      rw [hb l, e]; simp; ring
    · exact ⟨0, by omega, a, h1, by simp⟩

variable {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

def r2_φ (j : Fin g ⊕ {i : Fin m // B.w i ≠ 0}) : Fin B.h → ℂ_[p] := Sum.elim B.c (fun i => B.b i) j
def functionalVariableIndex (j : Fin g ⊕ {i : Fin m // B.w i ≠ 0}) : Fin (m + 1) := Sum.elim (fun _ => 0) (fun i => i.1.succ) j
def functionalOptionIndex (j : Fin g ⊕ {i : Fin m // B.w i ≠ 0}) : Option (Fin g) := Sum.elim some (fun _ => none) j

theorem r2_wt_ne (j : Fin g ⊕ {i : Fin m // B.w i ≠ 0}) : B.wt (functionalVariableIndex B j) ≠ 0 := by
  rcases j with k | i
  · exact one_ne_zero
  · exact i.2

theorem r2_sep : ∃ s : ℝ, 0 < s ∧ ∀ a, a ∉ pA p B.h 1 → ∃ j, s ≤ ‖form (r2_φ B j) a‖ := by
  classical
  have hcl : IsClosed {a : Fin B.h → ℤ_[p] | a ∉ pA p B.h 1} := by
    have : {a : Fin B.h → ℤ_[p] | a ∉ pA p B.h 1} = {a | ‖a‖ < 1}ᶜ := by
      ext a
      simp only [pA, Set.mem_setOf_eq, Set.mem_compl_iff, pi_norm_lt_iff one_pos, pow_one, PadicInt.norm_lt_one_iff_dvd]
    rw [this]
    exact (isOpen_lt continuous_norm continuous_const).isClosed_compl
  have hz : Continuous (GaussFieldAbelConverse.zc p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have hc : Continuous fun a : Fin B.h → ℤ_[p] => ‖fun j => form (r2_φ B j) a‖ :=
    (continuous_pi fun j => continuous_finset_sum _ fun l _ =>
      (hz.comp (continuous_apply l)).mul continuous_const).norm
  obtain ⟨s, hs, h⟩ := hcl.isCompact.exists_forall_le' (a := 0) hc.continuousOn fun a ha => by
    rw [norm_pos_iff]
    intro h0
    have := B.sep a (fun k => congrFun h0 (Sum.inl k)) fun i hi => congrFun h0 (Sum.inr ⟨i, hi⟩)
    exact ha (by rw [this]; intro l; simp)
  refine ⟨s, hs, fun a ha => ?_⟩
  by_contra hn
  push Not at hn
  exact absurd ((pi_norm_lt_iff hs).2 hn) (not_lt.2 (h a ha))

theorem r2_fun (Y : Gal G B.H0) (H : Subgroup Y.Γ) (l : Option (Fin g) → G.CC → ℂ_[p])
    (h1 : ∀ k k', l (some k) (G.θ k') = if k = k' then 1 else 0) (h2 : l none 1 = 1)
    (hs : ∀ k, ∀ x ∈ characterKernelFixedField Y H, ∀ c : ℂ_[p], l k (G.io c * x) = c * l k x)
    (ha : ∀ k, ∀ x ∈ characterKernelFixedField Y H, ∀ y ∈ characterKernelFixedField Y H, l k (x + y) = l k x + l k y)
    (j : Fin g ⊕ {i : Fin m // B.w i ≠ 0}) (a : Fin B.h → ℤ_[p]) :
    l (functionalOptionIndex B j) (B.β (functionalVariableIndex B j) a) = form (r2_φ B j) a := by
  classical
  rcases j with k | i
  · change l (some k) (∑ k', G.θ k' * G.io (form (B.c k') a)) = form (B.c k) a
    have key : ∀ T : Finset (Fin g), l (some k) (∑ k' ∈ T, G.θ k' * G.io (form (B.c k') a)) =
        ∑ k' ∈ T, form (B.c k') a * if k = k' then 1 else 0 := fun T => by
      induction T using Finset.induction_on with
      | empty => simpa using hs (some k) 1 (one_mem _) 0
      | insert b T hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, ha _ _ (mul_mem (theta_mem_characterKernelFixedField Y H b) (io_mem_F Y H _)) _
          (sum_mem fun k' _ => mul_mem (theta_mem_characterKernelFixedField Y H k') (io_mem_F Y H _)), ih, mul_comm (G.θ b),
          hs _ _ (theta_mem_characterKernelFixedField Y H b), h1]
    rw [key]; simp
  · change l none (G.io (form (B.b i) a)) = form (B.b i) a
    simpa [h2] using hs none 1 (one_mem _) (form (B.b i) a)

theorem r2_eval_F (Y : Gal G B.H0) (H : Subgroup Y.Γ) (P : Fin (m + 1) → G.CC) (hP : ∀ j, P j ∈ Y.RestrictionKernelFixedSet H)
    (f : MvPolynomial (Fin (m + 1)) G.CC) (hf : ∀ I, MvPolynomial.coeff I f ∈ Y.RestrictionKernelFixedSet H) :
    MvPolynomial.eval P f ∈ characterKernelFixedField Y H := by
  rw [MvPolynomial.eval_eq']
  exact sum_mem fun I _ => mul_mem (hf I) (prod_mem fun i _ => pow_mem (show P i ∈ characterKernelFixedField Y H from hP i) _)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
