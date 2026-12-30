import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.TwistedSumBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.CharacterExponential

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

theorem tr_beta_add (i : Fin (m + 1)) (a b : Fin B.h → ℤ_[p]) : B.β i (a + b) = B.β i a + B.β i b := by
  have h1 : ∀ c : Fin B.h → ℂ_[p], form c (a + b) = form c a + form c b := fun c => by
    simp [form, add_mul, sum_add_distrib]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [beta_zero_eq_sum_separatedCoordinates, separatedCoordinates, Sum.elim_inl, h1, map_add, mul_add, sum_add_distrib]
  · simp only [tr_betaS, separatedCoordinates, Sum.elim_inr, h1, map_add]

theorem tr_norm_y {k : ℕ} {y : ℂ_[p]} (hy : ‖y - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) : ‖y‖ = 1 := by
  have hp := one_lt_prime_cast_real₅ (p := p)
  have h1 : ‖y - 1‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one]
    exact hy.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hp (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rw [sub_add_cancel, max_eq_right h1.le, norm_one] at h2
  exact h2

theorem tr_half (hInd : IndependenceStatement p) (k0 : Fin g) (r : Fin (m + 1) → ℝ) (hr : GenericAtAllScales B.β r) :
    ∃ m' : ℕ, ∀ (k : ℕ) (ν : PS m G.CC → ℝ), IsMultiplicativeSpectralNorm B.β (pr p (m' + k : ℕ) r) ν →
    ∀ (T : Finset (Fin B.h → ℤ)) (x : (Fin B.h → ℤ) → G.CC) (y : Fin B.h → ℂ_[p]),
      (∀ a ∈ T, x a ∈ tr_C1 G (coefficientThetaIndices B k0)) → (∀ l, ‖y l - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) →
      ν (∑ a ∈ T, MvPowerSeries.C (G.io (∏ l, y l ^ a l) * x a) * br B.β (tr_j p B.h a)) ≤
        ν (∑ a ∈ T, MvPowerSeries.C (x a) * br B.β (tr_j p B.h a)) := by
  obtain ⟨A, hA, hexp⟩ := tr_exp B
  have hp := one_lt_prime_cast_real₅ (p := p)
  have hr0 : ∀ i, 0 < r i := fun i => by simpa [pr] using (hr 0 i).1
  have hev : ∀ᶠ m' : ℕ in Filter.atTop, ∀ i, A * (p : ℝ) ^ 2 / r i ≤ (p : ℝ) ^ m' :=
    Filter.eventually_all.2 fun i => (tendsto_pow_atTop_atTop_of_one_lt hp).eventually_ge_atTop _
  obtain ⟨m', hm'⟩ := hev.exists
  refine ⟨m', fun k ν hν T x y hx hy => ?_⟩
  set R := pr p (m' + k : ℕ) r
  have hG : Gen B.β R := hr _
  have hR : ∀ i, 0 < R i := fun i => (hG i).1
  have hAR : ∀ i, A * (p : ℝ) ^ (k + 2) ≤ R i := fun i => by
    have h1 := (div_le_iff₀ (hr0 i)).1 (hm' i)
    have h2 : R i = (p : ℝ) ^ k * ((p : ℝ) ^ m' * r i) := by
      simp only [R, pr, zpow_natCast]; ring
    rw [h2, pow_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hI0 := hInd G.CC m R G.norm_p fun i => ⟨(hG i).1, (hG i).2.1⟩
  have hI : tr_IndAt p G.CC R := ⟨fun y hy => (hI0.1 y hy).1, hI0.2⟩
  have hy1 : ∀ l, ‖y l‖ = 1 := fun l => tr_norm_y (hy l)
  have hy0 : ∀ l, y l ≠ 0 := fun l h => by simpa [h] using hy1 l
  obtain ⟨D, hD, hχ⟩ := hexp k (tr_rho R) (fun j => by cases j <;> exact hAR _) y hy
  refine tr_le (tr_beta_add B) hR hG hI hν (C := tr_C1 G (coefficientThetaIndices B k0)) (χ := fun a => G.io (∏ l, y l ^ a l))
    (fun a b => ?_) (by simp) (fun a => ?_) (fun S n z K hz hs hK => ⟨?_, fun I => ?_⟩) T x hx
  · rw [← map_mul, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun l _ => zpow_add₀ (hy0 l) _ _
  · simp [G.io_norm, norm_prod, hy1]
  · exact tr_restr_sum _ _ fun a ha => ⟨_, gaussLe_mul (fun i => (hR i).le) (gaussLe_C _) (hI.1 _ (hs a ha))⟩
  · have h1 := tr_core B k0 R hR S z (fun a => tr_j p B.h (n a)) hz (fun a ha => tr_small B hR (hs a ha)) hD hK.2 I
    convert h1 using 4
    refine sum_congr rfl fun a ha => ?_
    rw [mul_comm (z a)]
    congr 3
    exact hχ (n a) (tr_small B hR (hs a ha))

theorem tr_of_ind (hInd : IndependenceStatement p) : CharacterTranslationIsometric p := by
  intro g m G B k0 _ r hr
  obtain ⟨m', hm'⟩ := tr_half B hInd k0 r hr
  refine ⟨m', fun k ν hν T x y hx hy => le_antisymm (hm' k ν hν T x y hx hy) ?_⟩
  have hy1 : ∀ l, ‖y l‖ = 1 := fun l => tr_norm_y (hy l)
  have hy0 : ∀ l, y l ≠ 0 := fun l h => by simpa [h] using hy1 l
  have h := hm' k ν hν T (fun a => G.io (∏ l, y l ^ a l) * x a) (fun l => (y l)⁻¹)
    (fun a ha => mul_mem (show G.io _ ∈ tr_C1 G (coefficientThetaIndices B k0) from Subring.subset_closure (Or.inl ⟨_, rfl⟩)) (hx a ha))
    fun l => ?_
  · refine le_trans (le_of_eq ?_) h
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← map_mul, ← prod_mul_distrib,
      prod_eq_one fun l _ => by rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ (hy0 l))], map_one, one_mul]
    rfl
  · have : (y l)⁻¹ - 1 = -((y l)⁻¹ * (y l - 1)) := by field_simp [hy0 l]; ring
    rw [this, norm_neg, norm_mul, norm_inv, hy1, inv_one, one_mul]
    exact hy l

theorem tr_main (_ : IsNormProperties p) (hInd : IndependenceStatement p) : CharacterTranslationIsometric p := tr_of_ind hInd

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
