import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.SeparatingElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.MovedElements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.TA AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eventually_exists_separating_element_atEveryPrime (hp3 : 2 ≤ p) (U : Subgroup (padicInertiaSubgroup p)) [hN : U.Normal] (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (η : ℝ) (hη : 0 < η) : ∀ᶠ ν : ℕ in atTop, ∀ τ, cyclotomicCongrOne p ν τ → τ ∉ U →
      ∃ x : ℂ_[p], (∀ σ ∈ U, cyclotomicCongrOne p ν σ → σ • x = x) ∧ ‖x‖ ≤ (p : ℝ) ^ η ∧ 1 ≤ ‖τ • x - x‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : Finite (padicInertiaSubgroup p ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  suffices h : ∀ c : padicInertiaSubgroup p ⧸ U, ∀ᶠ ν : ℕ in atTop, ∀ τ, c.out⁻¹ * τ ∈ U → cyclotomicCongrOne p ν τ → τ ∉ U →
      ∃ x : ℂ_[p], (∀ σ ∈ U, cyclotomicCongrOne p ν σ → σ • x = x) ∧ ‖x‖ ≤ (p : ℝ) ^ η ∧ 1 ≤ ‖τ • x - x‖ by
    filter_upwards [eventually_all.2 h] with ν hν τ
    exact hν (τ : padicInertiaSubgroup p ⧸ U) τ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
  intro c
  by_cases hn : ∃ n ∈ cyclotomicCharKer p, c.out⁻¹ * n ∈ U
  · obtain ⟨n, hn0, hn⟩ := hn
    have hu : ∀ τ, c.out⁻¹ * τ ∈ U → n⁻¹ * τ ∈ U := fun τ h => by
      convert U.mul_mem (U.inv_mem hn) h using 1
      group
    by_cases hnU : n ∈ U
    · exact Eventually.of_forall fun ν τ h1 _ h3 => absurd (by simpa using U.mul_mem hnU (hu τ h1)) h3
    obtain ⟨x, hx, hx1, hx2⟩ := exists_fixed_moved_by_cyclotomicCharKer_atEveryPrime hp3 U hU η hη n hn0 hnU
    obtain ⟨k, y, hy, hxy⟩ := gl_approx U hU x hx (1 / 2) one_half_pos
    filter_upwards [eventually_ge_atTop k] with ν hν τ h1 h2 _
    refine ⟨y, fun σ a b => hy σ a (cyclotomicCongrOne_mono hν b), ?_, ?_⟩
    · have e : y = x + -(x - y) := by ring
      rw [e]
      refine gl_add_le hx1 ?_
      rw [norm_neg]
      exact hxy.trans (le_trans (by norm_num) (Real.one_le_rpow hp1.le hη.le))
    · have hc : cyclotomicCongrOne p ν (n⁻¹ * τ) :=
        (cyclotomicCongrSubgroup ν).mul_mem ((cyclotomicCongrSubgroup ν).inv_mem (gl_cl_of_ker ν hn0)) h2
      have e : τ • y = n • y := by
        rw [← mul_inv_cancel_left n τ, inertia_mul_smul₂, hy _ (hu τ h1) (cyclotomicCongrOne_mono hν hc)]
      rw [e]
      by_contra hlt
      have e2 : n • x - x = (n • y - y) + (n • (x - y) + -(x - y)) := by rw [inertia_smul_sub₂]; ring
      have h5 : ‖n • (x - y) + -(x - y)‖ ≤ 1 / 2 :=
        gl_add_le (by rwa [norm_inertia_smul]) (by rwa [norm_neg])
      have h6 := IsUltrametricDist.norm_add_le_max (n • y - y) (n • (x - y) + -(x - y))
      rw [← e2] at h6
      exact absurd (hx2.trans h6) (not_le.2 (max_lt (not_le.1 hlt) (h5.trans_lt (by norm_num))))
  · filter_upwards [gl_cpt {τ | c.out⁻¹ * τ ∈ U}
      ((U.isClosed_of_isOpen hU).preimage (continuous_const_mul _)) fun σ h1 h2 => hn ⟨σ, h2, h1⟩]
      with ν hν τ h1 h2
    exact absurd h2 (hν τ h1)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
