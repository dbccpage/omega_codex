import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Basic

namespace AbsoluteGrothendieck.SenDataFromTilt.D0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_mem_nhds_norm_cyclotomicChar_sub_one_eq_atEveryPrime (hp3 : 2 ≤ p) (H1 : Subgroup (padicInertiaSubgroup p)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (U : Set (padicInertiaSubgroup p)) (hU : U ∈ 𝓝 (1 : padicInertiaSubgroup p)) (L : ℕ) :
    ∃ γ : padicInertiaSubgroup p, γ ∈ H1 ∧ γ ∈ U ∧ ∃ l : ℕ, L ≤ l ∧ 2 ≤ l ∧
      ‖inertiaCyclotomicCharVal p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) := by
  obtain ⟨N, hNo, -, hNS⟩ := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.exists_open_normal_subgroup_inertia_subset (p := p) (U ∩ (H1 : Set (padicInertiaSubgroup p)))
    (Filter.inter_mem hU (hH1.mem_nhds H1.one_mem))
  obtain ⟨m, u, γ, g, l, n, e⟩ := AbsoluteGrothendieck.SenDataFromTilt.CharP.existsGammaOfLevel_holds p N hNo (max L 2)
  exact ⟨γ, (hNS g).2, (hNS g).1, m, le_of_max_le_left l, le_of_max_le_right l, (congrArg (‖· - 1‖) e).trans (AbsoluteGrothendieck.SenDataFromTilt.CharP.padicInt_norm_one_add_prime_pow_mul_sub_one m u n)⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.D0
