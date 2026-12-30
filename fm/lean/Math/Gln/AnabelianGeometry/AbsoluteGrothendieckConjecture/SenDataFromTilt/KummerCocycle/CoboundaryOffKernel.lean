import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.VanishingCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Surjectivity

noncomputable section

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem twisted_cocycle_coboundary_of_zero_on_ker (hp3 : 3 ≤ p) : coboundaryOfZeroOnKerChi p := by
  obtain ⟨γ, hγ⟩ := b_gamma (p := p)
  obtain ⟨C, hC, hb⟩ := tate_norm_le_mul_norm_twisted_smul_sub hp3 γ hγ
  exact b_of_bound γ C hb (fun e he => exists_fixed_chi_mul_smul_sub_eq γ C hC hb e he)

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
