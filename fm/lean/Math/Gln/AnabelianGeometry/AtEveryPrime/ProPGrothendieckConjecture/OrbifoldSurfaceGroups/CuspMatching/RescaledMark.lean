import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.RescaledMark
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.PadicUnitTorsion


noncomputable section

namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {D E X P : Type} [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Group X] [TopologicalSpace X] [Group P] [TopologicalSpace P] [Pf P]

theorem padicUnit_eq_one_of_isOfFinOrder_atEveryPrime (hp : 2 ≤ p) (u : ℤ_[p]ˣ) (h : IsOfFinOrder u) (h1 : (p : ℤ_[p]) ^ 2 ∣ u - 1) : u = 1 :=
  let ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 h; Units.ext (eq_one_of_prime_sq_dvd_sub_one_of_pow_eq_one h1 a.ne' (by rw [← Units.val_pow_eq_pow_val, b, Units.val_one]))

end ProPGrothendieck.OrbifoldSurfaceGroup
