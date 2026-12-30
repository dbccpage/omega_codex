import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p} {n : Type} [Fintype n] [DecidableEq n]

theorem mem_of_isClosed_of_generators_mem₄_atEveryPrime (D : Subgroup X.Q) (c : IsClosed (D : Set X.Q)) (h : ∀ i, X.z i ∈ D) (y) : y ∈ D :=
  ProSigmaSurfaceGroups.mem_of_isClosed_of_surface_generators_mem (P := {p}) ⟨X.sf.1, X.sf.2.1, fun G _ _ c => X.sf.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _)))⟩
    (fun U _ u v => let ⟨_, e⟩ := X.pro U.toSubgroup U.isOpen U.isNormal'; (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))) D c
    (fun i => h (.inl i)) (fun i => h (.inr i)) y

end ProPGrothendieck.SurfaceGroupOuterActions
