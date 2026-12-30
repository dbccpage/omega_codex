import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.SenOperatorTilt.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.T1

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch

noncomputable section

variable (p : ℕ) [Fact p.Prime]

structure PreTiltData (Cb : Type) [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] where
  isom : ∀ (σ : baseGaloisGroup p) (x : Cb), ‖σ • x‖ = ‖x‖
  orbit_cont : ∀ x : Cb, Continuous fun σ : baseGaloisGroup p => σ • x
  sharp : Cb →* ℂ_[p]
  sharp_norm : ∀ x, ‖sharp x‖ = ‖x‖
  sharp_add : ∀ x y : Cb, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖sharp (x + y) - sharp x - sharp y‖ ≤ (p : ℝ)⁻¹
  sharp_equiv : ∀ (σ : baseGaloisGroup p) (x : Cb), sharp (σ • x) = σ • sharp x
  sharp_lift : ∀ y : ℂ_[p], ‖y‖ ≤ 1 → ∃ x : Cb, ‖x‖ ≤ 1 ∧ ‖sharp x - y‖ ≤ (p : ℝ)⁻¹
  eps : ℕ → Cb
  eps_pow : ∀ n, eps (n + 1) ^ p = eps n
  eps_sharp : ∀ n, sharp (eps n) ^ (p ^ n) = 1 ∧ (0 < n → sharp (eps n) ^ (p ^ (n - 1)) ≠ 1)
  eps_act : ∀ (σ : baseGaloisGroup p) (n a : ℕ), ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = a → σ • eps n = eps n ^ a
  norm_eps_sub_one : ‖eps 0 - 1‖ = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1)))

def PreTiltDataExists : Prop :=
  ∃ (Cb : Type) (_ : NontriviallyNormedField Cb) (_ : IsUltrametricDist Cb) (_ : CompleteSpace Cb)
    (_ : CharP Cb p) (_ : PerfectRing Cb p) (_ : MulSemiringAction (baseGaloisGroup p) Cb),
    Nonempty (PreTiltData p Cb)

end

end AbsoluteGrothendieck.SenDataFromTilt.T1
