import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Statement

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.PadicGaloisTowers.Top MvPowerSeries Filter Topology

noncomputable section

open Classical

def gaussFieldLevelDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (m' m n : ℕ), m' ≤ m → m ≤ n →
  ∀ (Fm : gaussCompletedField p m) (Fn : gaussCompletedField p n) (π : gaussFieldPowMap Fm Fn (n - m)),
  ∃ (F' : gaussCompletedField p m') (π1 : gaussFieldPowMap F' Fm (m - m')) (π2 : gaussFieldPowMap F' Fn (n - m')),
    ∀ x, π.π (π1.π x) = π2.π x

def binomialBasisDecomposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ m0 : ℕ, ∀ (m n j : ℕ), m ≤ n → m0 + j ≤ m →
  ∀ (Fm : gaussCompletedField p m) (Fn : gaussCompletedField p n) (π : gaussFieldPowMap Fm Fn (n - m)),
  ∀ f ∈ relativeTateAlgebra Fn j, (∃ g : Fin (p ^ (n - m)) → Fin (p ^ (n - m)) → MvPowerSeries (Fin 1) Fm.F,
    (∀ a b, g a b ∈ relativeTateAlgebra Fm j) ∧
    (∀ a b, polyradiusGaussNorm (fun _ => torsionPointRadius p (m - j)) (g a b) ≤
      (p : ℝ) ^ 2 * polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) f) ∧
    f = ∑ a : Fin (p ^ (n - m)), ∑ b : Fin (p ^ (n - m)),
      liftToGaussField Fn (((1 + X 0) ^ (a : ℕ) * (1 + X 1) ^ (b : ℕ) : padicComplexPowerSeries p 2)) * π.pk (g a b)) ∧
  ∀ g' : Fin (p ^ (n - m)) → Fin (p ^ (n - m)) → MvPowerSeries (Fin 1) Fm.F,
    (∀ a b, g' a b ∈ relativeTateAlgebra Fm j) →
    f = ∑ a : Fin (p ^ (n - m)), ∑ b : Fin (p ^ (n - m)),
      liftToGaussField Fn (((1 + X 0) ^ (a : ℕ) * (1 + X 1) ^ (b : ℕ) : padicComplexPowerSeries p 2)) * π.pk (g' a b) →
    ∀ a b, polyradiusGaussNorm (fun _ => torsionPointRadius p (m - j)) (g' a b) ≤
      (p : ℝ) ^ 2 * polyradiusGaussNorm (fun _ => torsionPointRadius p (n - j)) f

def binomialTwistEstimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (w : ℤ), w ≠ 0 →
  ∀ (G2 : Subgroup (padicInertiaSubgroup p)), IsOpen (G2 : Set (padicInertiaSubgroup p)) →
  ∃ cR : ℝ, ∀ (m j : ℕ), ∃ nu1 : ℕ, ∀ nu, nu1 ≤ nu → ∀ (α β : ℤ_[p]), (¬ (p : ℤ_[p]) ∣ α ∨ ¬ (p : ℤ_[p]) ∣ β) →
  ∀ (Fm : gaussCompletedField p m), ∀ f ∈ relativeTateAlgebra Fm j, ∀ ε : ℝ, 0 ≤ ε →
    (∀ σ ∈ G2, isOneModPow p nu (inertiaCyclotomicCharVal p σ) → ∀ t u : ℤ_[p],
      (p : ℤ_[p]) ^ nu * t = (inertiaCyclotomicCharVal p σ - 1) * α →
      (p : ℤ_[p]) ^ nu * u = (((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) - 1) * β →
      polyradiusGaussNorm (fun _ => torsionPointRadius p (m - j))
        (galoisActionY Fm w σ f *
          liftToGaussField Fm (MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p 0 t * onePlusXPadicPow p 1 u)) - f) ≤ ε) →
    polyradiusGaussNorm (fun _ => torsionPointRadius p (m - j)) f ≤ (p : ℝ) ^ cR * ε

def idempotentImageFree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n j m : ℕ) (Fd : gaussCompletedField p n)
    (e : Matrix (Fin m) (Fin m) (MvPowerSeries (Fin 1) Fd.F)),
    (∀ i l, e i l ∈ relativeTateAlgebra Fd j) → e * e = e →
    ∃ (k : ℕ) (P : Matrix (Fin m) (Fin k) (MvPowerSeries (Fin 1) Fd.F))
      (Q : Matrix (Fin k) (Fin m) (MvPowerSeries (Fin 1) Fd.F)),
      (∀ i l, P i l ∈ relativeTateAlgebra Fd j) ∧ (∀ i l, Q i l ∈ relativeTateAlgebra Fd j) ∧ Q * P = 1 ∧ P * Q = e


end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
