import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Basic
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open scoped Kronecker
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {X : Type} (a : padicInertiaSubgroup p → X → X)

theorem alg_dat_one : Dat p a ⊤ (fun _ _ => (1 : ℤ_[p])) (fun _ => (1 : Matrix Unit Unit ℤ_[p])) := by
  refine ⟨by simp, ⟨fun _ _ _ _ => (mul_one _).symm, fun k => Eventually.of_forall fun _ _ i j => by simp⟩,
    fun _ _ _ _ => by simp⟩

theorem alg_co_one (c : ℂ_[p]) : co p (fun _ : Unit => c) (fun (_ : X) _ => (1 : ℤ_[p])) = fun _ => c := by
  funext y
  simp [co, padicIntToComplexPadic_one]

theorem alg_co_smul {I : Type} [Fintype I] (c : ℂ_[p]) (d : I → ℂ_[p]) (ν : X → I → ℤ_[p]) :
    c • co p d ν = co p (c • d) ν := by
  funext y
  simp [co, Finset.mul_sum, mul_assoc]

theorem alg_co_add {I : Type} [Fintype I] (d d' : I → ℂ_[p]) (ν : X → I → ℤ_[p]) :
    co p (d + d') ν = co p d ν + co p d' ν := by
  funext y
  simp [co, add_mul, Finset.sum_add_distrib]

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem alg_co_sum (d1 : I → ℂ_[p]) (d2 : J → ℂ_[p]) (ν1 : X → I → ℤ_[p]) (ν2 : X → J → ℤ_[p]) :
    co p d1 ν1 + co p d2 ν2 = co p (Sum.elim d1 d2) (fun y => Sum.elim (ν1 y) (ν2 y)) := by
  funext y
  simp [co, Fintype.sum_sum_type]

theorem alg_co_prod (d1 : I → ℂ_[p]) (d2 : J → ℂ_[p]) (ν1 : X → I → ℤ_[p]) (ν2 : X → J → ℤ_[p]) :
    co p d1 ν1 * co p d2 ν2 = co p (fun q : I × J => d1 q.1 * d2 q.2) (fun y q => ν1 y q.1 * ν2 y q.2) := by
  funext y
  simp only [co, Pi.mul_apply, Fintype.sum_prod_type, Finset.sum_mul_sum, padicIntToComplexPadic_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem alg_dat_sum {H1 H2 : Subgroup (padicInertiaSubgroup p)} {ν1 : X → I → ℤ_[p]} {ν2 : X → J → ℤ_[p]}
    {B1 : padicInertiaSubgroup p → Matrix I I ℤ_[p]} {B2 : padicInertiaSubgroup p → Matrix J J ℤ_[p]}
    (hD1 : Dat p a H1 ν1 B1) (hD2 : Dat p a H2 ν2 B2) :
    Dat p a (H1 ⊓ H2) (fun y => Sum.elim (ν1 y) (ν2 y))
      (fun σ => Matrix.fromBlocks (B1 σ) 0 0 (B2 σ)) := by
  refine ⟨alg_open_inf p hD1.1 hD2.1, ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩, fun σ hσ y i => ?_⟩
  · beta_reduce
    rw [Matrix.fromBlocks_multiply, hD1.2.1.1 σ (Subgroup.mem_inf.1 hσ).1 τ (Subgroup.mem_inf.1 hτ).1,
      hD2.2.1.1 σ (Subgroup.mem_inf.1 hσ).2 τ (Subgroup.mem_inf.1 hτ).2]
    simp
  · filter_upwards [hD1.2.1.2 k, hD2.2.1.2 k] with σ h1 h2 hσ
    rintro (i | i) (j | j)
    · simpa [Matrix.one_apply] using h1 (Subgroup.mem_inf.1 hσ).1 i j
    · simp
    · simp
    · simpa [Matrix.one_apply] using h2 (Subgroup.mem_inf.1 hσ).2 i j
  · rcases i with i | i
    · simp [Fintype.sum_sum_type, hD1.2.2 σ (Subgroup.mem_inf.1 hσ).1 y i]
    · simp [Fintype.sum_sum_type, hD2.2.2 σ (Subgroup.mem_inf.1 hσ).2 y i]

theorem alg_dat_prod {H1 H2 : Subgroup (padicInertiaSubgroup p)} {ν1 : X → I → ℤ_[p]} {ν2 : X → J → ℤ_[p]}
    {B1 : padicInertiaSubgroup p → Matrix I I ℤ_[p]} {B2 : padicInertiaSubgroup p → Matrix J J ℤ_[p]}
    (hD1 : Dat p a H1 ν1 B1) (hD2 : Dat p a H2 ν2 B2) :
    Dat p a (H1 ⊓ H2) (fun y q => ν1 y q.1 * ν2 y q.2) (fun σ => B1 σ ⊗ₖ B2 σ) := by
  refine ⟨alg_open_inf p hD1.1 hD2.1, ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩, fun σ hσ y q => ?_⟩
  · show B1 (σ * τ) ⊗ₖ B2 (σ * τ) = B1 σ ⊗ₖ B2 σ * (B1 τ ⊗ₖ B2 τ)
    rw [hD1.2.1.1 σ (Subgroup.mem_inf.1 hσ).1 τ (Subgroup.mem_inf.1 hτ).1,
      hD2.2.1.1 σ (Subgroup.mem_inf.1 hσ).2 τ (Subgroup.mem_inf.1 hτ).2, Matrix.mul_kronecker_mul]
  · filter_upwards [hD1.2.1.2 k, hD2.2.1.2 k] with σ h1 h2 hσ
    rintro ⟨i, j⟩ ⟨i', j'⟩
    rw [← Matrix.one_kronecker_one, Matrix.kronecker_apply, Matrix.kronecker_apply]
    have e : B1 σ i i' * B2 σ j j' - (1 : Matrix I I ℤ_[p]) i i' * (1 : Matrix J J ℤ_[p]) j j' =
        (B1 σ i i' - (1 : Matrix I I ℤ_[p]) i i') * B2 σ j j' +
          (1 : Matrix I I ℤ_[p]) i i' * (B2 σ j j' - (1 : Matrix J J ℤ_[p]) j j') := by ring
    rw [e]
    exact (dvd_mul_of_dvd_left (h1 (Subgroup.mem_inf.1 hσ).1 i i') _).add
      (dvd_mul_of_dvd_right (h2 (Subgroup.mem_inf.1 hσ).2 j j') _)
  · obtain ⟨i, j⟩ := q
    show ν1 (a σ y) i * ν2 (a σ y) j = _
    rw [hD1.2.2 σ (Subgroup.mem_inf.1 hσ).1 y i, hD2.2.2 σ (Subgroup.mem_inf.1 hσ).2 y j,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      beta_reduce; rw [Matrix.kronecker_apply]; ring
end

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
