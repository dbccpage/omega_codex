import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

def taylorCoeffAt (z : Fin g → ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) (I : Fin g →₀ ℕ) : ℂ_[p] :=
  ∑' J : Fin g →₀ ℕ, coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i)

def multiIndicesDegreeLe (g d : ℕ) : Finset (Fin g →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin g => d)).filter fun I => multiIndexTotalDegree I ≤ d

theorem mem_multiIndicesDegreeLe_iff {d : ℕ} {I : Fin g →₀ ℕ} : I ∈ multiIndicesDegreeLe g d ↔ multiIndexTotalDegree I ≤ d := by
  unfold multiIndicesDegreeLe
  rw [Finset.mem_filter, Finset.mem_Iic]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  show I i ≤ d
  refine le_trans ?_ h
  unfold multiIndexTotalDegree
  rw [Finsupp.sum]
  by_cases hi : i ∈ I.support
  · exact Finset.single_le_sum (f := fun j => I j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _

structure PowerSeriesMapHypotheses (r : ℝ) (φ : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) :
    Prop where
  r_pos : 0 < r
  r_lt : r < 1
  add : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, φ (f + f') = φ f + φ f'
  mul : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, φ (f * f') = φ f * φ f'
  map_C : ∀ c : ℂ_[p], φ (C c) = C c
  const_le : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
    ‖constantCoeff (φ f)‖ ≤ polyradiusGaussNorm (fun _ : Fin g => r) f
  z_le : ∀ i, ‖constantCoeff (φ (X i))‖ ≤ r

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
