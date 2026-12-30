import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Twist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.WeightVectors
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem alg_span_zero {X : Type} {m : ℕ} (ν' : X → Fin m → ℤ_[p])
    (hs : Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (ν' y l)) = ⊤)
    (e : Fin m → ℂ_[p]) (he : ∀ y, ∑ l, e l * padicIntToComplexPadic p (ν' y l) = 0) (l0 : Fin m) : e l0 = 0 := by
  let φ : (Fin m → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun v => ∑ l, e l * v l
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum, mul_left_comm] }
  have hk : Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (ν' y l)) ≤
      LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact LinearMap.mem_ker.2 (he y)
  rw [hs] at hk
  have h := LinearMap.mem_ker.1 (hk (Submodule.mem_top (x := (Pi.single l0 1 : Fin m → ℂ_[p]))))
  simpa [φ, Pi.single_apply] using h

theorem alg_chi_cancel (σ : padicInertiaSubgroup p) (k : ℤ) : cyclotomicCharPow p σ (-k) * cyclotomicCharPow p σ k = 1 := by
  rw [cyclotomicCharPow, cyclotomicCharPow, ← padicIntToComplexPadic_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, padicIntToComplexPadic_one]

theorem alg_chi_zero (σ : padicInertiaSubgroup p) : cyclotomicCharPow p σ 0 = 1 := by
  rw [cyclotomicCharPow, zpow_zero, Units.val_one]
  exact map_one _

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
