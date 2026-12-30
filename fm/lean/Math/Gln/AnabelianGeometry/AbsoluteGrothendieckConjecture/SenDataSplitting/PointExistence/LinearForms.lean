import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.LinearFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
  AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem chi_eq_rankOneBaseCp_iota (σ : padicInertiaSubgroup p) : chi p (σ : padicAbsGaloisGroup p) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) :=
  (AbsoluteGrothendieck.FreeProPHodgeTateWeights.padicIntToCp_eq_algebraMap p _).symm

theorem linearForm_toV_eq_form (l : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : ht_C l (toV p a) = form l a := by
  rw [ht_C_apply, form]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem apply_eq_linearForm_single (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (a : padicRationalSpace p h) :
    f a = ht_C (fun i => f (Pi.single i 1)) a := by
  rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single f hf, ht_C_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem toV_single (i : Fin h) : toV p (Pi.single i (1 : ℤ_[p])) = Pi.single i 1 := by
  funext m
  by_cases hm : m = i
  · subst hm; simp [toV]
  · simp [toV, hm]

theorem linearForm_single (l : Fin h → ℂ_[p]) (i : Fin h) : ht_C l (Pi.single i 1) = l i := by
  rw [← toV_single, linearForm_toV_eq_form, form, Finset.sum_eq_single i
    (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, zero_mul]) (by simp)]
  simp

theorem linearForm_sum_smul {n : ℕ} (μ : Fin n → ℂ_[p]) (l : Fin n → Fin h → ℂ_[p]) (a : padicRationalSpace p h) :
    ht_C (∑ k, μ k • l k) a = ∑ k, μ k * ht_C (l k) a := by
  simp only [ht_C_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem linearForm_equivariant_of_integral (l : Fin h → ℂ_[p]) (A : padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h) (σ : padicInertiaSubgroup p)
    (w : ℂ_[p]) (hb : ∀ b : Fin h → ℤ_[p], ht_C l (A (toV p b)) = w * σ • ht_C l (toV p b))
    (a : padicRationalSpace p h) : ht_C l (A a) = w * σ • ht_C l a := by
  have hA := ht_expand (fun a => ht_C l (A a)) (fun a b => by simp only [map_add])
    (fun q a => by simp only [map_smul]; exact ht_C_smul _ _ _) a
  have hB := ht_expand (fun a => w * σ • ht_C l a)
    (fun a b => by simp only [map_add, cl_smul_add, mul_add])
    (fun q a => by simp only [ht_C_smul, cl_smul_mul, cl_smul_alg]; ring) a
  beta_reduce at hA hB
  rw [hA, hB]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have := hb (Pi.single k 1)
  rwa [toV_single] at this

end
end AbsoluteGrothendieck.W71.Ex
