import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.HolomorphicClosure

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h R R' m n : ℕ} (Ψ : Matrix (Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC))

def izΦ (w : Fin R' → PowerSeries CC) : Fin R → PowerSeries CC := fun r => ∑ l, Ψ r (Sum.inl l) * w l

def comparisonLinearMap : (Fin R' → PowerSeries CC) →ₗ[CC] (Fin R → PowerSeries CC) where
  toFun := izΦ Ψ
  map_add' w w' := by
    funext r; simp [izΦ, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    funext r; simp [izΦ, Finset.smul_sum]

theorem mulVec_eq_comparisonMap_add_sum (u : Fin R' ⊕ Fin m → PowerSeries CC) :
    Ψ.mulVec u = fun r => izΦ Ψ (fun l => u (Sum.inl l)) r + ∑ j, Ψ r (Sum.inr j) * u (Sum.inr j) := by
  funext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, izΦ]

theorem mulVec_sum_elim_zero_eq_comparisonMap (w : Fin R' → PowerSeries CC) : Ψ.mulVec (Sum.elim w 0) = izΦ Ψ w := by
  rw [mulVec_eq_comparisonMap_add_sum]; funext r; simp

theorem comparisonMap_mul (a : PowerSeries CC) (w : Fin R' → PowerSeries CC) :
    izΦ Ψ (fun l => a * w l) = fun r => a * izΦ Ψ w r := by
  funext r; simp only [izΦ, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

theorem comparisonMap_sub (w w' : Fin R' → PowerSeries CC) : izΦ Ψ (w - w') = izΦ Ψ w - izΦ Ψ w' := by
  funext r; simp [izΦ, mul_sub, Finset.sum_sub_distrib]

theorem dd_mulVec_eq_sum (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) (u : Fin R' ⊕ Fin m → PowerSeries CC) :
    dd β δ (Ψ.mulVec u) = ∑ t, u t * dd β δ (fun r => Ψ r t) := by
  simp only [dd, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring

theorem mv_theta (β : (Fin h → ℤ_[p]) → CC) (ξ : Fin n → Fin h → ℤ_[p])
    (Θ : Matrix (Fin R' ⊕ Fin m) (Fin n × Fin R) (PowerSeries CC))
    (hΨΘ : ∀ (r : Fin R) (u : Fin n × Fin R), (Ψ * Θ) r u = if r = u.2 then es (β (ξ u.1)) else 0)
    (G : Fin n × Fin R → PowerSeries CC) :
    Ψ.mulVec (Θ.mulVec G) = fun r => ∑ i, es (β (ξ i)) * G (i, r) := by
  funext r
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, hΨΘ]
  rw [Fintype.sum_prod_type]
  simp [ite_mul, Finset.sum_ite_eq]

theorem mulVec_mulVec_of_mul_eq_one (Θ : Matrix (Fin R' ⊕ Fin m) (Fin n × Fin R) (PowerSeries CC))
    (Θ' : Matrix (Fin n × Fin R) (Fin R' ⊕ Fin m) (PowerSeries CC)) (hΘ : Θ * Θ' = 1)
    (u : Fin R' ⊕ Fin m → PowerSeries CC) : Θ.mulVec (Θ'.mulVec u) = u := by
  rw [Matrix.mulVec_mulVec, hΘ, Matrix.one_mulVec]

end
end AbsoluteGrothendieck.W72.Iso
