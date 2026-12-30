import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.FormalExponential

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section

theorem foldr_sub_smul_mem_of_eigenvectors_mod {K W : Type} [CommRing K] [AddCommGroup W] [Module K W] (Θ : Module.End K W) (Q : Submodule K W)
    (hQ : ∀ x ∈ Q, Θ x ∈ Q) (l : List ℤ) {n : ℕ} (u : Fin n → W) (w : Fin n → ℤ) (hw : ∀ i, w i ∈ l)
    (hu : ∀ i, Θ (u i) - w i • u i ∈ Q) (v : W) (a : Fin n → K) (hv : v - ∑ i, a i • u i ∈ Q) :
    l.foldr (fun w x => Θ x - w • x) v ∈ Q := by
  have h0 : ∀ l : List ℤ, ∃ F : Module.End K W, (∀ x, l.foldr (fun w x => Θ x - w • x) x = F x) ∧
      (∀ x, F (Θ x) = Θ (F x)) ∧ (∀ x ∈ Q, F x ∈ Q) ∧ ∀ x, ∀ c ∈ l, Θ x - c • x ∈ Q → F x ∈ Q := fun l => by
    induction l with
    | nil => exact ⟨1, fun _ => rfl, fun _ => rfl, fun _ hx => hx, fun _ _ hc => absurd hc List.not_mem_nil⟩
    | cons c l ih =>
      obtain ⟨F, h1, h2, h3, h4⟩ := ih
      have e : ∀ x, (Θ * F - c • F) x = Θ (F x) - c • F x := fun _ => rfl
      have h5 : ∀ x ∈ Q, Θ x - c • x ∈ Q := fun x hx => sub_mem (hQ x hx) (zsmul_mem hx c)
      refine ⟨Θ * F - c • F, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x d hd hx => ?_⟩
      · rw [List.foldr_cons, h1, e]
      · rw [e, e, h2, map_sub, map_zsmul]
      · rw [e]; exact h5 _ (h3 x hx)
      · rw [e]
        rcases List.mem_cons.1 hd with rfl | hd
        · rw [← h2, ← map_zsmul, ← map_sub]; exact h3 _ hx
        · exact h5 _ (h4 x d hd hx)
  obtain ⟨F, h1, -, h3, h4⟩ := h0 l
  have e : F v = F (v - ∑ i, a i • u i) + ∑ i, a i • F (u i) := by
    simp only [map_sub, map_sum, map_smul, sub_add_cancel]
  rw [h1, e]
  exact add_mem (h3 _ hv) (sum_mem fun i _ => Q.smul_mem _ (h4 _ _ (hw i) (hu i)))

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def seriesOrderGeIdeal (p : ℕ) [Fact p.Prime] (h j : ℕ) : Ideal (padicComplexPowerSeries p h) where
  carrier := {f | ∀ I, multiIndexTotalDegree I < j → coeff I f = 0}
  add_mem' := fun ha hb I hI => by rw [map_add, ha I hI, hb I hI, add_zero]
  zero_mem' := fun I _ => map_zero _
  smul_mem' := fun g f hf I hI => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have := multiIndexTotalDegree_add q.1 q.2
    rw [e] at this
    rw [hf q.2 (by omega), mul_zero]

theorem mul_pderiv_mem_seriesOrderGeIdeal {j : ℕ} {f g : padicComplexPowerSeries p h} (hf : f ∈ seriesOrderGeIdeal p h j) (hg : constantCoeff g = 0) (i : Fin h) :
    g * pderiv (R := ℂ_[p]) i f ∈ seriesOrderGeIdeal p h j := fun I hI => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  by_cases h0 : q.1 = 0
  · rw [h0, coeff_zero_eq_constantCoeff_apply, hg, zero_mul]
  · have h1 := multiIndexTotalDegree_add q.1 q.2
    have h2 : multiIndexTotalDegree q.1 ≠ 0 := fun hh => h0 (eq_zero_of_multiIndexTotalDegree_eq_zero hh)
    have h3 := multiIndexTotalDegree_add q.2 (Finsupp.single i 1)
    rw [e] at h1
    rw [multiIndexTotalDegree_single] at h3
    rw [coeff_pderiv, hf _ (by omega), zero_mul, mul_zero]

theorem matrixDerivation_mem_seriesOrderGeIdeal (N : Matrix (Fin h) (Fin h) ℂ_[p]) {j : ℕ} {f : padicComplexPowerSeries p h} (hf : f ∈ seriesOrderGeIdeal p h j) :
    LogarithmicVectorField p N f ∈ seriesOrderGeIdeal p h j :=
  sum_mem fun i _ => mul_pderiv_mem_seriesOrderGeIdeal hf (by simp [AbsoluteGrothendieck.W71.Sn.constantCoeff_log_coordinate]) i

def senOperatorLinearMap₂ {R : ℕ} (N : Matrix (Fin h) (Fin h) ℂ_[p]) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) :
    Module.End ℂ_[p] (Fin R → padicComplexPowerSeries p h) where
  toFun := SenOperatorOnVectors p N T
  map_add' v w := funext fun i => by
    simp only [SenOperatorOnVectors, Pi.add_apply, discEuler_add, Matrix.mulVec_add]
    ring
  map_smul' a v := funext fun i => by
    simp only [SenOperatorOnVectors, Matrix.mulVec_smul, RingHom.id_apply, Pi.smul_apply, ← characterDiscDerivation_apply, Derivation.map_smul, smul_add]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
