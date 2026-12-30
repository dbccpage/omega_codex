import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ModulusProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.Closure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.HeckeOperatorCommutation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.TestVectorExistence GeneralLinearForms.Proofs₂.ClosurePreservation

theorem act_comm {H : Type} [Group H] (μ μ' : H →₀ ℂ) (h : ∀ y ∈ μ.support, ∀ y' ∈ μ'.support, y * y' = y' * y) (φ : H → ℂ) :
    act μ (act μ' φ) = act μ' (act μ φ) := by
  funext g
  simp only [act_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' hy' => Finset.sum_congr rfl fun y hy => ?_
  rw [mul_assoc g y y', h y hy y' hy', ← mul_assoc g y' y]; ring

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem sup_comm (c : St_cmp) {S₁ S₂ : Finset (Pl k)} {μ μ' : G k (m + 1) →₀ ℂ} (h : IsSupportedOnEmbeddedSubgroup S₁ μ) (h' : IsSupportedOnEmbeddedSubgroup S₂ μ') (d : ∀ u ∈ S₁, u ∉ S₂) :
    ∀ y ∈ μ.support, ∀ y' ∈ μ'.support, y * y' = y' * y := fun y hy y' hy' =>
  comm c (Or.inl (sup_inf h hy).1) fun v => by
    by_cases hv : v ∈ S₁
    · exact Or.inr ((sup_inf h' hy').2.1 v (d v hv))
    · exact Or.inl ((sup_inf h hy).2.1 v hv)

theorem main : AdelicBasicFactsHold → HeckePolynomialsAreTranslateSums → St_opc := by
  intro kit peR k _ _ m v u₁ u₂ u₃ ϖ ϖ₁ ϖ₂ ϖ₃ P₁ P₂ Q F hϖ hϖ₂ hϖ₃ hv1 hv2 hv3 h12 h13 h23 kv k2 k3
  have c := kit.cmp
  obtain ⟨μ₁, hs₁, hμ₁⟩ := (peR k m v u₂ ϖ ϖ₂ hϖ hϖ₂ hv2).1 P₁
  obtain ⟨μ₂, hs₂, hμ₂⟩ := (peR k m u₂ u₃ ϖ₂ ϖ₃ hϖ₂ hϖ₃ h23).2 P₂
  have hsQ : IsSupportedOnEmbeddedSubgroup {u₁} (muQ (m := m) u₁ ϖ₁ Q) := supportedInBlock_singleton_polynomialMeasure c u₁ ϖ₁ Q
  have nv2 : v ∉ ({u₂, u₃} : Finset (Pl k)) := by simp [hv2, hv3]
  have nv1 : v ∉ ({u₁} : Finset (Pl k)) := by simp [hv1]
  have n21 : u₂ ∉ ({u₁} : Finset (Pl k)) := by simp [h12.symm]
  have n31 : u₃ ∉ ({u₁} : Finset (Pl k)) := by simp [h13.symm]
  have n2v : u₂ ∉ ({v} : Finset (Pl k)) := by simp [hv2.symm]
  have n3v : u₃ ∉ ({v} : Finset (Pl k)) := by simp [hv3.symm]
  have e2 : ∀ G, IsSmallerCompactInvariant u₂ G → IsSmallerCompactInvariant u₃ G → op2 u₂ u₃ ϖ₂ ϖ₃ P₂ G = act μ₂ G := fun G a b => (hμ₂ G a b).2.2
  have e1 : ∀ G, IsSmallerCompactInvariant v G → op1 v ϖ P₁ G = act μ₁ G := fun G a => (hμ₁ G a).2
  have c12 := sup_comm c hs₁ hs₂ (fun u hu => by rw [Finset.mem_singleton] at hu; exact hu ▸ nv2)
  have c1Q := sup_comm c hs₁ hsQ (fun u hu => by rw [Finset.mem_singleton] at hu; exact hu ▸ nv1)
  have cQ2 := sup_comm c hsQ hs₂ (fun u hu => by
    rw [Finset.mem_singleton] at hu; subst hu; simp [h12, h13])
  have L : op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ F)) = act μ₁ (act (muQ u₁ ϖ₁ Q) (act μ₂ F)) := by
    rw [e2 F k2 k3, polynomialOperator_eq_act_measure, e1 _ (localCompactInvariance_act c hsQ nv1 (localCompactInvariance_act c hs₂ nv2 kv))]
  refine ⟨?_, ?_⟩
  · rw [L, polynomialOperator_eq_act_measure, e1 _ (localCompactInvariance_act c hsQ nv1 kv), e2 _ (localCompactInvariance_act c hs₁ n2v (localCompactInvariance_act c hsQ n21 k2)) (localCompactInvariance_act c hs₁ n3v (localCompactInvariance_act c hsQ n31 k3)),
      act_comm _ _ cQ2, act_comm _ _ c12]
  · rw [L, e2 F k2 k3, e1 _ (localCompactInvariance_act c hs₂ nv2 kv), polynomialOperator_eq_act_measure, act_comm _ _ c1Q]

end GeneralLinearForms.Proofs₂.HeckeOperatorCommutation₂
