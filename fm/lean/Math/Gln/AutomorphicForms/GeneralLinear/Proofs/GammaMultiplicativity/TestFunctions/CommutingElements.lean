import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CommutingElements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mul_comm_of_components_one (C : AdelicGLComponentProperties k n) (a b : G k n) (hi : glInfiniteComponent a = 1 ∨ glInfiniteComponent b = 1) (hf : ∀ u, gv u a = 1 ∨ gv u b = 1) : a * b = b * a := by
  refine C.ext _ _ ?_ fun u => ?_
  · rw [map_mul, map_mul]; rcases hi with h | h <;> rw [h, one_mul, mul_one]
  · rw [map_mul, map_mul]; rcases hf u with h | h <;> rw [h, one_mul, mul_one]

theorem main : AdelicAnalysis.St_cmp → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.ArchimedeanKernelConvolution → OperatorsPassToComplementaryFactor := by
  intro hcmp hcoL hcvE k _ _ _ v n r c S' ν _ κi μ Φ w κ hn hv hMG hK hμ hFk
  have C := hcmp k n
  obtain ⟨hΦc, C₀, hC₀⟩ := hMG
  obtain ⟨K₀, K₁, hcv⟩ := hcvE k n r ν κi hn hK
  obtain ⟨hc1, -, -, -, -, -, -, hco⟩ := hcv Φ C₀ hΦc hC₀
  have mv : ∀ (z : G k n), glInfiniteComponent z = 1 → (∀ u ∈ S', gv u z = 1) → ∀ y ∈ μ.support, ∀ (g : G k n) (x : GL (Fin n) (EE k)), g * z * y * jE x = g * y * jE x * z := by
    intro z hz1 hz2 y hy g x
    have c1 : z * y = y * z := mul_comm_of_components_one C z y (Or.inl hz1) fun u => by
      by_cases hu : u ∈ S'
      · exact Or.inl (hz2 u hu)
      · exact Or.inr ((hμ y hy).2 u (by simpa using hu))
    have c2 : z * jE x = jE x * z := mul_comm_of_components_one C z (jE x) (Or.inl hz1) fun u => Or.inr ((C.jE x).2 u)
    calc g * z * y * jE x = g * (z * y) * jE x := by group
      _ = g * y * (z * jE x) := by rw [c1]; group
      _ = g * y * jE x * z := by rw [c2]; group
  have inv : ∀ (z : G k n), glInfiniteComponent z = 1 → (∀ u ∈ S', gv u z = 1) → (∀ g, κ (g * z) = κ g) → ∀ g, WhittakerRays.act μ (cvE ν κi κ) (g * z) = WhittakerRays.act μ (cvE ν κi κ) g := by
    intro z hz1 hz2 hκ g
    unfold WhittakerRays.act
    refine Finsupp.sum_congr fun y hy => ?_
    unfold cvE
    congr 2
    funext x
    rw [mv z hz1 hz2 y hy g x, hκ]
  refine ⟨⟨fun h => ?_, fun x h => ?_⟩, inv⟩
  · rw [hcoL k n c 0 μ _ hc1]
    unfold WhittakerRays.act
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y hy => ?_
    rw [hco c 0 (h * y)]
    unfold cvE
    have e1 : (fun x => co c 0 Φ (h * y * jE x) * κi x) = fun x => w (gv v h) * (κ (h * y * jE x) * κi x) := by
      funext x
      rw [hFk.1, map_mul, map_mul, (hμ y hy).2 v (by simpa using hv), (C.jE x).2 v, mul_one, mul_one]; ring
    rw [e1, integral_const_mul]; ring
  · obtain ⟨j1, -, j3⟩ := C.jF v x
    exact inv (finitePlaceEmbedding v x) j1 (fun u hu => j3 u fun e => hv (e ▸ hu)) (fun g => hFk.2 x g) h

end GeneralLinearForms.Proofs₂.CommutingElements
