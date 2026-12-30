import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem sums {m : ℕ} (S : Set (G k m)) (D φ : G k m → ℂ) {N r : ℕ} (hN : 0 < N) (c : Fin N → ℂ) (z : Fin N → G k m)
    (ψ : Fin r → G k m → ℂ) (hsum : ∀ g, ∑ j, c j * φ (g * z j) = N * ∑ i, ψ i g)
    (hone : ∀ j, c j * ∫ g in S, D g * φ (g * z j) ∂qm k m m = ∫ g in S, D g * φ g ∂qm k m m)
    (hI : ∀ j, IntegrableOn (fun g => D g * φ (g * z j)) S (qm k m m))
    (hIψ : ∀ i, IntegrableOn (fun g => D g * ψ i g) S (qm k m m))
    (h0 : ∀ i, ∫ g in S, D g * ψ i g ∂qm k m m = 0) :
    ∫ g in S, D g * φ g ∂qm k m m = 0 := by
  have e1 : ∫ g in S, D g * (∑ j, c j * φ (g * z j)) ∂qm k m m =
      ∑ j, c j * ∫ g in S, D g * φ (g * z j) ∂qm k m m := by
    have : ∀ g, D g * (∑ j, c j * φ (g * z j)) = ∑ j, c j * (D g * φ (g * z j)) := fun g => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [integral_finset_sum _ (fun j _ => Integrable.const_mul (hI j) (c j))]
    simp_rw [integral_const_mul]
  have e2 : ∫ g in S, D g * ((N : ℂ) * ∑ i, ψ i g) ∂qm k m m = 0 := by
    have : ∀ g, D g * ((N : ℂ) * ∑ i, ψ i g) = (N : ℂ) * ∑ i, D g * ψ i g := fun g => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this]
    rw [integral_const_mul, integral_finset_sum _ (fun i _ => hIψ i)]
    simp [h0]
  have e3 : ∑ j, c j * ∫ g in S, D g * φ (g * z j) ∂qm k m m = (N : ℂ) * ∫ g in S, D g * φ g ∂qm k m m := by
    simp_rw [hone]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e4 : (N : ℂ) * ∫ g in S, D g * φ g ∂qm k m m = 0 := by
    rw [← e3, ← e1]; simp_rw [hsum]; exact e2
  exact (mul_eq_zero.1 e4).resolve_left (by exact_mod_cast hN.ne')

end

end GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation
