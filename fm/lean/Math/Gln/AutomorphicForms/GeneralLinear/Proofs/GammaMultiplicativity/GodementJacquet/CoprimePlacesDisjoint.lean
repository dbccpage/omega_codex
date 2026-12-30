import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.DeepTwistCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanOverCosets
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.LocalZetaClassSpan

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem act_apply_eq_sum_support (m : G k n →₀ ℂ) (Φ : G k n → ℂ) (g : G k n) : WhittakerRays.act m Φ g = ∑ x ∈ m.support, m x * Φ (g * x) := rfl

theorem satake_of_mem_span_translates (hcmp : AdelicAnalysis.St_cmp) (S : Finset (Pl k)) (u : Pl k) (hu : u ∉ S) (Φ Ψ : G k n → ℂ) (a : Multiset ℂ) (ha : Sat u Φ a) (hΨ : Ψ ∈ spn S Φ) : Sat u Ψ a := by
  have C := hcmp k n
  obtain ⟨m, hOn, rfl⟩ := exists_act_eq_of_mem_translateSpan S Φ Ψ hΨ
  refine ⟨ha.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [act_apply_eq_sum_support, act_apply_eq_sum_support]
    exact Finset.sum_congr rfl fun y hy => by rw [mul_assoc, ← comm_off C (hOn y hy) hu, ← mul_assoc, ha.2.1 κ hκ]
  · have fin := orbit_fin GeneralLinearForms.Proofs₂.SymmetricHeckeCosets.main u i ϖ hϖ hi
    have e : ∀ F : G k n → ℂ, ∀ g, hecke u (blockScalarDiagonal i ϖ) F g = ∑ h ∈ fin.toFinset, F (g * finitePlaceEmbedding u h.out) := fun F g => finsum_mem_eq_finite_toFinset_sum _ fin
    rw [e]
    simp only [act_apply_eq_sum_support]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have := ha.2.2 ϖ hϖ i hi (g * y)
    rw [e] at this
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun h _ => by rw [mul_assoc, ← comm_off C (hOn y hy) hu, ← mul_assoc], this]
    ring

theorem disj (p M : ℕ) (V T : Finset (Pl k)) (hV : ∀ u, u ∈ V ↔ (p : 𝓞 k) ∈ u.asIdeal) (hT : ∀ u, u ∈ T ↔ (M : 𝓞 k) ∈ u.asIdeal) (h : p.Coprime M) : Disjoint V T := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : ((a : ℤ) : 𝓞 k) * (p : 𝓞 k) + ((b : ℤ) : 𝓞 k) * (M : 𝓞 k) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
  have : (1 : 𝓞 k) ∈ u.asIdeal := e ▸ u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ ((hV u).1 h1)) (u.asIdeal.mul_mem_left _ ((hT u).1 h2))
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

end GeneralLinearForms.Proofs₂.GodementJacquetData
