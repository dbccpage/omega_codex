import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.TwistedEulerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.LocalNorms
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem exNe (M : ℕ) (T : Finset (Pl k)) (h : DeepCharacters.IsPlacesOverModulus M T) : T.Nonempty := by
  have hM0 : ((M : ℕ) : 𝓞 k) ≠ 0 := by
    have : M ≠ 0 := by have := h.1; omega
    exact_mod_cast this
  have hnu : ¬ IsUnit ((M : ℕ) : 𝓞 k) := by
    intro hu
    have h1 : IsUnit (Algebra.norm ℤ ((M : ℕ) : 𝓞 k)) := hu.map (Algebra.norm ℤ)
    have h2 : ((M : ℕ) : 𝓞 k) = algebraMap ℤ (𝓞 k) (M : ℤ) := by simp
    rw [h2, Algebra.norm_algebraMap] at h1
    have h3 : IsUnit (M : ℤ) := (isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := 𝓞 k)).ne').1 h1
    have h4 := Int.isUnit_iff.1 h3
    have := h.1
    omega
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {((M : ℕ) : 𝓞 k)}) (by
    rw [Ne, Ideal.span_singleton_eq_top]; exact hnu)
  have hmem : ((M : ℕ) : 𝓞 k) ∈ m := hle (Ideal.mem_span_singleton_self _)
  refine ⟨⟨m, hm.isPrime, fun e => hM0 (by rw [e] at hmem; exact hmem)⟩, (h.2 _).2 hmem⟩

theorem tr0 (hbas : AdeleComponentProperties k) (T : Finset (Pl k)) (N a : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (h : TwistingDatum T N a χ) : IsTrivialAtInfinityAndOn₂ ∅ χ := by
  intro z hz
  have hz' : ∀ u, pv u z.val = 1 := fun u => hz u (Finset.notMem_empty u)
  have e1 := h.val z fun u => by rw [map_sub, hz' u, map_one, sub_self, norm_one, norm_zero]; exact ⟨rfl, norm_nonneg _⟩
  have e2 := h.val 1 fun u => by rw [Units.val_one, sub_self, map_one, map_zero, norm_one, norm_zero]; exact ⟨rfl, norm_nonneg _⟩
  have e3 : fn a.val * (z.val - 1) = fn a.val * (((1 : (Ad k)ˣ) : Ad k) - 1) := by
    refine hbas.ext _ _ ?_ fun u => ?_
    · simp only [fn, map_mul, map_sub, (hbas.infiniteEmbeddingComponents _).1, sub_self, zero_mul]
    · simp only [map_mul, map_sub, hz' u, Units.val_one, map_one, sub_self, mul_zero, map_zero]
  rw [e1, e3, ← e2, map_one]

theorem eventually_norm_pow_mul_lt (hbas : AdeleComponentProperties k) (M : ℕ) (T : Finset (Pl k)) (h : DeepCharacters.IsPlacesOverModulus M T) (M' : (Ad k)ˣ) (c : Pl k → ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ l ∈ T, ‖((M : ℕ) : l.adicCompletion k)‖ ^ j * c l < ‖pv l M'.val‖ := by
  rw [Filter.eventually_all_finset]
  intro l hl
  have ht : Tendsto (fun j : ℕ => ‖((M : ℕ) : l.adicCompletion k)‖ ^ j * c l) atTop (𝓝 (0 * c l)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (GeneralLinearForms.Proofs₂.MatrixZetaLocalNorms.nat_lt_one hbas l M ((h.2 l).1 hl))).mul_const _
  rw [zero_mul] at ht
  exact ht.eventually (gt_mem_nhds (norm_pos_iff.2 (GeneralLinearForms.Proofs₂.MatrixZetaLocalNorms.component_idele_ne_zero l M')))

end GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂
