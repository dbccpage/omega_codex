import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.ScalarSubstitution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.UniformiserExists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def conjCharacter (χ : (Ad k)ˣ →* ℂ) : (Ad k)ˣ →* ℂ := ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ).comp χ

theorem conjCharacter_apply (χ : (Ad k)ˣ →* ℂ) (z : (Ad k)ˣ) : conjCharacter χ z = conj (χ z) := rfl

theorem isChar_conjCharacter {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) : IsChar (conjCharacter χ) :=
  ⟨continuous_conj.comp h.cont, fun z => by rw [conjCharacter_apply, RCLike.norm_conj, h.abs], fun x => by rw [conjCharacter_apply, h.triv, map_one]⟩

theorem conjCharacter_value_at_place {χ : (Ad k)ˣ →* ℂ} {u : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ u e) : IsUnramifiedWithValueAt (conjCharacter χ) u (conj e) := fun t j ht => by
  rw [conjCharacter_apply, h t j ht, map_zpow₀]

theorem e_conj {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {u : Pl k} {e : ℂ} (h : IsUnramifiedWithValueAt χ u e) : conj e = e⁻¹ := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserExistence.unif_ex u
  have h1 := h ϖ 1 hϖ
  rw [zpow_one] at h1
  have : ‖e‖ = 1 := by rw [← h1, hχ.abs]
  exact (Complex.inv_eq_conj this).symm

theorem H0_left (C : AdelicGLComponentProperties k n) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ) (b' : (Fin (n * n) → EE k) → ℂ)
    (u : Pl k) (hu : u ∉ P) (x : GL (Fin n) (u.adicCompletion k)) (y : G k n) : H0 P Ψ al b' (finitePlaceEmbedding u x * y) = H0 P Ψ al b' y := by
  unfold H0
  rw [map_mul, (C.jF u x).1, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun u' hu' => ?_
  rw [map_mul, (C.jF u x).2.2 u' (fun h => hu (h ▸ hu')), one_mul]

theorem Psd_mem_TsF (hik : CongruenceIndicatorIsTestFunction) (hfvT : TransformOfTestFunctionIsTest) (v : Pl k) (S T : Finset (Pl k)) (hv : v ∈ S) (M N : (Ad k)ˣ) (hMS : ∀ u ∈ S, ‖pv u M.val‖ < 1) (χ : (Ad k)ˣ →* ℂ)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) (r : ℂ) :
    ∀ u ∈ S ∪ T, (DualLocalFunction v T M N χ μ r u : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := by
  intro u hu
  have := hμ u
  have hIK : ∀ u ∈ S, (IK u (pv u M.val) : Mx n _ → ℂ) ∈ TsF (u.adicCompletion k) n := fun u huS => by
    have := hμ u
    exact (hik k u n (μ u) (pv u M.val) (idele_component_ne_zero_congruence u M) (hMS u huS)).1
  by_cases huv : u = v
  · subst huv
    rw [dualLocalFunction_self]
    obtain ⟨h1, h2⟩ := hIK u hv
    exact ⟨h1.comp (r * ·), h2.mul_left⟩
  · by_cases huT : u ∈ T
    · rw [dualLocalFunction_of_mem v T M N χ μ r u huT huv]
      exact hfvT k u n (μ u) _ (hT u huT)
    · rw [dualLocalFunction_of_notMem v T M N χ μ r u huT huv]
      exact hfvT k u n (μ u) _ (hIK u ((Finset.mem_union.1 hu).resolve_right huT))

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
