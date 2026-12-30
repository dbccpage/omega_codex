import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.JointEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem main : LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassInnerProductProperties → JointEigenvalueAnisotropicForm → FixedVectorsFiniteDimensional → IwahoriEndomorphismsCommute → ExistsIwahoriAdjointEigenvector := by
  intro hclsp hipT hrz hvP huoL k _ _ _ _ v ϖ f ψ₀ c hϖ hCl hI hU
  have ht1 : ‖(ϖ : v.adicCompletion k)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, hϖ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  set P : Set (GL (Fin f.n) (v.adicCompletion k)) := {x | x ∈ KO v f.n ∧ ∀ a b, b < a → Valued.v (x.val a b) < 1} with hP
  have hsub : LocalZetaFunction.PrincipalCongruenceSubgroup₉ v f.n (ϖ : v.adicCompletion k) ⊆ P := by
    intro κ hκ
    refine ⟨hκ.1, fun a b hab => ?_⟩
    have h1 := hκ.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at h1
    exact Valued.toNormedField.norm_lt_one_iff.mp (lt_of_le_of_lt h1 ht1)
  obtain ⟨V, hfin, hV⟩ := hvP k v f ψ₀ ϖ P hϖ hCl hsub
  have hV' : ∀ ψ, ψ ∈ V ↔ ψ ∈ spn {v} ψ₀ ∧ IsIwahoriFixed v ψ := fun ψ => by
    rw [hV ψ]
    exact and_congr_right fun _ => ⟨fun h1 x hx hx' y => h1 x ⟨hx, hx'⟩ y, fun h1 x hx y => h1 x hx.1 hx.2 y⟩
  obtain ⟨T, hcomm, hT⟩ := huoL k v f.n ϖ ψ₀ V hϖ hV'
  have hclV : ∀ ψ : V, ψ.1 ≠ 0 → InCuspidalClass f ψ.1 := fun ψ h0 => hclsp k f ψ₀ ψ.1 {v} hCl ((hV' ψ.1).mp ψ.2).1 h0
  have hint : ∀ ψ ψ' : V, Integrable (fun g => ψ.1 g * conj (ψ'.1 g)) (mu0 k f.n) := by
    intro ψ ψ'
    by_cases h0 : ψ.1 = 0
    · simp [h0]
    by_cases h0' : ψ'.1 = 0
    · simp [h0']
    have := (hipT k f ψ.1 ψ'.1 (hclV ψ h0) (hclV ψ' h0')).1 1
    simpa using this
  set b : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun ψ ψ' => ip ψ.1 ψ'.1)
    (fun a₁ a₂ a' => by
      simp only [ip, Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (hint a₁ a') (hint a₂ a'))
    (fun r a a' => by
      simp only [ip, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
      exact integral_const_mul _ _)
    (fun a a₁ a₂ => by
      simp only [ip, Submodule.coe_add, Pi.add_apply, map_add, mul_add]
      exact integral_add (hint a a₁) (hint a a₂))
    (fun r a a' => by
      simp only [ip, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only; ring) with hb
  have hψV : ψ₀ ∈ V := (hV' ψ₀).mpr ⟨Submodule.subset_span ⟨1, ⟨map_one _, fun u _ => map_one _⟩, by simp⟩, hI⟩
  have hψ0 : ψ₀ ≠ 0 := by obtain ⟨h, -⟩ := hCl; exact h.ne
  obtain ⟨ξ, hξ0, hξ⟩ := hrz V b (Fin f.n) T (fun a => c (a.val + 1)) ⟨ψ₀, hψV⟩
    (fun y hy => by
      by_contra h0
      have h1 : y.1 ≠ 0 := fun h => h0 (Subtype.ext h)
      exact (hipT k f y.1 y.1 (hclV y h1) (hclV y h1)).2.2 hy)
    hcomm (fun h => hψ0 (congrArg Subtype.val h))
    (fun a => Subtype.ext (by rw [hT]; exact hU (a.val + 1) (Nat.succ_pos _) a.isLt))
  have hξ1 : ξ.1 ≠ 0 := fun h => hξ0 (Subtype.ext h)
  obtain ⟨hξs, hξI⟩ := (hV' ξ.1).mp ξ.2
  refine ⟨ξ.1, hξs, hclV ξ hξ1, hξI, fun i hi hi' φ hφ hφI => ?_⟩
  have h2 := hξ ⟨i - 1, by omega⟩ ⟨φ, (hV' φ).mpr ⟨hφ, hφI⟩⟩
  have h3 : b (T ⟨i - 1, by omega⟩ ⟨φ, (hV' φ).mpr ⟨hφ, hφI⟩⟩) ξ = ip (IwahoriHeckeOperator₆ v ϖ i φ) ξ.1 := by
    show ip ((T ⟨i - 1, by omega⟩ ⟨φ, (hV' φ).mpr ⟨hφ, hφI⟩⟩ : V) : G k f.n → ℂ) ξ.1 = _
    rw [hT]
    simp only [show i - 1 + 1 = i by omega]
  rw [h3] at h2
  simp only [show i - 1 + 1 = i by omega] at h2
  exact h2

end GeneralLinearForms.Proofs₂.JointEigenvector
