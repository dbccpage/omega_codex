import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.OrbitSums
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCompactAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem main : AdelicBasicFactsHold → DoubleCosetFiniteUnion → FixedVectorInSphericalHeckeSpan := by
  intro K hf k _ _ n v ψ ψ' hψ h1 h2
  have C := K.cmp k n
  let e : (GL (Fin n) (v.adicCompletion k) ⧸ KO v n) → (G k n → ℂ) := fun h g => ψ (g * finitePlaceEmbedding v h.out)
  have eq : ∀ x g, ψ (g * finitePlaceEmbedding v x) = e (x : _ ⧸ KO v n) g := fun x g => by
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) x
    show _ = ψ (g * finitePlaceEmbedding v (x : _ ⧸ KO v n).out)
    rw [hκ, map_mul, ← mul_assoc, hψ _ κ.2]
  let ρ : KO v n → (G k n → ℂ) →ₗ[ℂ] (G k n → ℂ) := fun κ =>
    { toFun := fun φ g => φ (g * finitePlaceEmbedding v κ.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hρ : ∀ κ x, ρ κ (e x) = e (κ • x) := fun κ x => funext fun g => by
    show ψ (g * finitePlaceEmbedding v κ.1 * finitePlaceEmbedding v x.out) = _
    rw [mul_assoc, ← map_mul, eq]
    congr 2
    conv_rhs => rw [← x.out_eq']
    rfl
  have fin : ∀ x : GL (Fin n) (v.adicCompletion k) ⧸ KO v n, (MulAction.orbit (KO v n) x).Finite := fun x => by
    rw [← x.out_eq']; exact hf k v n x.out
  have s1 : {θ : G k n → ℂ | ∃ y, IsTrivialOffPlaces {v} y ∧ θ = fun g => ψ (g * y)} ⊆ Set.range e := by
    rintro θ ⟨y, hy, e1⟩
    refine ⟨(gv v y : _ ⧸ KO v n), funext fun g => ?_⟩
    rw [← eq, e1]
    congr 2
    refine C.ext _ _ (by rw [(C.jF v _).1, hy.1]) fun w => ?_
    by_cases hw : w = v
    · subst hw; rw [(C.jF w _).2.1]
    · rw [(C.jF v _).2.2 w hw, hy.2 w (by simpa using hw)]
  have s2 : {θ : G k n → ℂ | ∃ x, θ = ∑ y ∈ (fin x).toFinset, e y} ⊆ {θ | ∃ t, θ = hecke v t ψ} := by
    rintro θ ⟨x, hx⟩
    refine ⟨x.out, funext fun g => ?_⟩
    rw [hx, Finset.sum_apply, hecke, QuotientGroup.out_eq' x, finsum_mem_eq_finite_toFinset_sum _ (fin x)]
  exact Submodule.span_mono s2 (avg_pure e ρ hρ fin ψ' (Submodule.span_mono s1 h1) (fun κ => funext fun g => h2 κ.1 κ.2 g))

end GeneralLinearForms.Proofs₂.HeckeCompactAverage
