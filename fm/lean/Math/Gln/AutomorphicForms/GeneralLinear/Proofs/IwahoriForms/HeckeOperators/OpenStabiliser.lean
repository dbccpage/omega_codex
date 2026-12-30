import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.FixedVectorEndomorphisms
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOpenStabiliser
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

theorem prod_ratio_telescope₃ (d : ℕ → ℂ) (hd : ∀ j, d j ≠ 0) : ∀ i : ℕ, ((List.range i).map fun j => d (j + 1) / d j).prod = d i / d 0 := by
  intro i
  induction i with
  | zero => simp [hd 0]
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have := hd i; have := hd 0
    field_simp

theorem stab_open {k : Type} [Field k] [NumberField k] (Bs : AdelicAnalysis.AdeleComponentProperties k) {n : ℕ} (C : AdelicAnalysis.AdelicGLComponentProperties k n) (v : Pl k) (t : v.adicCompletion k) (ht : t ≠ 0) (ψ : G k n → ℂ)
    (h : ∀ κ ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t, ∀ g, ψ (g * finitePlaceEmbedding v κ) = ψ g) : IsOpen {x | ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have ho := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.isOpen_congruenceSubgroup₄ Bs C v ht
  have h1 : (fun y => x⁻¹ * y) ⁻¹' (GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.KlS Bs C v t : Set (GL (Fin n) (v.adicCompletion k))) ∈ nhds x :=
    (ho.preimage (continuous_const.mul continuous_id)).mem_nhds (by
      show x⁻¹ * x ∈ GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.KlS Bs C v t
      rw [inv_mul_cancel]; exact (GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.KlS Bs C v t).one_mem)
  refine Filter.mem_of_superset h1 fun y hy g => ?_
  have h2 : x⁻¹ * y ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t := hy
  have h3 := h _ h2 (g * finitePlaceEmbedding v x)
  rw [mul_assoc, ← map_mul, mul_inv_cancel_left] at h3
  rw [h3]; exact hx g

end GeneralLinearForms.Proofs₂.HeckeOpenStabiliser
