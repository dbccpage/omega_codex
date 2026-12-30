import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.CosetPermutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
open GeneralLinearForms.Proofs₂.TypeSubgroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_res → IwahoriOperatorPreservesFixed := by
  intro _ _ _ hb hcm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R k _ _ v n ϖ i F hϖ _ hF
  have B := hb k
  have C := hcm k n
  have : Finite (𝓞 k ⧸ v.asIdeal) := (R k v).1
  let _ := Fintype.ofFinite (Blk n i → 𝓞 k ⧸ v.asIdeal)
  have uo : ∀ (ϖ : (v.adicCompletion k)ˣ) (g : G k n), IwahoriHeckeOperator₆ v ϖ i F g =
      ∑ b : Blk n i → 𝓞 k ⧸ v.asIdeal, F (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ)) :=
    fun ϖ g => finsum_eq_sum_of_fintype _
  refine ⟨fun x hx hxl g => ?_, ?_, fun ϖ' hϖ' => ?_⟩
  · have kx := (C.ko v x).1 hx
    obtain ⟨σ, σi, hσ⟩ := perm B R hϖ i x (fun a b => (kx a b).1) (fun a b => (kx a b).2)
      (fun a b hab => (GeneralLinearForms.Proofs₂.IwahoriBlockMatrices.vlt B _).1 (hxl a b hab))
    have σb := Finite.injective_iff_bijective.1 σi
    rw [uo, uo, ← σb.sum_comp (fun b => F (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨w, w1, w2, w3, e⟩ := hσ b
    rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, apply_mul_eq_of_iwahoriFixed B C hF w w1 w2 w3]
  · have e : IwahoriHeckeOperator₆ v ϖ i F = ∑ b : Blk n i → 𝓞 k ⧸ v.asIdeal, fun g => F (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ)) := by
      ext g; rw [uo, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun b _ => Submodule.subset_span
      ⟨finitePlaceEmbedding v _, ⟨(C.jF v _).1, fun w hw => (C.jF v _).2.2 w (by simpa using hw)⟩, rfl⟩
  · ext g
    rw [uo, uo]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ϖ' = ϖ * (ϖ⁻¹ * ϖ') := by group
    have q1 : 1 < q v := by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have nε : ‖(ϖ⁻¹ * ϖ' : (v.adicCompletion k)ˣ).val‖ = 1 := by
      rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, nrm_unif B hϖ, nrm_unif B hϖ', inv_inv]
      exact mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one q1))
    obtain ⟨d1, d2, d3⟩ := Ig_dia_and_inv_and_Lw (n := n) i _ nε
    rw [e, partialDiagonal_map_mul, ← mul_assoc, map_mul, ← mul_assoc, apply_mul_eq_of_iwahoriFixed B C hF _ d1 d2 d3]

end GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
