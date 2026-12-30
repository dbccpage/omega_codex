import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.RamifiedEstimates
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorCharacter
open GeneralLinearForms.Proofs₂.TypeSubgroup GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis

theorem xiEq {K : Type} [NormedField K] (ξ : Kˣ →* ℂˣ) (t : K) (h : ∀ x : Kˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1)
    (d d' : Kˣ) (h1 : ‖d.val‖ = 1) (h2 : ‖d'.val - d.val‖ ≤ ‖t‖) : ξ d' = ξ d := by
  have e : d' = d * (d⁻¹ * d') := by group
  have : ξ (d⁻¹ * d') = 1 := h _ (by
    have : (d⁻¹ * d').val - 1 = (↑d⁻¹ : K) * (d'.val - d.val) := by
      rw [Units.val_mul, mul_sub, Units.inv_mul]
    rw [this, norm_mul, Units.val_inv_eq_inv_val, norm_inv, h1, inv_one, one_mul]; exact h2)
  rw [e, map_mul, this, mul_one]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_res → CharacterIwahoriOperatorPreserves := by
  intro _ _ _ hb hcm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R k _ _ v n ϖ t ξ i F hϖ hC _ hF
  have B := hb k
  have C := hcm k n
  have : Finite (𝓞 k ⧸ v.asIdeal) := (R k v).1
  let _ := Fintype.ofFinite (Blk n i → 𝓞 k ⧸ v.asIdeal)
  have uo : ∀ (g : G k n), IwahoriHeckeOperator₆ v ϖ i F g =
      ∑ b : Blk n i → 𝓞 k ⧸ v.asIdeal, F (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ)) :=
    fun g => finsum_eq_sum_of_fintype _
  have le1 : ∀ (b : Blk n i → 𝓞 k ⧸ v.asIdeal) p, ‖lf v b p‖ ≤ 1 := fun b p => (R k v).2.1 _
  have hτ : ‖ϖ.val‖ < 1 := by
    rw [nrm_unif B hϖ]
    exact inv_lt_one_of_one_lt₀ (by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  refine ⟨fun x hx d hd hxl g => ?_, ?_⟩
  · have kx := (C.ko v x).1 hx
    have x1 : IsIntegralMatrix₁₄ x.val := fun a b => (kx a b).1
    have x2 : IsIntegralMatrix₁₄ x.inv := fun a b => (kx a b).2
    have x3 : Lw x.val := fun a b hab => lt_of_le_of_lt (hxl a b hab) hC.2.1
    obtain ⟨σ, σi, hσ⟩ := perm B R hϖ i x x1 x2 x3
    have σb := Finite.injective_iff_bijective.1 σi
    rw [uo, uo, Finset.mul_sum, ← σb.sum_comp (fun b => _ * F (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨w, w1, w2, w3, e⟩ := hσ b
    have ew : w = W i ϖ (lf v (σ b)) (x * uni (lf v b)) := by unfold W; exact wEq e
    obtain ⟨T1, T2⟩ := wT (norm_nonneg t) ϖ hτ.le x x1 hxl (le1 b) (le1 (σ b))
    rw [← ew] at T1 T2
    have nw := dg1 w w1 w2 w3
    have nz : ∀ a, w.val a a ≠ 0 := fun a h => by have := nw a; rw [h, norm_zero] at this; exact zero_ne_one this
    have key := hF w ((C.ko v w).2 fun a b => ⟨w1 a b, w2 a b⟩) (fun a => Units.mk0 _ (nz a)) (fun a => rfl) T1
      (g * finitePlaceEmbedding v (uni (lf v (σ b)) * blockScalarDiagonal i ϖ))
    have pe : (∏ a : Fin n, ξ a (Units.mk0 _ (nz a))) = ∏ a : Fin n, ξ a (d a) :=
      Finset.prod_congr rfl fun a _ => xiEq (ξ a) t (hC.2.2.1 a) (d a) _
        (by rw [← hd a]; exact dg1 x x1 x2 x3 a) (by rw [← hd a]; exact T2 a)
    rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, key, pe]
  · have e : IwahoriHeckeOperator₆ v ϖ i F = ∑ b : Blk n i → 𝓞 k ⧸ v.asIdeal, fun g => F (g * finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ)) := by
      ext g; rw [uo, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun b _ => Submodule.subset_span
      ⟨finitePlaceEmbedding v _, ⟨(C.jF v _).1, fun w hw => (C.jF v _).2.2 w (by simpa using hw)⟩, rfl⟩

end GeneralLinearForms.Proofs₂.IwahoriOperatorCharacter
