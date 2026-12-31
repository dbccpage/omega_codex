import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.ProductPermutation
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorsCommute
open GeneralLinearForms.Proofs₂.IwahoriOperatorCommutation₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem apply_mul_blockUnipotent_of_iwahoriEquivariant (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} {F : G k n → ℂ} (hF : IwX v t ξ F) {i : ℕ} (δ : Blk n i → v.adicCompletion k)
    (hδ : ∀ p, ‖δ p‖ ≤ 1) (g : G k n) : F (g * finitePlaceEmbedding v (uni δ)) = F g := by
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have h1 : ∀ a e : Fin n, ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a e‖ ≤ 1 := fun a e => by
    by_cases h : a = e
    · subst h; simp
    · simp [one_apply_ne h]
  have := hF _ ((C.ko v (uni δ)).2 fun a e => ⟨?_, ?_⟩) (fun _ => 1) (fun a => ?_) (fun a e hae => ?_) g
  · simpa using this
  · show ‖(1 + blk δ) a e‖ ≤ 1
    exact norm_add_le_one_of_le_one₂ (h1 a e) (integral_block_of_forall_norm_le_one hδ a e)
  · show ‖(1 - blk δ) a e‖ ≤ 1
    exact norm_sub_le_one_of_le_one₂ (h1 a e) (integral_block_of_forall_norm_le_one hδ a e)
  · show (1 + blk δ) a a = _
    rw [Matrix.add_apply, one_apply_eq, blk_not _ (by omega)]
    simp
  · show ‖(1 + blk δ) a e‖ ≤ ‖t‖
    have hae' : e.val < a.val := hae
    rw [Matrix.add_apply, one_apply_ne (ne_of_gt hae), blk_not _ (by omega)]
    simp

theorem comm_le (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (R : St_res) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {i j : ℕ} (hij : i ≤ j)
    {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} {F : G k n → ℂ} (hF : IwX v t ξ F) : IwahoriHeckeOperator₆ v ϖ i (IwahoriHeckeOperator₆ v ϖ j F) = IwahoriHeckeOperator₆ v ϖ j (IwahoriHeckeOperator₆ v ϖ i F) := by
  obtain ⟨fin, le1, ex, inj, sm⟩ := R k v
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have hτ : ‖ϖ.val‖ < 1 := by
    have := ((B.nrm v ϖ.val).2.1 1).1 hϖ
    rw [this, _root_.zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  obtain ⟨σ, hσ, H⟩ := permP2 (n := n) (fun o : 𝓞 k ⧸ v.asIdeal => algebraMap (𝓞 k) (v.adicCompletion k) o.out)
    (fun o => le1 _) ex inj ϖ hτ (fun t ht => sm ϖ t hϖ ht) hij
  have H' : ∀ x : (Blk n i → 𝓞 k ⧸ v.asIdeal) × (Blk n j → 𝓞 k ⧸ v.asIdeal), ∃ δ : Blk n i → v.adicCompletion k, (∀ p, ‖δ p‖ ≤ 1) ∧
      (uni (lf v x.1) : GL (Fin n) (v.adicCompletion k)) * blockScalarDiagonal i ϖ * (uni (lf v x.2) * blockScalarDiagonal j ϖ) =
        uni (lf v (σ x).2) * blockScalarDiagonal j ϖ * (uni (lf v (σ x).1) * blockScalarDiagonal i ϖ) * uni δ := H
  haveI := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  funext g
  simp only [IwahoriHeckeOperator₆, finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type_right',
    ← (Finite.injective_iff_bijective.1 hσ).sum_comp fun x : (Blk n i → 𝓞 k ⧸ v.asIdeal) × (Blk n j → 𝓞 k ⧸ v.asIdeal) =>
      F (g * finitePlaceEmbedding v (uni (lf v x.2) * blockScalarDiagonal j ϖ) * finitePlaceEmbedding v (uni (lf v x.1) * blockScalarDiagonal i ϖ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨δ, hδ, e⟩ := H' x
  rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, apply_mul_blockUnipotent_of_iwahoriEquivariant B C hF δ hδ, map_mul, mul_assoc]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_res → CharacterIwahoriOperatorsCommute := by
  intro _ _ _ B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R k _ _ v n ϖ t ξ i j F hϖ _ _ _ hF
  rcases le_total i j with h | h
  · exact comm_le (B k) (C k n) R hϖ h hF
  · exact (comm_le (B k) (C k n) R hϖ h hF).symm

end GeneralLinearForms.Proofs₂.IwahoriOperatorsCommute
