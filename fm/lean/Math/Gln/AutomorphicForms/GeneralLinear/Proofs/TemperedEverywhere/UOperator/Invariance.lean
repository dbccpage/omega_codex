import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.UOperator.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.WhittakerUnipotentConjugation GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.LocalZetaIntegral
open GeneralLinearForms.Proofs₂.IwahoriHeckeLinearity (Uo_map_add Uo_map_smul translateSpan_le_of_mem₃)

theorem u_operator_eigen_lemma {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : Module.End ℂ V) (L : V →ₗ[ℂ] ℂ) (x : V) (c w : ℂ) (hw : w ≠ 0) (h : ∀ j : ℕ, L ((T ^ j) x) = c ^ j * w) :
    ∃ y : V, y ≠ 0 ∧ T y = c • y := by
  have key : ∀ p : ℂ[X], L (aeval T p x) = p.eval c * w := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, eval_add, add_mul]
    | monomial j a => rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, h, eval_monomial, smul_eq_mul, mul_assoc]
  have := key (minpoly ℂ T)
  rw [minpoly.aeval, LinearMap.zero_apply, map_zero] at this
  obtain ⟨y, hy⟩ := (Module.End.hasEigenvalue_iff_isRoot.2 ((mul_eq_zero.1 this.symm).resolve_right hw)).exists_hasEigenvector
  exact ⟨y, hy.2, hy.apply_eq_smul⟩

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem co_sum [AdeleTopologyProperties k] (A : CoefficientOperatorProperties k n 1) {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → G k n) (φ : AdelicBoundedContinuous k n) (h : G k n) :
    co 1 0 (fun g => ∑ i ∈ s, c i * φ (g * y i)) h = ∑ i ∈ s, c i * co 1 0 φ (h * y i) := by
  obtain ⟨L, -, hL⟩ := A.clm 0
  have e : (fun g => ∑ i ∈ s, c i * φ (g * y i)) = ⇑(∑ i ∈ s, c i • RightTranslationOperator₂ (y i) φ) := by
    funext g
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    rfl
  rw [e, ← hL, map_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  show c i * (L (RightTranslationOperator₂ (y i) φ)) h = _
  rw [hL, ← A.rt]
  rfl
theorem sum_translate_mem_span {ι : Type} (C : AdelicGLComponentProperties k n) (s : Finset ι) (c : ι → ℂ) (x : ι → GL (Fin n) (v.adicCompletion k)) (φ : G k n → ℂ) : (fun g => ∑ i ∈ s, c i * φ (g * finitePlaceEmbedding v (x i))) ∈ spn {v} φ := by
  have e : (fun g => ∑ i ∈ s, c i * φ (g * finitePlaceEmbedding v (x i))) = ∑ i ∈ s, c i • fun g => φ (g * finitePlaceEmbedding v (x i)) := by
    funext g; rw [Finset.sum_apply]; rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, on_jFin C v _, rfl⟩)
theorem wu [AdeleTopologyProperties k] (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hpsi : St_psi) (hmat : ReductionTheory.St_mat) (co2 : St_co2) (φ : AdelicBoundedContinuous k n) (hi : IsInvariantRationalUnipotentFromRow n φ) {y : G k n} (hy : gv v y = 1) {r : (v.adicCompletion k)ˣ} (hr : ‖r.val‖ ≤ 1)
    {b : Blk n 1 → v.adicCompletion k} (hb : ∀ p, ‖b p‖ ≤ 1) (g : GL (Fin n) (v.adicCompletion k)) :
    co 1 0 φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 r) * finitePlaceEmbedding v (uni b * g)) = co 1 0 φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 r * g)) := by
  obtain ⟨U1, U2⟩ := unipotent_blockScalar_conj_and_norm_le B C hr (uni_uni b) (uni_mem B C (t := 0) hb).1
  obtain ⟨V1, V2⟩ := unipotent_localEmbedding₂ B v U1
  have dec : blockScalarDiagonal 1 r * (uni b * g) = (blockScalarDiagonal 1 r * uni b * (blockScalarDiagonal 1 r)⁻¹) * (blockScalarDiagonal 1 r * g) := by group
  have ps : psi (ev v (sup 0 (blockScalarDiagonal 1 r * uni b * (blockScalarDiagonal 1 r)⁻¹))) = 1 := by
    rw [(hpsi k).2.2.2.2 _ fun w => by
      by_cases e : w = v
      · subst e; rw [(B.ev w _).2.1]; exact U2
      · rw [(B.ev v _).2.2 w e]; simp, (B.ev v _).1]
    simp [ee]
  rw [mul_assoc, ← map_mul, dec, map_mul, ← mul_assoc, comm_v C hy, mul_assoc,
    (co2 k n 1 φ hi 0).2.1 _ _ (((hmat (Ad k) n).z0 _).2.2.1.1 V1), V2, map_one, one_mul, ps, one_mul]
theorem uOperator_one_eq_sum_translates [Fintype (𝓞 k ⧸ v.asIdeal)] (ϖ : (v.adicCompletion k)ˣ) (F : G k n → ℂ) :
    IwahoriHeckeOperator₆ v ϖ 1 F = fun g => ∑ b : Blk n 1 → 𝓞 k ⧸ v.asIdeal, 1 * F (g * finitePlaceEmbedding v (uni (IwahoriForms.lf v b) * blockScalarDiagonal 1 ϖ)) := by
  funext g; simp only [one_mul]; exact finsum_eq_sum_of_fintype _
theorem uOperator_one_invariant_of_invariant (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hr : St_res) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (ht : ‖t‖ ≤ ‖ϖ.val‖) {F : G k n → ℂ}
    (hF : ∀ x ∈ RowCongruenceSubgroup₂ B C v t, ∀ g, F (g * finitePlaceEmbedding v x) = F g) : ∀ x ∈ RowCongruenceSubgroup₂ B C v t, ∀ g, IwahoriHeckeOperator₆ v ϖ 1 F (g * finitePlaceEmbedding v x) = IwahoriHeckeOperator₆ v ϖ 1 F g := fun x hx g => by
  have := (hr k v).1
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  obtain ⟨σ, h1, h2⟩ := perm B C hr hϖ ht hx
  rw [uOperator_one_eq_sum_translates]
  refine Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 h1) _ _ fun β => ?_
  rw [← hF _ (h2 β) (g * finitePlaceEmbedding v (uni (IwahoriForms.lf v (σ β)) * blockScalarDiagonal 1 ϖ)), mul_assoc, mul_assoc g, ← map_mul, ← map_mul]
  congr 4; group

end GeneralLinearForms.Proofs₂.TemperedEverywhere_t1u
