import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.JointEigenspace

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays GeneralLinearForms.Proofs₂.MatrixDerivatives

theorem roots_ex (n : ℕ) (P : ℂ → ℂ) (a : ℕ → ℂ) (han : a n = 1) (h : ∀ u, P u = ∑ j ∈ Finset.range (n + 1), u ^ j * a j) :
    ∃ p : Multiset ℂ, p.card = n ∧ ∀ u, P u = (p.map (u + ·)).prod := by
  set R : Polynomial ℂ := ∑ j ∈ Finset.range n, Polynomial.C (a j) * Polynomial.X ^ j with hR
  have hdeg : R.degree < n := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le j (a j)).trans_lt (Nat.cast_lt.2 (Finset.mem_range.1 hj))
  have hm : (Polynomial.X ^ n + R).Monic := Polynomial.monic_X_pow_add hdeg
  have hnd : (Polynomial.X ^ n + R).natDegree = n := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact hdeg), Polynomial.natDegree_X_pow]
  have hs := IsAlgClosed.splits (Polynomial.X ^ n + R)
  refine ⟨(Polynomial.X ^ n + R).roots.map (fun r => -r), ?_, fun u => ?_⟩
  · rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, hnd]
  · have e := hs.eval_eq_prod_roots_of_monic hm u
    rw [Multiset.map_map]
    have e2 : (Polynomial.X ^ n + R).eval u = P u := by
      rw [h, Finset.sum_range_succ, han, hR, Polynomial.eval_add, Polynomial.eval_finsetSum, mul_one, add_comm]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [← e2, e]
    refine congrArg _ (Multiset.map_congr rfl fun r _ => ?_)
    simp [sub_eq_add_neg]

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
variable (A : UniformInfinitePlaces k 𝕜 ι) {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)} (hCS : IsClosedInvariantFormSpace f M 𝒰)
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure]
variable (β : ι → Mx f.n 𝕜 → ℝ) (c : ι → ℂ) (hβ : ∀ i, IsSymmetricBumpKernel (β i) ∧ c i ≠ 0)
variable {D : (GL (Fin f.n) 𝕜 → ℂ) → GL (Fin f.n) 𝕜 → ℂ} (hD : InvariantOperatorWithTranspose μ D)

def coL (k : Type) [Field k] [NumberField k] (n : ℕ) : AdelicBoundedContinuous k n →ₗ[ℂ] (G k n → ℂ) where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hCS hβ hD in
theorem exists_joint_eigenvector (hU : KernelOperatorPreservesInvariantSpace) (hS : BumpProductMapsToSmoothVectors) (i : ι) (hfd : FiniteDimensional ℂ (Submodule.span ℂ {v | IsJointEigenvector A μ β c 𝒰 v}))
    (hne : ∃ v, IsJointEigenvector A μ β c 𝒰 v ∧ v ≠ 0) : ∃ v, IsJointEigenvector A μ β c 𝒰 v ∧ v ≠ 0 ∧ ∃ l : ℂ, ∀ g, OperatorAtPlace A i D v g = l * v g := by
  obtain ⟨β', hβ', t⟩ := hD.tr _ (TF_ofReal_of_KJ (hβ i).1)
  set W := (Submodule.span ℂ {v | IsJointEigenvector A μ β c 𝒰 v}).map (coL k f.n) with hW
  have hmem : ∀ u ∈ W, ∃ v, IsJointEigenvector A μ β c 𝒰 v ∧ (v : G k f.n → ℂ) = u := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
    exact ⟨v, ES_of_mem_span A hCS μ β c hβ v hv, rfl⟩
  have hin : ∀ v, IsJointEigenvector A μ β c 𝒰 v → (v : G k f.n → ℂ) ∈ W := fun v hv => Submodule.mem_map.2 ⟨v, Submodule.subset_span hv, rfl⟩
  have hWne : W ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := hne
    intro hb
    have := hin v hv
    rw [hb, Submodule.mem_bot] at this
    exact hv0 (DFunLike.coe_injective this)
  have : FiniteDimensional ℂ W := inferInstance
  obtain ⟨u, hu, hu0, l, hl⟩ := eig_ex W hWne (fun u => (c i)⁻¹ • cJ μ A i (fun x => β' x.val) u)
    (fun u hu => by
      obtain ⟨v, hv, rfl⟩ := hmem u hu
      obtain ⟨v', h1, h2, -⟩ := pres A hCS μ β c hβ hD hU hS i hβ' t hv
      rw [← h2]; exact hin v' h1)
    (fun u hu u' hu' => by
      obtain ⟨v, hv, rfl⟩ := hmem u hu
      obtain ⟨v', hv', rfl⟩ := hmem u' hu'
      show _ • cJ μ A i _ (_ + _) = _ • cJ μ A i _ _ + _ • cJ μ A i _ _
      rw [cJ_add_of_mem A hCS μ hβ'.1 i hv.1 hv'.1, smul_add])
    (fun a u _ => by
      show _ • cJ μ A i _ (_ • _) = _ • _ • cJ μ A i _ _
      rw [cJ_const_smul, smul_comm])
  obtain ⟨v, hv, rfl⟩ := hmem u hu
  obtain ⟨v', -, h2, h3⟩ := pres A hCS μ β c hβ hD hU hS i hβ' t hv
  refine ⟨v, hv, fun h => hu0 (by rw [h]; rfl), l, fun g => ?_⟩
  have := congrFun (h3.symm.trans (h2.trans hl)) g
  simpa using this

include hCS hβ hD in
theorem exists_operatorAtPlace_eq_const_mul (hU : KernelOperatorPreservesInvariantSpace) (hS : BumpProductMapsToSmoothVectors) (hT : KernelAnnihilationTransfer) (i : ι) (hfd : FiniteDimensional ℂ (Submodule.span ℂ {v | IsJointEigenvector A μ β c 𝒰 v}))
    (hne : ∃ v, IsJointEigenvector A μ β c 𝒰 v ∧ v ≠ 0) : ∃ l : ℂ, ∀ v, InCuspidalClass f v → SmoothAt (jA A i) v → ∀ g, OperatorAtPlace A i D v g = l * v g := by
  obtain ⟨w, hw, hw0, l, hl⟩ := exists_joint_eigenvector A hCS μ β c hβ hD hU hS i hfd hne
  exact ⟨l, spread μ A i f hD hT ((hCS.2 w hw.1).1.resolve_left hw0) (smoothAt_of_isJointEigenvector A hCS μ β c hβ hS hw i) l hl⟩

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
