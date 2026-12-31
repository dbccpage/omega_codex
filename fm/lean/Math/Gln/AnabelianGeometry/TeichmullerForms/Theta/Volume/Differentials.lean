import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module
open scoped Matrix.Module

variable {k K L E ι : Type} [Field k] [Field K] [Field L] [Field E] [Algebra k K] [Algebra k L] [Algebra k E]

def mapForm (φ : K →ₐ[k] L) : Ω[K⁄k] →ₗ[k] Ω[L⁄k] :=
  letI := φ.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom φ
  (KaehlerDifferential.map k k K L).restrictScalars k

@[simp] theorem mapForm_D (φ : K →ₐ[k] L) (f : K) : mapForm φ (D k K f) = D k L (φ f) :=
  letI := φ.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom φ
  KaehlerDifferential.map_D k k K L f

@[simp] theorem mapForm_smul (φ : K →ₐ[k] L) (f : K) (ω : Ω[K⁄k]) :
    mapForm φ (f • ω) = φ f • mapForm φ ω :=
  letI := φ.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom φ
  ((KaehlerDifferential.map k k K L).map_smul f ω).trans (algebraMap_smul L f _).symm

@[elab_as_elim] theorem form_induction {P : Ω[K⁄k] → Prop} (exact : ∀ f, P (D k K f))
    (add : ∀ ω η, P ω → P η → P (ω + η)) (smul : ∀ (f : K) ω, P ω → P (f • ω)) (ω : Ω[K⁄k]) : P ω :=
  Submodule.span_induction (p := fun ω _ => P ω) (Set.forall_mem_range.2 exact) (by simpa using exact 0)
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) ((span_range_derivation k K).ge Submodule.mem_top)

theorem mapForm_mapForm (ψ : L →ₐ[k] E) (φ : K →ₐ[k] L) (ω : Ω[K⁄k]) :
    mapForm ψ (mapForm φ ω) = mapForm (ψ.comp φ) ω := by
  induction ω using form_induction <;> simp [*]

@[simp] theorem mapForm_id (ω : Ω[K⁄k]) : mapForm (.id k K) ω = ω := by
  induction ω using form_induction <;> simp [*]

theorem mapForm_matrix_smul [Fintype ι] [DecidableEq ι] (φ : K →ₐ[k] L) (A : Matrix ι ι K)
    (ω : ι → Ω[K⁄k]) : mapForm φ ∘ (A • ω) = φ.mapMatrix A • (mapForm φ ∘ ω) := by
  ext i
  simp

theorem mapForm_comp_D (φ : K →ₐ[k] L) (x : ι → K) : mapForm φ ∘ D k K ∘ x = D k L ∘ φ ∘ x := by
  ext i
  simp

theorem mapForm_mem_span (φ : K →ₐ[k] L) (b : Basis ι K Ω[K⁄k]) (ω : Ω[K⁄k]) :
    mapForm φ ω ∈ Submodule.span L (Set.range (mapForm φ ∘ b)) := by
  rw [← b.linearCombination_repr ω, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Submodule.sum_mem _ fun i _ => ?_
  simp only [mapForm_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_matrix_smul [Fintype ι] [DecidableEq ι] {M : Type} [AddCommGroup M] [Module K M]
    {v w : ι → M} (h : ∀ i, w i ∈ Submodule.span K (Set.range v)) : ∃ A : Matrix ι ι K, w = A • v := by
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (h i)
  exact ⟨.of A, funext fun i => (hA i).symm⟩

theorem D_mem_of_mem_sup {A B : IntermediateField k L} {N : AddSubgroup Ω[L⁄k]}
    (hN : ∀ f ∈ A ⊔ B, ∀ ω ∈ N, f • ω ∈ N) (hA : ∀ f ∈ A, D k L f ∈ N) (hB : ∀ f ∈ B, D k L f ∈ N)
    {f : L} (hf : f ∈ A ⊔ B) : D k L f ∈ N := by
  rw [IntermediateField.sup_def] at hf hN
  induction hf using IntermediateField.adjoin_induction with
  | mem f hf => exact hf.elim (hA f) (hB f)
  | algebraMap c => simp
  | add f g _ _ hf hg => simpa using add_mem hf hg
  | inv f mf hf => exact (D k L).leibniz_inv f ▸ hN _ (neg_mem (pow_mem (inv_mem mf) 2)) _ hf
  | mul f g mf mg hf hg => simpa using add_mem (hN f mf _ hg) (hN g mg _ hf)

variable [CharZero k]

theorem exists_basis_D {z : ι → K} (hz : IsTranscendenceBasis k z) :
    ∃ b : Basis ι K Ω[K⁄k], ⇑b = D k K ∘ z := by
  let P := MvPolynomial ι k
  let := (MvPolynomial.aeval z : P →ₐ[k] K).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (MvPolynomial.aeval z : P →ₐ[k] K)
  have : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective _ _).2 hz.1
  have := hz.isAlgebraic
  have : Algebra.IsAlgebraic P K := .of_ringHom_of_comp_eq hz.1.aevalEquiv (RingHom.id K)
    hz.1.aevalEquiv.surjective Function.injective_id (RingHom.ext hz.1.algebraMap_aevalEquiv)
  let := FractionRing.liftAlgebra P K
  have : Algebra.IsAlgebraic (FractionRing P) K := .extendScalars (IsFractionRing.injective P _)
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing P) K
  have : Algebra.FormallyEtale P (FractionRing P) := .of_isLocalization (nonZeroDivisors P)
  have := Algebra.FormallyEtale.comp P (FractionRing P) K
  refine ⟨(isBaseChange_of_formallyEtale k P K).basis (mvPolynomialBasis k ι), funext fun i => ?_⟩
  rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D]
  exact congrArg (D k K) (MvPolynomial.aeval_X z i)

theorem linearIndependent_D {z : ι → K} (hz : AlgebraicIndependent k z) :
    LinearIndependent K (D k K ∘ z) := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset hz.to_subtype_range
  obtain ⟨b, e⟩ := exists_basis_D hb
  exact (e ▸ b.linearIndependent).comp (fun i => ⟨z i, ht ⟨i, rfl⟩⟩) fun i j h =>
    hz.injective (congrArg Subtype.val h)

theorem eq_zero_of_map_mapForm [Algebra E L] [IsScalarTower k E L] (φ : K →ₐ[k] L)
    (hφ : ∀ (ι : Type) (z : ι → K), AlgebraicIndependent k z → AlgebraicIndependent E (φ ∘ z))
    {ω : Ω[K⁄k]} (h : KaehlerDifferential.map k E L L (mapForm φ ω) = 0) : ω = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k K
  obtain ⟨b, e⟩ := exists_basis_D ht
  rw [← b.linearCombination_repr ω, Finsupp.linearCombination_apply, Finsupp.sum] at h ⊢
  have := linearIndependent_iff'.1 (linearIndependent_D (hφ _ _ ht.1)) (b.repr ω).support
    (fun i => φ (b.repr ω i)) (by simpa [e] using h)
  exact Finset.sum_eq_zero fun i hi => by rw [(map_eq_zero φ).1 (this i hi), zero_smul]

theorem mapForm_injective (φ : K →ₐ[k] L) : Function.Injective (mapForm φ) :=
  (injective_iff_map_eq_zero _).2 fun _ h =>
    eq_zero_of_map_mapForm (E := k) φ (fun _ _ hz => hz.map' φ.injective) (by rw [h, map_zero])

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
