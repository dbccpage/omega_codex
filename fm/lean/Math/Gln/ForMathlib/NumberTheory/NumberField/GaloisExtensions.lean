import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open NumberField
open scoped Classical IsMulCommutative

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_isGalois_over {E : Type} [Field E] [NumberField E] [Algebra K E] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra E M) (_ : Algebra L M),
      IsScalarTower K E M ∧ IsScalarTower K L M ∧ IsGalois K M := by
  let a : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let b : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have : FiniteDimensional K a.fieldRange := Module.Finite.range a.toLinearMap
  have : FiniteDimensional K b.fieldRange := Module.Finite.range b.toLinearMap
  let S : IntermediateField K (AlgebraicClosure K) := a.fieldRange ⊔ b.fieldRange
  let F := IntermediateField.normalClosure K S (AlgebraicClosure K)
  have hS : S ≤ F := S.le_normalClosure
  have : NumberField F := NumberField.of_module_finite K F
  have : IsGalois K F := IsGalois.mk
  let a' : L →ₐ[K] F := (IntermediateField.inclusion hS).comp
    (a.codRestrict S.toSubalgebra fun x => (le_sup_left : a.fieldRange ≤ S) ⟨x, rfl⟩)
  let b' : E →ₐ[K] F := (IntermediateField.inclusion hS).comp
    (b.codRestrict S.toSubalgebra fun x => (le_sup_right : b.fieldRange ≤ S) ⟨x, rfl⟩)
  let : Algebra L F := a'.toRingHom.toAlgebra
  let : Algebra E F := b'.toRingHom.toAlgebra
  exact ⟨F, inferInstance, inferInstance, inferInstance, b'.toRingHom.toAlgebra, a'.toRingHom.toAlgebra,
    IsScalarTower.of_algebraMap_eq fun x => (b'.commutes x).symm,
    IsScalarTower.of_algebraMap_eq fun x => (a'.commutes x).symm, inferInstance⟩

theorem exists_isAbelianGalois_compositum {ι : Type} [Finite ι] (M : ι → Type) [∀ i, Field (M i)]
    [∀ i, NumberField (M i)] [∀ i, Algebra K (M i)] [∀ i, IsAbelianGalois K (M i)] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsAbelianGalois K L)
      (f : ∀ i, M i →ₐ[K] L), ∀ σ : Gal(L/K), (∀ i x, σ (f i x) = f i x) → σ = 1 := by
  let g : ∀ i, M i →ₐ[K] AlgebraicClosure K := fun i => IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := ⨆ i, (g i).fieldRange
  have hfd : ∀ i, FiniteDimensional K (g i).fieldRange := fun i =>
    Module.Finite.equiv (AlgEquiv.ofInjectiveField (g i)).toLinearEquiv
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_iSup_of_finite
  have : Normal K E := IntermediateField.normal_iSup K _ _ (h := fun i =>
    Normal.of_algEquiv (AlgEquiv.ofInjectiveField (g i)))
  have : IsGalois K E := ⟨⟩
  have : NumberField E := NumberField.of_module_finite K E
  let f : ∀ i, M i →ₐ[K] E := fun i => (g i).codRestrict E.toSubalgebra fun x =>
    (le_iSup (fun j => (g j).fieldRange) i) ⟨x, rfl⟩
  have hS : (⨆ i, (f i).fieldRange) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.map_iSup, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    exact iSup_congr fun i => by rw [AlgHom.map_fieldRange]; rfl
  have hsep : ∀ σ : Gal(E/K), (∀ i x, σ (f i x) = f i x) → σ = 1 := by
    intro σ hσ
    ext x : 1
    have hle : (⨆ i, (f i).fieldRange) ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨y, rfl⟩ ⟨τ, hτ⟩
      have : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(E/K) (f i y) := by
        rw [Subgroup.zpowers_le]
        exact hσ i y
      exact this hτ
    exact hle (hS.symm ▸ IntermediateField.mem_top) ⟨σ, Subgroup.mem_zpowers σ⟩
  have : IsMulCommutative Gal(E/K) := by
    refine ⟨⟨fun σ τ => ?_⟩⟩
    rw [← inv_mul_eq_one]
    refine hsep _ fun i x => ?_
    let := (f i).toRingHom.toAlgebra
    have : IsScalarTower K (M i) E := IsScalarTower.of_algebraMap_eq fun y => ((f i).commutes y).symm
    have h1 := AlgEquiv.restrictNormal_commutes ((σ * τ)⁻¹ * (τ * σ)) (M i) x
    have h2 : AlgEquiv.restrictNormalHom (M i) ((σ * τ)⁻¹ * (τ * σ)) = 1 := by
      simp only [map_mul, map_inv]
      rw [mul_comm' (AlgEquiv.restrictNormalHom (M i) τ), inv_mul_cancel]
    rw [show ((σ * τ)⁻¹ * (τ * σ)).restrictNormal (M i) = 1 from h2] at h1
    exact h1.symm
  have : IsAbelianGalois K E := ⟨⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, f, hsep⟩

theorem exists_isCyclic_character_descend [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) :
    ∃ (F : IntermediateField K L) (_ : IsAbelianGalois K F) (_ : IsCyclic Gal(F/K)) (φ : Gal(F/K) →* ℂˣ),
      Function.Injective φ ∧ ∀ σ : Gal(L/K), φ (σ.restrictNormal F) = ψ σ := by
  let F : IntermediateField K L := IntermediateField.fixedField ψ.ker
  have hF : F.fixingSubgroup = ψ.ker := IntermediateField.fixingSubgroup_fixedField _
  have : F.fixingSubgroup.Normal := hF.symm ▸ (inferInstance : ψ.ker.Normal)
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup ψ.ker
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) :=
    AlgEquiv.restrictNormalHom_surjective L
  have hk : (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F).ker = ψ.ker := by
    rw [IntermediateField.restrictNormalHom_ker, hF]
  let φ : Gal(F/K) →* ℂˣ := MonoidHom.liftOfSurjective _ hs ⟨ψ, hk.le⟩
  have hφ : ∀ σ : Gal(L/K), φ (σ.restrictNormal F) = ψ σ := fun σ =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ, hk.le⟩ σ
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro τ hτ
    obtain ⟨σ, rfl⟩ := hs τ
    have h1 : σ ∈ ψ.ker := (hφ σ).symm.trans hτ
    rw [← hk] at h1
    exact h1
  have : IsMulCommutative Gal(F/K) :=
    ⟨⟨fun a b => hi (by rw [map_mul, map_mul, mul_comm])⟩⟩
  exact ⟨F, IsAbelianGalois.mk, isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp φ)
    (Units.val_injective.comp hi), φ, hi, hφ⟩

omit [NumberField K] [NumberField L] in
theorem gal_ext_of_adjoin_simple_eq_top (θ : L) (ht : IntermediateField.adjoin K {θ} = ⊤) (σ τ : Gal(L/K)) (h : σ θ = τ θ) :
    σ = τ := by
  ext y
  have hy : y ∈ IntermediateField.adjoin K {θ} := by rw [ht]; trivial
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, h]
  | algebraMap z => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | inv a _ ha => simp [ha]
  | mul a b _ _ ha hb => simp [ha, hb]

theorem isTotallyComplex_of_forall_ringHom_real (h : ∀ φ : K →+* ℝ, False) : IsTotallyComplex K :=
  ⟨fun _ => InfinitePlace.not_isReal_iff_isComplex.mp fun hv => h (InfinitePlace.embedding_of_isReal hv)⟩

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
variable [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem restrictScalars_mem_of_fixedField (H : Subgroup Gal(M/K)) (g : Gal(M/IntermediateField.fixedField H)) :
    g.restrictScalars K ∈ H := by
  have : g.restrictScalars K ∈ (IntermediateField.fixedField H).fixingSubgroup := fun x => g.commutes x
  rwa [IntermediateField.fixingSubgroup_fixedField] at this

theorem exists_restrictScalars_eq_of_mem (H : Subgroup Gal(M/K)) (h : Gal(M/K)) (hh : h ∈ H) :
    ∃ g : Gal(M/IntermediateField.fixedField H), g.restrictScalars K = h := by
  refine ⟨{ h.toRingEquiv with commutes' := fun x => x.2 ⟨h, hh⟩ }, ?_⟩
  ext x; rfl

theorem exists_generator_fixedField_zpowers (ρ : Gal(M/K)) :
    ∃ τ : Gal(M/IntermediateField.fixedField (Subgroup.zpowers ρ)),
      τ.restrictScalars K = ρ ∧ ∀ g, g ∈ Subgroup.zpowers τ := by
  obtain ⟨τ, hτ⟩ := exists_restrictScalars_eq_of_mem _ ρ (Subgroup.mem_zpowers ρ)
  refine ⟨τ, hτ, fun g => ?_⟩
  obtain ⟨n, hn⟩ := restrictScalars_mem_of_fixedField _ g
  exact ⟨n, AlgEquiv.restrictScalarsHom_injective K ((map_zpow _ τ n).trans ((congrArg (· ^ n) hτ).trans hn))⟩

theorem restrictNormal_restrictScalars_eq_one [Normal K L] (g : Gal(M/L)) :
    (g.restrictScalars K).restrictNormal L = 1 :=
  AlgEquiv.ext fun x => (algebraMap L M).injective ((AlgEquiv.restrictNormal_commutes _ L x).trans (g.commutes x))

theorem restrictNormal_self [Normal K M] (g : Gal(M/K)) : g.restrictNormal M = g :=
  DFunLike.congr_fun (AlgEquiv.restrictNormalHom_id K M) g

end AlgebraicNumberTheory
