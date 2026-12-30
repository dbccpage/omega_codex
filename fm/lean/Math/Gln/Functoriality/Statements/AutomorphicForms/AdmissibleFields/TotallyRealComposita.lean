import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ArtinKernels
open NumberField IntermediateField SolubleTowers
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
namespace SolubleGaloisTower

theorem tr_fixed2 {F M : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] (Nc : Subgroup Gal(M/F)) (hc : ∀ (c : Gal(M/F)) (φ : M →+* ℂ), ComplexEmbedding.IsConj φ c → c ∈ Nc) :
    IsTotallyReal (fixedField Nc) := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := ext_emb (M := M) v.embedding
  obtain ⟨c, hcj⟩ := conj_ex (F := F) φ
  have cN := hc c _ hcj
  ext x
  have e : v.embedding x = φ (x : M) := (hφ x).symm
  have e2 := RingHom.congr_fun hcj (x : M)
  have e3 : c (x : M) = x := x.2 ⟨c, cN⟩
  rw [ComplexEmbedding.conjugate_coe_eq, e]
  simpa [ComplexEmbedding.conjugate_coe_eq, e3] using e2

theorem adm_conj (F M : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] (hs : Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c})) :
    Admissible M := by
  set Γ := Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c} with hΓ
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have tr : IsTotallyReal (fixedField Γ) := tr_fixed2 Γ fun c φ h => Subgroup.subset_normalClosure ⟨φ, h⟩
  have h1 : (fixedField Γ).fixingSubgroup = Γ := IntermediateField.fixingSubgroup_fixedField Γ
  have h2 : Group.IsSolvable (fixedField Γ).fixingSubgroup := h1.symm ▸ hs
  have sF : Group.IsSolvable Gal(M/fixedField Γ) :=
    Group.isSolvable_of_isSolvable_injective (f := ((fixingSubgroupEquiv (fixedField Γ)).symm.toMonoidHom))
      (MulEquiv.injective _)
  exact SolubleTowers.TowerEquivalences.adm (F := fixedField Γ) (K := M) (L := M) sF

theorem adm_of_fix {F M Ω : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M] [NumberField M]
    [Field Ω] [Algebra F M] [Algebra F Ω] [Algebra M Ω] [IsScalarTower F M Ω] [FiniteDimensional F M] [Normal F Ω] {n : ℕ}
    (hn : ∀ x ∈ derivedSeries Gal(Ω/F) n, ∀ y : M, x (algebraMap M Ω y) = algebraMap M Ω y) : Admissible M := by
  obtain ⟨T, _, _, hT, hm⟩ := closure_sol hn
  have : Module.Finite ℚ T := Module.Finite.trans F T
  have : NumberField T := ⟨⟩
  let f : M →+* T := (algebraMap M Ω).codRestrict T.toSubfield fun y => hm y
  let _ : Algebra M T := f.toAlgebra
  have tw : IsScalarTower F M T := .of_algebraMap_eq fun x => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply F M Ω x
  exact SolubleTowers.TowerEquivalences.adm (F := F) (K := M) (L := T) hT

theorem range_le {A E : Type} [Field A] [IsTotallyReal A] [Field E] [NumberField E] (g : A →+* E) :
    g.fieldRange ≤ maximalRealSubfield E :=
  isTotallyReal_iff_le_maximalRealSubfield.1 (.ofRingEquiv g.rangeRestrictFieldEquiv)
theorem adm_mix_aux {K K' F' L Ω : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field F'] [NumberField F']
    [IsTotallyReal F'] [Algebra K K'] [Algebra F' K'] [Field L] [NumberField L] [Algebra K L] [Field Ω] [Algebra K Ω]
    [Algebra K' Ω] [IsScalarTower K K' Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K' Ω] (F : Subfield K) [IsTotallyReal F]
    [IsGalois F L] (hs : Group.IsSolvable Gal(L/F)) : Admissible (adjoin K (Set.range (algebraMap F' K'))) := by
  generalize hE : adjoin K (Set.range (algebraMap F' K')) = E
  have : FiniteDimensional K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  have : NumberField E := by
    have : Module.Finite ℚ E := Module.Finite.trans K E
    exact ⟨⟩
  let g1 : F →+* E := (algebraMap K E).comp F.subtype
  let g2 : F' →+* E := (algebraMap F' K').codRestrict E.toSubfield fun y => hE ▸ subset_adjoin K _ ⟨y, rfl⟩
  let Fs : Subfield E := g1.fieldRange ⊔ g2.fieldRange
  have tr : IsTotallyReal Fs := isTotallyReal_iff_le_maximalRealSubfield.2 (sup_le (range_le g1) (range_le g2))
  let i : F →+* Fs := g1.codRestrict Fs.toSubring fun y => (le_sup_left : g1.fieldRange ≤ Fs) ⟨y, rfl⟩
  let _ : Algebra F Fs := i.toAlgebra
  have t0 : IsScalarTower F Fs Ω := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply K K' Ω (x : K)
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  have t3 : IsScalarTower F K' Ω := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply K K' Ω (x : K)
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K K' Ω
  let j : L →ₐ[K] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := j.toRingHom.toAlgebra
  have t1 : IsScalarTower K L Ω := .of_algebraMap_eq fun x => (j.commutes x).symm
  have t2 : IsScalarTower F L Ω := .of_algebraMap_eq fun x => (j.commutes (x : K)).symm
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F K' Ω
  have : Algebra.IsAlgebraic Fs Ω := Algebra.IsAlgebraic.tower_top (K := F) Fs
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure Fs Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  have : Normal Fs Ω := IsAlgClosure.normal Fs Ω
  have : FiniteDimensional Fs E := Module.Finite.of_restrictScalars_finite ℚ Fs E
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 hs
  refine adm_of_fix (F := Fs) (M := E) (Ω := Ω) (n := n) fun x hx y => ?_
  let r : Gal(Ω/Fs) →* Gal(Ω/F) := AlgEquiv.restrictScalarsHom F
  have h1 : r x ∈ derivedSeries Gal(Ω/F) n :=
    map_derivedSeries_le_derivedSeries _ n (Subgroup.mem_map_of_mem _ hx)
  have hk : ∀ k : K, x (algebraMap K Ω k) = algebraMap K Ω k := fun k => by
    rw [IsScalarTower.algebraMap_apply K L Ω]
    exact fix_of_mem hn h1 _
  let x' : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := x.toRingEquiv) hk
  have hf : (x'.toAlgHom.comp (IsScalarTower.toAlgHom K E Ω)) = IsScalarTower.toAlgHom K E Ω :=
    algHom_ext_of_eq_adjoin _ hE.symm (by
      rintro _ ⟨w, rfl⟩
      exact x.commutes (⟨g2 w, (le_sup_right : g2.fieldRange ≤ Fs) ⟨w, rfl⟩⟩ : Fs))
  exact DFunLike.congr_fun hf y

theorem checkMore : SolubleConjugationFieldExamples := by
  refine ⟨fun F M _ _ _ _ _ _ _ hs => adm_conj F M hs, fun F' K K' _ _ _ _ _ _ _ _ _ hA => ?_⟩
  obtain ⟨F, L, _, _, _, hF, _, hs⟩ := hA
  exact adm_mix_aux (L := L) (Ω := AlgebraicClosure K') F hs
end SolubleGaloisTower
end AdmissibleField
