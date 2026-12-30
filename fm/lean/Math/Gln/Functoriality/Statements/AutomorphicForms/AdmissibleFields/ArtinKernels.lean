import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.SolubleTowers
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
open NumberField IntermediateField SolubleTowers
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleField
namespace SolubleGaloisTower
section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ)

theorem ker_field (hc : Continuous ρ) : ∃ M : IntermediateField K (AlgebraicClosure K),
    FiniteDimensional K M ∧ IsGalois K M ∧ M.fixingSubgroup = ρ.ker := by
  obtain ⟨M₀, h₀, h₁⟩ := (ArtinSatoTate.openKer K (AlgebraicClosure K) N ρ).1.1 hc
  have o₀ : IsOpen (M₀.fixingSubgroup : Set Gal(AlgebraicClosure K/K)) :=
    (InfiniteGalois.isOpen_iff_finite M₀).2 h₀
  have o₁ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure K/K)) := Subgroup.isOpen_mono (fun σ hσ => h₁ σ hσ) o₀
  let H : ClosedSubgroup Gal(AlgebraicClosure K/K) := ⟨ρ.ker, Subgroup.isClosed_of_isOpen _ o₁⟩
  have hf : (fixedField ρ.ker).fixingSubgroup = ρ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  refine ⟨fixedField ρ.ker, ?_, ?_, hf⟩
  · refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
    show IsOpen ((fixedField ρ.ker).fixingSubgroup : Set Gal(AlgebraicClosure K/K))
    rw [hf]
    exact o₁
  · refine (InfiniteGalois.normal_iff_isGalois _).1 ?_
    rw [hf]
    infer_instance

theorem nf_int (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] : NumberField M := by
  have : Module.Finite ℚ M := Module.Finite.trans K M
  exact ⟨⟩

variable {ρ}
theorem ker_res {M : IntermediateField K (AlgebraicClosure K)} [Normal K M] (hM : M.fixingSubgroup = ρ.ker)
    {x : Gal(AlgebraicClosure K/K)} (hx : ρ x = 1) : AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M x = 1 := by
  have h1 : x ∈ M.fixingSubgroup := hM ▸ hx
  show x.restrictNormal M = 1
  ext t
  exact (AlgEquiv.restrictNormal_commutes x M t).trans (h1 t)

theorem kern_sol (hc : Continuous ρ) (hA : Admissible K) (hs : Group.IsSolvable ρ.range) : AdmKernel K N ρ := by
  obtain ⟨M, _, _, hM⟩ := ker_field ρ hc
  have := nf_int M
  have sol : Group.IsSolvable Gal(M/K) := sol_of_surj (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M)
    ρ.rangeRestrict (AlgEquiv.restrictNormalHom_surjective _) ρ.rangeRestrict_surjective hs
    fun x hx => ker_res hM (by simpa using hx)
  have sc : SolubleClosure K M := ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, sol, ⟨AlgHom.id K M⟩⟩
  exact ⟨M, inferInstance, inferInstance, inferInstance, M.val, adm_step K M sc hA, fun σ hσ => by
    have : σ ∈ M.fixingSubgroup := fun x => hσ x
    rw [hM] at this
    exact this⟩

theorem conj_ex {F M : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M] [Algebra F M] [IsGalois F M]
    (φ : M →+* ℂ) : ∃ c : Gal(M/F), ComplexEmbedding.IsConj φ c := by
  have r : ComplexEmbedding.IsReal (φ.comp (algebraMap F M)) :=
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  have e : φ.comp (algebraMap F M) = (ComplexEmbedding.conjugate φ).comp (algebraMap F M) := by
    rw [ComplexEmbedding.isReal_iff] at r
    exact r.symm
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ (ComplexEmbedding.conjugate φ) e
  exact ⟨σ.symm, hσ.symm⟩

theorem ext_emb {E M : Type} [Field E] [Field M] [Algebra E M] [Algebra.IsAlgebraic E M] (φ : E →+* ℂ) :
    ∃ ψ : M →+* ℂ, ∀ x, ψ (algebraMap E M x) = φ x := by
  let _ : Algebra E ℂ := φ.toAlgebra
  let ψ : M →ₐ[E] ℂ := IsAlgClosed.lift
  exact ⟨ψ, fun x => ψ.commutes x⟩

theorem tr_fixed [IsTotallyReal K] (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M]
    [Normal K M] (Q : Subgroup Gal(M/K))
    (hQ : ∀ (c : Gal(AlgebraicClosure K/K)) (φ : AlgebraicClosure K →+* ℂ), ComplexEmbedding.IsConj φ c →
      AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M c ∈ Q) :
    IsTotallyReal (fixedField Q) := by
  have := nf_int M
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := ext_emb (M := M) v.embedding
  obtain ⟨Φ, hΦ⟩ := ext_emb (M := AlgebraicClosure K) φ
  obtain ⟨c, hcj⟩ := conj_ex (F := K) Φ
  have cQ := hQ c Φ hcj
  ext x
  have e : v.embedding x = Φ ((x : M) : AlgebraicClosure K) := by
    rw [← hφ x]
    exact (hΦ _).symm
  have e2 := RingHom.congr_fun hcj ((x : M) : AlgebraicClosure K)
  have e3 : c ((x : M) : AlgebraicClosure K) = ((x : M) : AlgebraicClosure K) := by
    have h4 : (c.restrictNormal M) (x : M) = x := x.2 ⟨_, cQ⟩
    exact (AlgEquiv.restrictNormal_commutes c M (x : M)).symm.trans (congrArg (algebraMap M (AlgebraicClosure K)) h4)
  rw [ComplexEmbedding.conjugate_coe_eq, e]
  simpa [ComplexEmbedding.conjugate_coe_eq, e3] using e2

theorem kern_tr (hc : Continuous ρ) [IsTotallyReal K] (hs : Group.IsSolvable ((Subgroup.normalClosure
      {c | ∃ φ : AlgebraicClosure K →+* ℂ, ComplexEmbedding.IsConj φ c}).map ρ)) : AdmKernel K N ρ := by
  obtain ⟨M, _, _, hM⟩ := ker_field ρ hc
  have := nf_int M
  set Γ := Subgroup.normalClosure {c : Gal(AlgebraicClosure K/K) | ∃ φ : AlgebraicClosure K →+* ℂ, ComplexEmbedding.IsConj φ c} with hΓ
  let res := AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M
  let Q : Subgroup Gal(M/K) := Γ.map res
  have sQ : Group.IsSolvable Q := sol_of_surj (res.subgroupMap Γ) (ρ.subgroupMap Γ) (res.subgroupMap_surjective Γ)
    (ρ.subgroupMap_surjective Γ) hs fun x hx => by
      apply Subtype.ext
      exact ker_res hM (congrArg Subtype.val hx)
  have tr : IsTotallyReal (fixedField Q) := tr_fixed M Q fun c φ h =>
    Subgroup.mem_map_of_mem res (Subgroup.subset_normalClosure ⟨φ, h⟩)
  have : NumberField (fixedField Q) := by
    have : Module.Finite ℚ (fixedField Q) := Module.Finite.trans K _
    exact ⟨⟩
  have sF : Group.IsSolvable Gal(M/fixedField Q) := by
    have h1 : (fixedField Q).fixingSubgroup = Q := IntermediateField.fixingSubgroup_fixedField Q
    have h2 : Group.IsSolvable (fixedField Q).fixingSubgroup := h1.symm ▸ sQ
    exact Group.isSolvable_of_isSolvable_injective (f := ((fixingSubgroupEquiv (fixedField Q)).symm.toMonoidHom))
      (MulEquiv.injective _)
  exact ⟨M, inferInstance, inferInstance, inferInstance, M.val, SolubleTowers.TowerEquivalences.adm (F := fixedField Q) (K := M) (L := M) sF, fun σ hσ => by
    have : σ ∈ M.fixingSubgroup := fun x => hσ x
    rw [hM] at this
    exact this⟩

theorem scal_sol (h : ∀ c (ι : AlgebraicClosure K →+* ℂ), (∀ z, ι (c z) = star (ι z)) → ∃ a : ℂ, (ρ c).val = a • 1) :
    Group.IsSolvable ((Subgroup.normalClosure
      {c | ∃ φ : AlgebraicClosure K →+* ℂ, ComplexEmbedding.IsConj φ c}).map ρ) := by
  have h1 : Subgroup.normalClosure {c : Gal(AlgebraicClosure K/K) | ∃ φ : AlgebraicClosure K →+* ℂ,
      ComplexEmbedding.IsConj φ c} ≤ (Subgroup.center (GL (Fin N) ℂ)).comap ρ := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro c ⟨φ, hφ⟩
    obtain ⟨a, ha⟩ := h c φ fun z => (congrArg (fun g : AlgebraicClosure K →+* ℂ => g z) hφ).symm
    refine Subgroup.mem_center_iff.2 fun g => Units.ext ?_
    show g.val * (ρ c).val = (ρ c).val * g.val
    rw [ha, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine Group.isSolvable_of_comm fun a b => Subtype.ext ?_
  obtain ⟨x, hx, hxa⟩ := a.2
  have h2 : a.1 ∈ Subgroup.center (GL (Fin N) ℂ) := hxa ▸ h1 hx
  exact (Subgroup.mem_center_iff.1 h2 b.1).symm
end

theorem checkKernel : CheckKernel := by
  intro K _ _ N ρ hc h
  rcases h with ⟨hA, hs⟩ | ⟨hT, h | h⟩
  · exact kern_sol hc hA hs
  · exact kern_tr hc (scal_sol h)
  · exact kern_tr hc h
end SolubleGaloisTower
end AdmissibleField
