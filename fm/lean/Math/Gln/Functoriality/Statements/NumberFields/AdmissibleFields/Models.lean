import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
section
open NumberField IntermediateField
noncomputable section
namespace AutomorphicRepComparison
namespace Mod
open AutomorphicRepresentation (ScalarConj AdmKernel)

theorem model_ex (K : Type) [Field K] [NumberField K] :
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* K) := by
  obtain ⟨f, θ, σ, -⟩ := RamanujanSelberg.AlgebraicClosureModel.ex_model K
  exact ⟨f, NumberField.of_ringEquiv K _ σ, ⟨σ.symm⟩⟩

theorem ext_model (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] :
    ∃ (f k : CharactersWithLocalConditions.Fld) (_ : NumberField f) (_ : NumberField k) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K),
      ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a) := by
  let i : K →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let g : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := i.comp (algebraMap F K).toRatAlgHom
  let s' : F ≃+* g.fieldRange := (AlgEquiv.ofInjectiveField g).toRingEquiv
  let σ' : K ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n1 : NumberField g.fieldRange := NumberField.of_ringEquiv F _ s'
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv K _ σ'
  have hle : g.fieldRange ≤ i.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F K x, rfl⟩
  refine ⟨g.fieldRange, i.fieldRange, n1, n2, hle, s'.symm, σ'.symm, fun a => ?_⟩
  obtain ⟨y, rfl⟩ := s'.surjective a
  rw [s'.symm_apply_apply]
  apply σ'.injective
  rw [σ'.apply_symm_apply]
  rfl

theorem adm_model (k : CharactersWithLocalConditions.Fld) (K : Type) [Field K] [NumberField K] (σ : k ≃+* K) (H : SolubleTowers.Admissible K) : SolubleTowers.Adm k := by
  let g : K →ₐ[ℚ] CharactersWithLocalConditions.Qb := ((algebraMap k CharactersWithLocalConditions.Qb).comp σ.symm.toRingHom).toRatAlgHom
  have e : g.fieldRange = k := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (σ.symm y).2
    · intro hx
      refine ⟨σ ⟨x, hx⟩, ?_⟩
      show ((σ.symm (σ ⟨x, hx⟩) : k) : CharactersWithLocalConditions.Qb) = x
      rw [σ.symm_apply_apply]
  have := SolubleTowers.InductionAlongTowers.adm_of g H
  rwa [e] at this

theorem adm_real (K : Type) [Field K] [NumberField K] (h : IsTotallyReal K) : SolubleTowers.Admissible K := by
  refine ⟨⊤, K, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · have := h
    exact .ofRingEquiv (Subfield.topEquiv : (⊤ : Subfield K) ≃+* K).symm
  · have e : (⊤ : Subfield K) ≃ₐ[(⊤ : Subfield K)] K :=
      AlgEquiv.ofBijective (IsScalarTower.toAlgHom (⊤ : Subfield K) (⊤ : Subfield K) K)
        ⟨(algebraMap (⊤ : Subfield K) K).injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
    exact IsGalois.of_algEquiv e
  · have c : ∀ a b : Gal(K/(⊤ : Subfield K)), a * b = b * a := fun a b => by
      ext x
      have e : ∀ (u : Gal(K/(⊤ : Subfield K))) (y : K), u y = y := fun u y =>
        u.commutes (⟨y, trivial⟩ : (⊤ : Subfield K))
      simp [e]
    exact Group.isSolvable_of_comm c

theorem adm_cm (K : Type) [Field K] [NumberField K] (h : IsCMField K) : SolubleTowers.Admissible K := by
  refine ⟨maximalRealSubfield K, K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact inferInstance
  · have c : ∀ a b : Gal(K/maximalRealSubfield K), a * b = b * a :=
      (Algebra.IsQuadraticExtension.isMulCommutative_galoisGroup (maximalRealSubfield K) K).is_comm.comm
    exact Group.isSolvable_of_comm c

section ker
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

def centralActingSubgroup (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) : Subgroup Gal(AlgebraicClosure F/F) :=
  (Subgroup.center (GL (Fin N) ℂ)).comap ρ

theorem conj_ex [IsTotallyReal F] (φ : AlgebraicClosure F →+* ℂ) :
    ∃ c : Gal(AlgebraicClosure F/F), ∀ z, φ (c z) = star (φ z) := by
  have r : ComplexEmbedding.IsReal (φ.comp (algebraMap F (AlgebraicClosure F))) :=
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  have e : φ.comp (algebraMap F (AlgebraicClosure F)) =
      (ComplexEmbedding.conjugate φ).comp (algebraMap F (AlgebraicClosure F)) := by
    rw [ComplexEmbedding.isReal_iff] at r
    exact r.symm
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ (ComplexEmbedding.conjugate φ) e
  exact ⟨σ.symm, fun z => RingHom.congr_fun hσ z⟩

theorem mem_centralActingSubgroup_of_scalar {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} {c} {a : ℂ} (h : (ρ c).val = a • 1) : c ∈ centralActingSubgroup ρ := by
  refine Subgroup.mem_comap.2 (Subgroup.mem_center_iff.2 fun g => Units.ext ?_)
  simp [h]

theorem tr_sub [IsTotallyReal F] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} (hS : ScalarConj F N ρ)
    {E : Type} [Field E] (j : E →+* AlgebraicClosure F) (hj : ∀ x, ∀ g ∈ centralActingSubgroup ρ, g (j x) = j x) : IsTotallyReal E := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  have : CharZero E := (RingHom.charZero_iff j.injective).2 inferInstance
  let _ : Algebra E (AlgebraicClosure F) := j.toAlgebra
  let _ : Algebra E ℂ := v.embedding.toAlgebra
  have a0 : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)
  have a1 : Algebra.IsAlgebraic E (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let φ : AlgebraicClosure F →ₐ[E] ℂ := IsAlgClosed.lift
  have hφ : ∀ x, φ (j x) = v.embedding x := fun x => φ.commutes x
  obtain ⟨c, hc⟩ := conj_ex (φ : AlgebraicClosure F →+* ℂ)
  obtain ⟨a, ha⟩ := hS c φ hc
  ext x
  have e2 := hc (j x)
  rw [hj x c (mem_centralActingSubgroup_of_scalar ha)] at e2
  rw [ComplexEmbedding.conjugate_coe_eq, ← hφ x]
  exact e2.symm

theorem fd_fixed (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (hc : Continuous ρ) :
    FiniteDimensional F (fixedField ρ.ker) := by
  obtain ⟨E, fd, hE⟩ := ArtinSatoTate.Ok.finLev_of_cont ρ hc
  have hle : fixedField ρ.ker ≤ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact fixedField_antitone fun σ hσ => hE σ hσ
  exact FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion hle).toRingHom.injective

theorem fix_ker (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (hc : Continuous ρ)
    (σ : Gal(AlgebraicClosure F/F)) (hσ : ∀ x : fixedField ρ.ker, σ x = x) : ρ σ = 1 := by
  have hcl : IsClosed (ρ.ker : Set Gal(AlgebraicClosure F/F)) := by
    have : (ρ.ker : Set Gal(AlgebraicClosure F/F)) = ρ ⁻¹' {1} := by
      ext g; simp [MonoidHom.mem_ker]
    rw [this]
    exact isClosed_singleton.preimage hc
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨ρ.ker, hcl⟩ : ClosedSubgroup _)
  have m : σ ∈ (fixedField ρ.ker).fixingSubgroup :=
    (mem_fixingSubgroup_iff _ _).2 fun x hx => hσ ⟨x, hx⟩
  rw [e] at m
  exact m

theorem adm_ker [IsTotallyReal F] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (hc : Continuous ρ)
    (hS : ScalarConj F N ρ) : AdmKernel F N ρ := by
  have fd := fd_fixed ρ hc
  have nf : NumberField (fixedField ρ.ker) := NumberField.of_module_finite F _
  let M := fixedField ρ.ker
  have gM : IsGalois F M := inferInstance
  let r : Gal(AlgebraicClosure F/F) →* Gal(M/F) := AlgEquiv.restrictNormalHom M
  have hr : ∀ (g : Gal(AlgebraicClosure F/F)) (x : M), ((r g x : M) : AlgebraicClosure F) = g x := fun g x =>
    AlgEquiv.restrictNormal_commutes g M x
  have hk : ∀ u w, ρ u = ρ w → r u = r w := fun u w e => by
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [hr, hr]
    have m : u⁻¹ * w ∈ ρ.ker := by simp [MonoidHom.mem_ker, e]
    have fx : (u⁻¹ * w) (x : AlgebraicClosure F) = x := x.2 ⟨_, m⟩
    have := congrArg u fx
    simpa [AlgEquiv.mul_apply] using this.symm
  let K1 : Subgroup Gal(M/F) := (centralActingSubgroup ρ).map r
  let E : IntermediateField F M := fixedField K1
  have sol : Group.IsSolvable K1 := by
    refine Group.isSolvable_of_comm fun a b => Subtype.ext ?_
    obtain ⟨g, hg, ea⟩ := a.2
    obtain ⟨h, hh, eb⟩ := b.2
    show a.1 * b.1 = b.1 * a.1
    rw [← ea, ← eb, ← map_mul, ← map_mul]
    refine hk _ _ ?_
    rw [map_mul, map_mul]
    exact (Subgroup.mem_center_iff.1 hh _)
  have sE : Group.IsSolvable Gal(M/E) := by
    have e := IntermediateField.fixingSubgroup_fixedField K1
    have s2 : Group.IsSolvable E.fixingSubgroup := by
      show Group.IsSolvable (fixedField K1).fixingSubgroup
      rw [e]
      exact sol
    exact Group.isSolvable_of_surjective (f := (fixingSubgroupEquiv E).toMonoidHom) (fixingSubgroupEquiv E).surjective
  refine ⟨M, inferInstance, nf, inferInstance, M.val, ⟨E.toSubfield, M, inferInstance, nf, inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · refine tr_sub hS (M.val.toRingHom.comp (algebraMap E.toSubfield M)) fun x g hg => ?_
    have := x.2 ⟨r g, Subgroup.mem_map_of_mem r hg⟩
    show g ((x.1 : M) : AlgebraicClosure F) = _
    rw [← hr]
    exact congrArg _ this
  · exact (inferInstance : IsGalois E M)
  · exact sE
  · exact fun σ h => fix_ker ρ hc σ fun x => h x

end ker
end Mod
end AutomorphicRepComparison
end
end
section
noncomputable section
namespace AutomorphicRepComparison

theorem models : Models :=
  ⟨Mod.model_ex, Mod.ext_model, fun k _ K _ _ σ H => Mod.adm_model k K σ H,
    fun K _ _ h => h.elim (Mod.adm_real K) (Mod.adm_cm K), fun _ _ _ _ _ ρ hc hS => Mod.adm_ker ρ hc hS⟩

end AutomorphicRepComparison
end
end
