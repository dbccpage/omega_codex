import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Clauses
section
open NumberField
noncomputable section
namespace RamanujanSelberg
namespace ClauseTransportFieldIso
open CharactersWithLocalConditions (Fld Qb SolStep)
theorem sol_of {G H : Type} [Group G] [Group H] (hs : Group.IsSolvable H) (Φ : G →* H) (N : Subgroup G)
    (hN : N = Φ.ker) : ∃ _ : N.Normal, Group.IsSolvable (G ⧸ N) := by
  subst hN
  exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective Φ)⟩
theorem solStep {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (hs : Group.IsSolvable (L ≃ₐ[F] L)) (h : L →ₐ[ℚ] Qb) :
    SolStep (h.comp (algebraMap F L).toRatAlgHom).fieldRange h.fieldRange := by
  have hle : (h.comp (algebraMap F L).toRatAlgHom).fieldRange ≤ h.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F L x, rfl⟩
  have nl : NumberField h.fieldRange := NumberField.of_ringEquiv L _ (AlgEquiv.ofInjectiveField h).toRingEquiv
  refine ⟨hle, inferInstance, ?_⟩
  let _ : Algebra L Qb := h.toRingHom.toAlgebra
  let _ : Algebra F Qb := (h.toRingHom.comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L Qb := .of_algebraMap_eq fun _ => rfl
  let Ψ : CharactersWithLocalConditions.Gal (h.comp (algebraMap F L).toRatAlgHom).fieldRange →* (Qb ≃ₐ[F] Qb) :=
    { toFun := fun g => AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) fun x =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ ⟨x, rfl⟩
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  let Φ := (AlgEquiv.restrictNormalHom (F := F) (K₁ := Qb) L).comp Ψ
  have hc : ∀ g x, h (Φ g x) = g.1 (h x) := fun g x => AlgEquiv.restrictNormal_commutes (Ψ g) L x
  refine sol_of hs Φ _ ?_
  ext g
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  constructor
  · intro hg
    ext x
    refine h.injective ((hc g x).trans ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨x, rfl⟩
  · intro hg
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 ?_
    rintro _ ⟨x, rfl⟩
    show g.1 (h x) = h x
    rw [← hc, hg]
    rfl
theorem mod1 (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K] :
    ∃ (f k : Fld) (_ : NumberField f) (_ : IsTotallyReal f) (_ : NumberField k) (_ : Algebra f k)
      (s : f ≃+* F) (σ : k ≃+* K), Inc f k ∧ (∀ x, σ (algebraMap f k x) = algebraMap F K (s x)) ∧
      (IsTotallyReal K → IsTotallyReal k) ∧ (IsCMField K → IsCMField k) := by
  let i : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let g : F →ₐ[ℚ] Qb := i.comp (algebraMap F K).toRatAlgHom
  have hle : g.fieldRange ≤ i.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F K x, rfl⟩
  let s' : F ≃+* g.fieldRange := (AlgEquiv.ofInjectiveField g).toRingEquiv
  let σ' : K ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n1 : NumberField g.fieldRange := NumberField.of_ringEquiv F _ s'
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv K _ σ'
  have t1 : IsTotallyReal g.fieldRange := .ofRingEquiv s'
  let alg : Algebra g.fieldRange i.fieldRange := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  refine ⟨g.fieldRange, i.fieldRange, n1, t1, n2, alg, s'.symm, σ'.symm, fun x => rfl, fun x => ?_,
    fun t => .ofRingEquiv σ', fun c => GT.Tr.cm_of σ'.symm⟩
  obtain ⟨y, rfl⟩ := s'.surjective x
  rw [s'.symm_apply_apply]
  apply σ'.injective
  rw [σ'.apply_symm_apply]
  rfl
end ClauseTransportFieldIso
end RamanujanSelberg
end
end
section
open NumberField
noncomputable section
namespace RamanujanSelberg
theorem transportAlongFieldIso_holds : TransportAlongFieldIso := fun T k K _ _ _ _ σ => by
  obtain ⟨a, hq, hd, hu⟩ := ClauseTransportFieldIso.setup T σ
  choose d hd using hd
  choose u hu using hu
  exact ⟨ClauseTransportFieldIso.r2 hq hd hu, ClauseTransportFieldIso.r3 hd, ClauseTransportFieldIso.r3' hd, ClauseTransportFieldIso.r4 hq hd hu⟩
theorem mod : Mod := ⟨ClauseTransportFieldIso.mod1, fun F K L _ _ _ _ _ _ _ _ _ _ _ _ hs => by
  let h : L →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let g : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := h.comp (algebraMap F L).toRatAlgHom
  let i : K →ₐ[ℚ] CharactersWithLocalConditions.Qb := h.comp (algebraMap K L).toRatAlgHom
  let s' : F ≃+* g.fieldRange := (AlgEquiv.ofInjectiveField g).toRingEquiv
  let σ' : K ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n1 : NumberField g.fieldRange := NumberField.of_ringEquiv F _ s'
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv K _ σ'
  refine ⟨g.fieldRange, i.fieldRange, h.fieldRange, n1, .ofRingEquiv s', n2, ⟨σ'.symm⟩, ?_, ?_, ClauseTransportFieldIso.solStep hs h⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F K x, congrArg h (IsScalarTower.algebraMap_apply F K L x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K L x, rfl⟩⟩
end RamanujanSelberg
end
end
