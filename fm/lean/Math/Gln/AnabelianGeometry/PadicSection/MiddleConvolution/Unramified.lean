import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.SurfaceGroups
import Gln.AnabelianGeometry.PadicSection.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

open scoped Cardinal

section general
variable (k : Type) {F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra F Ω]

theorem isUnr_of_mem_iff [Algebra k F] [IsAlgClosure F Ω] (T : Set (ValuationSubring F))
    (L : IntermediateField F Ω) (h : ∀ x, x ∈ L ↔ ∀ (w : ValuationSubring Ω) (σ : Ω ≃ₐ[F] Ω),
      IsPlace k (w.comap (algebraMap F Ω)) → w.comap (algebraMap F Ω) ∉ T → Inertial w σ → σ x = x) :
    IsUnr k F T L := by
  let e : AlgebraicClosure F ≃ₐ[F] Ω := IsAlgClosure.equiv F _ _
  have key (x) : x ∈ unr k F T ↔ e x ∈ L := by
    rw [mem_unr_iff, h]
    constructor
    · intro hx w σ h₁ h₂ h₃
      have hc : (w.comap e.toRingHom).comap (algebraMap F _) = w.comap (algebraMap F Ω) := by
        ext; simp
      simpa using congrArg e (hx (w.comap e.toRingHom) (e.symm.autCongr σ)
        ((isPlace_comap_iff (F := F) _).1 (hc ▸ h₁)) (hc ▸ h₂) (BU.inertial_comap _ (by simp) h₃))
    · intro hx w σ h₁ h₂ h₃
      have hc : (w.comap e.symm.toRingHom).comap (algebraMap F _) = w.comap (algebraMap F _) := by
        ext a
        exact iff_of_eq (congrArg (· ∈ w) (e.symm.commutes a))
      simpa using hx (w.comap e.symm.toRingHom) (e.autCongr σ)
        (hc ▸ (isPlace_comap_iff (F := F) _).2 h₁) (hc ▸ h₂)
        (BU.inertial_comap _ (fun _ => e.symm_apply_apply _) h₃)
  obtain rfl : (unr k F T).map e.toAlgHom = L := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa using key x
  exact ⟨(IntermediateField.equivMap _ _).symm⟩

variable (W : IntermediateField F Ω) [Algebra k W] (T : Set (ValuationSubring W))

def unramifiedKernel : Subgroup (Ω ≃ₐ[F] Ω) :=
  (Subgroup.closure {σ | σ ∈ W.fixingSubgroup ∧ ∃ w : ValuationSubring Ω,
    IsPlace k (w.comap (algebraMap W Ω)) ∧ w.comap (algebraMap W Ω) ∉ T ∧
      Inertial w σ}).topologicalClosure

theorem exists_isUnr [CharZero k] [CharZero F] [IsAlgClosure F Ω] :
    ∃ (L : IntermediateField W Ω) (π : W.fixingSubgroup →* (L ≃ₐ[W] L)), IsUnr k W T L ∧
      Continuous π ∧ Function.Surjective π ∧ (∀ σ x, (π σ x).1 = σ.1 x.1) ∧
      ∀ σ, π σ = 1 ↔ σ.1 ∈ unramifiedKernel k W T := by
  have : IsAlgClosure W Ω := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  have hmem (x : Ω) : x ∈ IntermediateField.fixedField (unramifiedKernel k W T) ↔
      ∀ (w : ValuationSubring Ω) (σ : Ω ≃ₐ[W] Ω), IsPlace k (w.comap (algebraMap W Ω)) →
        w.comap (algebraMap W Ω) ∉ T → Inertial w σ → σ x = x := by
    rw [IntermediateField.mem_fixedField_iff]
    refine ⟨fun h w σ h₁ h₂ h₃ => h (σ.restrictScalars F) (Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨σ.commutes, w, h₁, h₂, h₃⟩)), fun h => ?_⟩
    change unramifiedKernel k W T ≤ MulAction.stabilizer (Ω ≃ₐ[F] Ω) x
    exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2
      fun σ ⟨hσ, w, h₁, h₂, h₃⟩ => h w (W.fixingSubgroupEquiv ⟨σ, hσ⟩) h₁ h₂ h₃)
      (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x))
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField W Ω,
      ∀ x, x ∈ L ↔ x ∈ IntermediateField.fixedField (unramifiedKernel k W T) :=
    ⟨.extendScalars (F := W) fun x hx => (hmem x).2 fun _ σ _ _ _ => σ.commutes ⟨x, hx⟩, fun _ => .rfl⟩
  have hu := isUnr_of_mem_iff k T L fun x => (hL x).trans (hmem x)
  have := maximal_unramified_outside_properties.galois k W L T hu
  let π := (AlgEquiv.restrictNormalHom (F := W) (K₁ := Ω) L).comp W.fixingSubgroupEquiv.toMonoidHom
  have hπ (σ x) : (π σ x).1 = σ.1 x.1 := AlgEquiv.restrictNormalHom_apply _ _ _
  refine ⟨L, π, hu, SurfaceGroups₃.continuous_gal _ fun x => ?_,
    (AlgEquiv.restrictNormalHom_surjective Ω).comp W.fixingSubgroupEquiv.surjective, hπ, fun σ => ?_⟩
  · filter_upwards [(continuous_subtype_val.tendsto (1 : W.fixingSubgroup)).eventually
      (SurfaceGroups₃.eventually_fix (F := F) x.1)] with σ h using Subtype.ext ((hπ σ x).trans h)
  · have h : (IntermediateField.fixedField (unramifiedKernel k W T)).fixingSubgroup =
        unramifiedKernel k W T :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_topologicalClosure _⟩
    rw [← h, IntermediateField.mem_fixingSubgroup_iff]
    simp only [AlgEquiv.ext_iff, Subtype.ext_iff, hπ, AlgEquiv.one_apply, Subtype.forall, hL]

end general

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

theorem card_le_continuum : #X.Ω ≤ 𝔠 := by
  have alg (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (h : #K ≤ 𝔠) :
      #L ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max K L).trans (max_le h Cardinal.aleph0_le_continuum)
  have hp : #ℚ_[p] ≤ 𝔠 :=
    (Cardinal.mk_quotient_le.trans (Cardinal.mk_subtype_le _)).trans (by simp : #(ℕ → ℚ) ≤ 𝔠)
  obtain ⟨t, -, _⟩ := X.isCurve.finite
  refine alg X.F _ (alg X.k⟮t⟯ _ ((IntermediateField.cardinalMk_adjoin_le _ _).trans ?_))
  exact max_le (max_le (alg _ _ hp) (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum))
    Cardinal.aleph0_le_continuum

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
