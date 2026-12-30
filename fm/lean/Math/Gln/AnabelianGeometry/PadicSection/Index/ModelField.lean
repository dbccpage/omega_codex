import Gln.AnabelianGeometry.PadicSection.Basic.Galois
import Gln.AnabelianGeometry.PadicSection.Index.LocalDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.ModelField
open IntermediateField Curve

theorem finiteDimensional_of_adjoin_eq_top {k C F L : Type} [Field k] [Field C] [Field F] [Field L]
    [Algebra k F] [Algebra C L] (i : F →+* L) (t : F) [FiniteDimensional k⟮t⟯ F]
    (hk : ∀ a : k, ∃ c : C, algebraMap C L c = i (algebraMap k F a))
    (h : adjoin C (Set.range i) = ⊤) : FiniteDimensional C⟮i t⟯ L := by
  have hle : k⟮t⟯.toSubfield ≤ C⟮i t⟯.toSubfield.comap i := by
    refine adjoin_le_subfield k _ ?_ (Set.singleton_subset_iff.2 (mem_adjoin_simple_self C _))
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hk a
    exact Subfield.mem_comap.2 (hc ▸ C⟮i t⟯.algebraMap_mem c)
  let φ : k⟮t⟯ →+* C⟮i t⟯ := i.restrict k⟮t⟯ C⟮i t⟯ fun _ hx => hle hx
  let b := Module.finBasis k⟮t⟯ F
  let E := adjoin C⟮i t⟯ (Set.range (i ∘ b))
  have : FiniteDimensional C⟮i t⟯ E := finiteDimensional_adjoin <| Set.forall_mem_range.2 fun m =>
    (IsIntegral.of_finite k⟮t⟯ (b m)).map_of_comp_eq φ i rfl
  have hE : adjoin C (Set.range i) ≤ E.restrictScalars C := by
    refine adjoin_le_iff.2 (Set.range_subset_iff.2 fun f => ?_)
    rw [← b.sum_repr f, map_sum]
    refine E.sum_mem fun m _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact E.mul_mem (E.algebraMap_mem (φ _)) (subset_adjoin _ _ ⟨m, rfl⟩)
  exact .of_surjective E.val.toLinearMap fun x => ⟨⟨x, hE (h ▸ mem_top)⟩, rfl⟩

theorem exists_algebra_ratFunc {C L : Type} [Field C] [Field L] [Algebra C L] {t : L}
    (ht : Transcendental C t) [FiniteDimensional C⟮t⟯ L] :
    ∃ _ : Algebra (RatFunc C) L, FiniteDimensional (RatFunc C) L ∧ IsScalarTower C (RatFunc C) L := by
  let e := RatFunc.algEquivOfTranscendental t ht
  let φ : RatFunc C →ₐ[C] L := C⟮t⟯.val.comp e.toAlgHom
  let _ : Algebra (RatFunc C) L := φ.toRingHom.toAlgebra
  refine ⟨‹_›, ?_, .of_algebraMap_eq fun c => (φ.commutes c).symm⟩
  exact Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl L)
    (RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply x))

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

structure Constants where
  ι : PadicAlgCl p →+* X.Ω
  Γ : Subgroup (AbsGalois p)
  isOpen : IsOpen (Γ : Set (AbsGalois p))
  range : ∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ c, ι c = a
  descend : ∀ σ : X.Galois, ∃ γ : Γ, ∀ c, σ (ι c) = ι (γ.1 c)
  lift : Γ → X.Galois
  lift_apply : ∀ γ c, lift γ (ι c) = ι (γ.1 c)

theorem nonempty_constants : Nonempty (Constants X) := by
  let i : X.k →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let _ : Algebra X.k (PadicAlgCl p) := i.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] X.k (PadicAlgCl p) := .of_algebraMap_eq fun c => (i.commutes c).symm
  have : IsAlgClosure X.k (PadicAlgCl p) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) X.k⟩
  have : FiniteDimensional ℚ_[p] i.fieldRange := i.toLinearMap.finiteDimensional_range
  let e := IsAlgClosure.equiv X.k (PadicAlgCl p) X.constants
  have hlift (γ : i.fieldRange.fixingSubgroup) : ∃ σ : X.Galois, ∀ c, σ (e c) = e (γ.1 c) := by
    obtain ⟨σ, hσ⟩ := X.restrictConstants_surjective
      (e.autCongr (.ofRingEquiv (f := γ.1.toRingEquiv) fun a => γ.2 ⟨i a, a, rfl⟩))
    exact ⟨σ, fun c => by rw [← coe_restrictConstants, hσ]; simp⟩
  choose s hs using hlift
  refine ⟨(X.constants.val.comp e.toAlgHom).toRingHom, _, i.fieldRange.fixingSubgroup_isOpen,
    fun a => ⟨fun ha => ?_, ?_⟩, fun σ => ?_, s, hs⟩
  · exact ⟨e.symm ⟨a, mem_algebraicClosure_iff.2 ha⟩, by simp⟩
  · rintro ⟨c, rfl⟩
    exact mem_algebraicClosure_iff.1 (e c).2
  · let γ := e.symm.autCongr (X.restrictConstants σ)
    refine ⟨⟨γ.restrictScalars ℚ_[p], ?_⟩, fun c => by simp [γ]⟩
    rintro ⟨_, a, rfl⟩
    exact γ.commutes a

namespace Constants
variable {X} (A : Constants X)

theorem isAlgebraic (c : PadicAlgCl p) : IsAlgebraic X.k (A.ι c) := (A.range _).2 ⟨c, rfl⟩

theorem apply_eq_lift {σ : X.Galois} {γ : A.Γ} (h : ∀ c, σ (A.ι c) = A.ι (γ.1 c))
    (f : X.geometric) : σ f = A.lift γ f := by
  refine eqOn_geometric (fun a ha => ?_) f.2
  obtain ⟨c, rfl⟩ := (A.range a).1 ha
  rw [h, A.lift_apply]

theorem exists_action : ∃ ρ : A.Γ →* RingAut X.geometric, ∀ γ f, (ρ γ f : X.Ω) = A.lift γ f := by
  let ρ (γ : A.Γ) : RingAut X.geometric := ((A.lift γ).restrictNormal X.geometric).toRingEquiv
  have hρ (γ f) : (ρ γ f : X.Ω) = A.lift γ f := (A.lift γ).restrictNormal_commutes X.geometric f
  refine ⟨.mk' ρ fun γ δ => RingEquiv.ext fun f => Subtype.ext ?_, hρ⟩
  change _ = (ρ γ (ρ δ f) : X.Ω)
  rw [hρ, hρ, hρ]
  exact (A.apply_eq_lift (σ := A.lift γ * A.lift δ) (fun c => by simp [A.lift_apply]) f).symm

theorem isLocallyConstant_lift {f : X.Ω} (hf : f ∈ X.geometric) :
    IsLocallyConstant fun γ => A.lift γ f := by
  induction hf using adjoin_induction with
  | mem a ha =>
    obtain ⟨c, rfl⟩ := (A.range a).1 ha
    have h : IsLocallyConstant fun γ : AbsGalois p => γ c :=
      (IsLocallyConstant.iff_exists_open _).2 fun γ =>
        ⟨_, (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).preimage
          (continuous_const_mul γ⁻¹), by simp, fun δ hδ => γ.symm_apply_eq.1 hδ⟩
    simp only [A.lift_apply]
    exact (h.comp A.ι).comp_continuous continuous_subtype_val
  | algebraMap a => simp only [AlgEquiv.commutes]; exact .const _
  | add _ _ _ _ h h' => simp only [map_add]; exact h.add h'
  | inv _ _ h => simp only [map_inv₀]; exact h.inv
  | mul _ _ _ _ h h' => simp only [map_mul]; exact h.mul h'

theorem exists_coordinate [Algebra (PadicAlgCl p) X.geometric]
    (h : ∀ c, (algebraMap (PadicAlgCl p) X.geometric c : X.Ω) = A.ι c) :
    ∃ t : X.geometric, Transcendental (PadicAlgCl p) t ∧
      FiniteDimensional (PadicAlgCl p)⟮t⟯ X.geometric := by
  obtain ⟨t, ht, _⟩ := X.isCurve.finite
  refine ⟨algebraMap X.F _ t, fun ha => ht ?_,
    finiteDimensional_of_adjoin_eq_top (k := X.k) _ t (fun a => ?_) (eq_top_iff.2 ?_)⟩
  · obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))
    exact (isAlgebraic_algebraMap_iff (algebraMap X.F X.Ω).injective).1
      ((A.range _).2 ⟨c, (h c).symm.trans (congrArg Subtype.val hc)⟩)
  · obtain ⟨c, hc⟩ := (A.range _).1 (isAlgebraic_algebraMap a)
    exact ⟨c, Subtype.ext ((h c).trans (hc.trans (IsScalarTower.algebraMap_apply X.k X.F X.Ω a)))⟩
  · rintro ⟨f, hf⟩ -
    induction hf using adjoin_induction with
    | mem a ha =>
      obtain ⟨c, hc⟩ := (A.range a).1 ha
      exact bot_le (α := IntermediateField _ _) (mem_bot.2 ⟨c, Subtype.ext ((h c).trans hc)⟩)
    | algebraMap a => exact subset_adjoin _ _ ⟨a, rfl⟩
    | add _ _ _ _ h h' => exact add_mem h h'
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h h' => exact mul_mem h h'

end Constants

theorem exists_finset_of_isOpen {H : Subgroup (AbsGalois p)} (hH : IsOpen (H : Set (AbsGalois p))) :
    ∃ s : Finset (PadicAlgCl p), ∀ γ, γ ∈ H ↔ ∀ c ∈ s, γ c = c := by
  have h : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have : FiniteDimensional ℚ_[p] (fixedField H) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (by rwa [h])
  obtain ⟨s, hs⟩ := essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType ℚ_[p] (fixedField H))
  refine ⟨s, fun γ => ?_⟩
  rw [← h, ← hs, IntermediateField.mem_fixingSubgroup_iff]
  exact forall_mem_adjoin_smul_eq_self_iff ℚ_[p] γ

end MainClauses.AnabelianReciprocity.PadicSection.Index.ModelField
