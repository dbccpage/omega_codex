import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function

variable {k L M : Type} [Field k] [Field L] [Field M]

theorem exists_comp_eq (i : k →+* L) (f : M →+* L) (h : ∀ x, f x ∈ i.fieldRange) :
    ∃ f₀ : M →+* k, ∀ x, i (f₀ x) = f x :=
  ⟨i.rangeRestrictFieldEquiv.symm.toRingHom.comp (f.codRestrict _ h),
    fun _ => i.rangeRestrictFieldEquiv_apply_symm_apply _⟩

theorem exists_ringEquiv_extension [IsAlgClosed L] (j : k →+* L) (σ : k ≃+* k) :
    ∃ τ : L ≃+* L, ∀ x, τ (j x) = j (σ x) := by
  let _ := j.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := hs.1.aevalEquiv.toRingEquiv
  have he (x) : j x = algebraMap _ L (e (.C x)) := (congrArg Subtype.val (hs.1.aevalEquiv.commutes x)).symm
  refine ⟨IsAlgClosure.equivOfEquiv L L (e.symm.trans ((MvPolynomial.mapEquiv s σ).trans e)), fun x => ?_⟩
  rw [he, he, IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_embedding [Countable L] (θ : k →+* L) (j : k →+* ℂ) : ∃ j' : L →+* ℂ, ∀ x, j' (θ x) = j x := by
  let _ := θ.toAlgebra
  let _ := j.toAlgebra
  have : Countable k := θ.injective.countable
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k ℂ
  have big := Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm
  obtain ⟨e⟩ : Cardinal.mk s ≤ .mk t := Cardinal.mk_le_aleph0.trans (big.le.trans_eq
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht Cardinal.mk_le_aleph0 big))
  let R := Algebra.adjoin k (Set.range ((↑) : s → L))
  let f : R →ₐ[k] ℂ := (MvPolynomial.aeval ((↑) ∘ e)).comp hs.1.aevalEquiv.symm.toAlgHom
  let _ := f.toAlgebra
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective ..).2
    fun _ _ h => hs.1.aevalEquiv.symm.injective (ht.1.comp e e.injective h)
  have : Algebra.IsAlgebraic R L := hs.isAlgebraic
  let j' : L →ₐ[R] ℂ := IsAlgClosed.lift
  exact ⟨j', fun x => (j'.commutes (algebraMap k R x)).trans (f.commutes x)⟩

theorem exists_countable_subfield [IsAlgClosed L] {S : Set L} (hS : S.Finite) :
    ∃ (k : Type) (_ : Field k) (i : k →+* L), Countable k ∧ IsAlgClosed k ∧ S ⊆ Set.range i ∧
      ∀ σ : L ≃+* L, S.MapsTo σ S → ∃ σ₀ : k ≃+* k, ∀ x, i (σ₀ x) = σ (i x) := by
  let F := Subfield.closure S
  have : Finite S := hS
  have : Module.IsTorsionFree F (algebraicClosure F L) := DivisionSemiring.to_moduleIsTorsionFree
  have stable (σ : L →+* L) (h : S.MapsTo σ S) (x) (hx : x ∈ algebraicClosure F L) : σ x ∈ algebraicClosure F L :=
    IsIntegral.map_of_comp_eq (σ.restrict F F fun _ hy =>
      (Subfield.closure_le (t := F.comap σ)).2 (fun _ hy => Subfield.subset_closure (h hy)) hy) σ rfl hx
  refine ⟨algebraicClosure F L, inferInstance, algebraMap _ _, Cardinal.mk_le_aleph0_iff.1 ?_,
    IsAlgClosure.isAlgClosed F, fun x hx => ⟨algebraMap F _ ⟨x, Subfield.subset_closure hx⟩, rfl⟩, fun σ h => ?_⟩
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max F _).trans
      (max_le ((Subfield.cardinalMk_closure_le_max S).trans (max_le Cardinal.mk_le_aleph0 le_rfl)) le_rfl)
  have h' : S.MapsTo σ.symm S := (((hS.injOn_iff_bijOn_of_mapsTo h).1 σ.injective.injOn).equiv_symm (e := σ.toEquiv)).1
  exact ⟨σ.restrict _ _ fun x => ⟨stable σ h x, fun hx => by simpa using stable σ.symm h' _ hx⟩, fun _ => rfl⟩

theorem exists_algebraic_comp_eq [IsAlgClosed k] [CharZero k] [CharZero L] (i : k →+* L)
    (θ : algebraicClosure ℚ ℂ →+* L) : ∃ θ₀ : algebraicClosure ℚ ℂ →+* k, ∀ x, i (θ₀ x) = θ x :=
  exists_comp_eq i θ fun x => IsIntegral.mem_range_algHom_of_minpoly_splits
    (((isIntegral_algHom_iff (algebraMap (algebraicClosure ℚ ℂ) ℂ).toRatAlgHom Subtype.val_injective).1 x.2).map θ.toRatAlgHom)
    (IsAlgClosed.splits _) i.toRatAlgHom

theorem exists_enumeration {S : Set k} (hS : S.Finite) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    ∃ (r : ℕ) (f : Fin (r + 2) → k), Injective f ∧ f 0 = 0 ∧ f 1 = 1 ∧ Set.range f = S := by
  obtain ⟨r, f, hf, e⟩ := (hS.sdiff (t := {0, 1})).fin_param
  refine ⟨r, Fin.cons 0 (Fin.cons 1 f), ?_, rfl, rfl, ?_⟩
  · simp [Fin.cons_injective_iff, e, hf]
  · simp only [Fin.range_cons, e]
    grind

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
