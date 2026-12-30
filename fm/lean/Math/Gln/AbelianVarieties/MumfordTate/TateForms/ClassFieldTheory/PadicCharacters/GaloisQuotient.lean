import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PlacesAndInertia

open scoped NumberField

namespace MumfordTateTateForms

variable {F : IntermediateField ℚ ℂ}

noncomputable def intermediateFixingSubgroup (F F₁ : IntermediateField ℚ ℂ) : Subgroup (ℂ ≃ₐ[F] ℂ) where
  carrier := {γ | ∀ z ∈ F₁, γ z = z}
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  one_mem' z _ := rfl
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [AlgEquiv.symm_apply_eq, ha z hz]

noncomputable def algEquivOfFixingRingEquiv (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ F, σ z = z) : ℂ ≃ₐ[F] ℂ :=
  AlgEquiv.ofRingEquiv (f := σ) (fun a => h a a.2)

theorem algEquivOfFixingRingEquiv_apply (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ F, σ z = z) (x : ℂ) :
    algEquivOfFixingRingEquiv σ h x = σ x := rfl

theorem exists_integral_fixed_imp_fixes_field (F₂ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₂] :
    ∃ θ : ℂ, IsIntegral ℚ θ ∧ ∀ σ : ℂ ≃+* ℂ, σ θ = θ → ∀ z ∈ F₂, σ z = z := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F₂
  have hF : F₂ = IntermediateField.adjoin ℚ {(α : ℂ)} := by
    have := congrArg IntermediateField.lift hα
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at this
    exact this.symm
  refine ⟨α, (IsIntegral.of_finite ℚ α).map F₂.val, fun σ hσ z hz => ?_⟩
  have hle : (IntermediateField.adjoin ℚ {(α : ℂ)}).toSubfield ≤
      (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ) := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r, rfl⟩
      show σ (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r
      simp
    · exact Set.singleton_subset_iff.2 hσ
  rw [hF] at hz
  exact hle hz

theorem exists_mem_subgroup_apply_eq_of_fixes_fixedPoints (K : Subgroup (ℂ ≃ₐ[F] ℂ)) {θ : ℂ} (hθ : IsIntegral ℚ θ)
    (γ : ℂ ≃ₐ[F] ℂ) (hγ : ∀ x : ℂ, (∀ κ ∈ K, κ x = x) → γ x = x) : ∃ κ ∈ K, γ θ = κ θ := by
  classical
  have hP0 : minpoly ℚ θ ≠ 0 := minpoly.ne_zero hθ
  have hroot : ∀ σ : ℂ ≃ₐ[F] ℂ, σ θ ∈ (minpoly ℚ θ).aroots ℂ := by
    intro σ
    rw [Polynomial.mem_aroots]
    refine ⟨hP0, ?_⟩
    have := Polynomial.aeval_algHom_apply ((σ : ℂ →+* ℂ).toRatAlgHom) θ (minpoly ℚ θ)
    rw [minpoly.aeval, map_zero] at this
    exact this
  set O : Finset ℂ := ((minpoly ℚ θ).aroots ℂ).toFinset.filter (fun r => ∃ κ ∈ K, κ θ = r) with hOdef
  have hO : ∀ r, r ∈ O ↔ ∃ κ ∈ K, κ θ = r := by
    intro r
    rw [hOdef, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · exact fun h => h.2
    · rintro ⟨κ, hκ, rfl⟩
      exact ⟨hroot κ, κ, hκ, rfl⟩
  have himage : ∀ κ ∈ K, O.image κ = O := by
    intro κ hκ
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨κ', hκ', rfl⟩ := (hO s).1 hs
      exact (hO _).2 ⟨κ * κ', K.mul_mem hκ hκ', rfl⟩
    · rw [Finset.card_image_of_injective _ κ.injective]
  set Q : Polynomial ℂ := ∏ r ∈ O, (Polynomial.X - Polynomial.C r) with hQdef
  have hQmap : ∀ κ ∈ K, Q.map (κ : ℂ →+* ℂ) = Q := by
    intro κ hκ
    have h1 : Q.map (κ : ℂ →+* ℂ) = ∏ r ∈ O, (Polynomial.X - Polynomial.C (κ r)) := by
      rw [hQdef, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [h1]
    conv_rhs => rw [hQdef, ← himage κ hκ]
    rw [Finset.prod_image (fun x _ y _ h => κ.injective h)]
  have hcoeff : ∀ n, γ (Q.coeff n) = Q.coeff n := by
    intro n
    apply hγ
    intro κ hκ
    have := congrArg (fun f => Polynomial.coeff f n) (hQmap κ hκ)
    simp only [Polynomial.coeff_map] at this
    exact this
  have hθO : θ ∈ O := (hO θ).2 ⟨1, K.one_mem, rfl⟩
  have hQθ : Q.eval θ = 0 := by
    rw [hQdef, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hθO (by simp)
  have hQγ : Q.eval (γ θ) = 0 := by
    have hmap : Q.map (γ : ℂ →+* ℂ) = Q := Polynomial.ext fun n => by
      rw [Polynomial.coeff_map]; exact hcoeff n
    have h2 : (Q.map (γ : ℂ →+* ℂ)).eval (γ θ) = γ (Q.eval θ) := by
      rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply _ _
    rw [hmap] at h2
    rw [h2, hQθ, map_zero]
  rw [hQdef, Polynomial.eval_prod] at hQγ
  obtain ⟨r, hr, hr0⟩ := Finset.prod_eq_zero_iff.1 hQγ
  obtain ⟨κ, hκ, rfl⟩ := (hO r).1 hr
  refine ⟨κ, hκ, sub_eq_zero.1 ?_⟩
  simpa using hr0

variable {A : Type} [CommGroup A]

noncomputable def fixingKernelSubgroup (F₁ : IntermediateField ℚ ℂ) (e : (ℂ ≃ₐ[F] ℂ) →* A) : Subgroup (ℂ ≃ₐ[F] ℂ) :=
  intermediateFixingSubgroup F F₁ ⊓ e.ker

noncomputable def fixingKernelFixedField (F₁ : IntermediateField ℚ ℂ) (e : (ℂ ≃ₐ[F] ℂ) →* A) : IntermediateField ℚ ℂ :=
  (IntermediateField.fixedField (fixingKernelSubgroup F₁ e)).restrictScalars ℚ

theorem mem_fixingKernelFixedField_iff {F₁ : IntermediateField ℚ ℂ} {e : (ℂ ≃ₐ[F] ℂ) →* A} {x : ℂ} :
    x ∈ fixingKernelFixedField F₁ e ↔ ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → e γ = 1 → γ x = x := by
  rw [fixingKernelFixedField, IntermediateField.mem_restrictScalars, IntermediateField.mem_fixedField_iff]
  exact ⟨fun h γ h1 h2 => h γ ⟨h1, h2⟩, fun h γ hγ => h γ hγ.1 hγ.2⟩

theorem fixedField_kernel_fixes_and_stable {F₁ : IntermediateField ℚ ℂ} (hF : F ≤ F₁) [FiniteDimensional ℚ F₁]
    (e : (ℂ ≃ₐ[F] ℂ) →* A) (he : ∃ F₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ F₂ ∧
      ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₂, γ z = z) → e γ = 1) :
    ∃ L : IntermediateField ℚ ℂ, F₁ ≤ L ∧ FiniteDimensional ℚ L ∧
      (∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → e γ = 1 → ∀ x ∈ L, γ x = x) ∧
      (∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → (∀ x ∈ L, γ x = x) → e γ = 1) ∧
      (∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → ∀ x ∈ L, γ x ∈ L) := by
  obtain ⟨F₂, hF₂, he2⟩ := he
  refine ⟨fixingKernelFixedField F₁ e, fun z hz => mem_fixingKernelFixedField_iff.2 fun γ h1 _ => h1 z hz, ?_, ?_, ?_, ?_⟩
  · have hle : fixingKernelFixedField F₁ e ≤ F₁ ⊔ F₂ := by
      intro x hx
      apply fixed_mem_int (F₁ ⊔ F₂)
      intro σ hσ
      have hσF : ∀ z ∈ F, σ z = z := fun z hz => hσ z (le_sup_left (b := F₂) (hF hz))
      exact (mem_fixingKernelFixedField_iff.1 hx) (algEquivOfFixingRingEquiv σ hσF) (fun z hz => hσ z (le_sup_left (b := F₂) hz))
        (he2 _ fun z hz => hσ z (le_sup_right (a := F₁) hz))
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  · exact fun γ h1 h2 x hx => mem_fixingKernelFixedField_iff.1 hx γ h1 h2
  · intro γ h1 h2
    obtain ⟨θ, hθ, hfix⟩ := exists_integral_fixed_imp_fixes_field F₂
    obtain ⟨κ, hκ, hγκ⟩ := exists_mem_subgroup_apply_eq_of_fixes_fixedPoints (fixingKernelSubgroup F₁ e) hθ γ
      (fun x hx => h2 x (mem_fixingKernelFixedField_iff.2 fun γ' a b => hx γ' ⟨a, b⟩))
    have hκ1 : e κ = 1 := hκ.2
    have hδ : e (κ⁻¹ * γ) = 1 := by
      apply he2
      intro z hz
      apply hfix ((κ⁻¹ * γ).toRingEquiv) _ z hz
      show κ.symm (γ θ) = θ
      rw [hγκ]
      exact κ.symm_apply_apply θ
    have : e γ = e κ * e (κ⁻¹ * γ) := by rw [← map_mul, mul_inv_cancel_left]
    rw [this, hκ1, hδ, one_mul]
  · intro γ h1 x hx
    rw [mem_fixingKernelFixedField_iff] at hx ⊢
    intro κ hκ1 hκ2
    have hc1 : ∀ z ∈ F₁, (γ⁻¹ * κ * γ) z = z := by
      intro z hz
      show γ.symm (κ (γ z)) = z
      rw [h1 z hz, hκ1 z hz, AlgEquiv.symm_apply_eq, h1 z hz]
    have hc2 : e (γ⁻¹ * κ * γ) = 1 := by
      rw [map_mul, map_mul, map_inv, hκ2, mul_one, inv_mul_cancel]
    have h' : γ.symm (κ (γ x)) = x := hx _ hc1 hc2
    rw [AlgEquiv.symm_apply_eq] at h'
    exact h'

noncomputable instance algebra_of_intermediateField_le {F₁ L : IntermediateField ℚ ℂ} [h : Fact (F₁ ≤ L)] : Algebra F₁ L :=
  (IntermediateField.inclusion h.out).toRingHom.toAlgebra

instance isScalarTower_of_intermediateField_le {F₁ L : IntermediateField ℚ ℂ} [Fact (F₁ ≤ L)] : IsScalarTower ℚ F₁ L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem coe_algebraMap_of_intermediateField_le {F₁ L : IntermediateField ℚ ℂ} [Fact (F₁ ≤ L)] (z : F₁) :
    ((algebraMap F₁ L z : L) : ℂ) = z := rfl

section Gal

variable {F₁ L : IntermediateField ℚ ℂ} [Fact (F₁ ≤ L)]

theorem exists_algEquiv_restrict_of_stable
    (hst : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → ∀ x ∈ L, γ x ∈ L)
    (γ : ℂ ≃ₐ[F] ℂ) (h1 : ∀ z ∈ F₁, γ z = z) : ∃ τ : L ≃ₐ[F₁] L, ∀ x : L, (τ x : ℂ) = γ (x : ℂ) := by
  have h1' : ∀ z ∈ F₁, γ.symm z = z := fun z hz => by rw [AlgEquiv.symm_apply_eq, h1 z hz]
  have hst' : ∀ x ∈ L, γ.symm x ∈ L := hst γ⁻¹ h1'
  exact ⟨{ toFun := fun x => ⟨γ (x : ℂ), hst γ h1 x x.2⟩
           invFun := fun x => ⟨γ.symm (x : ℂ), hst' x x.2⟩
           left_inv := fun x => Subtype.ext (γ.symm_apply_apply (x : ℂ))
           right_inv := fun x => Subtype.ext (γ.apply_symm_apply (x : ℂ))
           map_mul' := fun x y => Subtype.ext (map_mul γ (x : ℂ) (y : ℂ))
           map_add' := fun x y => Subtype.ext (map_add γ (x : ℂ) (y : ℂ))
           commutes' := fun z => Subtype.ext (h1 z z.2) }, fun x => rfl⟩

theorem exists_complex_algEquiv_extending [FiniteDimensional ℚ L] (hF : F ≤ F₁) (τ : L ≃ₐ[F₁] L) :
    ∃ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) ∧ ∀ x : L, γ (x : ℂ) = (τ x : ℂ) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨σ, hσ⟩ := ext_hom (L := L) (L.val : L →+* ℂ)
    ((L.val : L →+* ℂ).comp τ.toAlgHom.toRingHom)
  have hσ1 : ∀ z ∈ F₁, σ z = z := by
    intro z hz
    have h2 : τ (algebraMap F₁ L ⟨z, hz⟩) = algebraMap F₁ L ⟨z, hz⟩ := τ.commutes _
    have h3 := hσ (algebraMap F₁ L ⟨z, hz⟩)
    calc σ z = σ ((L.val : L →+* ℂ) (algebraMap F₁ L ⟨z, hz⟩)) := rfl
      _ = (L.val : L →+* ℂ) (τ (algebraMap F₁ L ⟨z, hz⟩)) := h3
      _ = z := by rw [h2]; rfl
  exact ⟨algEquivOfFixingRingEquiv σ (fun z hz => hσ1 z (hF hz)), hσ1, fun x => hσ x⟩

theorem isGalois_of_forall_exists_restrict [FiniteDimensional ℚ L] (hF : F ≤ F₁) [FiniteDimensional ℚ F₁]
    (hres : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → ∃ τ : L ≃ₐ[F₁] L, ∀ x : L, (τ x : ℂ) = γ (x : ℂ)) :
    IsGalois F₁ L := by
  haveI : FiniteDimensional F₁ L := FiniteDimensional.right ℚ F₁ L
  apply IsGalois.of_fixedField_eq_bot
  rw [eq_bot_iff]
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx
  have hmem : (x : ℂ) ∈ F₁ := by
    apply fixed_mem_int F₁
    intro σ hσ
    obtain ⟨τ, hτ⟩ := hres (algEquivOfFixingRingEquiv σ (fun z hz => hσ z (hF hz))) hσ
    calc σ x = algEquivOfFixingRingEquiv σ (fun z hz => hσ z (hF hz)) x := rfl
      _ = (τ x : ℂ) := (hτ x).symm
      _ = x := by rw [hx τ (Subgroup.mem_top τ)]
  rw [IntermediateField.mem_bot]
  exact ⟨⟨x, hmem⟩, rfl⟩

theorem exists_injective_hom_galois_eq_on_restrict [FiniteDimensional ℚ L] (hF : F ≤ F₁) (e : (ℂ ≃ₐ[F] ℂ) →* A)
    (mem : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → e γ = 1 → ∀ x ∈ L, γ x = x)
    (closed : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → (∀ x ∈ L, γ x = x) → e γ = 1) :
    ∃ φ : (L ≃ₐ[F₁] L) →* A, Function.Injective φ ∧ ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) →
      ∀ τ : L ≃ₐ[F₁] L, (∀ x : L, (τ x : ℂ) = γ (x : ℂ)) → φ τ = e γ := by
  choose lift hl1 hl2 using fun τ : L ≃ₐ[F₁] L => exists_complex_algEquiv_extending hF τ
  have key : ∀ γ γ' : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → (∀ z ∈ F₁, γ' z = z) →
      (∀ x : L, γ (x : ℂ) = γ' (x : ℂ)) → e γ = e γ' := by
    intro γ γ' h1 h1' hx
    have : e (γ'⁻¹ * γ) = 1 := by
      apply closed
      · intro z hz
        show γ'.symm (γ z) = z
        rw [h1 z hz, AlgEquiv.symm_apply_eq, h1' z hz]
      · intro x hx'
        show γ'.symm (γ x) = x
        rw [AlgEquiv.symm_apply_eq]
        exact hx ⟨x, hx'⟩
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  let φ : (L ≃ₐ[F₁] L) →* A :=
    { toFun := fun τ => e (lift τ)
      map_one' := by
        rw [key (lift 1) 1 (hl1 1) (fun z _ => rfl) (fun x => by rw [hl2]; rfl), map_one]
      map_mul' := fun τ τ' => by
        show e (lift (τ * τ')) = e (lift τ) * e (lift τ')
        rw [← map_mul]
        apply key _ _ (hl1 _)
        · intro z hz
          show lift τ (lift τ' z) = z
          rw [hl1 τ' z hz, hl1 τ z hz]
        · intro x
          rw [hl2]
          show ((τ * τ') x : ℂ) = lift τ (lift τ' x)
          rw [hl2 τ' x, hl2 τ]
          rfl }
  refine ⟨φ, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro τ hτ
    have h1 : e (lift τ) = 1 := hτ
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    have := mem (lift τ) (hl1 τ) h1 x x.2
    rw [hl2] at this
    exact this
  · intro γ h1 τ hγ
    exact key _ _ (hl1 τ) h1 (fun x => by rw [hl2, hγ])

end Gal

end MumfordTateTateForms
