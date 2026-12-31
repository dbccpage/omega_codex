import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Basic

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

theorem ext_of_local {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ]
    {Y Z : Scheme.{0}} (π : Y ⟶ Z) [FormallyUnramified π] [LocallyOfFiniteType π] {y y' : Spec (.of R) ⟶ Y}
    (h : y ≫ π = y' ≫ π) (h' : sp φ ≫ y = sp φ ≫ y') : y = y' := by
  have e : sp φ ≫ Limits.pullback.lift y y' h = (sp φ ≫ y) ≫ Limits.pullback.diagonal π := by
    apply Limits.pullback.hom_ext
    · simp [Limits.pullback.lift_fst]
    · simp [h', Limits.pullback.lift_snd]
  have hc : sp φ (IsLocalRing.closedPoint S) = IsLocalRing.closedPoint R := IsLocalRing.comap_closedPoint φ
  have h1 : Limits.pullback.lift y y' h (IsLocalRing.closedPoint R) ∈ (Limits.pullback.diagonal π).opensRange := by
    rw [← hc]
    change (sp φ ≫ Limits.pullback.lift y y' h) (IsLocalRing.closedPoint S) ∈ _
    rw [e]
    exact ⟨_, rfl⟩
  have h2 : Set.range (Limits.pullback.lift y y' h) ⊆ Set.range (Limits.pullback.diagonal π) := by
    rintro _ ⟨x, rfl⟩
    exact top_le_of_closedPoint _ h1 (Set.mem_univ x)
  have h3 := IsOpenImmersion.lift_fac (Limits.pullback.diagonal π) _ h2
  have h4 := congrArg (· ≫ Limits.pullback.fst π π) h3
  have h5 := congrArg (· ≫ Limits.pullback.snd π π) h3
  simp only [Category.assoc, Limits.pullback.diagonal_fst, Limits.pullback.diagonal_snd, Category.comp_id,
    Limits.pullback.lift_fst, Limits.pullback.lift_snd] at h4 h5
  exact h4.symm.trans h5

theorem fibMap_injective_of_local {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (φ : R →+* S)
    [IsLocalHom φ] {f : Spec (.of R) ⟶ X.left} {f' : Spec (.of S) ⟶ X.left} (h : sp φ ≫ f = f') (Y : Cover X) :
    Function.Injective ((fibMap (sp φ) h).app Y) := fun y y' e =>
  fibre_point_ext (ext_of_local φ Y.obj.hom ((lift_comp_coverHom y).trans (lift_comp_coverHom y').symm) (congrArg lft e))

variable {E : Type} [Field E]

theorem existsUnique_lift (w : ValuationSubring E) {Y Z : Scheme.{0}} (π : Y ⟶ Z) [hπ : IsProper π] (y : Spec (.of E) ⟶ Y)
    (z : Spec (.of w) ⟶ Z) (h : y ≫ π = sp w.subtype ≫ z) : ∃! c : Spec (.of w) ⟶ Y, sp w.subtype ≫ c = y ∧ c ≫ π = z := by
  rw [IsProper.eq_valuativeCriterion] at hπ
  obtain ⟨u⟩ := hπ.1.1.1 { R := w, K := E, i₁ := y, i₂ := z, commSq := ⟨h⟩ }
  exact ⟨u.default.l, ⟨u.default.fac_left, u.default.fac_right⟩, fun c hc => congrArg (·.l) (u.uniq ⟨c, hc.1, hc.2⟩)⟩

theorem exists_algebra {R : Type} [CommRing R] (f : Spec (.of R) ⟶ X.left) (Y : Cover X) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Module.Finite R B) (_ : Algebra.Etale R B)
      (b : Spec (.of B) ⟶ Y.obj.left), IsPullback b (sp (algebraMap R B)) Y.obj.hom f := by
  let P := Limits.pullback Y.obj.hom f
  have : IsAffine P := isAffine_of_isAffineHom (Limits.pullback.snd Y.obj.hom f)
  obtain ⟨g, hg⟩ := exists_specMap_eq₃ (R := R) (S := Γ(P, ⊤)) (P.isoSpec.inv ≫ Limits.pullback.snd Y.obj.hom f)
  have h1 : IsFinite (sp g) := hg ▸ inferInstanceAs (IsFinite (P.isoSpec.inv ≫ Limits.pullback.snd Y.obj.hom f))
  have h2 : Etale (sp g) := hg ▸ inferInstanceAs (Etale (P.isoSpec.inv ≫ Limits.pullback.snd Y.obj.hom f))
  have h3 : g.Finite := (IsFinite.SpecMap_iff _).1 h1
  have h4 : g.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 h2
  refine ⟨Γ(P, ⊤), inferInstance, g.toAlgebra, h3, h4, P.isoSpec.inv ≫ Limits.pullback.fst _ _, ?_⟩
  change IsPullback _ (sp g) _ _
  rw [hg]
  exact (IsPullback.of_hasPullback Y.obj.hom f).of_iso P.isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

theorem exists_section {R B Ω k : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Etale R B] [Field Ω] [IsAlgClosed Ω]
    [Field k] (j : R →+* Ω) (hj : Function.Injective j)
    (h : ∀ χ : B →+* Ω, χ.comp (algebraMap R B) = j → ∃ s : B →+* R, j.comp s = χ) (ψ : B →+* k) :
    ∃ s : B →+* R, s.comp (algebraMap R B) = RingHom.id R ∧ (ψ.comp (algebraMap R B)).comp s = ψ := by
  classical
  let := j.toAlgebra
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω (TensorProduct R Ω B)
  have := Algebra.FormallyUnramified.finite_of_free Ω (TensorProduct R Ω B)
  have : IsArtinianRing (TensorProduct R Ω B) := .of_finite Ω _
  have := Fintype.ofFinite (PrimeSpectrum (TensorProduct R Ω B))
  have hi : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] TensorProduct R Ω B) :=
    Algebra.TensorProduct.includeRight_injective hj
  let χ (p : PrimeSpectrum (TensorProduct R Ω B)) : B →+* Ω :=
    ((Pi.evalRingHom (fun _ => Ω) p).comp e.toRingEquiv.toRingHom).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[R] TensorProduct R Ω B).toRingHom
  have hχ (p) : (χ p).comp (algebraMap R B) = j := by
    ext a
    change e (Algebra.TensorProduct.includeRight (algebraMap R B a)) p = j a
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R Ω, AlgEquiv.commutes]
    rfl
  have hk : Finset.univ.inf (fun p => RingHom.ker (χ p)) ≤ RingHom.ker ψ := by
    intro b hb
    have : b = 0 := by
      apply hi
      apply e.injective
      rw [map_zero, map_zero]
      funext p
      exact (Finset.inf_le (f := fun p => RingHom.ker (χ p)) (Finset.mem_univ p)) hb
    rw [this]
    exact zero_mem _
  obtain ⟨p, -, hp⟩ := (RingHom.ker_isPrime ψ).inf_le'.1 hk
  obtain ⟨s, hs⟩ := h _ (hχ p)
  refine ⟨s, RingHom.ext fun a => hj ?_, RingHom.ext fun b => ?_⟩
  · exact (congr($hs (algebraMap R B a))).trans congr($(hχ p) a)
  · refine (RingHom.sub_mem_ker_iff ψ).1 (hp ((RingHom.sub_mem_ker_iff _).2 ?_))
    exact (congr($(hχ p) (s b))).trans congr($hs b)

theorem fibMap_bijective_subtype (w : ValuationSubring E) {f : Spec (.of w) ⟶ X.left} {f' : Spec (.of E) ⟶ X.left}
    (h : sp w.subtype ≫ f = f') (Y : Cover X) : Function.Bijective ((fibMap (sp w.subtype) h).app Y) := by
  rw [Function.bijective_iff_existsUnique]
  intro y
  obtain ⟨c, hc, hu⟩ := existsUnique_lift w Y.obj.hom (lft y) f ((lift_comp_coverHom y).trans h.symm)
  exact ⟨mkFib c hc.2, fibre_point_ext hc.1, fun c' hc' => fibre_point_ext (hu _ ⟨congrArg lft hc', lift_comp_coverHom c'⟩)⟩

theorem fibMap_surjective_of_split (w : ValuationSubring E) {Ω k : Type} [Field Ω] [IsAlgClosed Ω] [Field k] (j : E →+* Ω)
    (φ : w →+* k) {f : Spec (.of w) ⟶ X.left} {f' : Spec (.of E) ⟶ X.left} (h : sp w.subtype ≫ f = f')
    {f₁ : Spec (.of Ω) ⟶ X.left} (h₁ : sp j ≫ f' = f₁) {f₂ : Spec (.of k) ⟶ X.left} (h₂ : sp φ ≫ f = f₂) (Y : Cover X)
    (hY : Function.Surjective ((fibMap (sp j) h₁).app Y)) : Function.Surjective ((fibMap (sp φ) h₂).app Y) := by
  intro y
  obtain ⟨B, _, _, _, _, b, hb⟩ := exists_algebra f Y
  obtain ⟨ψ, hψ⟩ := exists_specMap_eq₃ (hb.lift (lft y) (sp φ) ((lift_comp_coverHom y).trans h₂.symm))
  have hφ : ψ.comp (algebraMap w B) = φ := specMap_injective₁₂ (by rw [← sp_comp, hψ, hb.lift_snd])
  obtain ⟨s, hs, hs'⟩ := exists_section (j.comp w.subtype) (j.injective.comp Subtype.val_injective) (B := B) (fun χ hχ => by
    obtain ⟨y₁, e₁⟩ := hY (mkFib (sp χ ≫ b) (by rw [Category.assoc, hb.w, specMap_comp_assoc₂, hχ, ← specMap_comp_assoc₂, h, h₁]))
    obtain ⟨y₀, rfl⟩ := (fibMap_bijective_subtype w h Y).2 y₁
    have e₂ : sp j ≫ sp w.subtype ≫ lft y₀ = sp χ ≫ b := congrArg lft e₁
    obtain ⟨s, hs⟩ := exists_specMap_eq₃ (hb.lift (lft y₀) (𝟙 _) (by rw [lift_comp_coverHom, Category.id_comp]))
    refine ⟨s, specMap_injective₁₂ (hb.hom_ext ?_ ?_)⟩
    · rw [← specMap_comp_assoc₂, hs, hb.lift_fst, ← e₂, specMap_comp_assoc₂]
    · rw [← specMap_comp_assoc₂, hs, hb.lift_snd, sp_comp, hχ, Category.comp_id]) ψ
  refine ⟨mkFib (sp s ≫ b) (by rw [Category.assoc, hb.w, specMap_comp_assoc₂, hs, specMap_id₈, Category.id_comp]), fibre_point_ext ?_⟩
  rw [lift_fibMap, lift_mkFib, specMap_comp_assoc₂, ← hφ, hs', hψ, hb.lift_fst]

theorem existsUnique_centre [IsProper X.hom] [Algebra K E] {f : Spec (.of E) ⟶ X.left} (hf : f ≫ X.hom = sp (algebraMap K E))
    (w : ValuationSubring E) (hw : ∀ a : K, algebraMap K E a ∈ w) : ∃! c : Spec (.of w) ⟶ X.left, sp w.subtype ≫ c = f := by
  obtain ⟨c, hc, hu⟩ := existsUnique_lift w X.hom f (sp ((algebraMap K E).codRestrict w hw)) (by rw [hf, sp_comp]; rfl)
  refine ⟨c, hc.1, fun c' hc' => hu c' ⟨hc', ?_⟩⟩
  obtain ⟨g, hg⟩ := exists_specMap_eq₃ (c' ≫ X.hom)
  have : sp (w.subtype.comp g) = sp (algebraMap K E) := by rw [← sp_comp, hg, ← Category.assoc, hc', hf]
  rw [← hg]
  congr 1
  ext a
  exact congr($(specMap_injective₁₂ this) a)

theorem exists_factor_of_fixed {Z : Scheme.{0}} (y : Spec (.of E) ⟶ Z) {L : Type} [Field L] (j : L →+* E) (H : Set (E →+* E))
    (hy : ∀ σ ∈ H, sp σ ≫ y = y) (hL : ∀ a, (∀ σ ∈ H, σ a = a) → a ∈ j.range) : ∃ z : Spec (.of L) ⟶ Z, sp j ≫ z = y := by
  obtain ⟨U, hU, -, h⟩ := exists_affine y
  have hm : ∀ a, ev y U h a ∈ j.range := fun a => hL _ fun σ hσ => congr($(ev_comp σ (hy σ hσ) hU h h) a).symm
  let e : L ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨j.rangeRestrict.injective, j.rangeRestrict_surjective⟩
  refine ⟨sp ((e.symm : j.range →+* L).comp ((ev y U h).codRestrict j.range hm)) ≫ hU.fromSpec, ?_⟩
  rw [specMap_comp_assoc₂]
  refine Eq.trans ?_ (specMap_ev_comp_fromSpec y hU h)
  congr 2
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hm a⟩)

theorem specMap_cancel₂ {L : Type} [Field L] (j : L →+* E) {Z : Scheme.{0}} {z z' : Spec (.of L) ⟶ Z} (h : sp j ≫ z = sp j ≫ z') :
    z = z' := by
  obtain ⟨U, hU, -, h₁⟩ := exists_affine z
  have hc : sp j (IsLocalRing.closedPoint E) = IsLocalRing.closedPoint L := IsLocalRing.comap_closedPoint j
  have h₂ : ⊤ ≤ z' ⁻¹ᵁ U := by
    apply top_le_of_closedPoint
    rw [← hc]
    change (sp j ≫ z') (IsLocalRing.closedPoint E) ∈ U
    rw [← h]
    exact top_le_comp (sp j) h₁ (Set.mem_univ _)
  have e := (ev_comp j rfl hU h₁ (top_le_comp _ h₁)).symm.trans (ev_comp j h.symm hU h₂ (top_le_comp _ h₁))
  rw [← specMap_ev_comp_fromSpec z hU h₁, ← specMap_ev_comp_fromSpec z' hU h₂]
  congr 2
  ext a
  exact j.injective congr($e a)

theorem exists_finite_factor {F : Type} [Field F] [Algebra F E] (η : Spec (.of F) ⟶ X.left) {Y : Cover X}
    (y : (fib (sp (algebraMap F E) ≫ η)).obj Y) : ∃ (L : IntermediateField F E) (_ : FiniteDimensional F L)
      (z : (fib (sp (algebraMap F L) ≫ η)).obj Y), sp (algebraMap L E) ≫ lft z = lft y := by
  obtain ⟨B, _, _, _, _, b, hb⟩ := exists_algebra η Y
  obtain ⟨ψ, hψ⟩ := exists_specMap_eq₃ (hb.lift (lft y) _ (lift_comp_coverHom y))
  have hφ : ψ.comp (algebraMap F B) = algebraMap F E := specMap_injective₁₂ (by rw [← sp_comp, hψ, hb.lift_snd])
  let ψ' : B →ₐ[F] E := { ψ with commutes' := fun a => congr($hφ a) }
  have hfin : Module.Finite F ψ'.range := .of_surjective ψ'.rangeRestrict.toLinearMap ψ'.rangeRestrict_surjective
  let L : IntermediateField F E := ψ'.range.toIntermediateField' (IsField.of_isDomain_of_finite F ψ'.range)
  let χ : B →+* L := ψ.codRestrict L fun a => ⟨a, rfl⟩
  refine ⟨L, hfin, mkFib (sp χ ≫ b) ?_, ?_⟩
  · rw [Category.assoc, hb.w, specMap_comp_assoc₂]
    congr 2
    ext a
    exact congr($hφ a)
  · rw [lift_mkFib, specMap_comp_assoc₂, ← hb.lift_fst (lft y) _ (lift_comp_coverHom y), ← hψ]
    rfl

theorem isOpen_galAut_eq {F : Type} [Field F] [Algebra F E] (η : Spec (.of F) ⟶ X.left) {Y : Cover X}
    (y y' : (fib (sp (algebraMap F E) ≫ η)).obj Y) : IsOpen {g : E ≃ₐ[F] E | (galAut E η g).hom.app Y y = y'} := by
  obtain ⟨L, _, z, hz⟩ := exists_finite_factor η y
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun g' => g⁻¹ * g') ⁻¹' L.fixingSubgroup, fun g' hg' => ?_,
    L.fixingSubgroup_isOpen.preimage (continuous_const_mul _), by simp⟩
  refine Eq.trans (fibre_point_ext ?_) hg
  rw [lift_galAut, lift_galAut, ← hz, specMap_comp_assoc₂, specMap_comp_assoc₂]
  congr 2
  ext a
  have : g.symm (g' a) = a := (IntermediateField.mem_fixingSubgroup_iff L _).1 hg' a a.2
  exact (g.symm_apply_eq).1 this

theorem exists_const_cover [CharZero K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ (Y : Cover X) (c : Y.obj.left ⟶ Spec (.of L)), c ≫ sp (algebraMap K L) = Y.obj.hom ≫ X.hom ∧
      ∀ (T : Scheme.{0}) (f : T ⟶ X.left) (t : T ⟶ Spec (.of L)), t ≫ sp (algebraMap K L) = f ≫ X.hom →
        ∃ y : (fib f).obj Y, lft y ≫ c = t := by
  have : Algebra.FormallyEtale K L := .of_isSeparable K L
  have : Algebra.FinitePresentation K L := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Etale K L := {}
  have : IsFinite (sp (algebraMap K L)) := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have : Etale (sp (algebraMap K L)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)
  refine ⟨⟨Over.mk (Limits.pullback.snd (sp (algebraMap K L)) X.hom),
    inferInstanceAs (IsFinite (Limits.pullback.snd _ _)), inferInstanceAs (Etale (Limits.pullback.snd _ _))⟩,
    Limits.pullback.fst _ _, Limits.pullback.condition, fun T f t h =>
      ⟨mkFib (Limits.pullback.lift t f h) (Limits.pullback.lift_snd _ _ _), Limits.pullback.lift_fst _ _ _⟩⟩

end SectionsAndComplements.SchemesToFields
