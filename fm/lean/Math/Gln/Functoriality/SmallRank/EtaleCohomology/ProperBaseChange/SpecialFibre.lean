import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.GluingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ConstantSheafRestriction
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem IsAbsIntClosedQuotient.of_equiv {R R' : Type} [CommRing R] [CommRing R'] (h : IsAbsIntClosedQuotient R) (e : R ≃+* R') : IsAbsIntClosedQuotient R' := by
  obtain ⟨L, i1, i2, B, π, hπ, hB⟩ := h
  exact ⟨L, i1, i2, B, e.toRingHom.comp π, e.surjective.comp hπ, hB⟩

theorem isAbsIntClosedQuotient_of_isAlgClosed (L : Type) [Field L] [IsAlgClosed L] : IsAbsIntClosedQuotient L := by
  let e : (⊤ : Subring L) ≃+* L := Subring.topEquiv
  exact ⟨L, _, inferInstance, ⊤, e.toRingHom, e.surjective, fun _ _ => trivial⟩

theorem isAbsIntClosedQuotient_of_subsingleton (R : Type) [CommRing R] [Subsingleton R] : IsAbsIntClosedQuotient R :=
  ⟨AlgebraicClosure ℚ, _, inferInstance, ⊤, ⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩,
    Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩, fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ => trivial⟩

theorem stalk_gen_inj {Y : SmallScheme₂} [IsIntegral Y] (y : Y) (hy : y = genericPoint Y) {R : Type} [CommRing R]
    [Nontrivial R] (φ : Y.presheaf.stalk y →+* R) : Function.Injective φ := by
  subst hy; exact RingHom.injective (φ : Y.functionField →+* R)

theorem appLE_inj_aux {L : Type} [Field L] {η : Sp L ⟶ Y} [IsIntegral Y] (x : Sp L) (hg : η x = genericPoint Y)
    (U : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ U) : Function.Injective (η.appLE U ⊤ e).hom := by
  have hx : η x ∈ U := e trivial
  intro a b hab
  apply germ_injective_of_isIntegral _ _ hx
  apply stalk_gen_inj _ hg (η.stalkMap x).hom
  have H : ∀ t, (η.stalkMap x).hom (Y.presheaf.germ U _ hx t) =
      (Sp L).presheaf.germ ⊤ x trivial ((η.appLE U ⊤ e).hom t) := by
    intro t
    rw [Scheme.Hom.germ_stalkMap_apply]
    simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply (Sp L).presheaf (homOfLE e) x trivial _).symm
  simp only [H, hab]

theorem IsAbsolutelyIntegrallyClosed.appLE_inj {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (U : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ U) :
    Function.Injective (η.appLE U ⊤ e).hom :=
  have := h.int
  appLE_inj_aux (IsLocalRing.closedPoint L) h.gen U e

theorem IsAbsolutelyIntegrallyClosed.injective' {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (U : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ U) :
    Function.Injective ((Scheme.ΓSpecIso (.of L)).hom.hom.comp (η.appLE U ⊤ e).hom) :=
  (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.injective.comp (h.appLE_inj U e)

theorem IsAbsolutelyIntegrallyClosed.top_le {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (U : Y.Opens)
    (hne : (U : Set Y).Nonempty) : ⊤ ≤ η ⁻¹ᵁ U := by
  haveI := h.int
  intro x _
  have hx : x = IsLocalRing.closedPoint L := Subsingleton.elim _ _
  show η x ∈ U
  rw [hx, h.gen]
  exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).2 (by simpa using hne)

theorem IsAbsolutelyIntegrallyClosed.isAbsIntClosedQuotient_sections {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (U : Y.Opens) (hU : IsAffineOpen U) :
    IsAbsIntClosedQuotient Γ(Y, U) := by
  by_cases hne : (U : Set Y).Nonempty
  · have e := h.top_le U hne
    let φ := (Scheme.ΓSpecIso (.of L)).hom.hom.comp (η.appLE U ⊤ e).hom
    have inj : Function.Injective φ := h.injective' U e
    let σ := RingEquiv.ofBijective φ.rangeRestrict ⟨fun a b hab => inj (congrArg Subtype.val hab), φ.rangeRestrict_surjective⟩
    refine ⟨L, _, h.cl, φ.range, σ.symm.toRingHom, σ.symm.surjective, fun y hy => ?_⟩
    obtain ⟨p, hp, hpy⟩ := hy
    refine h.icl U e hU y ⟨p.map σ.symm.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpy
    ext b
    show φ (σ.symm b) = (b : L)
    conv_rhs => rw [← σ.apply_symm_apply b]
    rfl
  · obtain rfl : U = ⊥ := TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp hne)
    exact isAbsIntClosedQuotient_of_subsingleton _

theorem mem_range_of_isIntegralElem_of_comp_eq {A B L : Type} [CommRing A] [CommRing B] [CommRing L] (φA : A →+* L) (φB : B →+* L)
    (σ : A →+* B) (τ : B →+* A) (h1 : φB.comp σ = φA) (h2 : φA.comp τ = φB) (y : L) (hy : φB.IsIntegralElem y)
    (hcl : φA.IsIntegralElem y → y ∈ φA.range) : y ∈ φB.range := by
  obtain ⟨p, hp, hpy⟩ := hy
  have : φA.IsIntegralElem y := ⟨p.map τ, hp.map τ, by rw [Polynomial.eval₂_map, h2]; exact hpy⟩
  obtain ⟨a, rfl⟩ := hcl this
  exact ⟨σ a, by rw [← h1]; rfl⟩

theorem IsAbsolutelyIntegrallyClosed.restrict' {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (j : X ⟶ Y) [IsOpenImmersion j]
    (η' : Sp L ⟶ X) (e : η' ≫ j = η) : IsAbsolutelyIntegrallyClosed η' := by
  subst e
  haveI := h.int
  haveI : Nonempty X := ⟨η' (IsLocalRing.closedPoint L)⟩
  haveI := isIntegral_of_isOpenImmersion j
  refine ⟨h.cl, inferInstance, ?_, ?_⟩
  · apply (IsGenericPoint.eq _ (genericPoint_spec X))
    show closure {η' (IsLocalRing.closedPoint L)} = ⊤
    rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
    have : j (η' (IsLocalRing.closedPoint L)) = (η' ≫ j) (IsLocalRing.closedPoint L) := rfl
    rw [this, h.gen, (genericPoint_spec Y).def]
    rfl
  · intro U e' hU y hy
    have hV := hU.image_of_isOpenImmersion j
    have e : ⊤ ≤ (η' ≫ j) ⁻¹ᵁ (j ''ᵁ U) := fun x hx => ⟨_, e' hx, rfl⟩
    refine mem_range_of_isIntegralElem_of_comp_eq _ _ (j.appLE (j ''ᵁ U) U (j.preimage_image_eq U).ge).hom (j.appIso U).inv.hom ?_ ?_ y hy
      (h.icl _ e hV y)
    · rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Category.assoc,
        Scheme.Hom.appLE_comp_appLE]
    · rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
        ← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (j.preimage_image_eq U).ge e', ← Scheme.Hom.appIso_hom',
        Category.assoc, Iso.inv_hom_id_assoc]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem range_spec_away {C : CommRingCat.{0}} (f : C) (x : Spec C) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away f)))) ↔ f ∉ x.asIdeal := by
  have := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap C (Localization.Away f))) ↔ _
  rw [this]; rfl

theorem completeOrthogonalIdempotents_existsUnique_not_mem {C : Type} [CommRing C] {n : ℕ} {e : Fin n → C} (h : CompleteOrthogonalIdempotents e)
    (p : Ideal C) [p.IsPrime] : ∃! i, e i ∉ p := by
  obtain ⟨i, hi⟩ : ∃ i, e i ∉ p := by
    by_contra hc
    push_neg at hc
    exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 (h.complete ▸ Ideal.sum_mem _ fun i _ => hc i))
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  have : e j * e i ∈ p := by rw [h.ortho hne]; exact p.zero_mem
  rcases Ideal.IsPrime.mem_or_mem ‹_› this with h1 | h1
  · exact hj h1
  · exact hi h1

theorem split_spec {R C : CommRingCat.{0}} (hR : IsAbsIntClosedQuotient R) (φ : R ⟶ C) (hφ : Etale (Spec.map φ)) :
    ∃ (n : ℕ) (V : Fin n → SmallScheme₂) (v : ∀ i, V i ⟶ Spec C), (∀ i, IsOpenImmersion (v i)) ∧
      (∀ i, IsOpenImmersion (v i ≫ Spec.map φ)) ∧ (∀ i, IsAffine (V i)) ∧ ∀ x, ∃! i, x ∈ Set.range (v i) := by
  letI := φ.hom.toAlgebra
  haveI : Algebra.Etale R C := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hφ
  obtain ⟨n, e, he, ho⟩ := stAicSplit R hR C
  refine ⟨n, fun i => Spec (.of (Localization.Away (e i))),
    fun i => Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away (e i)))), fun i => inferInstance,
    fun i => ?_, fun i => inferInstance, fun x => ?_⟩
  · have : φ ≫ CommRingCat.ofHom (algebraMap C (Localization.Away (e i))) =
        CommRingCat.ofHom (algebraMap R (Localization.Away (e i))) := by
      ext r
      exact (IsScalarTower.algebraMap_apply R C (Localization.Away (e i)) r).symm
    rw [← Spec.map_comp, this]
    exact ho i
  · haveI := x.isPrime
    obtain ⟨i, hi, hu⟩ := completeOrthogonalIdempotents_existsUnique_not_mem he x.asIdeal
    exact ⟨i, (range_spec_away _ x).2 hi, fun j hj => hu j ((range_spec_away _ x).1 hj)⟩

theorem range_comp_iso {A B C : SmallScheme₂} (v : A ⟶ B) (e : B ≅ C) (x : C) :
    x ∈ Set.range (v ≫ e.hom) ↔ e.inv x ∈ Set.range v := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl

theorem split_etale {Y S' : SmallScheme₂} [IsAffine Y] [IsAffine S'] (hY : IsAbsIntClosedQuotient Γ(Y, ⊤)) (g : S' ⟶ Y) [Etale g] :
    ∃ (n : ℕ) (V : Fin n → SmallScheme₂) (v : ∀ i, V i ⟶ S'), (∀ i, IsOpenImmersion (v i)) ∧
      (∀ i, IsOpenImmersion (v i ≫ g)) ∧ (∀ i, IsAffine (V i)) ∧ ∀ x, ∃! i, x ∈ Set.range (v i) := by
  have hφ : Etale (Spec.map g.appTop) := by
    have : Spec.map g.appTop = S'.isoSpec.inv ≫ g ≫ Y.isoSpec.hom := by
      rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
    rw [this]; infer_instance
  obtain ⟨n, V, v, h1, h2, h3, h4⟩ := split_spec hY g.appTop hφ
  refine ⟨n, V, fun i => v i ≫ S'.isoSpec.inv, fun i => inferInstance, fun i => ?_, h3, fun x => ?_⟩
  · have : v i ≫ S'.isoSpec.inv ≫ g = (v i ≫ Spec.map g.appTop) ≫ Y.isoSpec.inv := by
      rw [Category.assoc, Scheme.isoSpec_inv_naturality]
    rw [Category.assoc, this]; infer_instance
  · obtain ⟨i, hi, hu⟩ := h4 (S'.isoSpec.hom x)
    exact ⟨i, (range_comp_iso (v i) S'.isoSpec.symm x).2 hi,
      fun j hj => hu j ((range_comp_iso (v j) S'.isoSpec.symm x).1 hj)⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts

theorem fs_mem {Y : SmallScheme₂} {O : Y.Opens} (hO : IsAffineOpen O) (p : Spec Γ(Y, O)) (s : Γ(Y, O)) :
    hO.fromSpec p ∈ Y.basicOpen s ↔ s ∉ p.asIdeal := by
  change p ∈ hO.fromSpec ⁻¹ᵁ Y.basicOpen s ↔ _
  rw [hO.fromSpec_preimage_basicOpen]; rfl

theorem mem_primeIdealOf_iff₂ {Y : SmallScheme₂} {O : Y.Opens} (hO : IsAffineOpen O) (y : Y) (hy : y ∈ O) (s : Γ(Y, O)) :
    s ∈ (hO.primeIdealOf ⟨y, hy⟩).asIdeal ↔ y ∉ Y.basicOpen s := by
  have := fs_mem hO (hO.primeIdealOf ⟨y, hy⟩) s
  rw [hO.fromSpec_primeIdealOf] at this
  rw [this, not_not]

section
variable {A L : Type} [CommRing A] [IsLocalRing A] [Field L] [Algebra A L]

abbrev SubalgebraClosedFibre (C : Subalgebra A L) : Type :=
  {p : PrimeSpectrum C // (IsLocalRing.maximalIdeal A).map (algebraMap A C) ≤ p.asIdeal}

variable {Y Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y) [IsClosedImmersion a] {O : Y.Opens} (hO : IsAffineOpen O)
  {C : Subalgebra A L} (ψ : Γ(Y, O) ≃+* C) (V₀ : Y₀.Opens) (hV : V₀ = a ⁻¹ᵁ O)

def associatedPoint (y : V₀.toScheme) : PrimeSpectrum C :=
  PrimeSpectrum.comap (ψ.symm : C →+* Γ(Y, O)) (hO.isoSpec.hom (a.resLE O V₀ hV.le y))

theorem mem_gpt_iff (y : V₀.toScheme) (c : C) :
    c ∈ (associatedPoint a hO ψ V₀ hV y).asIdeal ↔ a y.1 ∉ Y.basicOpen (ψ.symm c) := by
  have e : a.resLE O V₀ hV.le y = ⟨a y.1, hV.le y.2⟩ := Subtype.ext (Scheme.Hom.coe_resLE_apply _ _ _)
  change ψ.symm c ∈ (hO.primeIdealOf (a.resLE O V₀ hV.le y)).asIdeal ↔ _
  rw [e]; exact mem_primeIdealOf_iff₂ hO _ _ _

theorem isEmbedding_gpt : IsEmbedding (associatedPoint a hO ψ V₀ hV) := by
  have h1 : IsEmbedding (a.resLE O V₀ hV.le) := by
    rw [← IsEmbedding.of_comp_iff O.ι.isOpenEmbedding.isEmbedding]
    have : (O.ι ∘ a.resLE O V₀ hV.le) = (a ∘ V₀.ι) := by
      funext y; rw [Function.comp_apply, ← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]; rfl
    rw [this]
    exact a.isClosedEmbedding.isEmbedding.comp V₀.ι.isOpenEmbedding.isEmbedding
  exact (PrimeSpectrum.homeomorphOfRingEquiv ψ).isEmbedding.comp
    ((hO.isoSpec.hom.homeomorph).isEmbedding.comp h1)

variable (φ : A →+* Γ(Y, O)) (hφ : ∀ z, ψ (φ z) = algebraMap A C z)
  (hm : ∀ y ∈ O, y ∈ Set.range a ↔ ∀ z ∈ IsLocalRing.maximalIdeal A, y ∉ Y.basicOpen (φ z))
include hφ hm

theorem range_gpt_eq_map_maximalIdeal_le : Set.range (associatedPoint a hO ψ V₀ hV) =
    {p | (IsLocalRing.maximalIdeal A).map (algebraMap A C) ≤ p.asIdeal} := by
  ext p
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_ofPred, Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, mem_gpt_iff, ← hφ, ψ.symm_apply_apply]
    exact (hm _ (hV.le y.2)).1 ⟨y.1, rfl⟩ z hz
  · intro hp
    let p' : Spec Γ(Y, O) := PrimeSpectrum.comap (ψ : Γ(Y, O) →+* C) p
    have hO' : hO.fromSpec p' ∈ O := by
      have : hO.fromSpec p' ∈ Set.range hO.fromSpec := ⟨p', rfl⟩
      rwa [hO.range_fromSpec] at this
    obtain ⟨y₀, hy₀⟩ := (hm _ hO').2 fun z hz hb => by
      rw [fs_mem] at hb
      exact hb (show ψ (φ z) ∈ p.asIdeal by rw [hφ]; exact hp (Ideal.mem_map_of_mem _ hz))
    refine ⟨⟨y₀, ?_⟩, ?_⟩
    · rw [hV, Scheme.Hom.mem_preimage, hy₀]; exact hO'
    · ext c
      refine (mem_gpt_iff a hO ψ V₀ hV _ c).trans ?_
      change ¬ (a y₀ ∈ _) ↔ _
      rw [hy₀, fs_mem, not_not]
      change ψ (ψ.symm c) ∈ p.asIdeal ↔ _
      rw [ψ.apply_symm_apply]

def gHomeo : V₀.toScheme ≃ₜ SubalgebraClosedFibre C :=
  (isEmbedding_gpt a hO ψ V₀ hV).toHomeomorph.trans (Homeomorph.setCongr (range_gpt_eq_map_maximalIdeal_le a hO ψ V₀ hV φ hφ hm))

theorem gHomeo_mem (y : V₀.toScheme) (c : C) :
    c ∈ (gHomeo a hO ψ V₀ hV φ hφ hm y).1.asIdeal ↔ a y.1 ∉ Y.basicOpen (ψ.symm c) :=
  mem_gpt_iff a hO ψ V₀ hV y c

end
end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem DerivedArrowOver.act_zero' {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k = 0 := (φ.actLinearMap n k h).map_zero

theorem mem_basicOpen_iff_not_mem_asIdeal [IsAffine X] (x : X) (r : Γ(X, ⊤)) : x ∈ X.basicOpen r ↔ r ∉ (X.toSpecΓ x).asIdeal := by
  rw [← Scheme.toSpecΓ_preimage_basicOpen]; rfl

theorem isAbsIntClosedQuotient_basicOpen [IsAffine X] (hX : IsAbsIntClosedQuotient Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    IsAffine (X.basicOpen b) ∧ IsAbsIntClosedQuotient Γ(X.basicOpen b, ⊤) := by
  refine ⟨(isAffineOpen_top X).basicOpen b, ?_⟩
  haveI := (isAffineOpen_top X).isLocalization_basicOpen b
  have h1 : IsAbsIntClosedQuotient Γ(X, X.basicOpen b) := (stAicLoc _ hX b).of_equiv
    (IsLocalization.algEquiv (Submonoid.powers b) (Localization.Away b) Γ(X, X.basicOpen b)).toRingEquiv
  exact h1.of_equiv (X.basicOpen b).topIso.symm.commRingCatIsoToRingEquiv

theorem cst_act_eq_zero_of_le {q : ℤ} {M : ModuleCat.{0} Λ} (c : EtaleHypercohomology (cK X M) q) {V T : SmallScheme₂} (j : V ⟶ X)
    [IsOpenImmersion j] (k : T ⟶ X) (hk : Set.range k ⊆ Set.range j) (h : (DerivedArrowOver.cst j M).act c q = 0) :
    (DerivedArrowOver.cst k M).act c q = 0 := by
  rw [← IsOpenImmersion.lift_fac j k hk, ← DerivedArrowOver.cst_comp M rfl,
    ← DerivedArrowOver.act_act _ _ _ rfl (zero_add _) (zero_add _) (add_zero 0), h, DerivedArrowOver.act_zero' _ (zero_add _)]

theorem cst_act_eq_kappa_act_cart_act {q : ℤ} {M : ModuleCat.{0} Λ} (c : EtaleHypercohomology (cK X M) q) (u : W ⟶ X) :
    (DerivedArrowOver.cst u M).act c q = (kappa u M).act ((DerivedArrowOver.cartesianArrow u _).act c q) q := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp u) (zero_add _) (zero_add _) (add_zero 0), kappa_spec]

theorem exists_basic_zero [IsAffine X] (hX : IsAbsIntClosedQuotient Γ(X, ⊤)) {q : ℤ} (hq : 0 < q) {M : ModuleCat.{0} Λ}
    (c : EtaleHypercohomology (cK X M) q) (x : X) : ∃ g : Γ(X, ⊤), x ∈ X.basicOpen g ∧ (DerivedArrowOver.cst (X.basicOpen g).ι M).act c q = 0 := by
  obtain ⟨U, u, hu, hU, ⟨y, rfl⟩, h0⟩ := exists_cover_zero ((cst Λ X).obj M) q hq c x
  have hc : (DerivedArrowOver.cst u M).act c q = 0 := by rw [cst_act_eq_kappa_act_cart_act, h0, DerivedArrowOver.act_zero' _ (zero_add _)]
  obtain ⟨n, V, v, h1, h2, h3, h4⟩ := split_etale hX u
  obtain ⟨i, ⟨z, rfl⟩, -⟩ := h4 y
  have hj : (DerivedArrowOver.cst (v i ≫ u) M).act c q = 0 := by
    rw [← DerivedArrowOver.cst_comp M rfl, ← DerivedArrowOver.act_act _ _ _ rfl (zero_add _) (zero_add _) (add_zero 0), hc,
      DerivedArrowOver.act_zero' _ (zero_add _)]
  have hx : u (v i z) ∈ (v i ≫ u).opensRange := ⟨z, rfl⟩
  obtain ⟨g, hg, hxg⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨_, hx⟩ trivial
  refine ⟨g, hxg, cst_act_eq_zero_of_le c (v i ≫ u) _ ?_ hj⟩
  rw [Scheme.Opens.range_ι]
  exact hg

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

def TwoPieceMayerVietoris (Λ : Type) [CommRing Λ] (M : ModuleCat.{0} Λ) (q : ℤ) : Prop :=
  ∀ (X : SmallScheme₂) [IsAffine X], IsAbsIntClosedQuotient Γ(X, ⊤) → ∀ (c : EtaleHypercohomology (cK (Λ := Λ) X M) q) (f b : Γ(X, ⊤)), f + b = 1 →
    (DerivedArrowOver.cst (X.basicOpen f).ι M).act c q = 0 → (DerivedArrowOver.cst (X.basicOpen b).ι M).act c q = 0 → c = 0

theorem zero_of_cover {q : ℤ} {M : ModuleCat.{0} Λ} (H : TwoPieceMayerVietoris Λ M q) (n : ℕ) :
    ∀ (X : SmallScheme₂) [IsAffine X], IsAbsIntClosedQuotient Γ(X, ⊤) → ∀ (c : EtaleHypercohomology (cK (Λ := Λ) X M) q) (s : Finset Γ(X, ⊤)), s.card ≤ n →
      (∀ x : X, ∃ g ∈ s, x ∈ X.basicOpen g) → (∀ g ∈ s, (DerivedArrowOver.cst (X.basicOpen g).ι M).act c q = 0) → c = 0 := by
  induction n with
  | zero =>
    intro X _ _ c s hs hcov _
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    haveI : IsEmpty X := ⟨fun x => by obtain ⟨g, hg, -⟩ := hcov x; simp at hg⟩
    exact (subsingleton_HH_of_isEmpty _ q).elim _ _
  | succ n ih =>
    intro X _ hX c s hs hcov hd
    classical
    rcases s.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
    · haveI : IsEmpty X := ⟨fun x => by obtain ⟨g, hg, -⟩ := hcov x; simp at hg⟩
      exact (subsingleton_HH_of_isEmpty _ q).elim _ _
    have hspan : Ideal.span (s : Set Γ(X, ⊤)) = ⊤ := by
      rw [← (isAffineOpen_top X).iSup_basicOpen_eq_self_iff]
      refine top_unique fun x _ => ?_
      obtain ⟨g, hg, hx⟩ := hcov x
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨g, hg⟩, hx⟩
    have h1 : (1 : Γ(X, ⊤)) ∈ Ideal.span (insert f₀ ((s.erase f₀ : Finset _) : Set Γ(X, ⊤))) := by
      rw [← Finset.coe_insert, Finset.insert_erase hf₀, hspan]; trivial
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_insert.1 h1
    obtain ⟨hA, hQ⟩ := isAbsIntClosedQuotient_basicOpen hX b
    have key : (DerivedArrowOver.cst (X.basicOpen b).ι M).act c q = 0 := by
      refine ih (X.basicOpen b) hQ _ ((s.erase f₀).image (X.basicOpen b).ι.appTop) ?_ ?_ ?_
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem hf₀]; omega
      · intro y
        have hy : (X.basicOpen b).ι y ∈ X.basicOpen b := y.2
        rw [mem_basicOpen_iff_not_mem_asIdeal] at hy
        by_contra hno
        simp only [not_exists, not_and] at hno
        refine hy (Ideal.span_le.2 (fun g hg => ?_) hb)
        have := hno _ (Finset.mem_image_of_mem _ hg)
        rw [← Scheme.preimage_basicOpen_top] at this
        by_contra hg'
        exact this ((mem_basicOpen_iff_not_mem_asIdeal _ _).2 hg')
      · intro g'' hg''
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg''
        rw [DerivedArrowOver.act_act _ _ _ rfl (zero_add _) (zero_add _) (add_zero 0), DerivedArrowOver.cst_comp M rfl]
        apply cst_act_eq_zero_of_le c (X.basicOpen g).ι _ _ (hd g (Finset.mem_of_mem_erase hg))
        rintro _ ⟨w, rfl⟩
        rw [Scheme.Opens.range_ι]
        have hw : w.1 ∈ (X.basicOpen b).ι ⁻¹ᵁ X.basicOpen g := by
          rw [Scheme.preimage_basicOpen_top]; exact w.2
        exact hw
    have hfa : (DerivedArrowOver.cst (X.basicOpen (a * f₀)).ι M).act c q = 0 := by
      refine cst_act_eq_zero_of_le c (X.basicOpen f₀).ι _ ?_ (hd f₀ hf₀)
      intro x hx
      rw [Scheme.Opens.range_ι] at hx ⊢
      rw [Scheme.basicOpen_mul] at hx
      exact hx.2
    exact H X hX c (a * f₀) b hab.symm hfa key

theorem subsingleton_HH_of_twoPieceMayerVietoris {q : ℤ} (hq : 0 < q) {M : ModuleCat.{0} Λ} (H : TwoPieceMayerVietoris Λ M q) (X : SmallScheme₂) [IsAffine X]
    (hX : IsAbsIntClosedQuotient Γ(X, ⊤)) : Subsingleton (EtaleHypercohomology (cK (Λ := Λ) X M) q) := by
  suffices h : ∀ c : EtaleHypercohomology (cK (Λ := Λ) X M) q, c = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro c
  classical
  choose g hg hz using exists_basic_zero hX hq c
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    rw [← (isAffineOpen_top X).iSup_basicOpen_eq_self_iff]
    exact top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨g x, x, rfl⟩, hg x⟩
  obtain ⟨s, hs, hs1⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  refine zero_of_cover H s.card X hX c s le_rfl (fun x => ?_) (fun f hf => ?_)
  · have := ((isAffineOpen_top X).iSup_basicOpen_eq_self_iff.2 hs1).ge (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨⟨f, hf⟩, hx⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    exact ⟨f, hf, hx⟩
  · obtain ⟨x, rfl⟩ := hs hf
    exact hz x

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem toSpecΓ_inv' [IsAffine X] (p : Spec Γ(X, ⊤)) : X.toSpecΓ (X.isoSpec.inv p) = p := by
  rw [← Scheme.isoSpec_hom, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl

theorem toSpecΓ_inv [IsAffine X] (p : PrimeSpectrum Γ(X, ⊤)) : X.toSpecΓ (X.isoSpec.inv p) = p :=
  toSpecΓ_inv' p

theorem inv_toSpecΓ [IsAffine X] (x : X) : X.isoSpec.inv (X.toSpecΓ x) = x := by
  rw [← Scheme.isoSpec_hom, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl

theorem h1top {n : ℕ} [Tor Λ n] [IsAffine X] (hX : IsAbsIntClosedQuotient Γ(X, ⊤)) (f b : Γ(X, ⊤)) (hfb : f + b = 1)
    (M : ModuleCat.{0} Λ) (φ : LocallyConstant ((X.basicOpen f ⊓ X.basicOpen b : X.Opens) : SmallScheme₂) M) :
    ∃ (α : LocallyConstant (X.basicOpen f : SmallScheme₂) M) (β : LocallyConstant (X.basicOpen b : SmallScheme₂) M),
      ∀ p, φ p = α (X.homOfLE inf_le_left p) - β (X.homOfLE inf_le_right p) := by
  have hn : ∀ m : M, n • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, Tor.tor, zero_smul]
  let τ : {p : PrimeSpectrum Γ(X, ⊤) // f ∉ p.asIdeal ∧ b ∉ p.asIdeal} →
      ((X.basicOpen f ⊓ X.basicOpen b : X.Opens) : SmallScheme₂) := fun p =>
    ⟨X.isoSpec.inv p.1, (mem_basicOpen_iff_not_mem_asIdeal _ f).2 (by rw [toSpecΓ_inv]; exact p.2.1),
      (mem_basicOpen_iff_not_mem_asIdeal _ b).2 (by rw [toSpecΓ_inv]; exact p.2.2)⟩
  have hτ : Continuous τ := (X.isoSpec.inv.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨a₁, a₂, h₁, h₂, h⟩ := absIntClosedH1Vanishing_holds Γ(X, ⊤) hX f b hfb n (Tor.ne (Λ := Λ)) M hn (φ ∘ τ)
    (φ.isLocallyConstant.comp_continuous hτ)
  refine ⟨⟨fun x => a₁ ⟨X.toSpecΓ x.1, (mem_basicOpen_iff_not_mem_asIdeal _ f).1 x.2⟩,
      h₁.comp_continuous ((X.toSpecΓ.continuous.comp continuous_subtype_val).subtype_mk _)⟩,
    ⟨fun x => a₂ ⟨X.toSpecΓ x.1, (mem_basicOpen_iff_not_mem_asIdeal _ b).1 x.2⟩,
      h₂.comp_continuous ((X.toSpecΓ.continuous.comp continuous_subtype_val).subtype_mk _)⟩, fun p => ?_⟩
  have hp : τ ⟨X.toSpecΓ p.1, (mem_basicOpen_iff_not_mem_asIdeal _ f).1 p.2.1, (mem_basicOpen_iff_not_mem_asIdeal _ b).1 p.2.2⟩ = p := Subtype.ext (inv_toSpecΓ _)
  have := h ⟨X.toSpecΓ p.1, (mem_basicOpen_iff_not_mem_asIdeal _ f).1 p.2.1, (mem_basicOpen_iff_not_mem_asIdeal _ b).1 p.2.2⟩
  simp only [Function.comp_apply, hp] at this
  rw [this]
  have e1 : (X.homOfLE (inf_le_left : X.basicOpen f ⊓ X.basicOpen b ≤ _) p).1 = p.1 :=
    Scheme.homOfLE_apply _ _
  have e2 : (X.homOfLE (inf_le_right : X.basicOpen f ⊓ X.basicOpen b ≤ _) p).1 = p.1 :=
    Scheme.homOfLE_apply _ _
  simp only [LocallyConstant.coe_mk, e1, e2]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem mayerVietorisSquare_basicOpen [IsAffine X] (f b : Γ(X, ⊤)) (hfb : f + b = 1) :
    MayerVietorisSquare₂ (X.basicOpen f).ι (X.basicOpen b).ι (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) := by
  refine ⟨inferInstance, inferInstance, isPullback_opens_inf _ _, fun x => ?_⟩
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  by_contra hx
  simp only [not_or, SetLike.mem_coe, mem_basicOpen_iff_not_mem_asIdeal, not_not] at hx
  exact (X.toSpecΓ x).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hfb ▸ Ideal.add_mem _ hx.1 hx.2))

theorem isAbsIntClosedQuotient_of_eq_basicOpen [IsAffine X] (hX : IsAbsIntClosedQuotient Γ(X, ⊤)) (V : X.Opens) (g : Γ(X, ⊤)) (hV : V = X.basicOpen g) :
    IsAffine V ∧ IsAbsIntClosedQuotient Γ(V, ⊤) := by
  subst hV; exact isAbsIntClosedQuotient_basicOpen hX g

theorem mv2_step {n : ℤ} {M : ModuleCat.{0} Λ}
    (Hw : ∀ (X : SmallScheme₂) [IsAffine X], IsAbsIntClosedQuotient Γ(X, ⊤) → ∀ (f b : Γ(X, ⊤)), f + b = 1 →
      ∀ w : EtaleHypercohomology (cK (Λ := Λ) ((X.basicOpen f ⊓ X.basicOpen b : X.Opens) : SmallScheme₂) M) n,
      ∃ (x : EtaleHypercohomology (cK (Λ := Λ) (X.basicOpen f : SmallScheme₂) M) n) (y : EtaleHypercohomology (cK (Λ := Λ) (X.basicOpen b : SmallScheme₂) M) n),
        w = (DerivedArrowOver.cst (X.homOfLE inf_le_left) M).act x n - (DerivedArrowOver.cst (X.homOfLE inf_le_right) M).act y n) :
    TwoPieceMayerVietoris Λ M (n + 1) := by
  intro X _ hX c f b hfb hf hb
  obtain ⟨δ, h1, h2, -⟩ := mayerVietoris (mayerVietorisSquare_basicOpen f b hfb) (cK X M) (bounded_single₂ _) (𝟙 X)
  set c₀ := (cstE (𝟙 X) M (n + 1)).symm c with hc₀
  have hu : c₀.res (X.basicOpen f).ι ((X.basicOpen f).ι ≫ 𝟙 X) = 0 := by
    apply (cstE _ M _).injective
    rw [cstE_res, hc₀, LinearEquiv.apply_symm_apply, map_zero]; exact hf
  have hv : c₀.res (X.basicOpen b).ι ((X.basicOpen b).ι ≫ 𝟙 X) = 0 := by
    apply (cstE _ M _).injective
    rw [cstE_res, hc₀, LinearEquiv.apply_symm_apply, map_zero]; exact hb
  obtain ⟨w, hw⟩ := (h1 n c₀).1 ⟨hu, hv⟩
  obtain ⟨x, y, hxy⟩ := Hw X hX f b hfb (cstE _ M n w)
  have hδ : δ n w = 0 := by
    refine (h2 n w).2 ⟨(cstE _ M n).symm x, (cstE _ M n).symm y, ?_⟩
    apply (cstE _ M n).injective
    rw [map_sub, cstE_res, cstE_res, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hxy
  have h0 : c₀ = 0 := hw ▸ hδ
  rw [← (cstE (𝟙 X) M (n + 1)).apply_symm_apply c, ← hc₀, h0, map_zero]

theorem subsingleton_cohomology_cK_of_isAbsIntClosedQuotient {n : ℕ} [Tor Λ n] (M : ModuleCat.{0} Λ) (k : ℕ) :
    ∀ (X : SmallScheme₂) [IsAffine X], IsAbsIntClosedQuotient Γ(X, ⊤) → Subsingleton (EtaleHypercohomology (cK (Λ := Λ) X M) ((k : ℤ) + 1)) := by
  induction k with
  | zero =>
    intro X _ hX
    rw [Nat.cast_zero]
    refine subsingleton_HH_of_twoPieceMayerVietoris (by norm_num) (mv2_step (n := 0) ?_) X hX
    intro X _ hX f b hfb w
    obtain ⟨α, β, hαβ⟩ := h1top hX f b hfb M (lcEquiv _ M w)
    refine ⟨(lcEquiv _ M).symm α, (lcEquiv _ M).symm β, ?_⟩
    apply (lcEquiv _ M).injective
    ext p
    rw [map_sub, LocallyConstant.sub_apply, lcEquiv_act, lcEquiv_act, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact hαβ p
  | succ k ih =>
    intro X _ hX
    refine subsingleton_HH_of_twoPieceMayerVietoris (by omega) (mv2_step ?_) X hX
    intro X _ hX f b hfb w
    obtain ⟨hA, hQ⟩ := isAbsIntClosedQuotient_of_eq_basicOpen hX (X.basicOpen f ⊓ X.basicOpen b) (f * b) (Scheme.basicOpen_mul _ _ _).symm
    have := ih _ hQ
    rw [← Nat.cast_succ] at this
    exact ⟨0, 0, Subsingleton.elim _ _⟩

theorem acyclic_const_affine_of_isAbsIntClosedQuotient {n : ℕ} [Tor Λ n] [IsAffine X] (h : IsAbsIntClosedQuotient Γ(X, ⊤)) (M : ModuleCat.{0} Λ) (q : ℤ)
    (hq : q ≠ 0) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ _).obj M)) q) := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · exact ⟨fun a b => (DerivedArrowOver.eq_zero_of_le a 0 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le b 0 0 (by omega)).symm⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = k + 1 := ⟨(q - 1).toNat, by omega⟩
    exact subsingleton_cohomology_cK_of_isAbsIntClosedQuotient M k X h

theorem acyclic_const_ring_of_isAbsIntClosedQuotient {n : ℕ} [Tor Λ n] (R : Type) [CommRing R] (h : IsAbsIntClosedQuotient R) (M : ModuleCat.{0} Λ) (q : ℤ)
    (hq : q ≠ 0) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ (Sp R)).obj ((cst Λ _).obj M)) q) :=
  acyclic_const_affine_of_isAbsIntClosedQuotient (h.of_equiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv) M q hq

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem isPullback_mono {A B C : SmallScheme₂} (e : A ⟶ B) (j : B ⟶ C) [Mono j] : IsPullback (𝟙 A) e (e ≫ j) j := by
  simpa using (IsPullback.of_id_fst (f := e)).paste_vert (IsKernelPair.id_of_mono j)

theorem range_snd_iff {A B C : SmallScheme₂} (f : A ⟶ C) (g : B ⟶ C) (x : B) :
    x ∈ Set.range (pullback.snd f g) ↔ g x ∈ Set.range f := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨pullback.fst f g z, by rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f g) y x hy
    exact ⟨z, hz⟩

theorem IsAbsolutelyIntegrallyClosed.acyc_aff {n : ℕ} [Tor Λ n] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) [IsAffine Y]
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst η M).Acyc := by
  haveI := h.int
  haveI := h.cl
  intro q k hk
  obtain rfl : q = k := by omega
  by_cases hq : q = 0
  · subst hq
    let G : LocallyConstant Y M → LocallyConstant (Sp L) M :=
      fun g => g.comap ⟨η.base, η.base.hom.continuous⟩
    have hG : Function.Bijective G := by
      have pt : Sp L := IsLocalRing.closedPoint L
      refine ⟨fun g g' hgg => ?_, fun g => ⟨LocallyConstant.const _ (g pt), ?_⟩⟩
      · ext y
        have := congrArg (fun g => g pt) hgg
        simp only [G, LocallyConstant.coe_comap, Function.comp_apply] at this
        rw [g.apply_eq_of_preconnectedSpace y (η pt), g'.apply_eq_of_preconnectedSpace y (η pt)]
        exact this
      · ext z
        simp only [G, LocallyConstant.coe_comap, Function.comp_apply, LocallyConstant.coe_const,
          Function.const_apply]
        rw [Subsingleton.elim z pt]
    have e : (fun c => (DerivedArrowOver.cst η M).act c 0) = (lcEquiv (Sp L) M).symm ∘ G ∘ lcEquiv Y M := by
      funext c
      apply (lcEquiv (Sp L) M).injective
      ext z
      simp only [Function.comp_apply, LinearEquiv.apply_symm_apply, G, LocallyConstant.coe_comap]
      exact lcEquiv_act η M c z
    rw [e]
    exact (lcEquiv (Sp L) M).symm.bijective.comp (hG.comp (lcEquiv Y M).bijective)
  · haveI := acyclic_const_affine_of_isAbsIntClosedQuotient (h.isAbsIntClosedQuotient_sections ⊤ (isAffineOpen_top Y)) M q hq
    haveI := acyclic_const_ring_of_isAbsIntClosedQuotient L (isAbsIntClosedQuotient_of_isAlgClosed L) M q hq
    exact bij_of_sub _

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem IsAbsolutelyIntegrallyClosed.acyc_piece {n : ℕ} [Tor Λ n] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) {V V' : SmallScheme₂}
    [IsAffine V] (j : V ⟶ Y) [IsOpenImmersion j] {a : V' ⟶ Sp L} {q : V' ⟶ V} (sq : IsPullback a q η j)
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst q M).Acyc := by
  rcases isEmpty_or_nonempty V with hV | hV
  · haveI : IsEmpty V' := ⟨fun z => isEmptyElim (q z)⟩
    intro m k _
    haveI := subsingleton_HH_of_isEmpty (cK (Λ := Λ) V M) m
    haveI := subsingleton_HH_of_isEmpty (cK (Λ := Λ) V' M) k
    exact bij_of_sub _
  · obtain ⟨v⟩ := hV
    have hr : Set.range η ⊆ Set.range j := by
      have := h.top_le j.opensRange ⟨j v, v, rfl⟩
      rintro _ ⟨z, rfl⟩
      exact this trivial
    have hη' : IsOpenImmersion.lift j η hr ≫ j = η := IsOpenImmersion.lift_fac j η hr
    have h' : IsAbsolutelyIntegrallyClosed (IsOpenImmersion.lift j η hr) := h.restrict' j _ hη'
    have sq' := isPullback_mono (IsOpenImmersion.lift j η hr) j
    rw [hη'] at sq'
    have hq : q = (IsPullback.isoIsPullback _ _ sq sq').hom ≫ IsOpenImmersion.lift j η hr :=
      (IsPullback.isoIsPullback_hom_snd _ _ sq sq').symm
    rw [hq, ← DerivedArrowOver.cst_comp M rfl]
    exact DerivedArrowOver.Acyc.comp (DerivedArrowOver.cst_acyc_iso _ M) (h'.acyc_aff M) _ _

theorem IsAbsolutelyIntegrallyClosed.cst_acyc_of_etale_baseChange {n : ℕ} [Tor Λ n] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) [IsAffine Y]
    {S' X' : SmallScheme₂} [IsAffine S'] (g : S' ⟶ Y) [Etale g] {p' : X' ⟶ S'} {g' : X' ⟶ Sp L}
    (sq : IsPullback g' p' η g) (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst p' M).Acyc := by
  obtain ⟨k, V, v, h1, h2, h3, h4⟩ := split_etale (h.isAbsIntClosedQuotient_sections ⊤ (isAffineOpen_top Y)) g
  haveI := h1
  refine acyc_cst_of_sum p' M v (fun i => pullback.snd (v i) p') (fun i => pullback.fst (v i) p') h4
    (fun x => ?_) (fun i => pullback.condition.symm) (fun i => ?_)
  · simp only [range_snd_iff]; exact h4 (p' x)
  · haveI := h2 i
    haveI := h3 i
    exact h.acyc_piece (v i ≫ g) ((IsPullback.of_hasPullback (v i) p').flip.paste_horiz sq) M

theorem IsAbsolutelyIntegrallyClosed.isPush_aff {n : ℕ} [Tor Λ n] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) [IsAffine Y]
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst η M).IsPush := by
  refine DerivedArrowOver.isPush_of_etale _ (bounded_single₂ _) (bounded_single₂ _) ?_
  intro S' X' g _ _ p' g' K' L' φ' ψ χ hbc
  exact hbc.acyc_of_cst M (h.cst_acyc_of_etale_baseChange g hbc.sq M)

theorem IsAbsolutelyIntegrallyClosed.isPush' {n : ℕ} [Tor Λ n] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η)
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst η M).IsPush := by
  refine DerivedArrowOver.isPush_of_cover _ (bounded_single₂ _) fun s => ?_
  obtain ⟨U, hU, hs, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  haveI : IsAffine U := hU
  have hr : Set.range η ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    have := h.top_le U ⟨s, hs⟩
    rintro _ ⟨z, rfl⟩
    exact this trivial
  have hη' := IsOpenImmersion.lift_fac U.ι η hr
  have h' : IsAbsolutelyIntegrallyClosed (IsOpenImmersion.lift U.ι η hr) := h.restrict' U.ι _ hη'
  have sq' := isPullback_mono (IsOpenImmersion.lift U.ι η hr) U.ι
  rw [hη'] at sq'
  refine ⟨U, Sp L, U.ι, inferInstance, IsOpenImmersion.lift U.ι η hr, 𝟙 _, _, _, DerivedArrowOver.cst _ M, DerivedArrowOver.cst (𝟙 _) M,
    DerivedArrowOver.cst U.ι M, by rw [Scheme.Opens.range_ι]; exact hs, ⟨sq', DerivedArrowOver.cst_isCartesianOfDegree M,
    DerivedArrowOver.cst_isCartesianOfDegree M, by rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]⟩, h'.isPush_aff M⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem acyclic_const_spec_of_isAbsIntClosedQuotient {n : ℕ} [Tor Λ n] (R : Type) [CommRing R] (h : IsAbsIntClosedQuotient R) (M : ModuleCat.{0} Λ) (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ (Sp R)).obj ((cst Λ _).obj M)) q) :=
  acyclic_const_ring_of_isAbsIntClosedQuotient R h M q hq
theorem acyclic_const_isAffine_of_isAbsIntClosedQuotient {n : ℕ} [Tor Λ n] [IsAffine X] (h : IsAbsIntClosedQuotient Γ(X, ⊤)) (M : ModuleCat.{0} Λ) (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ _).obj M)) q) :=
  acyclic_const_affine_of_isAbsIntClosedQuotient h M q hq
theorem IsAbsolutelyIntegrallyClosed.injective {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (U : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ U) :
    Function.Injective ((Scheme.ΓSpecIso (.of L)).hom.hom.comp (η.appLE U ⊤ e).hom) :=
  h.injective' U e
theorem IsAbsolutelyIntegrallyClosed.isAbsIntClosedQuotient_of_isAffineOpen {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (U : Y.Opens) (hU : IsAffineOpen U) :
    IsAbsIntClosedQuotient Γ(Y, U) := h.isAbsIntClosedQuotient_sections U hU
theorem IsAbsolutelyIntegrallyClosed.restrict {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (j : X ⟶ Y) [IsOpenImmersion j]
    (η' : Sp L ⟶ X) (e : η' ≫ j = η) : IsAbsolutelyIntegrallyClosed η' :=
  h.restrict' j η' e
theorem IsAbsolutelyIntegrallyClosed.isPush {n : ℕ} [Tor Λ n] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (M : ModuleCat.{0} Λ) :
    (DerivedArrowOver.cst η M).IsPush := h.isPush' M
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem isAbsIntClosedQuotient_field (L : Type) [Field L] [IsAlgClosed L] : IsAbsIntClosedQuotient L :=
  ⟨L, inferInstance, inferInstance, ⊤, (⊤ : Subring L).subtype, fun y => ⟨⟨y, trivial⟩, rfl⟩,
    fun _ _ => trivial⟩

theorem bij_of_subsingleton {α β : Type*} [Subsingleton α] [Subsingleton β] [Zero α] (f : α → β) :
    Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem acyc_of_fibre {N : ℕ} [Tor Λ N] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (a : Y₀ ⟶ Y)
    (M : ModuleCat.{0} Λ) (hne : Nonempty Y₀) (hc : ∀ f : LocallyConstant Y₀ M, ∀ y y', f y = f y')
    (hq : ∀ q : ℤ, q ≠ 0 → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ Y₀).obj ((cst Λ Y₀).obj M)) q)) :
    (DerivedArrowOver.cst a M).Acyc := by
  have := h.cl
  have := h.int
  intro n k hk
  have e : k = n := by omega
  subst e
  by_cases hn : k = 0
  · subst hn
    have key : ∀ c, lcEquiv Y₀ M ((DerivedArrowOver.cst a M).act c 0) = (lcEquiv Y M c).comap a.base.hom := by
      intro c; ext y; rw [lcEquiv_act]; rfl
    obtain ⟨y₀⟩ := hne
    constructor
    · intro c d hcd
      apply (lcEquiv Y M).injective
      ext y
      have := congrArg (fun c => lcEquiv Y₀ M c y₀) hcd
      simp only [key] at this
      rw [(lcEquiv Y M c).apply_eq_of_preconnectedSpace y (a y₀),
        (lcEquiv Y M d).apply_eq_of_preconnectedSpace y (a y₀)]
      exact this
    · intro d
      refine ⟨(lcEquiv Y M).symm (LocallyConstant.const _ (lcEquiv Y₀ M d y₀)), ?_⟩
      apply (lcEquiv Y₀ M).injective
      ext y
      simp only [key]
      show (lcEquiv Y M ((lcEquiv Y M).symm _)) (a y) = _
      rw [LinearEquiv.apply_symm_apply, hc _ y₀ y]; rfl
  · have h1 : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) k) := by
      have := acyclic_const_spec_of_isAbsIntClosedQuotient (n := N) L (isAbsIntClosedQuotient_field L) M k hn
      exact ((IsAbsolutelyIntegrallyClosed.isPush h M).acyc k k (zero_add k)).1.subsingleton
    have := hq k hn
    exact bij_of_subsingleton _

end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

def iota {L : Type} [Field L] (η : Sp L ⟶ Y) (O : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ O) : Γ(Y, O) →+* L :=
  (Scheme.ΓSpecIso (.of L)).hom.hom.comp (η.appLE O ⊤ e).hom

theorem iota_res {L : Type} [Field L] (η : Sp L ⟶ Y) {O O' : Y.Opens} (hle : O' ≤ O) (e : ⊤ ≤ η ⁻¹ᵁ O)
    (e' : ⊤ ≤ η ⁻¹ᵁ O') (r : Γ(Y, O)) :
    iota η O' e' (Y.presheaf.map (homOfLE hle).op r) = iota η O e r := by
  simp only [iota, RingHom.comp_apply]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

def reOf {A L R : Type} [CommRing A] [Field L] [Algebra A L] [CommRing R] (C : Subalgebra A L) (ι : R →+* L)
    (hi : Function.Injective ι) (hr : ∀ y, y ∈ C ↔ ∃ r, ι r = y) : R ≃+* C :=
  RingEquiv.ofBijective (ι.codRestrict C (fun r => (hr _).2 ⟨r, rfl⟩))
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun c =>
      let ⟨r, hr'⟩ := (hr c).1 c.2; ⟨r, Subtype.ext hr'⟩⟩

theorem reOf_apply {A L R : Type} [CommRing A] [Field L] [Algebra A L] [CommRing R] (C : Subalgebra A L)
    (ι : R →+* L) (hi : Function.Injective ι) (hr : ∀ y, y ∈ C ↔ ∃ r, ι r = y) (r : R) :
    (reOf C ι hi hr r : L) = ι r := rfl

theorem isAbsIntClosedQuotient_of_surjective₂ {R R' : Type} [CommRing R] [CommRing R'] (h : IsAbsIntClosedQuotient R) (g : R →+* R')
    (hg : Function.Surjective g) : IsAbsIntClosedQuotient R' := by
  obtain ⟨L, F, cl, B, π, hπ, hB⟩ := h
  exact ⟨L, F, cl, B, g.comp π, hg.comp hπ, hB⟩

theorem piece_acyc {N : ℕ} [Tor Λ N] {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) {Y₀ : SmallScheme₂}
    (a : Y₀ ⟶ Y) [IsClosedImmersion a] {O : Y.Opens} (hO : IsAffineOpen O) (V₀ : Y₀.Opens)
    (hV : V₀ = a ⁻¹ᵁ O) (M : ModuleCat.{0} Λ) (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ V₀.toScheme).obj ((cst Λ _).obj M)) q) := by
  subst hV
  have hA : IsAffineOpen (a ⁻¹ᵁ O) := hO.preimage a
  have : IsAffine (a ⁻¹ᵁ O).toScheme := hA
  refine acyclic_const_isAffine_of_isAbsIntClosedQuotient (n := N) ?_ M q hq
  exact isAbsIntClosedQuotient_of_surjective₂ (IsAbsolutelyIntegrallyClosed.isAbsIntClosedQuotient_of_isAffineOpen h O hO)
    ((a ⁻¹ᵁ O).topIso.commRingCatIsoToRingEquiv.symm.toRingHom.comp (a.app O).hom)
    ((a ⁻¹ᵁ O).topIso.commRingCatIsoToRingEquiv.symm.surjective.comp (a.app_surjective O hO))

section
variable {A L : Type} [CommRing A] [IsLocalRing A] [Field L] [Algebra A L]
  {Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y) [IsClosedImmersion a] {O O' : Y.Opens} (hO : IsAffineOpen O)
  (hO' : IsAffineOpen O') (hle : O' ≤ O) {C C' : Subalgebra A L} (ψ : Γ(Y, O) ≃+* C) (ψ' : Γ(Y, O') ≃+* C')
  (hψ : ∀ r, (ψ' (Y.presheaf.map (homOfLE hle).op r) : L) = ψ r)
  (V₀ V₀' : Y₀.Opens) (hV : V₀ = a ⁻¹ᵁ O) (hV' : V₀' = a ⁻¹ᵁ O') (hVle : V₀' ≤ V₀)
include hψ

theorem mem_gpt_homOfLE_iff (w : V₀'.toScheme) (b : L) (hs : b ∈ C) (ht : b ∈ C') :
    ⟨b, hs⟩ ∈ (associatedPoint a hO ψ V₀ hV (Y₀.homOfLE hVle w)).asIdeal ↔
      (⟨b, ht⟩ : C') ∈ (associatedPoint a hO' ψ' V₀' hV' w).asIdeal := by
  refine (mem_gpt_iff a hO ψ V₀ hV _ _).trans (Iff.trans ?_ (mem_gpt_iff a hO' ψ' V₀' hV' w _).symm)
  have e0 : a (V₀.ι (Y₀.homOfLE hVle w)) = a (V₀'.ι w) :=
    congrArg a (show V₀.ι (Y₀.homOfLE hVle w) = V₀'.ι w by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι])
  change a (V₀.ι (Y₀.homOfLE hVle w)) ∉ _ ↔ a (V₀'.ι w) ∉ _
  rw [e0]
  have e : ψ'.symm ⟨b, ht⟩ = Y.presheaf.map (homOfLE hle).op (ψ.symm ⟨b, hs⟩) := by
    rw [RingEquiv.symm_apply_eq]; apply Subtype.ext; rw [hψ, RingEquiv.apply_symm_apply]
  have key : ∀ y ∈ V₀', a y ∈ O' := by rw [hV']; intro y hy; exact hy
  have hw : a (V₀'.ι w) ∈ O' := key _ w.2
  rw [e, Scheme.basicOpen_res, TopologicalSpace.Opens.mem_inf]
  exact not_congr ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

end
end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem mem_asIdeal_iff_of_basicOpen {A L : Type} [CommRing A] [Field L] [Algebra A L] {O O' : Y.Opens} (hle : O' ≤ O)
    {C C' : Subalgebra A L} (ψ : Γ(Y, O) ≃+* C) (ψ' : Γ(Y, O') ≃+* C')
    (hψ : ∀ r, (ψ' (Y.presheaf.map (homOfLE hle).op r) : L) = ψ r) (P : PrimeSpectrum C)
    (P' : PrimeSpectrum C') (y : Y) (hy : y ∈ O')
    (hP : ∀ c, c ∈ P.asIdeal ↔ y ∉ Y.basicOpen (ψ.symm c))
    (hP' : ∀ c, c ∈ P'.asIdeal ↔ y ∉ Y.basicOpen (ψ'.symm c)) (b : L) (hs : b ∈ C) (ht : b ∈ C') :
    (⟨b, hs⟩ : C) ∈ P.asIdeal ↔ (⟨b, ht⟩ : C') ∈ P'.asIdeal := by
  rw [hP, hP']
  have e : ψ'.symm ⟨b, ht⟩ = Y.presheaf.map (homOfLE hle).op (ψ.symm ⟨b, hs⟩) := by
    rw [RingEquiv.symm_apply_eq]; apply Subtype.ext; rw [hψ, RingEquiv.apply_symm_apply]
  rw [e, Scheme.basicOpen_res, TopologicalSpace.Opens.mem_inf]
  exact not_congr ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩

section
variable {A : Type} [CommRing A] [HenselianLocalRing A] {L : Type} [Field L] [Algebra A L]
  {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) {Y₀ : SmallScheme₂} (a : Y₀ ⟶ Y) [IsClosedImmersion a] (φY : A →+* Γ(Y, ⊤))
  (hφ : ∀ z, algebraMap A L z = iota η ⊤ (fun _ _ => trivial) (φY z))
  (hm : ∀ y, y ∈ Set.range a ↔ ∀ z ∈ IsLocalRing.maximalIdeal A, y ∉ Y.basicOpen (φY z))
include hφ hm

theorem piece_data {O : Y.Opens} (hO : IsAffineOpen O) (e : ⊤ ≤ η ⁻¹ᵁ O) (s : Set L)
    (r : ∀ y, y ∈ AdjoinIntegralClosure₂ A s ↔ ∃ r, iota η O e r = y) (V₀ : Y₀.Opens) (hV : V₀ = a ⁻¹ᵁ O) :
    ∃ E : V₀.toScheme ≃ₜ Fib A s, ∀ y c, c ∈ (E y).1.asIdeal ↔
      a (V₀.ι y) ∉ Y.basicOpen ((reOf (AdjoinIntegralClosure₂ A s) (iota η O e) (IsAbsolutelyIntegrallyClosed.injective h O e) r).symm c) := by
  let ψ := reOf (AdjoinIntegralClosure₂ A s) (iota η O e) (IsAbsolutelyIntegrallyClosed.injective h O e) r
  let φO : A →+* Γ(Y, O) := (Y.presheaf.map (homOfLE le_top).op).hom.comp φY
  have hφO : ∀ z, ψ (φO z) = algebraMap A (AdjoinIntegralClosure₂ A s) z := fun z => by
    apply Subtype.ext
    change iota η O e (Y.presheaf.map (homOfLE le_top).op (φY z)) = algebraMap A L z
    rw [iota_res η le_top (fun _ _ => trivial), hφ]
  have hmO : ∀ y ∈ O, y ∈ Set.range a ↔
      ∀ z ∈ IsLocalRing.maximalIdeal A, y ∉ Y.basicOpen (φO z) := fun y hy => by
    rw [hm]
    refine forall_congr' fun z => imp_congr_right fun _ => not_congr ?_
    change _ ↔ y ∈ Y.basicOpen (Y.presheaf.map (homOfLE le_top).op (φY z))
    rw [Scheme.basicOpen_res, TopologicalSpace.Opens.mem_inf]
    exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  exact ⟨gHomeo a hO ψ V₀ hV φO hφO hmO, fun y c => gHomeo_mem a hO ψ V₀ hV φO hφO hmO y c⟩

end
end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts

theorem isClosedImmersion_of_isPullback_residue {A : Type} [CommRing A] [IsLocalRing A] {Y Y₀ : SmallScheme₂} {f : Y ⟶ Sp A} (a : Y₀ ⟶ Y)
    (b : Y₀ ⟶ Sp (IsLocalRing.ResidueField A)) (sq : IsPullback a b f (specMapOfRingHom₂ (IsLocalRing.residue A))) :
    IsClosedImmersion a :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip
    (IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective)

theorem mem_asIdeal {A : Type} [CommRing A] {Y : SmallScheme₂} (g : Y ⟶ Sp A) (y : Y) (r : A) :
    r ∈ (g y).asIdeal ↔ y ∉ Y.basicOpen (g.appTop ((Scheme.ΓSpecIso (.of A)).inv r)) := by
  rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage, basicOpen_eq_of_affine]
  exact not_not.symm

theorem closed_range {A : Type} [CommRing A] [IsLocalRing A] (q : Sp A) :
    q ∈ Set.range (specMapOfRingHom₂ (IsLocalRing.residue A)) ↔ ∀ z ∈ IsLocalRing.maximalIdeal A, z ∈ q.asIdeal := by
  constructor
  · rintro ⟨pt, rfl⟩ z hz
    change IsLocalRing.residue A z ∈ pt.asIdeal
    rw [(IsLocalRing.residue_eq_zero_iff z).2 hz]; exact zero_mem _
  · intro hq
    have hle : q.asIdeal ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal q.2.ne_top
    refine ⟨IsLocalRing.closedPoint _, PrimeSpectrum.ext (Ideal.ext fun z => ?_)⟩
    change IsLocalRing.residue A z ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not,
      IsLocalRing.residue_eq_zero_iff]
    exact ⟨hq z, fun h => hle h⟩

theorem mem_range_iff_forall_maximalIdeal {A : Type} [CommRing A] [IsLocalRing A] {Y Y₀ : SmallScheme₂} {f : Y ⟶ Sp A} (a : Y₀ ⟶ Y)
    (b : Y₀ ⟶ Sp (IsLocalRing.ResidueField A)) (sq : IsPullback a b f (specMapOfRingHom₂ (IsLocalRing.residue A)))
    (y : Y) : y ∈ Set.range a ↔ ∀ z ∈ IsLocalRing.maximalIdeal A,
      y ∉ Y.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of A)).inv z)) := by
  have : Set.range a = f ⁻¹' Set.range (specMapOfRingHom₂ (IsLocalRing.residue A)) := by
    rw [← Scheme.Pullback.range_fst, ← sq.isoPullback_hom_fst, Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.2, Set.image_univ]
    exact (sq.isoPullback.hom.homeomorph).surjective
  rw [this, Set.mem_preimage, closed_range]
  exact forall₂_congr fun z _ => mem_asIdeal f y z

theorem gen_le {L : Type} [Field L] {Y : SmallScheme₂} (η : Sp L ⟶ Y) (O : Y.Opens)
    (h : η (IsLocalRing.closedPoint L) ∈ O) : ⊤ ≤ η ⁻¹ᵁ O := fun q _ => by
  rw [Subsingleton.elim q (IsLocalRing.closedPoint L)]; exact h

theorem appLE_eq_of_eq {X Y : SmallScheme₂} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens) (e e') :
    f.appLE U V e = g.appLE U V e' := by subst h; rfl

theorem range_of_eq {L : Type} [Field L] {Y : SmallScheme₂} (η : Sp L ⟶ Y) {O O' : Y.Opens} (hO : O = O')
    (e : ⊤ ≤ η ⁻¹ᵁ O) (e' : ⊤ ≤ η ⁻¹ᵁ O') (y : L) :
    (∃ r, iota η O e r = y) ↔ ∃ r, iota η O' e' r = y := by
  subst hO
  rfl

theorem iota_zero {L : Type} [Field L] {Y : SmallScheme₂} (η : Sp L ⟶ Y) (O : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ O)
    (s : Γ(Y, O)) (hs : η (IsLocalRing.closedPoint L) ∉ Y.basicOpen s) : iota η O e s = 0 := by
  have h1 := Scheme.basicOpen_appLE η ⊤ O e s
  have h2 : IsLocalRing.closedPoint L ∉ (Sp L).basicOpen (η.appLE O ⊤ e s) := by
    rw [h1]; exact fun h => hs h.2
  rw [basicOpen_eq_of_affine'] at h2
  change (Scheme.ΓSpecIso (.of L)).hom (η.appLE O ⊤ e s) = 0
  by_contra hne
  exact h2 (show _ ∉ (IsLocalRing.closedPoint L).asIdeal from
    (IsLocalRing.mem_maximalIdeal _).not.2 (not_not.2 (isUnit_iff_ne_zero.2 hne)))

theorem mem_Bc_iff_of_adjoin_eq {A L : Type} [CommRing A] [Field L] [Algebra A L] {s t : Set L}
    (h : Algebra.adjoin A s = Algebra.adjoin A t) (y : L) : y ∈ AdjoinIntegralClosure₂ A s ↔ y ∈ AdjoinIntegralClosure₂ A t := by
  rw [mem_adjoinIntegralClosure, mem_adjoinIntegralClosure, h]

end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts

theorem x_key {L : Type} [Field L] {Y P Aₛ : SmallScheme₂} (η : Sp L ⟶ Y) (ν : Y ⟶ P) (j : Aₛ ⟶ P)
    [IsOpenImmersion j] (a₁ : Sp L ⟶ Aₛ) (h₁ : a₁ ≫ j = η ≫ ν) (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) :
    ν.app (j ''ᵁ ⊤) ≫ η.appLE _ ⊤ e = (j.appIso ⊤).hom ≫ a₁.appTop := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    appLE_eq_of_eq h₁.symm _ _ _ (by rw [h₁]; exact e), Scheme.Hom.comp_appLE,
    Scheme.Hom.appIso_hom', Scheme.Hom.appLE, Category.assoc]
  congr 1
  show _ = _ ≫ a₁.app ⊤
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
  rfl

theorem x_eq {L : Type} [Field L] {Y P Aₛ : SmallScheme₂} (η : Sp L ⟶ Y) (ν : Y ⟶ P) (j : Aₛ ⟶ P)
    [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)) (a₁ : Sp L ⟶ Aₛ) (h₁ : a₁ ≫ j = η ≫ ν)
    (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) :
    iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t)) = (Scheme.ΓSpecIso (.of L)).hom (a₁.appTop t) := by
  simp only [iota, RingHom.comp_apply]
  congr 1
  rw [← CommRingCat.comp_apply, x_key η ν j a₁ h₁ e, CommRingCat.comp_apply, Iso.inv_hom_id_apply]

end AffineLineCharts
end EtaleCohomologyTheory
end
end
