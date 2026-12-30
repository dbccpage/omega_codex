import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory

namespace Chart

section Alg

variable {A : Type u} [CommRing A] (J : Ideal A) (a : A)

lemma dvd_of_mem {j : A} (hj : j ∈ J) :
    algebraMap A (blowupAlg J a) a ∣ algebraMap A (blowupAlg J a) j := by
  have h : algebraMap A (Localization.Away a) a *
      (IsLocalization.Away.invSelf a * algebraMap A _ j) = algebraMap A _ j := by
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  exact ⟨⟨_, Algebra.subset_adjoin ⟨j, hj, h⟩⟩, Subtype.ext h.symm⟩

lemma reg : algebraMap A (blowupAlg J a) a ∈ (blowupAlg J a)⁰ :=
  mem_nonZeroDivisors_of_injective (f := (blowupAlg J a).val) Subtype.val_injective
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).mem_nonZeroDivisors

variable {J a} {C : Type u} [CommRing C]

lemma reg_of {x d : C} (hd : d ∈ C⁰) (e : Ideal.span {x} = Ideal.span {d}) : x ∈ C⁰ := by
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 (e.ge (Ideal.mem_span_singleton_self d))
  exact (mul_mem_nonZeroDivisors.1 hd).1

lemma map_eq (ha : a ∈ J) (ψ : blowupAlg J a →+* C) {φ : A →+* C}
    (e : ψ.comp (algebraMap A _) = φ) : J.map φ = Ideal.span {φ a} := by
  subst e
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro j hj
    exact Ideal.mem_span_singleton.2 (map_dvd ψ (dvd_of_mem J a hj))
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ ha

lemma uniq (ψ ψ' : blowupAlg J a →+* C) {φ : A →+* C} (e : ψ.comp (algebraMap A _) = φ)
    (e' : ψ'.comp (algebraMap A _) = φ) (h : φ a ∈ C⁰) : ψ = ψ' := by
  ext x
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj a (x : Localization.Away a)
  have hx : x * algebraMap A _ a ^ n = algebraMap A _ r := Subtype.ext hr
  have k (χ : blowupAlg J a →+* C) (e : χ.comp (algebraMap A _) = φ) : χ x * φ a ^ n = φ r := by
    subst e
    simpa using congrArg χ hx
  exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem h n)).1 ((k ψ e).trans (k ψ' e').symm)

lemma exists_lift (φ : A →+* C) (h : φ a ∈ C⁰) (hJ : J.map φ ≤ Ideal.span {φ a}) :
    ∃ ψ : blowupAlg J a →+* C, ψ.comp (algebraMap A _) = φ := by
  let L := Localization.Away (φ a)
  let i := algebraMap C L
  have hi : Function.Injective i := IsLocalization.injective L (Submonoid.powers_le.2 h)
  have hu : IsUnit ((i.comp φ) a) := IsLocalization.Away.algebraMap_isUnit (φ a)
  let m : Localization.Away a →+* L := IsLocalization.Away.lift a hu
  have hm (r : A) : m (algebraMap A _ r) = i (φ r) := IsLocalization.Away.lift_eq a hu r
  have hr : ∀ x ∈ blowupAlg J a, m x ∈ i.range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, e⟩ := hx
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.1 (hJ (Ideal.mem_map_of_mem φ hj))
      refine ⟨v, hu.mul_left_cancel ?_⟩
      have := congrArg m e
      rw [map_mul, hm, hm, hv, map_mul] at this
      exact this.symm
    | algebraMap r => exact ⟨φ r, (hm r).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let E : C ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun x y h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  refine ⟨E.symm.toRingHom.comp
    ((m.comp (blowupAlg J a).val.toRingHom).codRestrict i.range fun x => hr x x.2), ?_⟩
  ext r
  exact E.symm_apply_eq.2 (Subtype.ext (hm r))

lemma span_top (φ : A →+* C) {T : Set A} {c : C} (hc : c ∈ C⁰)
    (e : (Ideal.span T).map φ = Ideal.span {c}) :
    Ideal.span {u | ∃ t ∈ T, φ t = u * c} = ⊤ := by
  have h : Ideal.span {c} ≤ Ideal.span {u | ∃ t ∈ T, φ t = u * c} * Ideal.span {c} := by
    refine e.ge.trans ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1
      (e.le (Ideal.mem_map_of_mem φ (Ideal.subset_span ht)))
    rw [← hu]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨t, ht, hu.symm⟩) (Ideal.mem_span_singleton_self c)
  obtain ⟨z, hz, hzc⟩ := Ideal.mem_mul_span_singleton.1 (h (Ideal.mem_span_singleton_self c))
  rw [Ideal.eq_top_iff_one,
    ← (mul_cancel_right_mem_nonZeroDivisors hc).1 (hzc.trans (one_mul c).symm)]
  exact hz

end Alg

variable {S Y : Scheme.{u}} {I : S.IdealSheafData} {V : S.affineOpens} {a : Γ(S, V.1)}

lemma mem_V (h : Y ⟶ Spec (.of (blowupAlg (I.ideal V) a))) {g : Y ⟶ S}
    (hg : h ≫ chartMap I V a = g) (y : Y) : g y ∈ V.1 := by
  subst hg
  have : (h ≫ chartMap I V a) y ∈ Set.range V.2.fromSpec := by
    rw [chartMap, ← Category.assoc, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  rwa [V.2.range_fromSpec] at this

lemma ringOf (h : Y ⟶ Spec (.of (blowupAlg (I.ideal V) a))) {g : Y ⟶ S}
    (hg : h ≫ chartMap I V a = g) (W : Y.affineOpens) (e : W.1 ≤ g ⁻¹ᵁ V.1) :
    ∃ ψ : blowupAlg (I.ideal V) a →+* Γ(Y, W.1),
      W.2.fromSpec ≫ h = Spec.map (CommRingCat.ofHom ψ) ∧
      ψ.comp (algebraMap _ _) = (g.appLE V.1 W.1 e).hom := by
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (W.2.fromSpec ≫ h)
  refine ⟨ψ.hom, hψ.symm, ?_⟩
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) (blowupAlg (I.ideal V) a)) ≫ ψ) ≫
      V.2.fromSpec = Spec.map (g.appLE V.1 W.1 e) ≫ V.2.fromSpec := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec g V.2 W.2 e, Spec.map_comp, hψ, Category.assoc,
      Category.assoc, ← hg]
    rfl
  have hV : IsAffineOpen V.1 := V.2
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono hV.fromSpec).1 h1))

lemma top_reg (R : CommRingCat.{u}) (ψ : R ⟶ Γ(Spec R, ⊤))
    (h : (isAffineOpen_top (Spec R)).fromSpec ≫ 𝟙 _ = Spec.map ψ) {x : R} (hx : x ∈ R⁰) :
    ψ.hom x ∈ (Γ(Spec R, ⊤))⁰ := by
  rw [Category.comp_id, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  rw [← Spec.map_injective h]
  let E := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  refine mem_nonZeroDivisors_of_injective (f := E) E.injective ?_
  have : E ((Scheme.ΓSpecIso R).inv.hom x) = x := E.apply_symm_apply x
  rwa [this]

lemma lift (hM : RowComap.{u}) (hC : CartierLocalCriterion.{u}) {g : Y ⟶ S} (hg : IsCartier (I.comap g))
    (W : Y.affineOpens) (e : W.1 ≤ g ⁻¹ᵁ V.1) {c v : Γ(Y, W.1)}
    (hc : (I.ideal V).map (g.appLE V.1 W.1 e).hom = Ideal.span {c})
    (hu : (g.appLE V.1 W.1 e).hom a = v * c) {y : Y} (hy : y ∈ Y.basicOpen v) :
    ∃ W' : Y.Opens, y ∈ W' ∧ ∃ h : W'.toScheme ⟶ Spec (.of (blowupAlg (I.ideal V) a)),
      h ≫ chartMap I V a = W'.ι ≫ g := by
  obtain ⟨W', hy', hle, d, hd, hI⟩ := (hC Y _).1 hg y _ hy
  have l : W'.1 ≤ W.1 := hle.trans (Y.basicOpen_le v)
  have e' := l.trans e
  let ρ := (Y.presheaf.map (homOfLE l).op).hom
  have hφ : (g.appLE V.1 W'.1 e').hom = ρ.comp (g.appLE V.1 W.1 e).hom :=
    congrArg CommRingCat.Hom.hom (g.appLE_map e (homOfLE l).op).symm
  have hunit : IsUnit (ρ v) := by
    have := (Y.toRingedSpace.isUnit_res_basicOpen v).map (Y.presheaf.map (homOfLE hle).op).hom
    have e2 := Y.presheaf.map_comp (homOfLE (Y.basicOpen_le v)).op (homOfLE hle).op
    exact (congrArg (fun f : Γ(Y, W.1) ⟶ Γ(Y, W'.1) => IsUnit (f.hom v)) e2).mpr this
  have h1 : (I.ideal V).map (g.appLE V.1 W'.1 e').hom =
      Ideal.span {(g.appLE V.1 W'.1 e').hom a} := by
    rw [hφ, ← Ideal.map_map, hc, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, hu,
      map_mul, Ideal.span_singleton_mul_left_unit hunit]
  rw [hM S Y I g V W' e', h1] at hI
  obtain ⟨ψ, hψ⟩ := exists_lift _ (reg_of hd hI) h1.le
  refine ⟨W'.1, hy', W'.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ), ?_⟩
  have h2 : CommRingCat.ofHom (algebraMap Γ(S, V.1) (blowupAlg (I.ideal V) a)) ≫
      CommRingCat.ofHom ψ = g.appLE V.1 W'.1 e' := CommRingCat.hom_ext hψ
  have h3 : Spec.map (CommRingCat.ofHom ψ) ≫ chartMap I V a = W'.2.fromSpec ≫ g := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec g V.2 W'.2 e', ← h2, Spec.map_comp, Category.assoc]
    rfl
  rw [← W'.2.isoSpec_hom_fromSpec, Category.assoc, Category.assoc]
  exact congrArg _ h3

lemma cartier_exists_affine_ideal_comap_eq_span_singleton (hM : RowComap.{u}) (ha : a ∈ I.ideal V)
    (h : Y ⟶ Spec (.of (blowupAlg (I.ideal V) a))) {g : Y ⟶ S}
    (hg : h ≫ chartMap I V a = g) (W : Y.Opens) (hW : IsAffineOpen W)
    (H : ∀ ψ : CommRingCat.of (blowupAlg (I.ideal V) a) ⟶ Γ(Y, W), hW.fromSpec ≫ h = Spec.map ψ →
      ψ.hom (algebraMap Γ(S, V.1) (blowupAlg (I.ideal V) a) a) ∈ (Γ(Y, W))⁰) {y : Y} (hy : y ∈ W) :
    ∃ V' : Y.affineOpens, y ∈ V'.1 ∧
      ∃ d ∈ (Γ(Y, V'.1))⁰, (I.comap g).ideal V' = Ideal.span {d} := by
  have e : W ≤ g ⁻¹ᵁ V.1 := fun y _ => mem_V h hg y
  obtain ⟨ψ, h1, h2⟩ := ringOf h hg ⟨W, hW⟩ e
  refine ⟨⟨W, hW⟩, hy, _, ?_, (hM _ _ I _ V ⟨W, hW⟩ e).trans (map_eq ha ψ h2)⟩
  rw [← h2]
  exact H _ h1

end Chart

open Chart

theorem rowCover (hM : RowComap.{u}) (hC : CartierLocalCriterion.{u}) : RowCover.{u} := by
  intro S Y I g hg V T hT y hy
  obtain ⟨W, hyW, e, c, hc, hI⟩ := (hC Y _).1 hg y (g ⁻¹ᵁ V.1) hy
  rw [hM S Y I g V W e] at hI
  have := W.2.self_le_iSup_basicOpen_iff.2 (span_top _ hc (hT ▸ hI)) hyW
  obtain ⟨⟨v, t, ht, hv⟩, hyv⟩ := Opens.mem_iSup.1 this
  exact ⟨t, ht, lift hM hC hg W e hI hv hyv⟩

theorem rowChart (hM : RowComap.{u}) (hC : CartierLocalCriterion.{u}) : RowChart.{u} := by
  intro S I V a ha
  refine ⟨fun x => ?_, fun Y h h' hc hh => ?_, fun Y Z g k h hg hk hh z => ?_⟩
  · exact cartier_exists_affine_ideal_comap_eq_span_singleton hM ha (𝟙 _) (Category.id_comp _) ⊤ (isAffineOpen_top _)
      (fun ψ h => top_reg _ ψ h (reg (I.ideal V) a)) trivial
  · refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨W, hy, d, hd, hI⟩ := hc y
    have e : W.1 ≤ (h ≫ chartMap I V a) ⁻¹ᵁ V.1 := fun y _ => mem_V h rfl y
    obtain ⟨ψ, h1, h2⟩ := ringOf h rfl W e
    obtain ⟨ψ', h1', h2'⟩ := ringOf h' hh.symm W e
    rw [hM _ _ I _ V W e, map_eq ha ψ h2] at hI
    refine ⟨W.1, hy, ?_⟩
    rw [← W.2.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, h1, h1',
      uniq ψ ψ' h2 h2' (reg_of hd hI)]
  · have hz : g (k z) ∈ V.1 := by simpa using mem_V h hh z
    obtain ⟨W, hyW, e, c, -, hI⟩ := (hC Y _).1 hg (k z) (g ⁻¹ᵁ V.1) hz
    rw [hM S Y I g V W e] at hI
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 (hI.le (Ideal.mem_map_of_mem _ ha))
    refine lift hM hC hg W e hI hv.symm ?_
    obtain ⟨W', hz', e', d, hd, hI'⟩ := (hC Z _).1 hk z (k ⁻¹ᵁ W.1) hyW
    have e2 : W'.1 ≤ (k ≫ g) ⁻¹ᵁ V.1 := fun y _ => mem_V h hh y
    obtain ⟨ψ, -, h2⟩ := ringOf h hh W' e2
    let κ := (k.appLE W.1 W'.1 e').hom
    have hφ : ((k ≫ g).appLE V.1 W'.1 e2).hom = κ.comp (g.appLE V.1 W.1 e).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE k g V.1 W.1 W'.1 e e').symm
    have h3 := map_eq ha ψ h2
    rw [hM _ _ I _ V W' e2] at hI'
    rw [hφ, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton] at hI' h3
    rw [RingHom.comp_apply, ← hv, map_mul] at h3
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (h3.le (Ideal.mem_span_singleton_self _))
    rw [← mul_assoc] at hw
    have hu : IsUnit (κ v) := IsUnit.of_mul_eq_one_right w
      ((mul_cancel_right_mem_nonZeroDivisors (reg_of hd hI')).1 (hw.trans (one_mul _).symm))
    have h4 := Z.basicOpen_of_isUnit hu
    rw [Scheme.basicOpen_appLE] at h4
    exact (h4.ge hz').2

end FlatteningTheory
