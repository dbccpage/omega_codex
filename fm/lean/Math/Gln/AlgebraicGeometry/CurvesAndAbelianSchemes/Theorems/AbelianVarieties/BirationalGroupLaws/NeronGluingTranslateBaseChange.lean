import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.Reduced
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.BirationalGroupLaws.NeronGraphClosure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.BirationalGroupLaws.NeronGluingTranslateDenseOpen
section
namespace FermatProofs.NeronDenseFibreBaseChangeLift

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace StrictLawBaseChange

theorem dense_fibre_iff {P Y : Scheme.{u}} (f : P ⟶ Y) (x : Y) (S : Set P) :
    Dense ((Subtype.val : {p : P // f p = x} → P) ⁻¹' S) ↔ Dense ((f.fiberι x) ⁻¹' S) := by
  have hpre : (f.fiberι x) ⁻¹' S = (f.fiberHomeo x) ⁻¹' ((Subtype.val : {p : P // f p = x} → P) ⁻¹' S) := by
    ext z
    simp only [Set.mem_preimage]
    rw [Scheme.Hom.fiberHomeo_apply]
  constructor
  · intro hS
    rw [hpre]
    exact hS.preimage (f.fiberHomeo x).isOpenMap
  · intro hS
    rw [hpre] at hS
    have := hS.preimage (f.fiberHomeo x).symm.isOpenMap
    rwa [← Set.preimage_comp, show ((f.fiberHomeo x) ∘ (f.fiberHomeo x).symm) = id from
      funext fun z => (f.fiberHomeo x).apply_symm_apply z, Set.preimage_id] at this

theorem dense_preimage_of_isPullback {P Y W T : Scheme.{u}} (f : P ⟶ Y) (x : Y)
    (k : T ⟶ Spec (Y.residueField x)) (g : T ⟶ Y) (hgk : g = k ≫ Y.fromSpecResidueField x)
    {lam : W ⟶ P} {q : W ⟶ T} (sq : IsPullback q lam g f)
    (S : Set P) (hS : Dense ((Subtype.val : {p : P // f p = x} → P) ⁻¹' S)) :
    Dense (lam ⁻¹' S) := by
  subst hgk
  have hF : IsPullback (f.fiberι x) (f.fiberToSpecResidueField x) f (Y.fromSpecResidueField x) :=
    IsPullback.of_hasPullback f (Y.fromSpecResidueField x)
  let e : W ⟶ f.fiber x := hF.lift lam (q ≫ k) (by rw [Category.assoc, ← sq.w])
  have he₁ : e ≫ f.fiberι x = lam := hF.lift_fst _ _ _
  have he₂ : e ≫ f.fiberToSpecResidueField x = q ≫ k := hF.lift_snd _ _ _
  have sq' : IsPullback e q (f.fiberToSpecResidueField x) k := by
    refine IsPullback.of_right (h₁₂ := f.fiberι x) (v₁₃ := f) (h₂₂ := Y.fromSpecResidueField x) ?_ he₂ hF
    rw [he₁]
    exact sq.flip
  haveI : UniversallyOpen e :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen) sq'.flip inferInstance
  have h1 : Dense ((f.fiberι x) ⁻¹' S) := (dense_fibre_iff f x S).mp hS
  have h2 : lam ⁻¹' S = e ⁻¹' ((f.fiberι x) ⁻¹' S) := by
    rw [← he₁, ← Set.preimage_comp]
    rfl
  rw [h2]
  exact h1.preimage e.isOpenMap

theorem dense_fibre_of_isPullback {X X' Z Z' : Scheme.{u}} (f : X ⟶ Z) (f' : X' ⟶ Z') (c : X' ⟶ X) (p : Z' ⟶ Z)
    (h : IsPullback c f' f p) (x' : Z') (S : Set X)
    (hS : Dense ((Subtype.val : {q : X // f q = p x'} → X) ⁻¹' S)) :
    Dense ((Subtype.val : {q : X' // f' q = x'} → X') ⁻¹' (c ⁻¹' S)) := by
  have sq := (IsPullback.of_hasPullback f' (Z'.fromSpecResidueField x')).paste_horiz h
  have hd := dense_preimage_of_isPullback f (p x') (Spec.map (p.residueFieldMap x'))
    (Z'.fromSpecResidueField x' ≫ p) (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField p x').symm sq.flip S hS
  rw [dense_fibre_iff]
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp] at hd
  exact hd

theorem range_eq_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) : Set.range fst = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hs : Function.Surjective h.isoPullback.hom := (Scheme.homeoOfIso h.isoPullback).surjective
  rw [Set.range_eq_univ.mpr hs, Set.image_univ]

end StrictLawBaseChange

theorem solution
    {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
    (g : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R')) (p : Y' ⟶ Y) (hp : IsPullback p y' y g)
    (c : pullback y' y' ⟶ pullback y y)
    (hc₁ : c ≫ pullback.fst y y = pullback.fst y' y' ≫ p) (hc₂ : c ≫ pullback.snd y y = pullback.snd y' y' ≫ p) :
    ∃ m' : SchemeHomOver ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y') y',
      m'.1 ≫ p = c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ m.1 ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          ((c ⁻¹ᵁ U) : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          ((c ⁻¹ᵁ U) : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m'.1 ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y')),
        u.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' →
        p.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 →
        p.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' →
        q.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' = u.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' →
        q.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
        p.1 ≫ m'.1 = q.1 ≫ m'.1) := by

  have hcU : c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ U.ι = (c ⁻¹ᵁ U).ι ≫ c := Scheme.Hom.resLE_comp_ι _ _
  have hA : c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ U.ι ≫ pullback.fst y y = (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ p := by
    rw [← Category.assoc, hcU, Category.assoc, hc₁]
  have hB : c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ U.ι ≫ pullback.snd y y = (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' ≫ p := by
    rw [← Category.assoc, hcU, Category.assoc, hc₂]

  have hw : (c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ m.1) ≫ y = ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y') ≫ g := by
    rw [Category.assoc, m.2, reassoc_of% hA]
    simp only [Category.assoc, hp.w]
  have hm'p : hp.lift _ _ hw ≫ p = c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ m.1 := hp.lift_fst _ _ _
  have hm'y : hp.lift _ _ hw ≫ y' = (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y' := hp.lift_snd _ _ _
  let m' : SchemeHomOver ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y') y' := ⟨hp.lift _ _ hw, hm'y⟩

  have sq₁ : IsPullback c (pullback.fst y' y') (pullback.fst y y) p := by
    have outer := (IsPullback.of_hasPullback y' y').flip.paste_horiz hp
    rw [← hc₂, ← hp.w] at outer
    exact outer.of_right hc₁ (IsPullback.of_hasPullback y y).flip
  have sq₂ : IsPullback c (pullback.snd y' y') (pullback.snd y y) p := by
    have outer := (IsPullback.of_hasPullback y' y').paste_horiz hp
    rw [← hc₁, ← hp.w] at outer
    exact outer.of_right hc₂ (IsPullback.of_hasPullback y y)

  have presq : IsPullback (c ⁻¹ᵁ U).ι (c.resLE U (c ⁻¹ᵁ U) le_rfl) c U.ι := by
    have := (isPullback_morphismRestrict c U).flip
    rwa [← Scheme.Hom.resLE_eq_morphismRestrict] at this
  have sqΦ : IsPullback
      (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.1
        ((Category.assoc _ _ _).trans m'.2.symm))
      (c.resLE U (c ⁻¹ᵁ U) le_rfl) c
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1 ((Category.assoc _ _ _).trans m.2.symm)) := by
    have outer := presq.paste_horiz sq₁.flip
    refine IsPullback.of_right (h₁₂ := pullback.fst y' y') (v₁₃ := p) (h₂₂ := pullback.fst y y) ?_ ?_ sq₁.flip
    · simpa only [pullback.lift_fst] using outer
    · apply pullback.hom_ext
      · simp only [Category.assoc, hc₁, pullback.lift_fst, pullback.lift_fst_assoc]
        exact hA.symm
      · simp only [Category.assoc, hc₂, pullback.lift_snd, pullback.lift_snd_assoc]
        exact hm'p
  have sqΨ : IsPullback
      (pullback.lift (f := y') (g := y') m'.1 ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
        (m'.2.trans (by rw [Category.assoc, pullback.condition])))
      (c.resLE U (c ⁻¹ᵁ U) le_rfl) c
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))) := by
    have outer := presq.paste_horiz sq₂.flip
    refine IsPullback.of_right (h₁₂ := pullback.snd y' y') (v₁₃ := p) (h₂₂ := pullback.snd y y) ?_ ?_ sq₂.flip
    · simpa only [pullback.lift_snd] using outer
    · apply pullback.hom_ext
      · simp only [Category.assoc, hc₁, pullback.lift_fst, pullback.lift_fst_assoc]
        exact hm'p
      · simp only [Category.assoc, hc₂, pullback.lift_snd, pullback.lift_snd_assoc]
        exact hB.symm
  refine ⟨m', hm'p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x'
    exact StrictLawBaseChange.dense_fibre_of_isPullback _ _ c p sq₁ x' _ (hU₁ (p.base x'))
  · intro x'
    exact StrictLawBaseChange.dense_fibre_of_isPullback _ _ c p sq₂ x' _ (hU₂ (p.base x'))
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqΦ.flip hΦ
  · intro x'
    have h := StrictLawBaseChange.dense_fibre_of_isPullback _ _ c p sq₁ x' _ (hΦ₁ (p.base x'))
    rwa [← StrictLawBaseChange.range_eq_of_isPullback sqΦ] at h
  · intro x'
    have h := StrictLawBaseChange.dense_fibre_of_isPullback _ _ c p sq₂ x' _ (hΦ₂ (p.base x'))
    rwa [← StrictLawBaseChange.range_eq_of_isPullback sqΦ] at h
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqΨ.flip hΨ
  · intro x'
    have h := StrictLawBaseChange.dense_fibre_of_isPullback _ _ c p sq₁ x' _ (hΨ₁ (p.base x'))
    rwa [← StrictLawBaseChange.range_eq_of_isPullback sqΨ] at h
  · intro x'
    have h := StrictLawBaseChange.dense_fibre_of_isPullback _ _ c p sq₂ x' _ (hΨ₂ (p.base x'))
    rwa [← StrictLawBaseChange.range_eq_of_isPullback sqΨ] at h
  ·
    intro T t₀ u v pp qq h1 h2 h3 h4 h5
    have hbar : ∀ w : SchemeHomOver t₀ ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y'),
        (w.1 ≫ c.resLE U (c ⁻¹ᵁ U) le_rfl) ≫ U.ι ≫ pullback.fst y y ≫ y = t₀ ≫ g := fun w => by
      simp only [Category.assoc]
      rw [reassoc_of% hA, hp.w]
      have h2 := w.2
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      rw [← Category.assoc, ← Category.assoc] at h2
      rw [h2]
    let bar : SchemeHomOver t₀ ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y') → SchemeHomOver (t₀ ≫ g) (U.ι ≫ pullback.fst y y ≫ y) :=
      fun w => ⟨w.1 ≫ c.resLE U (c ⁻¹ᵁ U) le_rfl, hbar w⟩
    have post : ∀ {a b : T ⟶ Y'}, a = b → a ≫ p = b ≫ p := fun h => by rw [h]
    have H1 : (bar u).1 ≫ U.ι ≫ pullback.snd y y = (bar v).1 ≫ U.ι ≫ pullback.fst y y := by
      have e := post h1
      simp only [Category.assoc] at e
      show (u.1 ≫ _) ≫ _ = (v.1 ≫ _) ≫ _
      simp only [Category.assoc]; rw [hB, hA]; exact e
    have H2 : (bar pp).1 ≫ U.ι ≫ pullback.fst y y = (bar u).1 ≫ m.1 := by
      have e := post h2
      simp only [Category.assoc] at e
      show (pp.1 ≫ _) ≫ _ = (u.1 ≫ _) ≫ _
      simp only [Category.assoc]; rw [hA, ← hm'p]; exact e
    have H3 : (bar pp).1 ≫ U.ι ≫ pullback.snd y y = (bar v).1 ≫ U.ι ≫ pullback.snd y y := by
      have e := post h3
      simp only [Category.assoc] at e
      show (pp.1 ≫ _) ≫ _ = (v.1 ≫ _) ≫ _
      simp only [Category.assoc]; rw [hB]; exact e
    have H4 : (bar qq).1 ≫ U.ι ≫ pullback.fst y y = (bar u).1 ≫ U.ι ≫ pullback.fst y y := by
      have e := post h4
      simp only [Category.assoc] at e
      show (qq.1 ≫ _) ≫ _ = (u.1 ≫ _) ≫ _
      simp only [Category.assoc]; rw [hA]; exact e
    have H5 : (bar qq).1 ≫ U.ι ≫ pullback.snd y y = (bar v).1 ≫ m.1 := by
      have e := post h5
      simp only [Category.assoc] at e
      show (qq.1 ≫ _) ≫ _ = (v.1 ≫ _) ≫ _
      simp only [Category.assoc]; rw [hB, ← hm'p]; exact e
    have key := hassoc (t₀ ≫ g) (bar u) (bar v) (bar pp) (bar qq) H1 H2 H3 H4 H5
    apply hp.hom_ext
    · show pp.1 ≫ hp.lift _ _ hw ≫ p = qq.1 ≫ hp.lift _ _ hw ≫ p
      rw [hm'p]
      exact key
    · show pp.1 ≫ hp.lift _ _ hw ≫ y' = qq.1 ≫ hp.lift _ _ hw ≫ y'
      rw [hm'y, pp.2, qq.2]
end NeronDenseFibreBaseChangeLift
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_lift_forall_dense_preimage_fibre_of_isPullback_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
    (g : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R')) (p : Y' ⟶ Y) (hp : IsPullback p y' y g)
    (c : pullback y' y' ⟶ pullback y y)
    (hc₁ : c ≫ pullback.fst y y = pullback.fst y' y' ≫ p) (hc₂ : c ≫ pullback.snd y y = pullback.snd y' y' ≫ p) :
    ∃ m' : SchemeHomOver ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y') y',
      m'.1 ≫ p = c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ m.1 ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          ((c ⁻¹ᵁ U) : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          ((c ⁻¹ᵁ U) : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m'.1 ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y')),
        u.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' →
        p.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 →
        p.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' →
        q.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' = u.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' →
        q.1 ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
        p.1 ≫ m'.1 = q.1 ≫ m'.1) := by p2m_exact_reverting @_root_.FermatProofs.NeronDenseFibreBaseChangeLift.solution
end
section
namespace FermatProofs.NeronSeparatedTranslateGluing

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GlueTranslateSeparated

section General

theorem exists_lift_of_isClosedImmersion {D G Z : Scheme.{u}} [IsReduced D] (f : D ⟶ Z) (γ : G ⟶ Z)
    [IsClosedImmersion γ] (h : Set.range f.base ⊆ Set.range γ.base) : ∃ g : D ⟶ G, g ≫ γ = f := by
  haveI : Surjective (pullback.fst f γ) := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst, Set.eq_univ_iff_forall]
    intro d
    exact h ⟨d, rfl⟩⟩
  haveI : IsIso (pullback.fst f γ) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.fst f γ) ≫ pullback.snd f γ, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem mem_of_dense_of_forall_specializes {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [TopologicalSpace.NoetherianSpace X] {W : Set X} (hWo : IsOpen W) (hWd : Dense W) (x : X)
    (hx : ∀ x' : X, x' ⤳ x → x' = x) : x ∈ W := by

  set C := irreducibleComponent x with hC
  have hCmem : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have hCirr : IsIrreducible C := isIrreducible_irreducibleComponent
  have hCcl : IsClosed C := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hCirr hCcl
  have hηx : η ⤳ x := by
    rw [specializes_iff_mem_closure, hη.def]
    exact mem_irreducibleComponent
  have hηeq : η = x := hx η hηx

  obtain ⟨o, ho, hone, hoC⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hCmem
  obtain ⟨z, hzo, hzW⟩ := hWd.inter_open_nonempty o ho hone
  have hz : η ⤳ z := by
    rw [specializes_iff_mem_closure, hη.def]
    exact hoC hzo
  rw [← hηeq]
  exact hz.mem_open hWo hzW

variable {A B C : Scheme.{u}} (f : A ⟶ B) (g : A ⟶ C) [IsOpenImmersion f] [IsOpenImmersion g]

theorem isOpenImmersion_inl : IsOpenImmersion (pushout.inl f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) .left))

theorem isOpenImmersion_inr : IsOpenImmersion (pushout.inr f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) .right))

theorem inl_eq_inr_iff (b : B) (c : C) :
    (pushout.inl f g).base b = (pushout.inr f g).base c ↔ ∃ x : A, f.base x = b ∧ g.base x = c := by
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g) (i := .left) (j := .right) (xi := b)
    (xj := c)).trans ?_
  constructor
  · rintro ⟨k, fi, fj, x, h1, h2⟩
    obtain - | k := fi
    · obtain - | - := fj
    · obtain - | - := fj
      exact ⟨x, h1, h2⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, x, h1, h2⟩

theorem inl_or_inr (p : ↑(pushout f g)) :
    p ∈ Set.range (pushout.inl f g).base ∨ p ∈ Set.range (pushout.inr f g).base := by
  obtain ⟨i, xi, h⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) p
  obtain - | i := i
  · left
    refine ⟨f.base xi, ?_⟩
    rw [← h]
    change (colimit.ι (span f g) WalkingSpan.left).base (((span f g).map WalkingSpan.Hom.fst).base xi) = _
    rw [← Scheme.Hom.comp_apply, colimit.w]
  · cases i with
    | left => exact Or.inl ⟨xi, h⟩
    | right => exact Or.inr ⟨xi, h⟩

theorem isPullback_inl_inr : IsPullback f g (pushout.inl f g) (pushout.inr f g) := by
  haveI := isOpenImmersion_inl f g
  haveI := isOpenImmersion_inr f g
  have hrange : Set.range (pullback.snd (pushout.inl f g) (pushout.inr f g)).base = Set.range g.base := by
    rw [Scheme.Pullback.range_snd]
    ext c
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨x, -, hx⟩ := (inl_eq_inr_iff f g b c).mp hb
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨f.base x, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]⟩
  let e : A ≅ pullback (pushout.inl f g) (pushout.inr f g) :=
    (IsOpenImmersion.isoOfRangeEq g (pullback.snd (pushout.inl f g) (pushout.inr f g)) hrange.symm)
  have he : e.hom ≫ pullback.snd _ _ = g := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine IsPullback.of_iso_pullback ⟨pushout.condition⟩ e ?_ he
  rw [← cancel_mono (pushout.inl f g), Category.assoc, pullback.condition, ← Category.assoc, he,
    pushout.condition]

end General

section Data

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y)
variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

abbrev Y3 : Scheme.{u} := pullback (pullback.fst y y ≫ y) y

abbrev p12 : Y3 y ⟶ pullback y y := pullback.fst (pullback.fst y y ≫ y) y

abbrev p13 : Y3 y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y)
    (pullback.snd (pullback.fst y y ≫ y) y) (by rw [Category.assoc]; exact pullback.condition)

abbrev p23 : Y3 y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y)
    (pullback.snd (pullback.fst y y ≫ y) y)
    (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition)

abbrev jA : Y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (y ≫ a) (𝟙 Y) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

abbrev sA : pullback y y ⟶ Y3 y :=
  pullback.lift (f := pullback.fst y y ≫ y) (g := y)
    (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
      (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
    (pullback.snd y y)
    (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id, pullback.condition])

abbrev Ga : Scheme.{u} := pullback γ (sA y a ha)

abbrev cA : Ga y γ a ha ⟶ pullback y y := pullback.snd γ (sA y a ha)

def pτ : Ga y γ a ha ⟶ Y := cA y γ a ha ≫ pullback.fst y y

def pι : Ga y γ a ha ⟶ Y := cA y γ a ha ≫ pullback.snd y y

theorem pτ_def : pτ y γ a ha = cA y γ a ha ≫ pullback.fst y y := rfl

theorem pι_def : pι y γ a ha = cA y γ a ha ≫ pullback.snd y y := rfl

theorem tripleSection_proj12 : sA y a ha ≫ p12 y = pullback.fst y y ≫ jA y a ha := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]

theorem tripleSection_proj13 : sA y a ha ≫ p13 y = pullback.snd y y ≫ jA y a ha := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc,
      pullback.lift_fst, ← Category.assoc, pullback.condition, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, pullback.lift_snd,
      Category.comp_id]

theorem tripleSection_proj23 : sA y a ha ≫ p23 y = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

theorem isPullback_sA_fst : IsPullback (sA y a ha) (pullback.fst y y) (p12 y) (jA y a ha) := by
  have comm : sA y a ha ≫ p12 y = pullback.fst y y ≫ jA y a ha := tripleSection_proj12 y a ha
  have c1 : pullback.fst (p12 y) (jA y a ha) ≫ p12 y ≫ pullback.fst y y =
      pullback.snd (p12 y) (jA y a ha) ≫ y ≫ a := by
    rw [← Category.assoc, pullback.condition, Category.assoc, pullback.lift_fst]
  have c2 : pullback.fst (p12 y) (jA y a ha) ≫ p12 y ≫ pullback.snd y y =
      pullback.snd (p12 y) (jA y a ha) := by
    rw [← Category.assoc, pullback.condition, Category.assoc, pullback.lift_snd, Category.comp_id]
  have key : pullback.fst (p12 y) (jA y a ha) ≫ p23 y ≫ sA y a ha = pullback.fst (p12 y) (jA y a ha) := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        rw [reassoc_of% c2, c1]
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · simp only [Category.assoc, pullback.lift_snd]
  let e : pullback y y ≅ pullback (p12 y) (jA y a ha) :=
    { hom := pullback.lift (sA y a ha) (pullback.fst y y) comm
      inv := pullback.fst (p12 y) (jA y a ha) ≫ p23 y
      hom_inv_id := by rw [pullback.lift_fst_assoc, tripleSection_proj23]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst, key, Category.id_comp]
        · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_fst]
          exact c2 }
  exact IsPullback.of_iso_pullback ⟨comm⟩ e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

theorem isPullback_sA_snd : IsPullback (sA y a ha) (pullback.snd y y) (p13 y) (jA y a ha) := by
  have comm : sA y a ha ≫ p13 y = pullback.snd y y ≫ jA y a ha := tripleSection_proj13 y a ha
  have c1 : pullback.fst (p13 y) (jA y a ha) ≫ p12 y ≫ pullback.fst y y =
      pullback.snd (p13 y) (jA y a ha) ≫ y ≫ a := by
    have := pullback.condition (f := p13 y) (g := jA y a ha)
    have h2 := congrArg (· ≫ pullback.fst y y) this
    simp only [Category.assoc, pullback.lift_fst] at h2
    exact h2
  have c2 : pullback.fst (p13 y) (jA y a ha) ≫ pullback.snd (pullback.fst y y ≫ y) y =
      pullback.snd (p13 y) (jA y a ha) := by
    have := pullback.condition (f := p13 y) (g := jA y a ha)
    have h2 := congrArg (· ≫ pullback.snd y y) this
    simp only [Category.assoc, pullback.lift_snd, Category.comp_id] at h2
    exact h2

  have key : pullback.fst (p13 y) (jA y a ha) ≫ p23 y ≫ sA y a ha = pullback.fst (p13 y) (jA y a ha) := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]

        rw [← Category.assoc (pullback.snd y y) y a, ← pullback.condition (f := y) (g := y),
          pullback.condition_assoc, reassoc_of% c2]
        exact c1.symm
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · simp only [Category.assoc, pullback.lift_snd]
  let e : pullback y y ≅ pullback (p13 y) (jA y a ha) :=
    { hom := pullback.lift (sA y a ha) (pullback.snd y y) comm
      inv := pullback.fst (p13 y) (jA y a ha) ≫ p23 y
      hom_inv_id := by rw [pullback.lift_fst_assoc, tripleSection_proj23]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst, key, Category.id_comp]
        · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_snd]
          exact c2 }
  exact IsPullback.of_iso_pullback ⟨comm⟩ e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

theorem isOpenImmersion_pτ [IsOpenImmersion (γ ≫ pullback.fst (pullback.fst y y ≫ y) y)] : IsOpenImmersion (pτ y γ a ha) := by
  have h := (IsPullback.of_hasPullback γ (sA y a ha)).paste_vert (isPullback_sA_fst y a ha)
  rw [pτ_def, show cA y γ a ha ≫ pullback.fst y y = h.isoPullback.hom ≫ pullback.snd _ _ from
    (h.isoPullback_hom_snd).symm]
  infer_instance

theorem isOpenImmersion_pι [IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
    (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫ y) y)
    (by rw [Category.assoc]; exact pullback.condition))] : IsOpenImmersion (pι y γ a ha) := by
  have h := (IsPullback.of_hasPullback γ (sA y a ha)).paste_vert (isPullback_sA_snd y a ha)
  rw [pι_def, show cA y γ a ha ≫ pullback.snd y y = h.isoPullback.hom ≫ pullback.snd _ _ from
    (h.isoPullback_hom_snd).symm]
  infer_instance

end Data

section Glue

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y)
variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
variable [IsOpenImmersion (pτ y γ a ha)] [IsOpenImmersion (pι y γ a ha)]

omit [IsOpenImmersion (pτ y γ a ha)] [IsOpenImmersion (pι y γ a ha)] in
theorem pτ_y : pτ y γ a ha ≫ y = pι y γ a ha ≫ y := by
  simp only [pτ_def, pι_def, Category.assoc, pullback.condition]

abbrev Yg : Scheme.{u} := pushout (pτ y γ a ha) (pι y γ a ha)

abbrev yg : Yg y γ a ha ⟶ Spec (CommRingCat.of R) := pushout.desc y y (pτ_y y γ a ha)

abbrev τg : Y ⟶ Yg y γ a ha := pushout.inl (pτ y γ a ha) (pι y γ a ha)

abbrev ιg : Y ⟶ Yg y γ a ha := pushout.inr (pτ y γ a ha) (pι y γ a ha)

theorem translateChart_gluedStructureMap : τg y γ a ha ≫ yg y γ a ha = y := pushout.inl_desc _ _ (pτ_y y γ a ha)

theorem inclusionChart_gluedStructureMap : ιg y γ a ha ≫ yg y γ a ha = y := pushout.inr_desc _ _ (pτ_y y γ a ha)

scoped instance : IsOpenImmersion (τg y γ a ha) := isOpenImmersion_inl _ _

scoped instance : IsOpenImmersion (ιg y γ a ha) := isOpenImmersion_inr _ _

theorem isPullback_τg_ιg : IsPullback (pτ y γ a ha) (pι y γ a ha) (τg y γ a ha) (ιg y γ a ha) :=
  isPullback_inl_inr _ _

theorem cover (p : ↑(Yg y γ a ha)) :
    p ∈ Set.range (ιg y γ a ha).base ∨ p ∈ Set.range (τg y γ a ha).base :=
  (inl_or_inr (pτ y γ a ha) (pι y γ a ha) p).symm

theorem of_openCover_gluedStructureMap (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    (h0 : P (pτ y γ a ha ≫ y)) (h1 : P y) : P (yg y γ a ha) := by
  apply IsZariskiLocalAtSource.of_openCover
    (Scheme.IsLocallyDirected.openCover (span (pτ y γ a ha) (pι y γ a ha)))
  intro i
  obtain - | i := i
  · simp only [Scheme.IsLocallyDirected.openCover_f]
    rw [← colimit.w (span (pτ y γ a ha) (pι y γ a ha)) WalkingSpan.Hom.fst]
    change P ((pτ y γ a ha ≫ τg y γ a ha) ≫ yg y γ a ha)
    rw [Category.assoc, translateChart_gluedStructureMap]
    exact h0
  · cases i with
    | left =>
      simp only [Scheme.IsLocallyDirected.openCover_f]
      change P (τg y γ a ha ≫ yg y γ a ha)
      rw [translateChart_gluedStructureMap]; exact h1
    | right =>
      simp only [Scheme.IsLocallyDirected.openCover_f]
      change P (ιg y γ a ha ≫ yg y γ a ha)
      rw [inclusionChart_gluedStructureMap]; exact h1

theorem locallyOfFiniteType_gluedStructureMap [LocallyOfFiniteType y] : LocallyOfFiniteType (yg y γ a ha) :=
  of_openCover_gluedStructureMap y γ a ha @LocallyOfFiniteType inferInstance inferInstance

theorem smooth_gluedStructureMap [Smooth y] : Smooth (yg y γ a ha) :=
  of_openCover_gluedStructureMap y γ a ha @Smooth inferInstance inferInstance

theorem quasiCompact_gluedStructureMap [QuasiCompact y] : QuasiCompact (yg y γ a ha) := by
  haveI : CompactSpace Y := (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mp ‹QuasiCompact y›
  refine (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr ⟨?_⟩
  have h : (Set.univ : Set ↑(Yg y γ a ha)) =
      Set.range (ιg y γ a ha).base ∪ Set.range (τg y γ a ha).base := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, true_iff]
    exact cover y γ a ha p
  rw [h]
  exact (isCompact_range (ιg y γ a ha).base.hom.continuous).union
    (isCompact_range (τg y γ a ha).base.hom.continuous)

end Glue

section Separated

theorem range_comp_of_surjective {X₁ X₂ X₃ : Scheme.{u}} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hf : Function.Surjective f.base) : Set.range (f ≫ g).base = Set.range g.base := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f.base x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := hf w
    exact ⟨x, Scheme.Hom.comp_apply _ _ _⟩

theorem isClosed_preimage_range_diagonal {S Y' Y₁ Y₂ P : Scheme.{u}} (y' : Y' ⟶ S)
    (i₁ : Y₁ ⟶ Y') (i₂ : Y₂ ⟶ Y') [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (y₁ : Y₁ ⟶ S) (y₂ : Y₂ ⟶ S) (h₁ : y₁ = i₁ ≫ y') (h₂ : y₂ = i₂ ≫ y')
    (u : P ⟶ Y₁) (v : P ⟶ Y₂) (hP : IsPullback u v i₁ i₂) (huv : u ≫ y₁ = v ≫ y₂)
    (hc : IsClosed (Set.range (pullback.lift u v huv).base)) :
    IsClosed ((pullback.map y₁ y₂ y' y' i₁ i₂ (𝟙 S) (by rw [Category.comp_id, h₁])
      (by rw [Category.comp_id, h₂])).base ⁻¹' Set.range (pullback.diagonal y').base) := by
  subst h₁ h₂
  rw [← Scheme.Pullback.range_snd]
  set e := pullbackDiagonalMapIdIso i₁ i₂ y'
  have h1 : e.inv ≫ pullback.snd _ _ = pullback.lift (pullback.fst i₁ i₂) (pullback.snd i₁ i₂)
      (by rw [← Category.assoc, pullback.condition, Category.assoc]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullbackDiagonalMapIdIso_inv_snd_fst]
    · rw [Category.assoc, pullback.lift_snd, pullbackDiagonalMapIdIso_inv_snd_snd]
  have h2 : hP.isoPullback.hom ≫ pullback.lift (pullback.fst i₁ i₂) (pullback.snd i₁ i₂)
      (by rw [← Category.assoc, pullback.condition, Category.assoc]) = pullback.lift u v huv := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, IsPullback.isoPullback_hom_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, IsPullback.isoPullback_hom_snd]
  have h3 : Set.range (pullback.snd (pullback.diagonal y') (pullback.map (i₁ ≫ y') (i₂ ≫ y') y' y' i₁ i₂
      (𝟙 S) (by rw [Category.comp_id]) (by rw [Category.comp_id]))).base =
      Set.range (pullback.lift u v huv).base := by
    rw [← h2, ← h1, range_comp_of_surjective _ _ hP.isoPullback.hom.surjective,
      range_comp_of_surjective _ _ e.inv.surjective]
  rw [h3]
  exact hc

theorem exists_open_subset_compl {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (φ : A → B)
    (hφ : IsOpenMap φ) (D : Set B) (hD : IsClosed (φ ⁻¹' D)) (q : B) (hq : q ∈ Set.range φ)
    (hqD : q ∉ D) : ∃ O : Set B, O ⊆ Dᶜ ∧ IsOpen O ∧ q ∈ O := by
  obtain ⟨z, rfl⟩ := hq
  refine ⟨φ '' (φ ⁻¹' D)ᶜ, ?_, hφ _ hD.isOpen_compl, ⟨z, hqD, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hw

theorem isClosed_range_diagonal_of_two_charts {S Y' Y₁ Y₂ : Scheme.{u}} (y' : Y' ⟶ S)
    (i₁ : Y₁ ⟶ Y') (i₂ : Y₂ ⟶ Y') [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (y₁ : Y₁ ⟶ S) (y₂ : Y₂ ⟶ S) (e₁ : y₁ = i₁ ≫ y') (e₂ : y₂ = i₂ ≫ y')
    (hcov : ∀ p : Y', p ∈ Set.range i₁.base ∨ p ∈ Set.range i₂.base)
    (H₁₁ : IsClosed ((pullback.map y₁ y₁ y' y' i₁ i₁ (𝟙 S) (by rw [Category.comp_id, e₁])
      (by rw [Category.comp_id, e₁])).base ⁻¹' Set.range (pullback.diagonal y').base))
    (H₁₂ : IsClosed ((pullback.map y₁ y₂ y' y' i₁ i₂ (𝟙 S) (by rw [Category.comp_id, e₁])
      (by rw [Category.comp_id, e₂])).base ⁻¹' Set.range (pullback.diagonal y').base))
    (H₂₁ : IsClosed ((pullback.map y₂ y₁ y' y' i₂ i₁ (𝟙 S) (by rw [Category.comp_id, e₂])
      (by rw [Category.comp_id, e₁])).base ⁻¹' Set.range (pullback.diagonal y').base))
    (H₂₂ : IsClosed ((pullback.map y₂ y₂ y' y' i₂ i₂ (𝟙 S) (by rw [Category.comp_id, e₂])
      (by rw [Category.comp_id, e₂])).base ⁻¹' Set.range (pullback.diagonal y').base)) :
    IsClosed (Set.range (pullback.diagonal y').base) := by
  subst e₁ e₂
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro q hq
  rw [Set.mem_compl_iff] at hq

  have key : ∀ {Y₃ Y₄ : Scheme.{u}} (i₃ : Y₃ ⟶ Y') (i₄ : Y₄ ⟶ Y') [IsOpenImmersion i₃] [IsOpenImmersion i₄],
      IsClosed ((pullback.map (i₃ ≫ y') (i₄ ≫ y') y' y' i₃ i₄ (𝟙 S) (by rw [Category.comp_id])
        (by rw [Category.comp_id])).base ⁻¹' Set.range (pullback.diagonal y').base) →
      (pullback.fst y' y').base q ∈ Set.range i₃.base → (pullback.snd y' y').base q ∈ Set.range i₄.base →
      ∃ O : Set ↑(pullback y' y'), O ⊆ (Set.range (pullback.diagonal y').base)ᶜ ∧ IsOpen O ∧ q ∈ O := by
    intro Y₃ Y₄ i₃ i₄ _ _ H h₃ h₄
    refine exists_open_subset_compl _ (Scheme.Hom.isOpenEmbedding _).isOpenMap _ H q ?_ hq
    rw [Scheme.Pullback.range_map]
    exact ⟨h₃, h₄⟩
  rcases hcov ((pullback.fst y' y').base q) with h₃ | h₃ <;>
    rcases hcov ((pullback.snd y' y').base q) with h₄ | h₄
  · exact key i₁ i₁ H₁₁ h₃ h₄
  · exact key i₁ i₂ H₁₂ h₃ h₄
  · exact key i₂ i₁ H₂₁ h₃ h₄
  · exact key i₂ i₂ H₂₂ h₃ h₄

end Separated

section SeparatedGlue

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y)
variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
variable [IsOpenImmersion (pτ y γ a ha)] [IsOpenImmersion (pι y γ a ha)]

theorem isSeparated_gluedStructureMap [IsClosedImmersion γ] [IsSeparated y] : IsSeparated (yg y γ a ha) := by
  have hcov : ∀ p : ↑(Yg y γ a ha), p ∈ Set.range (τg y γ a ha).base ∨ p ∈ Set.range (ιg y γ a ha).base :=
    fun p => (cover y γ a ha p).symm

  have hdiag : IsClosed (Set.range (pullback.lift (𝟙 Y) (𝟙 Y) rfl : Y ⟶ pullback y y).base) :=
    (pullback.diagonal y).isClosedEmbedding.isClosed_range
  have hpb := isPullback_τg_ιg y γ a ha

  have hlift : pullback.lift (pτ y γ a ha) (pι y γ a ha) (pτ_y y γ a ha) = cA y γ a ha := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pτ_def]
    · rw [pullback.lift_snd, pι_def]
  have hc12 : IsClosed (Set.range (pullback.lift (pτ y γ a ha) (pι y γ a ha) (pτ_y y γ a ha)).base) := by
    rw [hlift]
    exact (cA y γ a ha).isClosedEmbedding.isClosed_range
  have hlift' : pullback.lift (pι y γ a ha) (pτ y γ a ha) (pτ_y y γ a ha).symm =
      cA y γ a ha ≫ (pullbackSymmetry y y).hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSymmetry_hom_comp_fst, pι_def]
    · rw [pullback.lift_snd, Category.assoc, pullbackSymmetry_hom_comp_snd, pτ_def]
  have hc21 : IsClosed (Set.range (pullback.lift (pι y γ a ha) (pτ y γ a ha) (pτ_y y γ a ha).symm).base) := by
    rw [hlift']
    exact (cA y γ a ha ≫ (pullbackSymmetry y y).hom).isClosedEmbedding.isClosed_range
  refine ⟨IsClosedImmersion.of_isPreimmersion _ (isClosed_range_diagonal_of_two_charts (yg y γ a ha)
    (τg y γ a ha) (ιg y γ a ha) y y (translateChart_gluedStructureMap y γ a ha).symm (inclusionChart_gluedStructureMap y γ a ha).symm hcov ?_ ?_ ?_ ?_)⟩
  · exact isClosed_preimage_range_diagonal (yg y γ a ha) (τg y γ a ha) (τg y γ a ha) y y
      (translateChart_gluedStructureMap y γ a ha).symm (translateChart_gluedStructureMap y γ a ha).symm (𝟙 Y) (𝟙 Y) (IsKernelPair.id_of_mono _) rfl hdiag
  · exact isClosed_preimage_range_diagonal (yg y γ a ha) (τg y γ a ha) (ιg y γ a ha) y y
      (translateChart_gluedStructureMap y γ a ha).symm (inclusionChart_gluedStructureMap y γ a ha).symm _ _ hpb (pτ_y y γ a ha) hc12
  · exact isClosed_preimage_range_diagonal (yg y γ a ha) (ιg y γ a ha) (τg y γ a ha) y y
      (inclusionChart_gluedStructureMap y γ a ha).symm (translateChart_gluedStructureMap y γ a ha).symm _ _ hpb.flip (pτ_y y γ a ha).symm hc21
  · exact isClosed_preimage_range_diagonal (yg y γ a ha) (ιg y γ a ha) (ιg y γ a ha) y y
      (inclusionChart_gluedStructureMap y γ a ha).symm (inclusionChart_gluedStructureMap y γ a ha).symm (𝟙 Y) (𝟙 Y) (IsKernelPair.id_of_mono _) rfl hdiag

end SeparatedGlue

section Points

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
variable {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y)
variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

abbrev auxiliaryConstruction₅ : (U : Scheme.{u}) ⟶ Y3 y :=
  pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.1 m.2.symm

variable (g₀ : (U : Scheme.{u}) ⟶ G) (hg₀ : g₀ ≫ γ = auxiliaryConstruction₅ y U m)

def mkΓa {T : Scheme.{u}} (x : T ⟶ Y) (w : T ⟶ (U : Scheme.{u}))
    (h1 : w ≫ U.ι ≫ pullback.fst y y = x ≫ y ≫ a) (h2 : w ≫ U.ι ≫ pullback.snd y y = x) :
    T ⟶ Ga y γ a ha :=
  pullback.lift (w ≫ g₀)
    (pullback.lift (f := y) (g := y) x (w ≫ m.1)
      (by rw [Category.assoc, m.2, ← h2, Category.assoc, Category.assoc, pullback.condition]))
    (by
      rw [Category.assoc, hg₀]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
          exact h1
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst]
          exact h2
      · simp only [Category.assoc, pullback.lift_snd])

theorem mkΓa_pτ {T : Scheme.{u}} (x : T ⟶ Y) (w : T ⟶ (U : Scheme.{u}))
    (h1 : w ≫ U.ι ≫ pullback.fst y y = x ≫ y ≫ a) (h2 : w ≫ U.ι ≫ pullback.snd y y = x) :
    mkΓa y U m γ a ha g₀ hg₀ x w h1 h2 ≫ pτ y γ a ha = x := by
  rw [pτ_def, mkΓa, pullback.lift_snd_assoc, pullback.lift_fst]

theorem mkΓa_pι {T : Scheme.{u}} (x : T ⟶ Y) (w : T ⟶ (U : Scheme.{u}))
    (h1 : w ≫ U.ι ≫ pullback.fst y y = x ≫ y ≫ a) (h2 : w ≫ U.ι ≫ pullback.snd y y = x) :
    mkΓa y U m γ a ha g₀ hg₀ x w h1 h2 ≫ pι y γ a ha = w ≫ m.1 := by
  rw [pι_def, mkΓa, pullback.lift_snd_assoc, pullback.lift_snd]

include hg₀ in

theorem translate [IsOpenImmersion (pτ y γ a ha)] [IsOpenImmersion (pι y γ a ha)]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t y)
    (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y))
    (hw₁ : w.1 ≫ U.ι ≫ pullback.fst y y = t ≫ a) (hw₂ : w.1 ≫ U.ι ≫ pullback.snd y y = x.1) :
    x.1 ≫ τg y γ a ha = w.1 ≫ m.1 ≫ ιg y γ a ha := by
  have h1 : w.1 ≫ U.ι ≫ pullback.fst y y = x.1 ≫ y ≫ a := by rw [hw₁, reassoc_of% x.2]
  rw [← mkΓa_pτ y U m γ a ha g₀ hg₀ x.1 w.1 h1 hw₂, Category.assoc, pushout.condition, ← Category.assoc,
    mkΓa_pι, Category.assoc]

include hg₀ in

theorem exists_pτ_eq_and_exists_pι_eq [IsSeparated y] (u : ↑(U : Scheme.{u}))
    (hu : (U.ι ≫ pullback.fst y y).base u ∈ Set.range a.base) :
    (∃ g : ↑(Ga y γ a ha), (pτ y γ a ha).base g = (U.ι ≫ pullback.snd y y).base u) ∧
      (∃ g : ↑(Ga y γ a ha), (pι y γ a ha).base g = m.1.base u) := by

  haveI : IsClosedImmersion (a ≫ y) := by rw [ha]; infer_instance
  haveI : IsClosedImmersion a := IsClosedImmersion.of_comp a y

  set w : Spec ((U : Scheme.{u}).residueField u) ⟶ (U : Scheme.{u}) := (U : Scheme.{u}).fromSpecResidueField u
  have hrange : Set.range (w ≫ U.ι ≫ pullback.fst y y).base ⊆ Set.range a.base := by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hu
  obtain ⟨α, hα⟩ := exists_lift_of_isClosedImmersion (w ≫ U.ι ≫ pullback.fst y y) a hrange
  have h1 : w ≫ U.ι ≫ pullback.fst y y = (w ≫ U.ι ≫ pullback.snd y y) ≫ y ≫ a := by
    have hα' : α = (w ≫ U.ι ≫ pullback.snd y y) ≫ y := by
      rw [← Category.comp_id α, ← ha, ← Category.assoc, hα, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, pullback.condition]
    rw [← hα, hα', Category.assoc]
  set z := mkΓa y U m γ a ha g₀ hg₀ _ w h1 rfl
  refine ⟨⟨z.base (IsLocalRing.closedPoint _), ?_⟩, ⟨z.base (IsLocalRing.closedPoint _), ?_⟩⟩
  · rw [← Scheme.Hom.comp_apply, mkΓa_pτ, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  · rw [← Scheme.Hom.comp_apply, mkΓa_pι, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

include hg₀ in

theorem preimage_leftSlice_subset_range_proj [IsSeparated y] :
    (jA y a ha).base ⁻¹' (U : Set ↑(pullback y y)) ⊆ Set.range (pτ y γ a ha).base := by
  intro b hb
  have hu : (U.ι ≫ pullback.fst y y).base (⟨(jA y a ha).base b, hb⟩ : ↑(U : Scheme.{u})) ∈ Set.range a.base := by
    refine ⟨y.base b, ?_⟩
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    change (y ≫ a).base b = (pullback.fst y y).base ((jA y a ha).base b)
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  obtain ⟨⟨g, hg⟩, -⟩ := exists_pτ_eq_and_exists_pι_eq y U m γ a ha g₀ hg₀ _ hu
  refine ⟨g, ?_⟩
  rw [hg, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  change (pullback.snd y y).base ((jA y a ha).base b) = b
  rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
  rfl

include hg₀ in

theorem preimage_leftSlice_range_subset_range_proj [IsSeparated y] :
    (jA y a ha).base ⁻¹' Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
      ((Category.assoc _ _ _).trans m.2.symm)).base ⊆ Set.range (pι y γ a ha).base := by
  rintro c ⟨u, hu⟩
  have hu' : (U.ι ≫ pullback.fst y y).base u ∈ Set.range a.base := by
    refine ⟨y.base c, ?_⟩
    rw [← pullback.lift_fst (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1 ((Category.assoc _ _ _).trans m.2.symm),
      Scheme.Hom.comp_apply, hu]
    change (y ≫ a).base c = (pullback.fst y y).base ((jA y a ha).base c)
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  obtain ⟨-, ⟨g, hg⟩⟩ := exists_pτ_eq_and_exists_pι_eq y U m γ a ha g₀ hg₀ _ hu'
  refine ⟨g, ?_⟩
  rw [hg, ← pullback.lift_snd (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1 ((Category.assoc _ _ _).trans m.2.symm),
    Scheme.Hom.comp_apply, hu, ← Scheme.Hom.comp_apply, pullback.lift_snd]
  rfl

end Points

section Density

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))

theorem mem_of_dense_fibre [TopologicalSpace.NoetherianSpace Y] (W : Set Y) (hW : IsOpen W)
    (s : Spec (CommRingCat.of R)) (hd : Dense ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' W))
    (x : Y) (hxs : y.base x = s) (hmax : ∀ x' : Y, x' ⤳ x → y.base x' = y.base x → x' = x) : x ∈ W := by
  set e := y.fiberι s with he
  have hemb : Topology.IsEmbedding e.base := e.isEmbedding
  have hrange : Set.range e.base = y.base ⁻¹' {s} := y.range_fiberι s
  obtain ⟨ξ, hξ⟩ : x ∈ Set.range e.base := by rw [hrange]; exact hxs
  haveI : TopologicalSpace.NoetherianSpace ↑(y.fiber s) := hemb.isInducing.noetherianSpace

  have hd' : Dense (e.base ⁻¹' W) := by
    rw [hemb.isInducing.dense_iff]
    intro ζ
    have hζ : e.base ζ ∈ y.base ⁻¹' {s} := hrange ▸ ⟨ζ, rfl⟩
    have h1 : (⟨e.base ζ, hζ⟩ : {b : ↑Y // y.base b = s}) ∈
        closure ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' W) := hd _
    rw [closure_subtype] at h1
    refine closure_mono ?_ h1
    rintro _ ⟨⟨b, hb⟩, hbW, rfl⟩
    obtain ⟨ζ', rfl⟩ : b ∈ Set.range e.base := by rw [hrange]; exact hb
    exact ⟨ζ', hbW, rfl⟩
  have hmax' : ∀ ξ' : ↑(y.fiber s), ξ' ⤳ ξ → ξ' = ξ := by
    intro ξ' hξ'
    apply hemb.injective
    rw [hξ]
    refine hmax _ (hξ ▸ hξ'.map e.base.hom.continuous) ?_
    have h1 : e.base ξ' ∈ y.base ⁻¹' {s} := hrange ▸ ⟨ξ', rfl⟩
    rw [h1, hxs]
  have := mem_of_dense_of_forall_specializes (e.base.hom.continuous.isOpen_preimage W hW) hd' ξ hmax'
  rwa [Set.mem_preimage, hξ] at this

variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

theorem dense_fibre_leftSlice [IsSeparated y] (S : Set ↑(pullback y y)) (s : Spec (CommRingCat.of R))
    (hS : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = a.base s} →
      ↑(pullback y y)) ⁻¹' S)) :
    Dense ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' ((jA y a ha).base ⁻¹' S)) := by

  haveI : IsClosedImmersion (jA y a ha ≫ pullback.snd y y) := by rw [pullback.lift_snd]; infer_instance
  haveI : IsClosedImmersion (jA y a ha) := IsClosedImmersion.of_comp (jA y a ha) (pullback.snd y y)
  have hainj : Function.Injective a.base := by
    intro s₁ s₂ h
    have := congrArg y.base h
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha] at this

  let φ : {b : ↑Y // y.base b = s} → {q : ↑(pullback y y) // (pullback.fst y y).base q = a.base s} :=
    fun b => ⟨(jA y a ha).base b.1, by rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply, b.2]⟩
  have hφc : Continuous φ := ((jA y a ha).base.hom.continuous.comp continuous_subtype_val).subtype_mk _
  have hφi : Topology.IsInducing φ := by
    refine Topology.IsInducing.of_comp hφc continuous_subtype_val ?_
    exact (jA y a ha).isClosedEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
  have hE : pullback.fst (pullback.fst y y) a = (pullback.fst (pullback.fst y y) a ≫ pullback.snd y y) ≫ jA y a ha := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.condition, Category.assoc, ← pullback.condition_assoc,
        reassoc_of% (pullback.condition (f := pullback.fst y y) (g := a)), reassoc_of% ha]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
  have hφs : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨z, hz⟩ : q ∈ Set.range (pullback.fst (pullback.fst y y) a).base := by
      rw [Scheme.Pullback.range_fst]; exact ⟨s, hq.symm⟩
    refine ⟨⟨(pullback.snd y y).base q, hainj ?_⟩, ?_⟩
    · change a.base (y.base ((pullback.snd y y).base q)) = a.base s
      congr 1
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hq, ← Scheme.Hom.comp_apply, ha]
      rfl
    · apply Subtype.ext
      change (jA y a ha).base ((pullback.snd y y).base q) = q
      conv_rhs => rw [← hz, hE]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz]
  have hpre : ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' ((jA y a ha).base ⁻¹' S)) =
      φ ⁻¹' ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = a.base s} → ↑(pullback y y)) ⁻¹' S) :=
    rfl
  rw [hpre, hφi.dense_iff]
  intro b
  rw [Set.image_preimage_eq _ hφs, hS.closure_eq]
  exact Set.mem_univ _

end Density

end GlueTranslateSeparated
p2m_reactivate "FermatProofs.NeronSeparatedTranslateGluing.GlueTranslateSeparated"

open GlueTranslateSeparated in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y) [IsClosedImmersion γ]
    (hγ : Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.1 m.2.symm).base ⊆
      Set.range γ.base)
    [IsOpenImmersion (γ ≫ pullback.fst (pullback.fst y y ≫ y) y)]
    [IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫ y) y)
        (by rw [Category.assoc]; exact pullback.condition))]
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _) :
    ∃ (Y' : Scheme.{u}) (y' : Y' ⟶ Spec (CommRingCat.of R)) (ι τ : SchemeHomOver y y'),
      Smooth y' ∧ IsSeparated y' ∧ LocallyOfFiniteType y' ∧ QuasiCompact y' ∧
      IsOpenImmersion ι.1 ∧ IsOpenImmersion τ.1 ∧
      (∀ p : Y', p ∈ Set.range ι.1.base ∨ p ∈ Set.range τ.1.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range τ.1.base) ∧
      IsPullback
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.fst y y)
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.snd y y)
        τ.1 ι.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t y)
          (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
        w.1 ≫ U.ι ≫ pullback.fst y y = t ≫ a → w.1 ≫ U.ι ≫ pullback.snd y y = x.1 →
        x.1 ≫ τ.1 = w.1 ≫ m.1 ≫ ι.1) := by

  haveI := isOpenImmersion_pτ y γ a ha
  haveI := isOpenImmersion_pι y γ a ha

  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  haveI : CompactSpace ↑Y := (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mp ‹QuasiCompact y›
  haveI : IsNoetherian Y := {}
  haveI : IsReduced (U : Scheme.{u}) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (U.ι ≫ pullback.fst y y ≫ y)
  obtain ⟨g₀, hg₀⟩ := exists_lift_of_isClosedImmersion (auxiliaryConstruction₅ y U m) γ hγ

  refine ⟨Yg y γ a ha, yg y γ a ha, ⟨ιg y γ a ha, inclusionChart_gluedStructureMap y γ a ha⟩, ⟨τg y γ a ha, translateChart_gluedStructureMap y γ a ha⟩,
    smooth_gluedStructureMap y γ a ha, isSeparated_gluedStructureMap y γ a ha, locallyOfFiniteType_gluedStructureMap y γ a ha, quasiCompact_gluedStructureMap y γ a ha,
    inferInstance, inferInstance, cover y γ a ha, ?_, ?_, isPullback_τg_ιg y γ a ha,
    fun t x w hw₁ hw₂ => translate y U m γ a ha g₀ hg₀ t x w hw₁ hw₂⟩
  ·
    intro p hp
    rcases cover y γ a ha p with h | ⟨x, rfl⟩
    · exact h
    have hxmax : ∀ x' : Y, x' ⤳ x → y.base x' = y.base x → x' = x := by
      intro x' h1 h2
      apply (τg y γ a ha).isOpenEmbedding.injective
      refine hp _ (h1.map (τg y γ a ha).base.hom.continuous) ?_
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, translateChart_gluedStructureMap]
      exact h2
    have hx : x ∈ Set.range (pτ y γ a ha).base :=
      mem_of_dense_fibre y _ (pτ y γ a ha).isOpenEmbedding.isOpen_range (y.base x)
        ((dense_fibre_leftSlice y a ha _ _ (hU₁ (a.base (y.base x)))).mono
          (Set.preimage_mono (preimage_leftSlice_subset_range_proj y U m γ a ha g₀ hg₀))) x rfl hxmax
    obtain ⟨g, rfl⟩ := hx
    refine ⟨(pι y γ a ha).base g, ?_⟩
    change (ιg y γ a ha).base ((pι y γ a ha).base g) = (τg y γ a ha).base ((pτ y γ a ha).base g)
    rw [← Scheme.Hom.comp_apply, ← pushout.condition, Scheme.Hom.comp_apply]
  ·
    intro p hp
    rcases cover y γ a ha p with ⟨z, rfl⟩ | h
    swap
    · exact h
    have hzmax : ∀ z' : Y, z' ⤳ z → y.base z' = y.base z → z' = z := by
      intro z' h1 h2
      apply (ιg y γ a ha).isOpenEmbedding.injective
      refine hp _ (h1.map (ιg y γ a ha).base.hom.continuous) ?_
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, inclusionChart_gluedStructureMap]
      exact h2
    have hz : z ∈ Set.range (pι y γ a ha).base :=
      mem_of_dense_fibre y _ (pι y γ a ha).isOpenEmbedding.isOpen_range (y.base z)
        ((dense_fibre_leftSlice y a ha _ _ (hΦ₁ (a.base (y.base z)))).mono
          (Set.preimage_mono (preimage_leftSlice_range_subset_range_proj y U m γ a ha g₀ hg₀))) z rfl hzmax
    obtain ⟨g, rfl⟩ := hz
    refine ⟨(pτ y γ a ha).base g, ?_⟩
    change (τg y γ a ha).base ((pτ y γ a ha).base g) = (ιg y γ a ha).base ((pι y γ a ha).base g)
    rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply]
end
end NeronSeparatedTranslateGluing
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_isSeparated_isOpenImmersion_isPullback_glue_translate_of_isClosedImmersion_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y) [IsClosedImmersion γ]
    (hγ : Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.1 m.2.symm).base ⊆
      Set.range γ.base)
    [IsOpenImmersion (γ ≫ pullback.fst (pullback.fst y y ≫ y) y)]
    [IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫ y) y)
        (by rw [Category.assoc]; exact pullback.condition))]
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _) :
    ∃ (Y' : Scheme.{u}) (y' : Y' ⟶ Spec (CommRingCat.of R)) (ι τ : SchemeHomOver y y'),
      Smooth y' ∧ IsSeparated y' ∧ LocallyOfFiniteType y' ∧ QuasiCompact y' ∧
      IsOpenImmersion ι.1 ∧ IsOpenImmersion τ.1 ∧
      (∀ p : Y', p ∈ Set.range ι.1.base ∨ p ∈ Set.range τ.1.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range τ.1.base) ∧
      IsPullback
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.fst y y)
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.snd y y)
        τ.1 ι.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t y)
          (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
        w.1 ≫ U.ι ≫ pullback.fst y y = t ≫ a → w.1 ≫ U.ι ≫ pullback.snd y y = x.1 →
        x.1 ≫ τ.1 = w.1 ≫ m.1 ≫ ι.1) := by p2m_exact_reverting @_root_.FermatProofs.NeronSeparatedTranslateGluing.solution
end
section
namespace FermatProofs.NeronTranslateGluingBaseChange

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GlueTranslateStep

section General

theorem exists_lift_of_isClosedImmersion {D G Z : Scheme.{u}} [IsReduced D] (f : D ⟶ Z) (γ : G ⟶ Z)
    [IsClosedImmersion γ] (h : Set.range f.base ⊆ Set.range γ.base) : ∃ g : D ⟶ G, g ≫ γ = f := by
  haveI : Surjective (pullback.fst f γ) := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst, Set.eq_univ_iff_forall]
    intro d
    exact h ⟨d, rfl⟩⟩
  haveI : IsIso (pullback.fst f γ) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.fst f γ) ≫ pullback.snd f γ, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem specMap_apply_ne_closedPoint {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsDomain B]
    [IsLocalRing B] [Ring.DimensionLEOne B] (hA : IsLocalRing.maximalIdeal A ≠ ⊥) (f : A →+* B)
    (hf : Function.Injective f) (p : ↥(Spec (CommRingCat.of B))) (hp : p ≠ IsLocalRing.closedPoint B) :
    (Spec.map (CommRingCat.ofHom f)).base p ≠ IsLocalRing.closedPoint A := by
  have hbot : p.asIdeal = ⊥ := by
    by_contra h
    exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal p.isPrime h)))
  intro h
  have h' : (PrimeSpectrum.comap f p).asIdeal = IsLocalRing.maximalIdeal A := by
    have := congrArg PrimeSpectrum.asIdeal h
    simp at this
    exact this
  rw [PrimeSpectrum.comap_asIdeal, hbot, Ideal.comap_bot_of_injective f hf] at h'
  exact hA h'.symm

theorem dense_of_forall_dense_fibre {X Z : Type*} [TopologicalSpace X] (p : X → Z) (S : Set X)
    (h : ∀ z : Z, Dense ((Subtype.val : {x : X // p x = z} → X) ⁻¹' S)) : Dense S := by
  intro x
  have hx : (⟨x, rfl⟩ : {x' : X // p x' = p x}) ∈
      closure ((Subtype.val : {x' : X // p x' = p x} → X) ⁻¹' S) := h (p x) ⟨x, rfl⟩
  rw [closure_subtype] at hx
  exact closure_mono (Set.image_preimage_subset _ _) hx

theorem maximal_fst_of_maximal {X S Z : Scheme.{u}} (f : X ⟶ S) (g : Z ⟶ S) (p : ↑(pullback f g))
    (hp : ∀ p' : ↑(pullback f g), p' ⤳ p → (pullback.snd f g).base p' = (pullback.snd f g).base p → p' = p) :
    ∀ x' : X, x' ⤳ (pullback.fst f g).base p → f.base x' = f.base ((pullback.fst f g).base p) →
      x' = (pullback.fst f g).base p := by
  obtain ⟨z, hz⟩ : ∃ z, (pullback.snd f g).base p = z := ⟨_, rfl⟩
  obtain ⟨φ, sq, hφ⟩ : ∃ φ : (pullback.snd f g).fiber z ⟶ f.fiber (g.base z),
      IsPullback φ ((pullback.snd f g).fiberToSpecResidueField z) (f.fiberToSpecResidueField (g.base z))
        (Spec.map (g.residueFieldMap z)) ∧
      φ ≫ f.fiberι (g.base z) = (pullback.snd f g).fiberι z ≫ pullback.fst f g :=
    ⟨_, isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) z,
      pullback.lift_fst _ _ _⟩
  let e₂ := (pullback.snd f g).fiberι z
  let e₁ := f.fiberι (g.base z)
  obtain ⟨ζ, hζ⟩ : p ∈ Set.range e₂.base := by
    rw [Scheme.Hom.range_fiberι]; exact hz
  haveI : Flat (Spec.map (g.residueFieldMap z)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    letI := (g.residueFieldMap z).hom.toAlgebra
    exact Module.Flat.of_free
  haveI : Flat φ := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have hφp : e₁.base (φ.base ζ) = (pullback.fst f g).base p := by
    rw [← Scheme.Hom.comp_apply]
    change (φ ≫ f.fiberι (g.base z)).base ζ = _
    rw [hφ, Scheme.Hom.comp_apply]
    exact congrArg _ hζ
  intro x' hx' hfx'
  obtain ⟨ξ', rfl⟩ : x' ∈ Set.range e₁.base := by
    rw [Scheme.Hom.range_fiberι]
    show f.base x' = g.base z
    rw [hfx', ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hz]
  have h1 : ξ' ⤳ φ.base ζ := by
    apply (e₁.isEmbedding.isInducing.specializes_iff).mp
    rw [hφp]
    exact hx'
  obtain ⟨ζ', hζ', hζ'ξ⟩ := Flat.generalizingMap φ h1
  have hζ'ζ : ζ' = ζ := by
    apply e₂.isEmbedding.injective
    rw [hζ]
    refine hp _ ?_ ?_
    · have := hζ'.map e₂.continuous
      rwa [hζ] at this
    · have : e₂.base ζ' ∈ (pullback.snd f g).base ⁻¹' {z} := by
        rw [← Scheme.Hom.range_fiberι]; exact ⟨ζ', rfl⟩
      rw [hz]; exact this
  rw [hζ'ζ] at hζ'ξ
  rw [← hζ'ξ, hφp]

end General

section StrictLaw

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

structure Strict : Prop where
  hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y)))
  hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y)))
  hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm))
  hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base))
  hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base))
  hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition])))
  hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base))
  hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base))
  hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of A))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1

def jA (a : Spec (CommRingCat.of A) ⟶ Y) (ha : a ≫ y = 𝟙 _) : Y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (y ≫ a) (𝟙 Y) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem jA_fst (a : Spec (CommRingCat.of A) ⟶ Y) (ha : a ≫ y = 𝟙 _) : jA y a ha ≫ pullback.fst y y = y ≫ a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem jA_snd (a : Spec (CommRingCat.of A) ⟶ Y) (ha : a ≫ y = 𝟙 _) : jA y a ha ≫ pullback.snd y y = 𝟙 Y :=
  pullback.lift_snd _ _ _

theorem dense_preimage_sectionSlice (a : Spec (CommRingCat.of A) ⟶ Y) (ha : a ≫ y = 𝟙 _) (S : Set ↑(pullback y y))
    (hS : ∀ x : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
      ↑(pullback y y)) ⁻¹' S)) :
    Dense ((jA y a ha).base ⁻¹' S) := by
  have hainj : Function.Injective a.base := by
    intro s₁ s₂ h
    have := congrArg y.base h
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha] at this
  refine dense_of_forall_dense_fibre y.base _ fun s => ?_

  let φ : {b : ↑Y // y.base b = s} → {q : ↑(pullback y y) // (pullback.fst y y).base q = a.base s} :=
    fun b => ⟨(jA y a ha).base b.1, by rw [← Scheme.Hom.comp_apply, jA_fst, Scheme.Hom.comp_apply, b.2]⟩
  have hφc : Continuous φ := ((jA y a ha).base.hom.continuous.comp continuous_subtype_val).subtype_mk _
  have hji : Topology.IsInducing (jA y a ha).base := by
    refine Topology.IsInducing.of_comp (jA y a ha).continuous (pullback.snd y y).continuous ?_
    have : (pullback.snd y y).base ∘ (jA y a ha).base = id := by
      funext b
      change ((jA y a ha) ≫ pullback.snd y y).base b = b
      rw [jA_snd]; rfl
    rw [this]; exact Topology.IsInducing.id
  have hφi : Topology.IsInducing φ := by
    refine Topology.IsInducing.of_comp hφc continuous_subtype_val ?_
    exact hji.comp Topology.IsInducing.subtypeVal
  have hE : pullback.fst (pullback.fst y y) a =
      (pullback.fst (pullback.fst y y) a ≫ pullback.snd y y) ≫ jA y a ha := by
    apply pullback.hom_ext
    · rw [Category.assoc, jA_fst, pullback.condition, Category.assoc, ← pullback.condition_assoc,
        reassoc_of% (pullback.condition (f := pullback.fst y y) (g := a)), reassoc_of% ha]
    · rw [Category.assoc, jA_snd, Category.comp_id]
  have hφs : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨z, hz⟩ : q ∈ Set.range (pullback.fst (pullback.fst y y) a).base := by
      rw [Scheme.Pullback.range_fst]; exact ⟨s, hq.symm⟩
    refine ⟨⟨(pullback.snd y y).base q, hainj ?_⟩, ?_⟩
    · change a.base (y.base ((pullback.snd y y).base q)) = a.base s
      congr 1
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hq, ← Scheme.Hom.comp_apply, ha]
      rfl
    · apply Subtype.ext
      change (jA y a ha).base ((pullback.snd y y).base q) = q
      conv_rhs => rw [← hz, hE]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz]
  have hpre : ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' ((jA y a ha).base ⁻¹' S)) =
      φ ⁻¹' ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = a.base s} → ↑(pullback y y)) ⁻¹' S) :=
    rfl
  rw [hpre, hφi.dense_iff]
  intro b
  rw [Set.image_preimage_eq _ hφs, (hS _).closure_eq]
  exact Set.mem_univ _

end StrictLaw

abbrev bS (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

structure Ctx : Type (u + 1) where
  R : Type u
  [cR : CommRing R]
  [domR : IsDomain R]
  [isDVRBase : IsDiscreteValuationRing R]
  Y : Scheme.{u}
  y : Y ⟶ Spec (CommRingCat.of R)
  [sm : Smooth y]
  [sep : IsSeparated y]
  [loft : LocallyOfFiniteType y]
  [qc : QuasiCompact y]
  U : (pullback y y).Opens
  m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y
  hS : Strict y U m
  hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U
  R' : Type u
  [cR' : CommRing R']
  [domR' : IsDomain R']
  [isDVRExt : IsDiscreteValuationRing R']
  [alg' : Algebra R R']
  [ff' : Module.FaithfullyFlat R R']
  Y' : Scheme.{u}
  y' : Y' ⟶ Spec (CommRingCat.of R')
  [sm' : Smooth y']
  [sep' : IsSeparated y']
  [loft' : LocallyOfFiniteType y']
  [qc' : QuasiCompact y']
  ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y'
  [oi : IsOpenImmersion ι.1]
  hgen : ∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base
  hmax : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base
  U' : (pullback y' y').Opens
  m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'
  hS' : Strict y' U' m'
  hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫ pullback.fst y y ≫ y))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
      a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
      ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
        w'.1 ≫ m'.1 =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) c).1 ≫ ι.1
  R'' : Type u
  [cR'' : CommRing R'']
  [domR'' : IsDomain R'']
  [isDVRSecondExt : IsDiscreteValuationRing R'']
  [alg'' : Algebra R' R'']
  [ff'' : Module.FaithfullyFlat R' R'']
  [algR'' : Algebra R R'']
  [tower : IsScalarTower R R' R'']
  a : Spec (CommRingCat.of R'') ⟶ Y
  ha : a ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R R''))

namespace Ctx

variable (C : Ctx.{u})

scoped instance : CommRing C.R := C.cR
scoped instance : IsDomain C.R := C.domR
scoped instance : IsDiscreteValuationRing C.R := C.isDVRBase
scoped instance : Smooth C.y := C.sm
scoped instance : IsSeparated C.y := C.sep
scoped instance : LocallyOfFiniteType C.y := C.loft
scoped instance : QuasiCompact C.y := C.qc
scoped instance : CommRing C.R' := C.cR'
scoped instance : IsDomain C.R' := C.domR'
scoped instance : IsDiscreteValuationRing C.R' := C.isDVRExt
scoped instance : Algebra C.R C.R' := C.alg'
scoped instance : Module.FaithfullyFlat C.R C.R' := C.ff'
scoped instance : Smooth C.y' := C.sm'
scoped instance : IsSeparated C.y' := C.sep'
scoped instance : LocallyOfFiniteType C.y' := C.loft'
scoped instance : QuasiCompact C.y' := C.qc'
scoped instance : IsOpenImmersion C.ι.1 := C.oi
scoped instance : CommRing C.R'' := C.cR''
scoped instance : IsDomain C.R'' := C.domR''
scoped instance : IsDiscreteValuationRing C.R'' := C.isDVRSecondExt
scoped instance : Algebra C.R' C.R'' := C.alg''
scoped instance : Module.FaithfullyFlat C.R' C.R'' := C.ff''
scoped instance : Algebra C.R C.R'' := C.algR''
scoped instance : IsScalarTower C.R C.R' C.R'' := C.tower

abbrev s' : Spec (CommRingCat.of C.R') ⟶ Spec (CommRingCat.of C.R) := bS C.R C.R'

abbrev s'' : Spec (CommRingCat.of C.R'') ⟶ Spec (CommRingCat.of C.R) := bS C.R C.R''

abbrev t : Spec (CommRingCat.of C.R'') ⟶ Spec (CommRingCat.of C.R') := bS C.R' C.R''

theorem t_s' : C.t ≫ C.s' = C.s'' := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem t_ne (s : ↥(Spec (CommRingCat.of C.R''))) (hs : s ≠ IsLocalRing.closedPoint C.R'') :
    C.t.base s ≠ IsLocalRing.closedPoint C.R' :=
  specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field C.R') _
    (FaithfulSMul.algebraMap_injective C.R' C.R'') s hs

theorem s'_ne (s : ↥(Spec (CommRingCat.of C.R'))) (hs : s ≠ IsLocalRing.closedPoint C.R') :
    C.s'.base s ≠ IsLocalRing.closedPoint C.R :=
  specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field C.R) _
    (FaithfulSMul.algebraMap_injective C.R C.R') s hs

abbrev Y1 : Scheme.{u} := pullback C.y C.s'

abbrev Y2 : Scheme.{u} := pullback C.y C.s''

abbrev Yp : Scheme.{u} := pullback C.y' C.t

abbrev yp : C.Yp ⟶ Spec (CommRingCat.of C.R'') := pullback.snd C.y' C.t

abbrev π : C.Yp ⟶ C.Y' := pullback.fst C.y' C.t

scoped instance : Smooth C.yp := MorphismProperty.pullback_snd (P := @Smooth) _ _ inferInstance
scoped instance : IsSeparated C.yp := MorphismProperty.pullback_snd (P := @IsSeparated) _ _ inferInstance
scoped instance : LocallyOfFiniteType C.yp := MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
scoped instance : QuasiCompact C.yp := MorphismProperty.pullback_snd (P := @QuasiCompact) _ _ inferInstance

def k₁ : C.Y2 ⟶ C.Y1 :=
  pullback.lift (pullback.fst C.y C.s'') (pullback.snd C.y C.s'' ≫ C.t)
    (by rw [Category.assoc, C.t_s']; exact pullback.condition)

@[reassoc (attr := simp)]
theorem k₁_fst : C.k₁ ≫ pullback.fst C.y C.s' = pullback.fst C.y C.s'' := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem k₁_snd : C.k₁ ≫ pullback.snd C.y C.s' = pullback.snd C.y C.s'' ≫ C.t := pullback.lift_snd _ _ _

theorem isPullback_k₁ : IsPullback C.k₁ (pullback.snd C.y C.s'') (pullback.snd C.y C.s') C.t := by
  refine IsPullback.of_right ?_ C.k₁_snd (IsPullback.of_hasPullback C.y C.s')
  rw [k₁_fst, t_s']
  exact IsPullback.of_hasPullback _ _

def k : C.Y2 ⟶ C.Yp :=
  pullback.lift (C.k₁ ≫ C.ι.1) (pullback.snd C.y C.s'') (by rw [Category.assoc, C.ι.2, k₁_snd])

@[reassoc (attr := simp)]
theorem k_π : C.k ≫ C.π = C.k₁ ≫ C.ι.1 := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comp_structureMap_eq_snd : C.k ≫ C.yp = pullback.snd C.y C.s'' := pullback.lift_snd _ _ _

theorem isPullback_k : IsPullback C.k C.k₁ C.π C.ι.1 := by
  refine IsPullback.of_right ?_ C.k_π (IsPullback.of_hasPullback C.y' C.t).flip
  rw [comp_structureMap_eq_snd, C.ι.2]
  exact C.isPullback_k₁.flip

scoped instance isOpenImmersion_k : IsOpenImmersion C.k :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) C.isPullback_k.flip C.oi

theorem mem_range_k (z : ↥C.Yp) (hz : C.π.base z ∈ Set.range C.ι.1.base) : z ∈ Set.range C.k.base := by
  obtain ⟨w, hw⟩ : z ∈ Set.range (pullback.fst C.π C.ι.1).base := by
    rw [Scheme.Pullback.range_fst]; exact hz
  refine ⟨C.isPullback_k.isoPullback.inv.base w, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  exact hw

def aa : Spec (CommRingCat.of C.R'') ⟶ C.Y2 :=
  pullback.lift C.a (𝟙 _) (by rw [C.ha, Category.id_comp])

@[reassoc (attr := simp)]
theorem pullbackComparison_fst : C.aa ≫ pullback.fst C.y C.s'' = C.a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pullbackComparison_snd : C.aa ≫ pullback.snd C.y C.s'' = 𝟙 _ := pullback.lift_snd _ _ _

def ap : Spec (CommRingCat.of C.R'') ⟶ C.Yp := C.aa ≫ C.k

theorem section_comp_structureMap_eq_id : C.ap ≫ C.yp = 𝟙 _ := by
  rw [ap, Category.assoc, comp_structureMap_eq_snd, pullbackComparison_snd]

abbrev y1 : C.Y1 ⟶ Spec (CommRingCat.of C.R') := pullback.snd C.y C.s'

def pi1 : pullback C.y1 C.y1 ⟶ pullback C.y C.y :=
  pullback.map _ _ _ _ (pullback.fst C.y C.s') (pullback.fst C.y C.s') C.s'
    pullback.condition.symm pullback.condition.symm

def ιι : pullback C.y1 C.y1 ⟶ pullback C.y' C.y' :=
  pullback.map _ _ _ _ C.ι.1 C.ι.1 (𝟙 _) (by rw [Category.comp_id, C.ι.2]) (by rw [Category.comp_id, C.ι.2])

@[reassoc]
theorem ιι_fst : C.ιι ≫ pullback.fst C.y' C.y' = pullback.fst C.y1 C.y1 ≫ C.ι.1 := pullback.lift_fst _ _ _

@[reassoc]
theorem ιι_snd : C.ιι ≫ pullback.snd C.y' C.y' = pullback.snd C.y1 C.y1 ≫ C.ι.1 := pullback.lift_snd _ _ _

theorem mem_U'_of_ne (q : ↥(pullback C.y' C.y'))
    (hq : (pullback.fst C.y' C.y' ≫ C.y').base q ≠ IsLocalRing.closedPoint C.R') : q ∈ C.U' := by
  have h1 : (pullback.fst C.y' C.y').base q ∈ Set.range C.ι.1.base :=
    C.hgen _ (by rw [← Scheme.Hom.comp_apply]; exact hq)
  have h2 : (pullback.snd C.y' C.y').base q ∈ Set.range C.ι.1.base :=
    C.hgen _ (by rw [← Scheme.Hom.comp_apply, ← pullback.condition]; exact hq)
  obtain ⟨q₁, rfl⟩ : q ∈ Set.range C.ιι.base := by
    rw [ιι, Scheme.Pullback.range_map]; exact ⟨h1, h2⟩
  have e2 : C.ιι ≫ pullback.fst C.y' C.y' ≫ C.y' = pullback.fst C.y1 C.y1 ≫ C.y1 := by
    rw [ιι, pullback.lift_fst_assoc, Category.assoc, C.ι.2]

  let U₁ : (pullback C.y1 C.y1).Opens := C.pi1 ⁻¹ᵁ C.U
  have hq₁ : q₁ ∈ U₁ := by
    change C.pi1.base q₁ ∈ C.U
    apply C.hUK
    have e1 : C.pi1 ≫ pullback.fst C.y C.y ≫ C.y = (pullback.fst C.y1 C.y1 ≫ C.y1) ≫ C.s' := by
      rw [pi1, pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc]
    rw [← Scheme.Hom.comp_apply, e1, Scheme.Hom.comp_apply]
    apply C.s'_ne
    rw [← e2, Scheme.Hom.comp_apply]
    exact hq

  let wU : (U₁ : Scheme.{u}) ⟶ C.U := C.pi1.resLE C.U U₁ le_rfl
  have hwU : wU ≫ C.U.ι = U₁.ι ≫ C.pi1 := Scheme.Hom.resLE_comp_ι _ _
  let t' : (U₁ : Scheme.{u}) ⟶ Spec (CommRingCat.of C.R') := U₁.ι ≫ pullback.fst C.y1 C.y1 ≫ C.y1
  have ht' : t' = U₁.ι ≫ pullback.snd C.y1 C.y1 ≫ C.y1 := by simp only [t', pullback.condition]
  have hA : wU ≫ C.U.ι ≫ pullback.fst C.y C.y = (U₁.ι ≫ pullback.fst C.y1 C.y1) ≫ pullback.fst C.y C.s' := by
    rw [reassoc_of% hwU, pi1, pullback.lift_fst, Category.assoc]
  have hB : wU ≫ C.U.ι ≫ pullback.snd C.y C.y = (U₁.ι ≫ pullback.snd C.y1 C.y1) ≫ pullback.fst C.y C.s' := by
    rw [reassoc_of% hwU, pi1, pullback.lift_snd, Category.assoc]
  have ha_ : (wU ≫ C.U.ι ≫ pullback.fst C.y C.y) ≫ C.y = t' ≫ C.s' := by
    rw [hA, Category.assoc, pullback.condition]; simp only [t', Category.assoc]
  have hb_ : (wU ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y = t' ≫ C.s' := by
    rw [hB, Category.assoc, pullback.condition, ht']; simp only [Category.assoc]
  have hc_ : (wU ≫ C.m.1) ≫ C.y = t' ≫ C.s' := by
    rw [Category.assoc, C.m.2]; simpa only [Category.assoc] using ha_
  obtain ⟨w', hw'₁, hw'₂, -⟩ :=
    C.hext t' ⟨wU, by simpa only [Category.assoc] using ha_⟩ ⟨_, ha_⟩ ⟨_, hb_⟩ ⟨_, hc_⟩ rfl rfl rfl
  rw [RelativeGroupLaw.baseChangePointOfBase_coe] at hw'₁ hw'₂
  have e₁ : pullback.lift (wU ≫ C.U.ι ≫ pullback.fst C.y C.y) t' ha_ = U₁.ι ≫ pullback.fst C.y1 C.y1 := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hA]
    · rw [pullback.lift_snd]; simp only [t', Category.assoc]
  have e₂ : pullback.lift (wU ≫ C.U.ι ≫ pullback.snd C.y C.y) t' hb_ = U₁.ι ≫ pullback.snd C.y1 C.y1 := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hB]
    · rw [pullback.lift_snd, ht']; simp only [Category.assoc]
  have key : w'.1 ≫ C.U'.ι = U₁.ι ≫ C.ιι := by
    apply pullback.hom_ext
    · rw [Category.assoc, hw'₁, e₁, Category.assoc, Category.assoc, ιι_fst]
    · rw [Category.assoc, hw'₂, e₂, Category.assoc, Category.assoc, ιι_snd]
  have hmem : (U₁.ι ≫ C.ιι).base ⟨q₁, hq₁⟩ ∈ C.U' := by
    rw [← key, Scheme.Hom.comp_apply]; exact (w'.1.base _).2
  rwa [Scheme.Hom.comp_apply] at hmem

def cc : pullback C.yp C.yp ⟶ pullback C.y' C.y' :=
  pullback.map _ _ _ _ C.π C.π C.t pullback.condition.symm pullback.condition.symm

theorem cc_fst : C.cc ≫ pullback.fst C.y' C.y' = pullback.fst C.yp C.yp ≫ C.π := pullback.lift_fst _ _ _

theorem cc_snd : C.cc ≫ pullback.snd C.y' C.y' = pullback.snd C.yp C.yp ≫ C.π := pullback.lift_snd _ _ _

abbrev Up : (pullback C.yp C.yp).Opens := C.cc ⁻¹ᵁ C.U'

theorem mem_Up_of_ne (q : ↥(pullback C.yp C.yp))
    (hq : (pullback.fst C.yp C.yp ≫ C.yp).base q ≠ IsLocalRing.closedPoint C.R'') : q ∈ C.Up := by
  change C.cc.base q ∈ C.U'
  apply C.mem_U'_of_ne
  have e : C.cc ≫ pullback.fst C.y' C.y' ≫ C.y' = (pullback.fst C.yp C.yp ≫ C.yp) ≫ C.t := by
    rw [cc, pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc]
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
  exact C.t_ne _ hq

abbrev sectionSliceMap : C.Yp ⟶ pullback C.yp C.yp := jA C.yp C.ap C.section_comp_structureMap_eq_id

abbrev W₀ : C.Yp.Opens := C.sectionSliceMap ⁻¹ᵁ C.Up

theorem mem_W₀_of_ne (z : ↥C.Yp) (hz : C.yp.base z ≠ IsLocalRing.closedPoint C.R'') : z ∈ C.W₀ := by
  change C.sectionSliceMap.base z ∈ C.Up
  apply C.mem_Up_of_ne
  have e : C.sectionSliceMap ≫ pullback.fst C.yp C.yp ≫ C.yp = C.yp := by
    rw [jA_fst_assoc, section_comp_structureMap_eq_id, Category.comp_id]
  rw [← Scheme.Hom.comp_apply, e]
  exact hz

abbrev jW : (C.W₀ : Scheme.{u}) ⟶ C.Up := C.sectionSliceMap.resLE C.Up C.W₀ le_rfl

theorem sliceRestrict_comp_incl : C.jW ≫ C.Up.ι = C.W₀.ι ≫ C.sectionSliceMap := Scheme.Hom.resLE_comp_ι _ _

@[reassoc]
theorem jW_comp_incl_comp_fst : C.jW ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = (C.W₀.ι ≫ C.yp) ≫ C.ap := by
  rw [reassoc_of% C.sliceRestrict_comp_incl, jA_fst, Category.assoc]

@[reassoc]
theorem jW_comp_incl_comp_snd : C.jW ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = C.W₀.ι := by
  rw [reassoc_of% C.sliceRestrict_comp_incl, jA_snd, Category.comp_id]

end Ctx
p2m_reactivate "FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Ctx"

structure Glued (C : Ctx.{u}) : Type (u + 1) where
  mp : SchemeHomOver (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp) C.yp
  hmp : mp.1 ≫ C.π = C.cc.resLE C.U' C.Up le_rfl ≫ C.m'.1
  hSp : Strict C.yp C.Up mp
  Y'' : Scheme.{u}
  y'' : Y'' ⟶ Spec (CommRingCat.of C.R'')
  [sm : Smooth y'']
  [sep : IsSeparated y'']
  [loft : LocallyOfFiniteType y'']
  [qc : QuasiCompact y'']
  jj : SchemeHomOver C.yp y''
  τ : SchemeHomOver C.yp y''
  [isOpenImmersion_gluedMap : IsOpenImmersion jj.1]
  [oiτ : IsOpenImmersion τ.1]
  cover : ∀ p : ↥Y'', p ∈ Set.range jj.1.base ∨ p ∈ Set.range τ.1.base
  fibre_maximal_mem_range : ∀ p : ↥Y'', (∀ p' : ↥Y'', p' ⤳ p → y''.base p' = y''.base p → p' = p) → p ∈ Set.range jj.1.base
  tr : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of C.R'')) (x : SchemeHomOver t C.yp)
      (w : SchemeHomOver t (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp)),
    w.1 ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = t ≫ C.ap → w.1 ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = x.1 →
    x.1 ≫ τ.1 = w.1 ≫ mp.1 ≫ jj.1
  U'' : (pullback y'' y'').Opens
  m'' : SchemeHomOver (U''.ι ≫ pullback.fst y'' y'' ≫ y'') y''
  hS'' : Strict y'' U'' m''
  hext'' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of C.R''))
      (w : SchemeHomOver t (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp)),
    ∃ w' : SchemeHomOver t (U''.ι ≫ pullback.fst y'' y'' ≫ y''),
      w'.1 ≫ U''.ι ≫ pullback.fst y'' y'' = w.1 ≫ C.Up.ι ≫ pullback.fst C.yp C.yp ≫ jj.1 ∧
      w'.1 ≫ U''.ι ≫ pullback.snd y'' y'' = w.1 ≫ C.Up.ι ≫ pullback.snd C.yp C.yp ≫ jj.1 ∧
      w'.1 ≫ m''.1 = w.1 ≫ mp.1 ≫ jj.1

namespace Glued

variable {C : Ctx.{u}} (G : Glued C)

scoped instance : Smooth G.y'' := G.sm
scoped instance : IsSeparated G.y'' := G.sep
scoped instance : LocallyOfFiniteType G.y'' := G.loft
scoped instance : QuasiCompact G.y'' := G.qc
scoped instance : IsOpenImmersion G.jj.1 := G.isOpenImmersion_gluedMap
scoped instance : IsOpenImmersion G.τ.1 := G.oiτ

end Glued
p2m_reactivate "FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Ctx FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Glued"

namespace Ctx

variable (C : Ctx.{u})

theorem nonempty_glued : Nonempty (Glued C) := by

  obtain ⟨mp, hmp, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    NeronModelInfra.exists_lift_forall_dense_preimage_fibre_of_isPullback_of_forall_dense_preimage_fibre
      C.t C.y' C.U' C.m' C.hS'.hU₁ C.hS'.hU₂ C.hS'.hΦ C.hS'.hΦ₁ C.hS'.hΦ₂ C.hS'.hΨ C.hS'.hΨ₁ C.hS'.hΨ₂
      C.hS'.hassoc C.yp C.π (IsPullback.of_hasPullback C.y' C.t) C.cc C.cc_fst C.cc_snd

  obtain ⟨G, γ, hγ, -, hΓ, hq12, hq13, hq23, -⟩ :=
    NeronModelInfra.exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      C.yp C.Up mp h1 h2 h3 h4 h5 h6 h7 h8 h9
  haveI := hγ
  haveI := hq12
  haveI := hq13
  haveI := hq23
  have hsub : Set.range (pullback.lift (f := pullback.fst C.yp C.yp ≫ C.yp) (g := C.yp) C.Up.ι mp.1 mp.2.symm).base ⊆
      Set.range γ.base := hΓ ▸ subset_closure

  obtain ⟨Y'', y'', jj, τ, hsm, hsep, hloft, hqc, hjj, hτ, hcov, fibre_maximal_mem_range, -, hpb, htr⟩ :=
    NeronModelInfra.exists_isSeparated_isOpenImmersion_isPullback_glue_translate_of_isClosedImmersion_of_section
      C.yp C.Up mp h1 h4 γ hsub C.ap C.section_comp_structureMap_eq_id
  haveI := hsm
  haveI := hsep
  haveI := hloft
  haveI := hqc
  haveI := hjj
  haveI := hτ

  obtain ⟨U'', m'', g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, gext⟩ :=
    NeronModelInfra.exists_opens_forall_dense_preimage_fibre_of_isPullback_glue_translate_of_section
      C.yp C.Up mp h1 h2 h3 h4 h5 h6 h7 h8 h9 γ hΓ C.ap C.section_comp_structureMap_eq_id y'' jj τ hcov hpb
  exact ⟨⟨mp, hmp, ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun t u v p q => h9 t u v p q⟩, Y'', y'', jj, τ, hcov, fibre_maximal_mem_range,
    fun t x w => htr t x w, U'', m'', ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, fun t u v p q => g₉ t u v p q⟩,
    fun t w => gext t w⟩⟩

end Ctx
p2m_reactivate "FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Ctx FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Glued"

namespace Ctx

variable (C : Ctx.{u})

theorem dense_W₀ (G : Glued C) : Dense (C.W₀ : Set ↥C.Yp) :=
  dense_preimage_sectionSlice C.yp C.ap C.section_comp_structureMap_eq_id _ G.hSp.hU₁

theorem tr_W₀ (G : Glued C) : C.W₀.ι ≫ G.τ.1 = C.jW ≫ G.mp.1 ≫ G.jj.1 :=
  G.tr (C.W₀.ι ≫ C.yp) ⟨C.W₀.ι, rfl⟩
    ⟨C.jW, by rw [reassoc_of% C.sliceRestrict_comp_incl, jA_fst_assoc, section_comp_structureMap_eq_id, Category.comp_id]⟩
    C.jW_comp_incl_comp_fst C.jW_comp_incl_comp_snd

theorem gen₂ (G : Glued C) (p : ↥G.Y'') (hp : G.y''.base p ≠ IsLocalRing.closedPoint C.R'') :
    p ∈ Set.range (C.k ≫ G.jj.1).base := by

  obtain ⟨z, rfl⟩ : p ∈ Set.range G.jj.1.base := by
    rcases G.cover p with h | ⟨x, rfl⟩
    · exact h
    · have hx : x ∈ C.W₀ := C.mem_W₀_of_ne x (by
        have e : (G.τ.1 ≫ G.y'').base x = C.yp.base x := by rw [G.τ.2]
        rw [Scheme.Hom.comp_apply] at e
        rw [← e]; exact hp)
      have h := congrArg (fun f => f.base ⟨x, hx⟩) (C.tr_W₀ G)
      simp only [Scheme.Hom.comp_apply] at h
      exact ⟨_, h.symm⟩

  have hz : C.yp.base z ≠ IsLocalRing.closedPoint C.R'' := by
    have e : (G.jj.1 ≫ G.y'').base z = C.yp.base z := by rw [G.jj.2]
    rw [Scheme.Hom.comp_apply] at e
    rw [← e]; exact hp
  have hπz : C.y'.base (C.π.base z) ≠ IsLocalRing.closedPoint C.R' := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact C.t_ne _ hz
  obtain ⟨w, rfl⟩ := C.mem_range_k z (C.hgen _ hπz)
  exact ⟨w, by rw [Scheme.Hom.comp_apply]⟩

theorem max₂ (G : Glued C) (p : ↥G.Y'') (hp : ∀ p' : ↥G.Y'', p' ⤳ p → G.y''.base p' = G.y''.base p → p' = p) :
    p ∈ Set.range (C.k ≫ G.jj.1).base := by
  obtain ⟨z, rfl⟩ := G.fibre_maximal_mem_range p hp
  have hz : ∀ z' : ↥C.Yp, z' ⤳ z → C.yp.base z' = C.yp.base z → z' = z := by
    intro z' h1 h2
    apply G.jj.1.isOpenEmbedding.injective
    apply hp _ (h1.map G.jj.1.continuous)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, G.jj.2]
    exact h2
  obtain ⟨w, rfl⟩ := C.mem_range_k z (C.hmax _ (maximal_fst_of_maximal C.y' C.t z hz))
  exact ⟨w, by rw [Scheme.Hom.comp_apply]⟩

theorem hext₂ (G : Glued C) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of C.R''))
    (w : SchemeHomOver (t' ≫ C.s'') (C.U.ι ≫ pullback.fst C.y C.y ≫ C.y))
    (a b c : SchemeHomOver (t' ≫ C.s'') C.y)
    (ha : a.1 = w.1 ≫ C.U.ι ≫ pullback.fst C.y C.y) (hb : b.1 = w.1 ≫ C.U.ι ≫ pullback.snd C.y C.y)
    (hc : c.1 = w.1 ≫ C.m.1) :
    ∃ w' : SchemeHomOver t' (G.U''.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y''),
      w'.1 ≫ G.U''.ι ≫ pullback.fst G.y'' G.y'' = pullback.lift a.1 t' a.2 ≫ C.k ≫ G.jj.1 ∧
      w'.1 ≫ G.U''.ι ≫ pullback.snd G.y'' G.y'' = pullback.lift b.1 t' b.2 ≫ C.k ≫ G.jj.1 ∧
      w'.1 ≫ G.m''.1 = pullback.lift c.1 t' c.2 ≫ C.k ≫ G.jj.1 := by

  have hT : (t' ≫ C.t) ≫ C.s' = t' ≫ C.s'' := by rw [Category.assoc, C.t_s']
  obtain ⟨w', hw'₁, hw'₂, hw'₃⟩ := C.hext (t' ≫ C.t) ⟨w.1, by rw [hT]; exact w.2⟩ ⟨a.1, by rw [hT]; exact a.2⟩
    ⟨b.1, by rw [hT]; exact b.2⟩ ⟨c.1, by rw [hT]; exact c.2⟩ ha hb hc
  simp only [RelativeGroupLaw.baseChangePointOfBase_coe] at hw'₁ hw'₂ hw'₃

  have hlift : ∀ (x : SchemeHomOver (t' ≫ C.s'') C.y) (h : x.1 ≫ C.y = (t' ≫ C.t) ≫ C.s'),
      pullback.lift x.1 t' x.2 ≫ C.k ≫ C.π = pullback.lift x.1 (t' ≫ C.t) h ≫ C.ι.1 := by
    intro x h
    rw [k_π, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, k₁_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, k₁_snd, pullback.lift_snd_assoc, pullback.lift_snd]

  let wp : T ⟶ pullback C.yp C.yp :=
    pullback.lift (pullback.lift a.1 t' a.2 ≫ C.k) (pullback.lift b.1 t' b.2 ≫ C.k)
      (by simp only [Category.assoc, comp_structureMap_eq_snd, pullback.lift_snd])
  have hwp : wp ≫ C.cc = w'.1 ≫ C.U'.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, cc_fst, pullback.lift_fst_assoc, Category.assoc, Category.assoc, hw'₁]
      exact hlift a _
    · rw [Category.assoc, cc_snd, pullback.lift_snd_assoc, Category.assoc, Category.assoc, hw'₂]
      exact hlift b _
  have hrange : Set.range wp.base ⊆ Set.range C.Up.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨θ, rfl⟩
    change (wp ≫ C.cc).base θ ∈ C.U'
    rw [hwp, Scheme.Hom.comp_apply]
    exact (w'.1.base θ).2
  let wU : T ⟶ C.Up := IsOpenImmersion.lift C.Up.ι wp hrange
  have hwU : wU ≫ C.Up.ι = wp := IsOpenImmersion.lift_fac _ _ _
  have hres : wU ≫ C.cc.resLE C.U' C.Up le_rfl = w'.1 := by
    rw [← cancel_mono C.U'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, reassoc_of% hwU, hwp]
  have hm : wU ≫ G.mp.1 = pullback.lift c.1 t' c.2 ≫ C.k := by
    apply pullback.hom_ext
    · rw [Category.assoc, G.hmp, reassoc_of% hres, hw'₃]
      exact ((Category.assoc _ _ _).trans (hlift c _)).symm
    · rw [Category.assoc, G.mp.2, reassoc_of% hwU, pullback.lift_fst_assoc, Category.assoc, comp_structureMap_eq_snd,
        pullback.lift_snd, Category.assoc, comp_structureMap_eq_snd, pullback.lift_snd]
  obtain ⟨w'', h₁, h₂, h₃⟩ := G.hext'' t' ⟨wU, by
    rw [reassoc_of% hwU, pullback.lift_fst_assoc, Category.assoc, comp_structureMap_eq_snd, pullback.lift_snd]⟩
  refine ⟨w'', ?_, ?_, ?_⟩
  · rw [h₁, reassoc_of% hwU, pullback.lift_fst_assoc, Category.assoc]
  · rw [h₂, reassoc_of% hwU, pullback.lift_snd_assoc, Category.assoc]
  · rw [h₃, reassoc_of% hm]

theorem dom (G : Glued C) {T : Scheme.{u}} (x : T ⟶ C.Y2) (x₁ : T ⟶ C.Y1) (x₂ : T ⟶ C.Yp)
    (h₁ : x₁ ≫ pullback.fst C.y C.s' = x ≫ pullback.fst C.y C.s'')
    (h₂ : x₁ ≫ pullback.snd C.y C.s' = x ≫ pullback.snd C.y C.s'' ≫ C.t)
    (h₃ : x₂ ≫ C.π = x₁ ≫ C.ι.1) (h₄ : x₂ ≫ C.yp = x ≫ pullback.snd C.y C.s'') :
    x₂ ≫ G.jj.1 = x ≫ C.k ≫ G.jj.1 := by
  rw [← Category.assoc]
  congr 1
  have hx₁ : x ≫ C.k₁ = x₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, k₁_fst, h₁]
    · rw [Category.assoc, k₁_snd, h₂]
  apply pullback.hom_ext
  · rw [h₃, Category.assoc, k_π, ← Category.assoc, hx₁]
  · rw [h₄, Category.assoc, comp_structureMap_eq_snd]

theorem progress (G : Glued C) :
    ∃ (D : (pullback G.y'' G.y'').Opens) (hle : G.U'' ≤ D)
      (M : SchemeHomOver (D.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y'') G.y''),
      (pullback G.y'' G.y'').homOfLE hle ≫ M.1 = G.m''.1 ∧
      ∀ (a₂ : Spec (CommRingCat.of C.R'') ⟶ C.Y2),
        a₂ ≫ pullback.fst C.y C.s'' = C.a → a₂ ≫ pullback.snd C.y C.s'' = 𝟙 _ →
        ∀ {T : Scheme.{u}} (b : T ⟶ C.Y2) (q : T ⟶ pullback G.y'' G.y''),
          q ≫ pullback.fst G.y'' G.y'' = b ≫ pullback.snd C.y C.s'' ≫ a₂ ≫ C.k ≫ G.jj.1 →
          q ≫ pullback.snd G.y'' G.y'' = b ≫ C.k ≫ G.jj.1 →
          Set.range q.base ⊆ (D : Set ↥(pullback G.y'' G.y'')) := by

  obtain ⟨G₂, γ₂, hγ₂, -, hΓ₂, hq₁₂, -, -, -⟩ :=
    NeronModelInfra.exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      G.y'' G.U'' G.m'' G.hS''.hU₁ G.hS''.hU₂ G.hS''.hΦ G.hS''.hΦ₁ G.hS''.hΦ₂ G.hS''.hΨ G.hS''.hΨ₁ G.hS''.hΨ₂
      G.hS''.hassoc
  haveI := hγ₂
  let q12 : G₂ ⟶ pullback G.y'' G.y'' := γ₂ ≫ pullback.fst (pullback.fst G.y'' G.y'' ≫ G.y'') G.y''
  haveI : IsOpenImmersion q12 := hq₁₂
  let auxiliaryConstruction₅ : (G.U'' : Scheme.{u}) ⟶ pullback (pullback.fst G.y'' G.y'' ≫ G.y'') G.y'' :=
    pullback.lift (f := pullback.fst G.y'' G.y'' ≫ G.y'') (g := G.y'') G.U''.ι G.m''.1 G.m''.2.symm
  have hsub : Set.range auxiliaryConstruction₅.base ⊆ Set.range γ₂.base := hΓ₂ ▸ subset_closure

  let D : (pullback G.y'' G.y'').Opens := q12.opensRange
  have hDr : Set.range D.ι.base ⊆ Set.range q12.base := by
    rw [Scheme.Opens.range_ι]; exact fun x hx => hx
  let l : (D : Scheme.{u}) ⟶ G₂ := IsOpenImmersion.lift q12 D.ι hDr
  have hl : l ≫ γ₂ ≫ pullback.fst _ _ = D.ι := IsOpenImmersion.lift_fac _ _ _
  let M₀ : (D : Scheme.{u}) ⟶ G.Y'' := l ≫ γ₂ ≫ pullback.snd _ _
  have hM₀ : M₀ ≫ G.y'' = D.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y'' := by
    simp only [M₀, Category.assoc]
    rw [← pullback.condition (f := pullback.fst G.y'' G.y'' ≫ G.y'') (g := G.y''), reassoc_of% hl]
  have hle : G.U'' ≤ D := by
    intro u hu
    obtain ⟨g, hg⟩ := hsub ⟨⟨u, hu⟩, rfl⟩
    refine ⟨g, ?_⟩
    change (γ₂ ≫ pullback.fst _ _).base g = u
    rw [Scheme.Hom.comp_apply, hg, ← Scheme.Hom.comp_apply, pullback.lift_fst]
    rfl
  haveI : IsReduced (G.U'' : Scheme.{u}) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
      (G.U''.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y'')
  obtain ⟨g₀, hg₀⟩ := exists_lift_of_isClosedImmersion auxiliaryConstruction₅ γ₂ hsub
  have hM : (pullback G.y'' G.y'').homOfLE hle ≫ M₀ = G.m''.1 := by
    have h1 : (pullback G.y'' G.y'').homOfLE hle ≫ l = g₀ := by
      rw [← cancel_mono q12, Category.assoc]
      change _ ≫ l ≫ γ₂ ≫ pullback.fst _ _ = g₀ ≫ γ₂ ≫ pullback.fst _ _
      rw [hl, Scheme.homOfLE_ι, reassoc_of% hg₀, pullback.lift_fst]
    simp only [M₀]
    rw [reassoc_of% h1, reassoc_of% hg₀, pullback.lift_snd]
  refine ⟨D, hle, ⟨M₀, hM₀⟩, hM, ?_⟩

  intro a₂ ha₁ ha₂ T b q hq₁ hq₂
  have haa : a₂ = C.aa := by
    apply pullback.hom_ext
    · rw [ha₁, pullbackComparison_fst]
    · rw [ha₂, pullbackComparison_snd]
  subst haa

  let σ₁₂ : C.Yp ⟶ pullback G.y'' G.y'' :=
    pullback.lift (C.yp ≫ C.ap ≫ G.jj.1) G.jj.1
      (by rw [Category.assoc, Category.assoc, G.jj.2, section_comp_structureMap_eq_id, Category.comp_id])
  let σ : C.Yp ⟶ pullback (pullback.fst G.y'' G.y'' ≫ G.y'') G.y'' :=
    pullback.lift σ₁₂ G.τ.1 (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, G.jj.2,
      section_comp_structureMap_eq_id, Category.comp_id, G.τ.2])

  have hW : (C.W₀ : Set ↥C.Yp) ⊆ σ.base ⁻¹' Set.range γ₂.base := by
    intro v hv
    obtain ⟨w'', h₁, h₂, h₃⟩ := G.hext'' (C.W₀.ι ≫ C.yp)
      ⟨C.jW, by rw [reassoc_of% C.sliceRestrict_comp_incl, jA_fst_assoc, section_comp_structureMap_eq_id, Category.comp_id]⟩
    have hgr : w''.1 ≫ auxiliaryConstruction₅ = C.W₀.ι ≫ σ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
        apply pullback.hom_ext
        · rw [Category.assoc, h₁, Category.assoc, pullback.lift_fst]
          exact C.jW_comp_incl_comp_fst_assoc _
        · rw [Category.assoc, h₂, Category.assoc, pullback.lift_snd]
          exact C.jW_comp_incl_comp_snd_assoc _
      · rw [Category.assoc, pullback.lift_snd, h₃, Category.assoc, pullback.lift_snd, tr_W₀]
    have e : σ.base v = (w''.1 ≫ auxiliaryConstruction₅).base ⟨v, hv⟩ := by rw [hgr, Scheme.Hom.comp_apply]; rfl
    rw [Set.mem_preimage, e, Scheme.Hom.comp_apply]
    exact hsub ⟨_, rfl⟩
  have hall : σ.base ⁻¹' Set.range γ₂.base = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (C.dense_W₀ G).closure_eq]
    exact closure_minimal hW ((γ₂.isClosedEmbedding.isClosed_range).preimage σ.continuous)

  have hqσ : q = (b ≫ C.k) ≫ σ₁₂ := by
    apply pullback.hom_ext
    · rw [hq₁, Category.assoc, pullback.lift_fst, Category.assoc, comp_structureMap_eq_snd_assoc, ap, Category.assoc]
    · rw [hq₂, Category.assoc, pullback.lift_snd, Category.assoc]
  rintro _ ⟨θ, rfl⟩
  obtain ⟨g, hg⟩ : σ.base ((b ≫ C.k).base θ) ∈ Set.range γ₂.base := by
    rw [← Set.mem_preimage, hall]; trivial
  refine ⟨g, ?_⟩
  change (γ₂ ≫ pullback.fst _ _).base g = q.base θ
  rw [Scheme.Hom.comp_apply, hg, ← Scheme.Hom.comp_apply, pullback.lift_fst, hqσ]
  simp only [Scheme.Hom.comp_apply]

end Ctx
p2m_reactivate "FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Ctx FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Glued"

end GlueTranslateStep
p2m_reactivate "FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Ctx FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep.Glued FermatProofs.NeronTranslateGluingBaseChange.GlueTranslateStep"

open GlueTranslateStep in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [Module.FaithfullyFlat R R']
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R'))
    [Smooth y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y') [IsOpenImmersion ι.1]
    (hgen : ∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base)
    (hmax : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base)
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (hU'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hU'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hΦ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)))
    (hΦ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΦ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΨ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (level_mul_assoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
        (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
      u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
      p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 → p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.snd y' y' →
      q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' → q.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
      p.1 ≫ m'.1 = q.1 ≫ m'.1)
    (hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫ pullback.fst y y ≫ y))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
      a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
      ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
        w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) c).1 ≫ ι.1)
    (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R' R'']
    [Module.FaithfullyFlat R' R''] [Algebra R R''] [IsScalarTower R R' R'']
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R R''))) :
    ∃ (Y'' : Scheme.{u}) (y'' : Y'' ⟶ Spec (CommRingCat.of R''))
      (ι₂ : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) y'')
      (U'' : (pullback y'' y'').Opens) (m'' : SchemeHomOver (U''.ι ≫ pullback.fst y'' y'' ≫ y'') y''),
      Smooth y'' ∧ IsSeparated y'' ∧ LocallyOfFiniteType y'' ∧ QuasiCompact y'' ∧
      IsOpenImmersion ι₂.1 ∧
      (∀ p : Y'', y''.base p ≠ IsLocalRing.closedPoint R'' → p ∈ Set.range ι₂.1.base) ∧
      (∀ p : Y'', (∀ p' : Y'', p' ⤳ p → y''.base p' = y''.base p → p' = p) → p ∈ Set.range ι₂.1.base) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (U'' : Set ↑(pullback y'' y'')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (U'' : Set ↑(pullback y'' y'')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R''))
          (u v p q : SchemeHomOver t (U''.ι ≫ pullback.fst y'' y'' ≫ y'')),
        u.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ U''.ι ≫ pullback.fst y'' y'' →
        p.1 ≫ U''.ι ≫ pullback.fst y'' y'' = u.1 ≫ m''.1 →
        p.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ U''.ι ≫ pullback.snd y'' y'' →
        q.1 ≫ U''.ι ≫ pullback.fst y'' y'' = u.1 ≫ U''.ι ≫ pullback.fst y'' y'' →
        q.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ m''.1 →
        p.1 ≫ m''.1 = q.1 ≫ m''.1) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R''))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) (U.ι ≫ pullback.fst y y ≫ y))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) y),
        a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
        ∃ w' : SchemeHomOver t' (U''.ι ≫ pullback.fst y'' y'' ≫ y''),
          w'.1 ≫ U''.ι ≫ pullback.fst y'' y'' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R''))) a).1 ≫ ι₂.1 ∧
          w'.1 ≫ U''.ι ≫ pullback.snd y'' y'' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R''))) b).1 ≫ ι₂.1 ∧
          w'.1 ≫ m''.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R''))) c).1 ≫ ι₂.1) ∧
      (∃ a'' : Spec (CommRingCat.of R'') ⟶ Y'', a'' ≫ y'' = 𝟙 _) ∧
      (∃ j : pullback y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ⟶ Y'',
        IsOpenImmersion j ∧ j ≫ y'' = pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ∧
        ∀ {T : Scheme.{u}} (x : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R''))))
          (x₁ : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (x₂ : T ⟶ pullback y' (Spec.map (CommRingCat.ofHom (algebraMap R' R'')))),
          x₁ ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) →
          x₁ ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) ≫ Spec.map (CommRingCat.ofHom (algebraMap R' R'')) →
          x₂ ≫ pullback.fst y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = x₁ ≫ ι.1 →
          x₂ ≫ pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = x ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) →
          x₂ ≫ j = x ≫ ι₂.1) ∧
      (∃ (D : (pullback y'' y'').Opens) (hle : U'' ≤ D)
        (M : SchemeHomOver (D.ι ≫ pullback.fst y'' y'' ≫ y'') y''),
        (pullback y'' y'').homOfLE hle ≫ M.1 = m''.1 ∧
        ∀ (a₂ : Spec (CommRingCat.of R'') ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R'')))),
          a₂ ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) = a → a₂ ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) = 𝟙 _ →
          ∀ {T : Scheme.{u}} (b : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) (q : T ⟶ pullback y'' y''),
            q ≫ pullback.fst y'' y'' = b ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) ≫ a₂ ≫ ι₂.1 →
            q ≫ pullback.snd y'' y'' = b ≫ ι₂.1 →
            Set.range q.base ⊆ (D : Set ↑(pullback y'' y''))) := by
  let C : Ctx.{u} :=
    ⟨R, Y, y, U, m, ⟨hU₁, hU₂, hΦ, hΦ₁, hΦ₂, hΨ, hΨ₁, hΨ₂, fun t u v p q => hassoc t u v p q⟩, hUK, R', Y', y', ι,
      hgen, hmax, U', m', ⟨hU'₁, hU'₂, hΦ', hΦ'₁, hΦ'₂, hΨ', hΨ'₁, hΨ'₂, fun t u v p q => level_mul_assoc t u v p q⟩,
      fun t' w a b c => hext t' w a b c, R'', a, ha⟩
  obtain ⟨G⟩ := C.nonempty_glued
  refine ⟨G.Y'', G.y'', ⟨C.k ≫ G.jj.1, ?_⟩, G.U'', G.m'', G.sm, G.sep, G.loft, G.qc, inferInstance,
    C.gen₂ G, C.max₂ G, G.hS''.hU₁, G.hS''.hU₂, G.hS''.hΦ, G.hS''.hΦ₁, G.hS''.hΦ₂, G.hS''.hΨ, G.hS''.hΨ₁,
    G.hS''.hΨ₂, fun t u v p q => G.hS''.hassoc t u v p q, ?_, ⟨C.ap ≫ G.jj.1, ?_⟩,
    ⟨G.jj.1, inferInstance, G.jj.2, fun x x₁ x₂ h₁ h₂ h₃ h₄ => C.dom G x x₁ x₂ h₁ h₂ h₃ h₄⟩, C.progress G⟩
  · rw [Category.assoc, G.jj.2, Ctx.comp_structureMap_eq_snd]
  · intro T t' w a b c ha hb hc
    simp only [RelativeGroupLaw.baseChangePointOfBase_coe]
    exact C.hext₂ G t' w a b c ha hb hc
  · rw [Category.assoc, G.jj.2, Ctx.section_comp_structureMap_eq_id]
end
end NeronTranslateGluingBaseChange
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_glue_translate_baseChange_isOpenImmersion_forall_range_subset_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [Module.FaithfullyFlat R R']
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R'))
    [Smooth y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y') [IsOpenImmersion ι.1]
    (hgen : ∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base)
    (hmax : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base)
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (hU'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hU'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hΦ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)))
    (hΦ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΦ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΨ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} → ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (level_mul_assoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
        (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
      u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
      p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 → p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.snd y' y' →
      q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' → q.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
      p.1 ≫ m'.1 = q.1 ≫ m'.1)
    (hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫ pullback.fst y y ≫ y))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
      a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
      ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
        w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) c).1 ≫ ι.1)
    (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R' R'']
    [Module.FaithfullyFlat R' R''] [Algebra R R''] [IsScalarTower R R' R'']
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R R''))) :
    ∃ (Y'' : Scheme.{u}) (y'' : Y'' ⟶ Spec (CommRingCat.of R''))
      (ι₂ : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) y'')
      (U'' : (pullback y'' y'').Opens) (m'' : SchemeHomOver (U''.ι ≫ pullback.fst y'' y'' ≫ y'') y''),
      Smooth y'' ∧ IsSeparated y'' ∧ LocallyOfFiniteType y'' ∧ QuasiCompact y'' ∧
      IsOpenImmersion ι₂.1 ∧
      (∀ p : Y'', y''.base p ≠ IsLocalRing.closedPoint R'' → p ∈ Set.range ι₂.1.base) ∧
      (∀ p : Y'', (∀ p' : Y'', p' ⤳ p → y''.base p' = y''.base p → p' = p) → p ∈ Set.range ι₂.1.base) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (U'' : Set ↑(pullback y'' y'')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (U'' : Set ↑(pullback y'' y'')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q = x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R''))
          (u v p q : SchemeHomOver t (U''.ι ≫ pullback.fst y'' y'' ≫ y'')),
        u.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ U''.ι ≫ pullback.fst y'' y'' →
        p.1 ≫ U''.ι ≫ pullback.fst y'' y'' = u.1 ≫ m''.1 →
        p.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ U''.ι ≫ pullback.snd y'' y'' →
        q.1 ≫ U''.ι ≫ pullback.fst y'' y'' = u.1 ≫ U''.ι ≫ pullback.fst y'' y'' →
        q.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ m''.1 →
        p.1 ≫ m''.1 = q.1 ≫ m''.1) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R''))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) (U.ι ≫ pullback.fst y y ≫ y))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) y),
        a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
        ∃ w' : SchemeHomOver t' (U''.ι ≫ pullback.fst y'' y'' ≫ y''),
          w'.1 ≫ U''.ι ≫ pullback.fst y'' y'' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R''))) a).1 ≫ ι₂.1 ∧
          w'.1 ≫ U''.ι ≫ pullback.snd y'' y'' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R''))) b).1 ≫ ι₂.1 ∧
          w'.1 ≫ m''.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R''))) c).1 ≫ ι₂.1) ∧
      (∃ a'' : Spec (CommRingCat.of R'') ⟶ Y'', a'' ≫ y'' = 𝟙 _) ∧
      (∃ j : pullback y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ⟶ Y'',
        IsOpenImmersion j ∧ j ≫ y'' = pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ∧
        ∀ {T : Scheme.{u}} (x : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R''))))
          (x₁ : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (x₂ : T ⟶ pullback y' (Spec.map (CommRingCat.ofHom (algebraMap R' R'')))),
          x₁ ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) →
          x₁ ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) ≫ Spec.map (CommRingCat.ofHom (algebraMap R' R'')) →
          x₂ ≫ pullback.fst y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = x₁ ≫ ι.1 →
          x₂ ≫ pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = x ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) →
          x₂ ≫ j = x ≫ ι₂.1) ∧
      (∃ (D : (pullback y'' y'').Opens) (hle : U'' ≤ D)
        (M : SchemeHomOver (D.ι ≫ pullback.fst y'' y'' ≫ y'') y''),
        (pullback y'' y'').homOfLE hle ≫ M.1 = m''.1 ∧
        ∀ (a₂ : Spec (CommRingCat.of R'') ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R'')))),
          a₂ ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) = a → a₂ ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) = 𝟙 _ →
          ∀ {T : Scheme.{u}} (b : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) (q : T ⟶ pullback y'' y''),
            q ≫ pullback.fst y'' y'' = b ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) ≫ a₂ ≫ ι₂.1 →
            q ≫ pullback.snd y'' y'' = b ≫ ι₂.1 →
            Set.range q.base ⊆ (D : Set ↑(pullback y'' y''))) := by p2m_exact_reverting @_root_.FermatProofs.NeronTranslateGluingBaseChange.solution
end
