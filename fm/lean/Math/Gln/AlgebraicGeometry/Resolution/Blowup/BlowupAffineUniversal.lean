import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.AffineBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCartier
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupExistence
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupLocal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupUnique
import Gln.AlgebraicGeometry.Resolution.Statement

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

universe u

private theorem exists_unit_comb {R A : Type u} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : R →+* A) (s : A) (hmap : Ideal.map φ I = Ideal.span {s})
    (hs : s ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (a : Fin n → ↥I) (c d : Fin n → A),
      (∀ i, φ (a i : R) = d i * s) ∧ ∑ i, c i * d i = 1 := by
  have hsmem : s ∈ Ideal.map φ I := by
    rw [hmap]; exact Ideal.subset_span rfl
  rw [← Ideal.span_eq I, Ideal.map_span] at hsmem
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp hsmem
  choose a ha hφa using fun i => (gg i).2
  have hdex : ∀ i, ∃ e : A, φ (a i) = e * s := by
    intro i
    have hmem : φ (a i) ∈ Ideal.span {s} := by
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ (ha i)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨e, he.symm⟩
  choose d hdd using hdex
  refine ⟨n, fun i => ⟨a i, ha i⟩, c, d, fun i => hdd i, ?_⟩
  have hss : (∑ i, c i * d i) * s = s := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hφa i, hdd i, mul_assoc]
  have h1 : ((∑ i, c i * d i) - 1) * s = 0 := by
    rw [sub_mul, hss, one_mul, sub_self]
  have h2 := mem_nonZeroDivisors_iff_right.mp hs _ h1
  linear_combination h2

private theorem exists_mem_basicOpen {X : Scheme.{u}} {V : X.Opens} {n : ℕ}
    (c d : Fin n → ↥Γ(X, V)) (hsum : ∑ i, c i * d i = 1) (w : ↥X) (hw : w ∈ V) :
    ∃ i, w ∈ X.basicOpen (d i) := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, (X.presheaf.germ V w hw).hom (d i)
      ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hcon i ((X.mem_basicOpen (d i) w hw).mpr hu)
  have h1 : (1 : ↥(X.presheaf.stalk w)) ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    have hone : (X.presheaf.germ V w hw).hom (1 : ↥Γ(X, V)) = 1 := map_one _
    rw [← hone, ← hsum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hmem i)
  exact (IsLocalRing.maximalIdeal.isMaximal ↥(X.presheaf.stalk w)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem appTop_eq_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) : f.appLE ⊤ ⊤ h = f.appTop := by
  have h2 : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [Scheme.Hom.appLE, h2]
  rfl

private theorem appLE_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (V' : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ f ⁻¹ᵁ V)
    (e : V' ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U V' e = g.appLE U V e₁ ≫ f.appLE V V' e₂ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem isIso_ι_appLE {W : Scheme.{u}} (U : W.Opens)
    (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : IsIso (U.ι.appLE U ⊤ hle) := by
  have h1 : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h2 : U.ι.appLE U ⊤ hle
      = W.presheaf.map (eqToHom h1).op ≫ (U.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rw [h2, eqToHom_op, eqToHom_map]
  infer_instance

private theorem ι_comp_appTop {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :
    (U.ι ≫ g).appTop = g.appLE ⊤ U hle' ≫ U.ι.appLE U ⊤ hle := by
  rw [← appTop_eq_appLE (U.ι ≫ g) (by simp)]
  exact appLE_comp U.ι g ⊤ U ⊤ hle' hle (by simp)

private theorem exists_sectionIso {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) :
    ∃ e : Γ(W, U) ≅ Γ(U.toScheme, ⊤),
      ∀ r : R, specGlobalHom (U.ι ≫ g) r
        = (CommRingCat.Hom.hom e.hom) (specSectionHom g U r) := by
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have := isIso_ι_appLE U hle
  refine ⟨asIso (U.ι.appLE U ⊤ hle), fun r => ?_⟩
  have hcomp := ι_comp_appTop U g hle hle'
  simp only [specGlobalHom_eq, hcomp, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    specSectionHom_apply]

theorem exists_local_lift_of_isEffectiveCartier {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (hcart : IsEffectiveCartier ((specIdealSheaf I).comap g)) (w : ↥W) :
    ∃ (U : W.Opens) (_ : w ∈ U) (h : U.toScheme ⟶ affineBlowup I),
      h ≫ AffineBlowup.toSpec I = U.ι ≫ g := by
  obtain ⟨V, s, hwV, hs, hspan⟩ := hcart w
  have hmap : Ideal.map (specSectionHom g (V : W.Opens)) I = Ideal.span {s} :=
    (comap_specIdealSheaf_ideal I g V).symm.trans hspan
  obtain ⟨n, a, c, d, hd, hsum⟩ :=
    exists_unit_comb I (specSectionHom g (V : W.Opens)) s hmap hs
  obtain ⟨i, hi⟩ := exists_mem_basicOpen c d hsum w hwV
  have hLoc : IsLocalization.Away (d i) ↥Γ(W, W.basicOpen (d i)) :=
    V.2.isLocalization_basicOpen (d i)
  have hUV : W.basicOpen (d i) ≤ (V : W.Opens) := W.basicOpen_le (d i)
  have : IsAffine (W.basicOpen (d i)).toScheme := V.2.basicOpen (d i)
  have hunit : IsUnit ((W.presheaf.map (homOfLE hUV).op).hom (d i)) :=
    IsLocalization.map_units (M := Submonoid.powers (d i)) _ ⟨d i, Submonoid.mem_powers _⟩
  have hrs : (W.presheaf.map (homOfLE hUV).op).hom s
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (d i)) _ hs
  have hres : ∀ r : R, specSectionHom g (W.basicOpen (d i)) r
      = (W.presheaf.map (homOfLE hUV).op).hom (specSectionHom g (V : W.Opens) r) :=
    fun r => specSectionHom_restrict g hUV r
  have hcomp : specSectionHom g (W.basicOpen (d i))
      = (W.presheaf.map (homOfLE hUV).op).hom.comp (specSectionHom g (V : W.Opens)) :=
    RingHom.ext hres
  have hgenU : Ideal.map (specSectionHom g (W.basicOpen (d i))) I
      = Ideal.span {specSectionHom g (W.basicOpen (d i)) (a i : R)} := by
    have h1 : Ideal.map (specSectionHom g (W.basicOpen (d i))) I
        = Ideal.span {(W.presheaf.map (homOfLE hUV).op).hom (d i)
            * (W.presheaf.map (homOfLE hUV).op).hom s} := by
      rw [hcomp, ← Ideal.map_map, hmap, Ideal.map_span, Set.image_singleton]
      exact (Ideal.span_singleton_mul_left_unit hunit _).symm
    rw [h1, hres (a i : R), hd i, map_mul]
  have hnonZeroDivU : specSectionHom g (W.basicOpen (d i)) (a i : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) := by
    rw [hres, hd i, map_mul]
    exact mul_mem hunit.mem_nonZeroDivisors hrs
  obtain ⟨e, he⟩ := exists_sectionIso (W.basicOpen (d i)) g
  have hgen' : Ideal.map (specGlobalHom ((W.basicOpen (d i)).ι ≫ g)) I
      = Ideal.span {specGlobalHom ((W.basicOpen (d i)).ι ≫ g) (a i : R)} := by
    have e1 : Ideal.map (specGlobalHom ((W.basicOpen (d i)).ι ≫ g)) I
        = Ideal.map (CommRingCat.Hom.hom e.hom)
            (Ideal.map (specSectionHom g (W.basicOpen (d i))) I) := by
      rw [Ideal.map_map]
      exact congrArg (fun ϕ => Ideal.map ϕ I) (RingHom.ext he)
    rw [e1, hgenU, Ideal.map_span, Set.image_singleton, he]
  have hnonZeroDiv' : specGlobalHom ((W.basicOpen (d i)).ι ≫ g) (a i : R)
      ∈ nonZeroDivisors ↥Γ((W.basicOpen (d i)).toScheme, ⊤) := by
    rw [he]
    exact mem_nonZeroDivisors_of_iso e hnonZeroDivU
  obtain ⟨h, hh, -⟩ :=
    exists_lift_affineBlowup I ((W.basicOpen (d i)).ι ≫ g) (a i) hgen' hnonZeroDiv'
  exact ⟨W.basicOpen (d i), hi, h, hh⟩

private def opensCover {W : Scheme.{u}} (U : ↥W → W.Opens) (hU : ∀ w, w ∈ U w) :
    W.OpenCover :=
  Scheme.Cover.mkOfCovers (↥W) (fun w => (U w).toScheme) (fun w => (U w).ι)
    (fun x => ⟨x, ⟨x, hU x⟩, rfl⟩)

theorem exists_global_lift_of_isEffectiveCartier {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (hcart : IsEffectiveCartier ((specIdealSheaf I).comap g)) :
    ∃ h : W ⟶ affineBlowup I, h ≫ AffineBlowup.toSpec I = g := by
  choose U hU h hh using fun w => exists_local_lift_of_isEffectiveCartier I g hcart w
  have hcompat : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine affineBlowup_hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ AffineBlowup.toSpec I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (specIdealSheaf I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((specIdealSheaf I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact IsEffectiveCartier.comap_of_isOpenImmersion hcart _
  refine ⟨(opensCover U hU).glueMorphisms h (fun x y => hcompat x y), ?_⟩
  refine (opensCover U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (opensCover U hU).ι_glueMorphisms h (fun x y => hcompat x y) x]
  exact hh x

theorem isBlowup_affineBlowup_toSpec {R : Type u} [CommRing R] (I : Ideal R) :
    IsBlowup (AffineBlowup.toSpec I) (specIdealSheaf I) := by
  refine And.intro (isEffectiveCartier_comap_toSpec I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := exists_global_lift_of_isEffectiveCartier I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine affineBlowup_hom_ext h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg

end Hironaka
