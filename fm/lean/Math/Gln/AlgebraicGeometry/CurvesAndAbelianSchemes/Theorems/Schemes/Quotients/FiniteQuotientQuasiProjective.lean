import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.GradedRings.HomogeneousPrimeAvoidance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proj.BasicOpenCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.CocyclePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.QuasiProjectiveFromCocycle
section
namespace FermatProofs.S_AlgebraicGeometry_exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj

set_option autoImplicit false

universe u v

open CategoryTheory

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsClosedImmersion.of_isPreimmersion Scheme.Hom IsAffine.of_isIso Scheme.Hom.image_preimage_eq_opensRange_inf IsAffine Scheme Proj.mem_basicOpen Proj IsClosedImmersion morphismRestrict_base IsImmersion Proj.isAffineOpen_basicOpen Proj.basicOpen IsAffineOpen Scheme.Opens Scheme.Opens.opensRange_ι"
p2m_open "AlgebraicGeometry"

namespace A1ChartFin

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem Proj.exists_basicOpen_le_forall_mem_of_finset (U : (Proj 𝒜).Opens) (S : Finset (Proj 𝒜))
    (hS : ∀ x ∈ S, x ∈ U) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧ Proj.basicOpen 𝒜 f ≤ U ∧ ∀ x ∈ S, x ∈ Proj.basicOpen 𝒜 f := by
  classical
  set Z : Set (Proj 𝒜) := (U : Set (Proj 𝒜))ᶜ with hZdef
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  set J : HomogeneousIdeal 𝒜 := ProjectiveSpectrum.vanishingIdeal Z with hJdef
  have hZJ : ProjectiveSpectrum.zeroLocus 𝒜 (J : Set A) = Z := by
    rw [hJdef, ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hZ.closure_eq
  have havoid : ∀ p ∈ S.image (fun x : Proj 𝒜 => x.asHomogeneousIdeal),
      ¬ (J ⊓ HomogeneousIdeal.irrelevant 𝒜 ≤ p) := by
    intro p hp hle
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
    change (J ⊓ HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ x.asHomogeneousIdeal.toIdeal at hle
    rw [HomogeneousIdeal.toIdeal_inf, x.isPrime.inf_le] at hle
    rcases hle with hle | hle
    · have hxZ : x ∈ Z := by
        rw [← hZJ]
        exact (ProjectiveSpectrum.mem_zeroLocus 𝒜 x _).mpr hle
      exact hxZ (hS x hxS)
    · exact x.not_irrelevant_le hle
  obtain ⟨n, f, hn, hfn, hfI, hf⟩ :=
    (J ⊓ HomogeneousIdeal.irrelevant 𝒜).exists_homogeneous_pos_mem_forall_notMem inf_le_right
      (S.image fun x : Proj 𝒜 => x.asHomogeneousIdeal)
      (fun p hp => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
        exact x.isPrime)
      havoid
  refine ⟨n, f, hn, hfn, ?_, ?_⟩
  · intro y hy
    by_contra hyU
    have hyZ : y ∈ Z := hyU
    rw [← hZJ] at hyZ
    have hfJ : f ∈ J := (inf_le_left : J ⊓ HomogeneousIdeal.irrelevant 𝒜 ≤ J) hfI
    exact (Proj.mem_basicOpen 𝒜 f y).mp hy ((ProjectiveSpectrum.mem_zeroLocus 𝒜 y _).mp hyZ hfJ)
  · intro x hx
    rw [Proj.mem_basicOpen]
    exact hf _ (Finset.mem_image_of_mem _ hx)

end A1ChartFin

theorem A1ChartFin.isAffineOpen_ι_preimage_of_le {Y : Scheme.{u}} {U V : Y.Opens} (hV : IsAffineOpen V) (h : V ≤ U) :
    IsAffineOpen (U.ι ⁻¹ᵁ V) := by
  have himg : IsAffineOpen (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
    exact hV
  haveI : IsAffine (U.ι ''ᵁ U.ι ⁻¹ᵁ V) := himg
  exact IsAffine.of_isIso (U.ι.isoImage (U.ι ⁻¹ᵁ V)).hom

theorem A1ChartFin.isClosedImmersion_morphismRestrict_of_le_coborderRange {X Y : Scheme.{u}} (ι : X ⟶ Y) [IsImmersion ι]
    (W : Y.Opens) (hW : W ≤ ι.coborderRange) : IsClosedImmersion (ι ∣_ W) := by
  apply IsClosedImmersion.of_isPreimmersion
  have hsub : (Subtype.val : ↥W → ↥Y) ⁻¹' coborder (Set.range ι) = Set.univ :=
    Set.eq_univ_of_forall fun w => hW w.2
  have hcl : (Subtype.val : ↥W → ↥Y) ⁻¹' Set.range ι =
      (Subtype.val : ↥W → ↥Y) ⁻¹' closure (Set.range ι) := by
    conv_lhs => rw [← coborder_inter_closure (s := Set.range ι)]
    rw [Set.preimage_inter, hsub, Set.univ_inter]
  have key : IsClosed ((Subtype.val : ↥W → ↥Y) ⁻¹' Set.range ι) := by
    rw [hcl]; exact isClosed_closure.preimage continuous_subtype_val
  rw [morphismRestrict_base]
  erw [Set.range_restrictPreimage]
  exact key

end AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj.AlgebraicGeometry in
theorem solution
    {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{0}} (ι : X ⟶ Proj 𝒜) [IsImmersion ι] (S : Finset X) :
    ∃ (d : ℕ) (F : A) (_ : F ∈ 𝒜 d), 0 < d ∧ (∀ x ∈ S, x ∈ ι ⁻¹ᵁ Proj.basicOpen 𝒜 F) ∧
      IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen 𝒜 F) ∧ IsClosedImmersion (ι ∣_ Proj.basicOpen 𝒜 F) := by
  classical
  set U := ι.coborderRange with hU
  set g := ι.liftCoborder with hgdef
  have hg : g ≫ U.ι = ι := ι.liftCoborder_ι
  obtain ⟨n, F, hn, hFn, hle, hmem⟩ := A1ChartFin.Proj.exists_basicOpen_le_forall_mem_of_finset 𝒜 U (S.image ι.base) (by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    rw [← hg]
    exact (g.base x).2)
  refine ⟨n, F, hFn, hn, ?_, ?_, ?_⟩
  · intro x hx
    exact hmem _ (Finset.mem_image_of_mem _ hx)
  · have H : IsAffineOpen ((g ≫ U.ι) ⁻¹ᵁ Proj.basicOpen 𝒜 F) :=
      (A1ChartFin.isAffineOpen_ι_preimage_of_le (Proj.isAffineOpen_basicOpen 𝒜 F hFn hn) hle).preimage g
    rwa [hg] at H
  · exact A1ChartFin.isClosedImmersion_morphismRestrict_of_le_coborderRange ι _ hle
end S_AlgebraicGeometry_exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

theorem AlgebraicGeometry.exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj
    {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{0}} (ι : X ⟶ Proj 𝒜) [IsImmersion ι] (S : Finset X) :
    ∃ (d : ℕ) (F : A) (_ : F ∈ 𝒜 d), 0 < d ∧ (∀ x ∈ S, x ∈ ι ⁻¹ᵁ Proj.basicOpen 𝒜 F) ∧
      IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen 𝒜 F) ∧ IsClosedImmersion (ι ∣_ Proj.basicOpen 𝒜 F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace K3Aux

theorem mem_finset_inf {X : Scheme.{0}} {ι : Type} (s : Finset ι) (f : ι → X.Opens) (x : X) :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, TopologicalSpace.Opens.mem_inf, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

theorem preimage_finset_inf {X Y : Scheme.{0}} (φ : X ⟶ Y) {ι : Type} (s : Finset ι) (f : ι → Y.Opens) :
    φ ⁻¹ᵁ (s.inf f) = s.inf fun i => φ ⁻¹ᵁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, Scheme.Hom.preimage_inf, ih]

theorem basicOpen_finset_prod {X : Scheme.{0}} {U : X.Opens} {ι : Type} (s : Finset ι) (f : ι → Γ(X, U)) :
    X.basicOpen (∏ i ∈ s, f i) = U ⊓ s.inf fun i => X.basicOpen (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.inf_insert, Scheme.basicOpen_mul, ih, inf_left_comm]

theorem hom_appLE_congr {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (U : Y.Opens) (V : X.Opens)
    (p₁ : V ≤ f₁ ⁻¹ᵁ U) (p₂ : V ≤ f₂ ⁻¹ᵁ U) (t : Γ(Y, U)) :
    f₁.appLE U V p₁ t = f₂.appLE U V p₂ t := by
  subst h; rfl

theorem map_appLE_apply {X Y : Scheme.{0}} (f : X ⟶ Y) {U : Y.Opens} {V V' : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (hV : V' ≤ V) (t : Γ(Y, U)) :
    X.presheaf.map (homOfLE hV).op (f.appLE U V e t) = f.appLE U V' (hV.trans e) t := by
  have h := CategoryTheory.ConcreteCategory.congr_hom (Scheme.Hom.appLE_map f e (homOfLE hV).op) t
  simpa only [CommRingCat.comp_apply] using h

theorem appLE_map_apply {X Y : Scheme.{0}} (f : X ⟶ Y) {U U' : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (hU : U ≤ U') (t : Γ(Y, U')) :
    f.appLE U V e (Y.presheaf.map (homOfLE hU).op t) = f.appLE U' V (e.trans (f.preimage_mono hU)) t := by
  have h := CategoryTheory.ConcreteCategory.congr_hom (Scheme.Hom.map_appLE f e (homOfLE hU).op) t
  simpa only [CommRingCat.comp_apply] using h

theorem appLE_appLE_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (t : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ t) =
      (f ≫ g).appLE U W (e₂.trans ((Opens.map f.base).map (homOfLE e₁)).le) t := by
  have h := CategoryTheory.ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂) t
  simpa only [CommRingCat.comp_apply] using h

end K3Aux

open K3Aux

theorem solution
    (X : Scheme.{0}) (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X)
    (r : ℕ) (U : Fin r → X.Opens) (w : ∀ i j : Fin r, Γ(X, U i)) (hw1 : ∀ i, w i i = 1)
    (hw2 : ∀ i j k : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
          X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k))
    (hw3 : ∀ i j : Fin r, X.basicOpen (w i j) = U i ⊓ U j) :
    ∃ (U' : Fin r → X.Opens) (hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).hom ⁻¹ᵁ U' i = U' i)
      (w' : ∀ i j : Fin r, Γ(X, U' i)),
      (∀ i, U' i = ⨅ γ : Γ, (ρ γ).hom ⁻¹ᵁ U i) ∧
      (∀ i, w' i i = 1) ∧
      (∀ i j k : Fin r,
        X.presheaf.map (homOfLE (inf_le_left : U' i ⊓ U' j ≤ U' i)).op (w' i k) =
          X.presheaf.map (homOfLE (inf_le_left : U' i ⊓ U' j ≤ U' i)).op (w' i j) *
            X.presheaf.map (homOfLE (inf_le_right : U' i ⊓ U' j ≤ U' j)).op (w' j k)) ∧
      (∀ i j : Fin r, X.basicOpen (w' i j) = U' i ⊓ U' j) ∧
      (∀ (γ : Γ) (i j : Fin r), (ρ γ).hom.appLE (U' i) (U' i) (le_of_eq (hinv γ i).symm) (w' i j) = w' i j)  := by
  classical
  letI : Fintype Γ := Fintype.ofFinite Γ

  let U' : Fin r → X.Opens := fun i => Finset.univ.inf fun γ : Γ => (ρ γ).hom ⁻¹ᵁ U i
  have hle : ∀ (γ : Γ) (i : Fin r), U' i ≤ (ρ γ).hom ⁻¹ᵁ U i := fun γ i => Finset.inf_le (Finset.mem_univ γ)
  have hcomp : ∀ γ δ : Γ, (ρ δ).hom ≫ (ρ γ).hom = (ρ (γ * δ)).hom := fun γ δ => by
    rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul]
  have hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).hom ⁻¹ᵁ U' i = U' i := by
    intro δ i
    change (ρ δ).hom ⁻¹ᵁ (Finset.univ.inf fun γ : Γ => (ρ γ).hom ⁻¹ᵁ U i) = Finset.univ.inf fun γ : Γ => (ρ γ).hom ⁻¹ᵁ U i
    rw [preimage_finset_inf]
    apply le_antisymm
    · apply Finset.le_inf
      intro γ _
      have e : (ρ δ).hom ⁻¹ᵁ ((ρ (γ * δ⁻¹)).hom ⁻¹ᵁ U i) = (ρ γ).hom ⁻¹ᵁ U i := by
        rw [← Scheme.Hom.comp_preimage, hcomp, inv_mul_cancel_right]
      rw [← e]
      exact Finset.inf_le (Finset.mem_univ (γ * δ⁻¹))
    · apply Finset.le_inf
      intro γ _
      rw [← Scheme.Hom.comp_preimage, hcomp]
      exact Finset.inf_le (Finset.mem_univ (γ * δ))

  let w' : ∀ i j : Fin r, Γ(X, U' i) := fun i j => ∏ γ : Γ, (ρ γ).hom.appLE (U i) (U' i) (hle γ i) (w i j)
  refine ⟨U', hinv, w', fun i => (Finset.inf_univ_eq_iInf _), ?_, ?_, ?_, ?_⟩
  ·
    intro i
    simp only [w', hw1, map_one, Finset.prod_const_one]
  ·
    intro i j k
    rw [show w' i k = ∏ γ : Γ, (ρ γ).hom.appLE (U i) (U' i) (hle γ i) (w i k) from rfl,
      show w' i j = ∏ γ : Γ, (ρ γ).hom.appLE (U i) (U' i) (hle γ i) (w i j) from rfl,
      show w' j k = ∏ γ : Γ, (ρ γ).hom.appLE (U j) (U' j) (hle γ j) (w j k) from rfl,
      map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun γ _ => ?_
    rw [map_appLE_apply, map_appLE_apply, map_appLE_apply]

    have e : U' i ⊓ U' j ≤ (ρ γ).hom ⁻¹ᵁ (U i ⊓ U j) := by
      rw [Scheme.Hom.preimage_inf]; exact inf_le_inf (hle γ i) (hle γ j)
    have h := congrArg ((ρ γ).hom.appLE (U i ⊓ U j) (U' i ⊓ U' j) e) (hw2 i j k)
    rw [map_mul, appLE_map_apply, appLE_map_apply, appLE_map_apply] at h
    exact h
  ·
    intro i j
    rw [show w' i j = ∏ γ : Γ, (ρ γ).hom.appLE (U i) (U' i) (hle γ i) (w i j) from rfl, basicOpen_finset_prod]
    simp only [Scheme.basicOpen_appLE, hw3, Scheme.Hom.preimage_inf]
    apply le_antisymm
    · refine inf_le_inf le_rfl ?_
      change (Finset.univ.inf fun γ : Γ => U' i ⊓ ((ρ γ).hom ⁻¹ᵁ U i ⊓ (ρ γ).hom ⁻¹ᵁ U j)) ≤
        Finset.univ.inf fun γ : Γ => (ρ γ).hom ⁻¹ᵁ U j
      exact Finset.inf_mono_fun fun γ _ => inf_le_right.trans inf_le_right
    · refine le_inf inf_le_left (Finset.le_inf fun γ _ => ?_)
      exact le_inf inf_le_left (le_inf (inf_le_left.trans (hle γ i)) (inf_le_right.trans (hle γ j)))
  ·
    intro δ i j
    rw [show w' i j = ∏ γ : Γ, (ρ γ).hom.appLE (U i) (U' i) (hle γ i) (w i j) from rfl, map_prod]
    refine Fintype.prod_equiv (Equiv.mulRight δ) _ _ (fun γ => ?_)
    rw [appLE_appLE_apply, Equiv.coe_mulRight]
    exact hom_appLE_congr (hcomp γ δ) _ _ _ _ _
end S_AlgebraicGeometry_Scheme_exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

theorem AlgebraicGeometry.Scheme.exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite
    (X : Scheme.{0}) (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X)
    (r : ℕ) (U : Fin r → X.Opens) (w : ∀ i j : Fin r, Γ(X, U i)) (hw1 : ∀ i, w i i = 1)
    (hw2 : ∀ i j k : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
          X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k))
    (hw3 : ∀ i j : Fin r, X.basicOpen (w i j) = U i ⊓ U j) :
    ∃ (U' : Fin r → X.Opens) (hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).hom ⁻¹ᵁ U' i = U' i)
      (w' : ∀ i j : Fin r, Γ(X, U' i)),
      (∀ i, U' i = ⨅ γ : Γ, (ρ γ).hom ⁻¹ᵁ U i) ∧
      (∀ i, w' i i = 1) ∧
      (∀ i j k : Fin r,
        X.presheaf.map (homOfLE (inf_le_left : U' i ⊓ U' j ≤ U' i)).op (w' i k) =
          X.presheaf.map (homOfLE (inf_le_left : U' i ⊓ U' j ≤ U' i)).op (w' i j) *
            X.presheaf.map (homOfLE (inf_le_right : U' i ⊓ U' j ≤ U' j)).op (w' j k)) ∧
      (∀ i j : Fin r, X.basicOpen (w' i j) = U' i ⊓ U' j) ∧
      (∀ (γ : Γ) (i j : Fin r), (ρ γ).hom.appLE (U' i) (U' i) (le_of_eq (hinv γ i).symm) (w' i j) = w' i j) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace A2Asm

theorem isAffineOpen_inf_of_isSeparated {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (.of R)) [IsSeparated π]
    {U W : X.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W) : IsAffineOpen (U ⊓ W) := by
  haveI : IsAffineHom (pullback.diagonal π) := inferInstance
  exact isAffineHom_diagonal_iff.mp this ⊤ (isAffineOpen_top _) U (by simp) W (by simp) hU hW

theorem mem_finset_inf {X : Scheme.{0}} {ι : Type} (V : ι → X.Opens) (s : Finset ι) (y : X) :
    y ∈ s.inf V ↔ ∀ i ∈ s, y ∈ V i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.inf_cons, Opens.mem_inf, ih, Finset.forall_mem_cons]

theorem isAffineOpen_finset_inf {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (.of R)) [IsSeparated π]
    {ι : Type} (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) (s : Finset ι) (hs : s.Nonempty) :
    IsAffineOpen (s.inf V) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    rw [Finset.inf_cons]
    by_cases hs' : s.Nonempty
    · exact isAffineOpen_inf_of_isSeparated π (hV a) (ih hs')
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs', Finset.inf_empty, inf_top_eq]; exact hV a

theorem preimage_finset_univ_inf_eq {X : Scheme.{0}} {Γ : Type} [Group Γ] [Fintype Γ] (ρ : Γ →* Aut X)
    (U₀ : X.Opens) (h : Γ) :
    (ρ h).hom ⁻¹ᵁ (Finset.univ.inf fun g : Γ => (ρ g).hom ⁻¹ᵁ U₀) = Finset.univ.inf fun g : Γ => (ρ g).hom ⁻¹ᵁ U₀ := by
  classical
  set V : Γ → X.Opens := fun g => (ρ g).hom ⁻¹ᵁ U₀ with hVdef
  ext y
  constructor
  · intro hy
    have hy' : (ρ h).hom.base y ∈ Finset.univ.inf V := hy
    rw [SetLike.mem_coe, mem_finset_inf]
    intro g _
    have := (mem_finset_inf V _ _).mp hy' (g * h⁻¹) (Finset.mem_univ _)
    show (ρ g).hom.base y ∈ U₀
    have e : (ρ h).hom ≫ (ρ (g * h⁻¹)).hom = (ρ g).hom := by
      rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [← e, Scheme.Hom.comp_base, TopCat.comp_app]
    exact this
  · intro hy
    have hy' : y ∈ Finset.univ.inf V := hy
    show (ρ h).hom.base y ∈ Finset.univ.inf V
    rw [mem_finset_inf]
    intro g _
    have := (mem_finset_inf V _ _).mp hy' (g * h) (Finset.mem_univ _)
    show (ρ g).hom.base ((ρ h).hom.base y) ∈ U₀
    have e : (ρ h).hom ≫ (ρ g).hom = (ρ (g * h)).hom := by
      rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul]
    rw [← TopCat.comp_app, ← Scheme.Hom.comp_base, e]
    exact this

theorem isSeparated_of_isImmersion_proj (B : Type) [CommRing B] {X : Scheme.{0}} (πX : X ⟶ Spec (CommRingCat.of B))
    (m : ℕ) (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B)) [IsImmersion ι]
    (h : ι ≫ ProjSpace.π B m = πX) : IsSeparated πX := by
  rw [← h]; infer_instance

theorem exists_fin_cover {X : Scheme.{0}} [CompactSpace X] (O : X → X.Opens) (hO : ∀ x, x ∈ O x) :
    ∃ (r : ℕ) (c : Fin r → X), (⨆ i, O (c i)) = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (O x : Set X)) (fun x => (O x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hO x⟩)
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, ?_⟩
  apply top_le_iff.mp
  intro y _
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
  obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.mp hx
  exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hxt⟩, by simpa using hyx⟩

theorem proj_basicOpen_pow {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (F : A) (e : ℕ) (he : 0 < e) : Proj.basicOpen 𝒜 (F ^ e) = Proj.basicOpen 𝒜 F := by
  exact Proj.basicOpen_pow 𝒜 F e he

end A2Asm
open A2Asm in
theorem solution
    (B : Type) [CommRing B] (X : Scheme.{0}) [CompactSpace X] (πX : X ⟶ Spec (CommRingCat.of B))
    (hQP : ∃ (qpm : ℕ) (qpι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πX)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πX = πX) :
    ∃ (r : ℕ) (U : Fin r → X.Opens) (hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).hom ⁻¹ᵁ U i = U i)
      (w : ∀ i j : Fin r, Γ(X, U i)),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
      (∀ i, w i i = 1) ∧
      (∀ i j k : Fin r,
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
          X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
            X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k)) ∧
      (∀ i j : Fin r, X.basicOpen (w i j) = U i ⊓ U j) ∧
      (∀ (γ : Γ) (i j : Fin r), (ρ γ).hom.appLE (U i) (U i) (le_of_eq (hinv γ i).symm) (w i j) = w i j) := by
  classical
  haveI : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨m, ι, hι, hιπ⟩ := hQP
  haveI := hι
  haveI : IsSeparated πX := isSeparated_of_isImmersion_proj B πX m ι hιπ

  have hA1 : ∀ x : X, ∃ (d : ℕ) (F : MvPolynomial (Fin (m + 1)) B),
      F ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B d ∧ 0 < d ∧
      (∀ γ : Γ, (ρ γ).hom.base x ∈ ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) F) ∧
      IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) F) := by
    intro x
    obtain ⟨d, F, hFd, hd, hS, isAffineOpen_coverInter, -⟩ :=
      AlgebraicGeometry.exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) ι (Finset.univ.image fun γ : Γ => (ρ γ).hom.base x)
    exact ⟨d, F, hFd, hd, fun γ => hS _ (Finset.mem_image_of_mem _ (Finset.mem_univ γ)), isAffineOpen_coverInter⟩
  choose d F hFd hd hmem isAffineOpen_coverInter using hA1

  set O : X → X.Opens := fun x => ⨅ γ : Γ, (ρ γ).hom ⁻¹ᵁ (ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) (F x)) with hOdef
  have hO : ∀ x, x ∈ O x := by
    intro x
    show x ∈ (⨅ γ : Γ, (ρ γ).hom ⁻¹ᵁ (ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) (F x)) : X.Opens)
    rw [← Finset.inf_univ_eq_iInf, mem_finset_inf]
    intro γ _
    exact hmem x γ
  obtain ⟨r, c, hcov⟩ := exists_fin_cover O hO

  set D : ℕ := ∏ i : Fin r, d (c i) with hDdef
  have hDpos : 0 < D := Finset.prod_pos fun i _ => hd (c i)
  have hdvd : ∀ i : Fin r, d (c i) ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  set e : Fin r → ℕ := fun i => D / d (c i) with hedef
  have he : ∀ i, e i * d (c i) = D := fun i => Nat.div_mul_cancel (hdvd i)
  have hepos : ∀ i, 0 < e i := fun i => Nat.div_pos (Nat.le_of_dvd hDpos (hdvd i)) (hd (c i))
  set G : Fin r → MvPolynomial (Fin (m + 1)) B := fun i => F (c i) ^ e i with hGdef
  have hG : ∀ i, G i ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B D := by
    intro i
    have := SetLike.pow_mem_graded (e i) (hFd (c i))
    rwa [smul_eq_mul, he i] at this
  have hGF : ∀ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) (G i) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) (F (c i)) := fun i =>
    proj_basicOpen_pow _ _ _ (hepos i)

  obtain ⟨v, hVaff, hv1, hv2, hv3⟩ := AlgebraicGeometry.Proj.exists_cocycle_basicOpen_eq_inf_of_mem_of_pos (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) hDpos G hG
  obtain ⟨hu1, hu2, hu3⟩ := AlgebraicGeometry.Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf ι (fun i => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) (G i)) v hv1 hv2 hv3
  obtain ⟨U', hinv, w', hU', h1, h2, h3, h4⟩ := AlgebraicGeometry.Scheme.exists_invariant_cocycle_basicOpen_eq_iInf_preimage_of_finite X Γ ρ r
    (fun i => ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B) (G i))
    (fun i j => ι.app _ (v i j)) hu1 hu2 hu3
  refine ⟨r, U', hinv, w', ?_, ?_, h1, h2, h3, h4⟩
  · intro i
    rw [hU' i, ← Finset.inf_univ_eq_iInf]
    apply isAffineOpen_finset_inf πX _ _ _ Finset.univ_nonempty
    intro γ
    rw [hGF i]
    exact (isAffineOpen_coverInter (c i)).preimage_of_isIso (ρ γ).hom
  · have : (fun i => U' i) = fun i => O (c i) := by
      funext i
      rw [hU' i]
      show (⨅ γ : Γ, (ρ γ).hom ⁻¹ᵁ (ι ⁻¹ᵁ Proj.basicOpen _ (G i))) = ⨅ γ : Γ, (ρ γ).hom ⁻¹ᵁ (ι ⁻¹ᵁ Proj.basicOpen _ (F (c i)))
      rw [hGF i]
    show (⨆ i, U' i) = ⊤
    rw [this]
    exact hcov
end S_AlgebraicGeometry_Scheme_exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj
end FermatProofs
end
section

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

theorem AlgebraicGeometry.Scheme.exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj
    (B : Type) [CommRing B] (X : Scheme.{0}) [CompactSpace X] (πX : X ⟶ Spec (CommRingCat.of B))
    (hQP : ∃ (qpm : ℕ) (qpι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πX)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πX = πX) :
    ∃ (r : ℕ) (U : Fin r → X.Opens) (hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).hom ⁻¹ᵁ U i = U i)
      (w : ∀ i j : Fin r, Γ(X, U i)),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
      (∀ i, w i i = 1) ∧
      (∀ i j k : Fin r,
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
          X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
            X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k)) ∧
      (∀ i j : Fin r, X.basicOpen (w i j) = U i ⊓ U j) ∧
      (∀ (γ : Γ) (i j : Fin r), (ρ γ).hom.appLE (U i) (U i) (le_of_eq (hinv γ i).symm) (w i j) = w i j) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_affineCover_cocycle_basicOpen_eq_of_quotient_of_invariant

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace QPB

universe u
variable {X Y : Scheme.{u}}

noncomputable abbrev rO {A B : X.Opens} (h : B ≤ A) : Γ(X, A) →+* Γ(X, B) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem restrictionMap_restrictionMap {A B C : X.Opens} (hBA : B ≤ A) (hCB : C ≤ B) (g : Γ(X, A)) :
    rO hCB (rO hBA g) = rO (hCB.trans hBA) g := by
  change (X.presheaf.map (homOfLE hBA).op ≫ X.presheaf.map (homOfLE hCB).op).hom g = _
  rw [← Functor.map_comp]; rfl

theorem restrictionMap_refl {A : X.Opens} (g : Γ(X, A)) : rO (le_refl A) g = g := by
  change (X.presheaf.map (homOfLE (le_refl A)).op).hom g = g
  rw [Subsingleton.elim (homOfLE (le_refl A)) (𝟙 A), op_id, X.presheaf.map_id]; rfl

theorem restrictionMap_restrictionMap_self {A B : X.Opens} (h : B ≤ A) (h' : A ≤ B) (g : Γ(X, B)) : rO h (rO h' g) = g := by
  rw [restrictionMap_restrictionMap]; exact restrictionMap_refl g

variable (q : X ⟶ Y)

theorem preimage_injective (hsurj : Function.Surjective q.base) {V V' : Y.Opens}
    (h : q ⁻¹ᵁ V = q ⁻¹ᵁ V') : V = V' := by
  ext1
  have := congrArg (fun W : X.Opens => (W : Set X)) h
  simpa [Set.preimage_eq_preimage hsurj] using this

theorem restrict_appLE_eq_appLE_trans {V : Y.Opens} {U U' : X.Opens} (e : U ≤ q ⁻¹ᵁ V) (h : U' ≤ U) (s : Γ(Y, V)) :
    rO h (q.appLE V U e s) = q.appLE V U' (h.trans e) s := by
  change (q.appLE V U e ≫ X.presheaf.map (homOfLE h).op) s = _
  rw [Scheme.Hom.appLE_map]

theorem appLE_restrictOpen {V V' : Y.Opens} {U : X.Opens} (h : V' ≤ V) (e : U ≤ q ⁻¹ᵁ V') (s : Γ(Y, V)) :
    q.appLE V' U e (rO h s) = q.appLE V U (e.trans (q.preimage_mono h)) s := by
  change (Y.presheaf.map (homOfLE h).op ≫ q.appLE V' U e) s = _
  rw [Scheme.Hom.map_appLE]

theorem appLE_injective (hinj : ∀ V : Y.Opens, Function.Injective (q.app V))
    {V : Y.Opens} {U : X.Opens} (hU : q ⁻¹ᵁ V = U) :
    Function.Injective (q.appLE V U hU.ge) := by
  intro a b hab
  have := congrArg (rO hU.le) hab
  rw [restrict_appLE_eq_appLE_trans, restrict_appLE_eq_appLE_trans, Scheme.Hom.appLE_eq_app] at this
  exact hinj V this

end QPB

open QPB in
theorem solution
    (X Y : Scheme.{0}) (Γ : Type) [Group Γ] (ρ : Γ →* Aut X)
    (q : X ⟶ Y) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hsurj : Function.Surjective q.base)
    (hinj : ∀ V : Y.Opens, Function.Injective (q.app V))
    (hrange : ∀ V : Y.Opens, Set.range (q.app V) =
      {t | ∀ γ : Γ, (ρ γ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq γ]) t = t})
    (hdesc : ∀ U : X.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : Y.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U)
    (r : ℕ) (U : Fin r → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i))
    (hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).hom ⁻¹ᵁ U i = U i) (hcov : (⨆ i, U i) = ⊤)
    (w : ∀ i j : Fin r, Γ(X, U i)) (hw1 : ∀ i, w i i = 1)
    (hw2 : ∀ i j k : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
          X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k))
    (hw3 : ∀ i j : Fin r, X.basicOpen (w i j) = U i ⊓ U j)
    (hw4 : ∀ (γ : Γ) (i j : Fin r), (ρ γ).hom.appLE (U i) (U i) (le_of_eq (hinv γ i).symm) (w i j) = w i j) :
    ∃ (V : Fin r → Y.Opens) (v : ∀ i j : Fin r, Γ(Y, V i)),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, q ⁻¹ᵁ V i = U i) ∧ (⨆ i, V i) = ⊤ ∧
      (∀ i, v i i = 1) ∧
      (∀ i j k : Fin r,
        Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (v i k) =
          Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (v i j) *
            Y.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (v j k)) ∧
      (∀ i j : Fin r, Y.basicOpen (v i j) = V i ⊓ V j) ∧
      (∀ (i j : Fin r) (e : U i ≤ q ⁻¹ᵁ V i), q.appLE (V i) (U i) e (v i j) = w i j) := by
  classical

  choose V hVaff hVU using fun i => hdesc (U i) (hUaff i) (fun γ => hinv γ i)

  have hdes : ∀ (i : Fin r) (t : Γ(X, U i)),
      (∀ γ : Γ, (ρ γ).hom.appLE (U i) (U i) (le_of_eq (hinv γ i).symm) t = t) →
      ∃ s : Γ(Y, V i), q.appLE (V i) (U i) (hVU i).ge s = t := by
    intro i t ht
    have hmem : rO (hVU i).le t ∈ Set.range (q.app (V i)) := by
      rw [hrange]
      intro γ
      have e1 : q ⁻¹ᵁ V i ≤ (ρ γ).hom ⁻¹ᵁ U i := (hVU i).le.trans (le_of_eq (hinv γ i).symm)
      calc (ρ γ).hom.appLE (q ⁻¹ᵁ V i) (q ⁻¹ᵁ V i) _ (rO (hVU i).le t)
          = (ρ γ).hom.appLE (U i) (q ⁻¹ᵁ V i) e1 t := by
            change (X.presheaf.map (homOfLE (hVU i).le).op ≫ (ρ γ).hom.appLE _ _ _) t = _
            rw [Scheme.Hom.map_appLE]
        _ = rO (hVU i).le ((ρ γ).hom.appLE (U i) (U i) (le_of_eq (hinv γ i).symm) t) := by
            change _ = ((ρ γ).hom.appLE _ _ _ ≫ X.presheaf.map (homOfLE (hVU i).le).op) t
            rw [Scheme.Hom.appLE_map]
        _ = rO (hVU i).le t := by rw [ht γ]
    obtain ⟨s, hs⟩ := hmem
    refine ⟨s, ?_⟩
    have : q.appLE (V i) (U i) (hVU i).ge s = rO (hVU i).ge (q.app (V i) s) := by
      rw [← Scheme.Hom.appLE_eq_app, restrict_appLE_eq_appLE_trans]
    rw [this, hs, restrictionMap_restrictionMap_self]
  choose v hv using fun i j => hdes i (w i j) (fun γ => hw4 γ i j)
  have hTinj : ∀ i, Function.Injective (q.appLE (V i) (U i) (hVU i).ge) :=
    fun i => appLE_injective q hinj (hVU i)
  have hw2' : ∀ i j k : Fin r, rO (inf_le_left : U i ⊓ U j ≤ U i) (w i k) =
      rO (inf_le_left : U i ⊓ U j ≤ U i) (w i j) * rO (inf_le_right : U i ⊓ U j ≤ U j) (w j k) := hw2
  refine ⟨V, v, hVaff, hVU, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine top_le_iff.mp fun y _ => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ (⨆ i, U i : X.Opens) := by rw [hcov]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    rw [← hVU i] at hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  ·
    intro i
    apply hTinj i
    rw [hv, hw1, map_one]
  ·
    intro i j k
    change rO (inf_le_left : V i ⊓ V j ≤ V i) (v i k) =
      rO (inf_le_left : V i ⊓ V j ≤ V i) (v i j) * rO (inf_le_right : V i ⊓ V j ≤ V j) (v j k)
    have hVUij : q ⁻¹ᵁ (V i ⊓ V j) = U i ⊓ U j := by
      rw [Scheme.Hom.preimage_inf, hVU, hVU]
    apply appLE_injective q hinj hVUij
    rw [map_mul, appLE_restrictOpen, appLE_restrictOpen, appLE_restrictOpen,
      ← restrict_appLE_eq_appLE_trans q (hVU i).ge inf_le_left, ← restrict_appLE_eq_appLE_trans q (hVU i).ge inf_le_left,
      ← restrict_appLE_eq_appLE_trans q (hVU j).ge inf_le_right, hv, hv, hv, hw2']
  ·
    intro i j
    apply preimage_injective q hsurj
    have h1 := Scheme.basicOpen_appLE q (U i) (V i) (hVU i).ge (v i j)
    rw [hv, hw3] at h1
    have h2 : q ⁻¹ᵁ Y.basicOpen (v i j) ≤ U i := (q.preimage_mono (Y.basicOpen_le _)).trans (hVU i).le
    rw [inf_eq_right.mpr h2] at h1
    rw [← h1, Scheme.Hom.preimage_inf, hVU, hVU]
  · intro i j e
    exact hv i j
end S_AlgebraicGeometry_Scheme_exists_affineCover_cocycle_basicOpen_eq_of_quotient_of_invariant
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

theorem AlgebraicGeometry.Scheme.exists_affineCover_cocycle_basicOpen_eq_of_quotient_of_invariant
    (X Y : Scheme.{0}) (Γ : Type) [Group Γ] (ρ : Γ →* Aut X)
    (q : X ⟶ Y) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hsurj : Function.Surjective q.base)
    (hinj : ∀ V : Y.Opens, Function.Injective (q.app V))
    (hrange : ∀ V : Y.Opens, Set.range (q.app V) =
      {t | ∀ γ : Γ, (ρ γ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq γ]) t = t})
    (hdesc : ∀ U : X.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : Y.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U)
    (r : ℕ) (U : Fin r → X.Opens) (hUaff : ∀ i, IsAffineOpen (U i))
    (hinv : ∀ (γ : Γ) (i : Fin r), (ρ γ).hom ⁻¹ᵁ U i = U i) (hcov : (⨆ i, U i) = ⊤)
    (w : ∀ i j : Fin r, Γ(X, U i)) (hw1 : ∀ i, w i i = 1)
    (hw2 : ∀ i j k : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
          X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k))
    (hw3 : ∀ i j : Fin r, X.basicOpen (w i j) = U i ⊓ U j)
    (hw4 : ∀ (γ : Γ) (i j : Fin r), (ρ γ).hom.appLE (U i) (U i) (le_of_eq (hinv γ i).symm) (w i j) = w i j) :
    ∃ (V : Fin r → Y.Opens) (v : ∀ i j : Fin r, Γ(Y, V i)),
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, q ⁻¹ᵁ V i = U i) ∧ (⨆ i, V i) = ⊤ ∧
      (∀ i, v i i = 1) ∧
      (∀ i j k : Fin r,
        Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (v i k) =
          Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (v i j) *
            Y.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (v j k)) ∧
      (∀ i j : Fin r, Y.basicOpen (v i j) = V i ⊓ V j) ∧
      (∀ (i j : Fin r) (e : U i ≤ q ⁻¹ᵁ V i), q.appLE (V i) (U i) e (v i j) = w i j) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_affineCover_cocycle_basicOpen_eq_of_quotient_of_invariant.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isImmersion_proj_of_isIntegralHom_of_quotient_of_finite_of_isImmersion_proj
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    (B : Type) [CommRing B] (X Y : Scheme.{0}) (πX : X ⟶ Spec (CommRingCat.of B)) (πY : Y ⟶ Spec (CommRingCat.of B))
    (hQP : ∃ (qpm : ℕ) (qpι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πX)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πX = πX)
    (q : X ⟶ Y) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πY = πX)
    (hint : IsIntegralHom q) (isAffineOpen_coverInter : IsAffineHom q) (hsurj : Function.Surjective q.base)
    (exists_place_above₆ : ∀ x x' : X, q.base x = q.base x' ↔ ∃ γ : Γ, (ρ γ).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (q.app V))
    (hrange : ∀ V : Y.Opens, Set.range (q.app V) =
      {t | ∀ γ : Γ, (ρ γ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq γ]) t = t})
    (hdesc : ∀ U : X.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : Y.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U)
    (hsepY : IsSeparated πY) (hqcY : QuasiCompact πY) (hfpY : LocallyOfFinitePresentation πY) :
    ∃ (qpn : ℕ) (qpι : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πY := by
  haveI : IsAffineHom q := isAffineOpen_coverInter
  haveI : QuasiCompact πY := hqcY
  haveI : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace πY
  haveI : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  haveI : LocallyOfFinitePresentation πY := hfpY
  obtain ⟨r, U, hinv, w, hUaff, hcov, hw1, hw2, hw3, hw4⟩ :=
    AlgebraicGeometry.Scheme.exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj
      B X πX hQP Γ ρ hρ
  obtain ⟨V, v, hVaff, -, hVcov, hv1, hv2, hv3, -⟩ :=
    AlgebraicGeometry.Scheme.exists_affineCover_cocycle_basicOpen_eq_of_quotient_of_invariant
      X Y Γ ρ q hq hsurj hinj hrange hdesc r U hUaff hinv hcov w hw1 hw2 hw3 hw4
  exact AlgebraicGeometry.Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType
    B Y πY r V hVaff hVcov v hv1 hv2 hv3
end S_AlgebraicGeometry_Scheme_exists_isImmersion_proj_of_isIntegralHom_of_quotient_of_finite_of_isImmersion_proj
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_isImmersion_proj_of_isIntegralHom_of_quotient_of_finite_of_isImmersion_proj
    (B : Type) [CommRing B] (X Y : Scheme.{0}) (πX : X ⟶ Spec (CommRingCat.of B)) (πY : Y ⟶ Spec (CommRingCat.of B))
    (hQP : ∃ (qpm : ℕ) (qpι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πX)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut X) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πX = πX)
    (q : X ⟶ Y) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πY = πX)
    (hint : IsIntegralHom q) (isAffineOpen_coverInter : IsAffineHom q) (hsurj : Function.Surjective q.base)
    (exists_place_above₆ : ∀ x x' : X, q.base x = q.base x' ↔ ∃ γ : Γ, (ρ γ).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (q.app V))
    (hrange : ∀ V : Y.Opens, Set.range (q.app V) =
      {t | ∀ γ : Γ, (ρ γ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq γ]) t = t})
    (hdesc : ∀ U : X.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : Y.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U)
    (hsepY : IsSeparated πY) (hqcY : QuasiCompact πY) (hfpY : LocallyOfFinitePresentation πY) :
    ∃ (qpn : ℕ) (qpι : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πY := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isImmersion_proj_of_isIntegralHom_of_quotient_of_finite_of_isImmersion_proj.solution
end
