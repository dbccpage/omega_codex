import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
section
namespace FermatProofs.S_AlgebraicGeometry_eq_of_isStandardSmoothOfRelativeDimension_appLE_of_smoothOfRelativeDimension

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace KaehlerRankOfLocalization

theorem rank_kaehlerDifferential_of_isLocalization
    (A S O : Type u) [CommRing A] [CommRing S] [CommRing O] [Algebra A S] [Algebra S O] [Algebra A O]
    [IsScalarTower A S O] (M : Submonoid S) [IsLocalization M O] [Nontrivial O]
    (r : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension r A S] :
    Module.rank O (Ω[O⁄A]) = r := by
  haveI : Nontrivial S := (algebraMap S O).domain_nontrivial
  haveI : Algebra.IsStandardSmooth A S := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth r
  haveI : IsLocalizedModule M (KaehlerDifferential.map A A S O) := KaehlerDifferential.isLocalizedModule_map A S O M
  let b := Module.Free.chooseBasis S (Ω[S⁄A])
  let b' := b.ofIsLocalizedModule O M (KaehlerDifferential.map A A S O)
  rw [← b'.mk_eq_rank'', ← Module.Free.rank_eq_card_chooseBasisIndex,
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential r]

end KaehlerRankOfLocalization

theorem solution
    {k : Type u} [Field k] {F : Scheme.{u}} (g : F ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    (hg : SmoothOfRelativeDimension n g)
    (m : ℕ) (U : (Spec (CommRingCat.of k)).Opens) (W : F.Opens) (hW : IsAffineOpen W)
    (w : F) (hw : w ∈ W) (e : W ≤ g ⁻¹ᵁ U)
    (hm : (g.appLE U W e).hom.IsStandardSmoothOfRelativeDimension m) : m = n := by
  classical
  obtain ⟨U', hU', V', hV', hwV', e', hn⟩ := hg.exists_isStandardSmoothOfRelativeDimension w

  have hUtop : U = ⊤ := by
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [Subsingleton.elim x (g.base w)]
    exact e hw
  have hU'top : U' = ⊤ := by
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [Subsingleton.elim x (g.base w)]
    exact e' hwV'
  subst hUtop hU'top

  letI algAO : Algebra (Γ(Spec (CommRingCat.of k), ⊤)) (F.presheaf.stalk w) :=
    (g.app ⊤ ≫ F.presheaf.germ (g ⁻¹ᵁ ⊤) w (e hw)).hom.toAlgebra

  letI a₁ : Algebra (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, W) := (g.appLE ⊤ W e).hom.toAlgebra
  haveI : Algebra.IsStandardSmoothOfRelativeDimension m (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, W) := hm
  letI s₁ : Algebra Γ(F, W) (F.presheaf.stalk w) := F.presheaf.algebra_section_stalk (⟨w, hw⟩ : W)
  haveI t₁ : IsScalarTower (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, W) (F.presheaf.stalk w) :=
    IsScalarTower.of_algebraMap_eq' (by
      change (g.app ⊤ ≫ F.presheaf.germ (g ⁻¹ᵁ ⊤) w (e hw)).hom =
        (F.presheaf.germ W w hw).hom.comp (g.appLE ⊤ W e).hom
      rw [← CommRingCat.hom_comp, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res])
  haveI l₁ := hW.isLocalization_stalk ⟨w, hw⟩
  have r₁ := KaehlerRankOfLocalization.rank_kaehlerDifferential_of_isLocalization (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, W)
    (F.presheaf.stalk w) (hW.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl m

  letI a₂ : Algebra (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, V') := (g.appLE ⊤ V' e').hom.toAlgebra
  haveI : Algebra.IsStandardSmoothOfRelativeDimension n (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, V') := hn
  letI s₂ : Algebra Γ(F, V') (F.presheaf.stalk w) := F.presheaf.algebra_section_stalk (⟨w, hwV'⟩ : V')
  haveI t₂ : IsScalarTower (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, V') (F.presheaf.stalk w) :=
    IsScalarTower.of_algebraMap_eq' (by
      change (g.app ⊤ ≫ F.presheaf.germ (g ⁻¹ᵁ ⊤) w (e hw)).hom =
        (F.presheaf.germ V' w hwV').hom.comp (g.appLE ⊤ V' e').hom
      rw [← CommRingCat.hom_comp, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res])
  haveI l₂ := hV'.isLocalization_stalk ⟨w, hwV'⟩
  have r₂ := KaehlerRankOfLocalization.rank_kaehlerDifferential_of_isLocalization (Γ(Spec (CommRingCat.of k), ⊤)) Γ(F, V')
    (F.presheaf.stalk w) (hV'.primeIdealOf ⟨w, hwV'⟩).asIdeal.primeCompl n
  exact_mod_cast r₁.symm.trans r₂
end S_AlgebraicGeometry_eq_of_isStandardSmoothOfRelativeDimension_appLE_of_smoothOfRelativeDimension
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.eq_of_isStandardSmoothOfRelativeDimension_appLE_of_smoothOfRelativeDimension
    {k : Type u} [Field k] {F : Scheme.{u}} (g : F ⟶ Spec (CommRingCat.of k)) (n : ℕ)
    (hg : SmoothOfRelativeDimension n g)
    (m : ℕ) (U : (Spec (CommRingCat.of k)).Opens) (W : F.Opens) (hW : IsAffineOpen W)
    (w : F) (hw : w ∈ W) (e : W ≤ g ⁻¹ᵁ U)
    (hm : (g.appLE U W e).hom.IsStandardSmoothOfRelativeDimension m) : m = n := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_eq_of_isStandardSmoothOfRelativeDimension_appLE_of_smoothOfRelativeDimension.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isStandardSmoothOfRelativeDimension_appLE_fiberToSpecResidueField

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (m : ℕ)
    (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hxV : x ∈ V) (e : V ≤ f ⁻¹ᵁ U)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m) :
    ∃ (U' : (Spec (Y.residueField (f.base x))).Opens) (V' : (f.fiber (f.base x)).Opens) (_ : IsAffineOpen V')
      (_ : f.asFiber x ∈ V') (e' : V' ≤ (f.fiberToSpecResidueField (f.base x)) ⁻¹ᵁ U'),
      ((f.fiberToSpecResidueField (f.base x)).appLE U' V' e').hom.IsStandardSmoothOfRelativeDimension m := by
  classical

  let P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop :=
    fun g => g.IsStandardSmoothOfRelativeDimension m
  have hPi : RingHom.RespectsIso P := RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  have hPb : RingHom.IsStableUnderBaseChange P := RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange m

  set y : Y := f.base x with hy
  let ι : Spec (Y.residueField y) ⟶ Y := Y.fromSpecResidueField y
  have hyU : y ∈ U := e hxV
  have hιU : (⊤ : (Spec (Y.residueField y)).Opens) ≤ ι ⁻¹ᵁ U := by
    intro p _
    show ι.base p ∈ U
    rw [Scheme.fromSpecResidueField_apply]
    exact hyU

  have H : IsPullback (f.fiberι y) (f.fiberToSpecResidueField y) f ι := IsPullback.of_hasPullback f ι
  let V' : (f.fiber y).Opens := (f.fiberι y) ⁻¹ᵁ V ⊓ (f.fiberToSpecResidueField y) ⁻¹ᵁ ⊤
  have H' := Scheme.Hom.isPullback_resLE H hιU e (UY := V') rfl

  haveI : IsAffine U := hU
  haveI : IsAffine V := hV
  haveI : IsAffine (⊤ : (Spec (Y.residueField y)).Opens) := isAffineOpen_top (Spec (Y.residueField y))

  have h1 : P (f.resLE U V e).appTop.hom := (hPi.arrow_mk_iso_iff (arrowResLEAppIso f U V e)).mpr h

  have h2 : P (pullback.fst (ι.resLE U ⊤ hιU) (f.resLE U V e)).appTop.hom :=
    RingHom.IsStableUnderBaseChange.pullback_fst_appTop P hPb hPi _ _ h1

  let c := H'.flip.isoPullback
  have hc : c.hom ≫ pullback.fst _ _ = (f.fiberToSpecResidueField y).resLE ⊤ V' (by simp [V']) :=
    H'.flip.isoPullback_hom_fst
  haveI : IsAffine V' := IsAffine.of_isIso c.hom
  haveI : IsIso c.hom.appTop := by show IsIso (c.hom.app ⊤); infer_instance
  have h3 : P ((f.fiberToSpecResidueField y).resLE ⊤ V' (by simp [V'])).appTop.hom := by
    rw [← hc, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, hPi.cancel_right_isIso]
    exact h2
  have h4 : P ((f.fiberToSpecResidueField y).appLE ⊤ V' (by simp [V'])).hom :=
    (hPi.arrow_mk_iso_iff (arrowResLEAppIso _ ⊤ V' _)).mp h3
  refine ⟨⊤, V', ‹IsAffine V'›, ?_, by simp [V'], h4⟩

  show f.asFiber x ∈ (f.fiberι y) ⁻¹ᵁ V ⊓ (f.fiberToSpecResidueField y) ⁻¹ᵁ ⊤
  refine ⟨?_, trivial⟩
  show (f.fiberι y).base (f.asFiber x) ∈ V
  rw [Scheme.Hom.fiberι_asFiber]
  exact hxV
end S_AlgebraicGeometry_exists_isStandardSmoothOfRelativeDimension_appLE_fiberToSpecResidueField
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension_appLE_fiberToSpecResidueField
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (m : ℕ)
    (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hxV : x ∈ V) (e : V ≤ f ⁻¹ᵁ U)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m) :
    ∃ (U' : (Spec (Y.residueField (f.base x))).Opens) (V' : (f.fiber (f.base x)).Opens) (_ : IsAffineOpen V')
      (_ : f.asFiber x ∈ V') (e' : V' ≤ (f.fiberToSpecResidueField (f.base x)) ⁻¹ᵁ U'),
      ((f.fiberToSpecResidueField (f.base x)).appLE U' V' e').hom.IsStandardSmoothOfRelativeDimension m := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isStandardSmoothOfRelativeDimension_appLE_fiberToSpecResidueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_smoothOfRelativeDimension_of_smooth_of_forall_fiber

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (n : ℕ)
    (h : ∀ y : Y, SmoothOfRelativeDimension n (f.fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n f := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ := Smooth.exists_isStandardSmooth f x

  obtain ⟨m, hm⟩ : ∃ m : ℕ, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m := by
    letI := (f.appLE U V e).hom.toAlgebra
    have : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V) := hstd
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := this
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

  obtain ⟨U', V', hV', hxV', e', hm'⟩ :=
    AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension_appLE_fiberToSpecResidueField f x m U hU V hV hxV e hm
  have hmn : m = n :=
    AlgebraicGeometry.eq_of_isStandardSmoothOfRelativeDimension_appLE_of_smoothOfRelativeDimension
      (f.fiberToSpecResidueField (f.base x)) n (h (f.base x)) m U' V' hV' (f.asFiber x) hxV' e' hm'
  subst hmn
  exact ⟨U, hU, V, hV, hxV, e, hm⟩
end S_AlgebraicGeometry_smoothOfRelativeDimension_of_smooth_of_forall_fiber
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.smoothOfRelativeDimension_of_smooth_of_forall_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (n : ℕ)
    (h : ∀ y : Y, SmoothOfRelativeDimension n (f.fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_smoothOfRelativeDimension_of_smooth_of_forall_fiber.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f]
    (G : RelativeGroupLaw R f) (n : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of R)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = n) :
    SmoothOfRelativeDimension n f := by
  apply AlgebraicGeometry.smoothOfRelativeDimension_of_smooth_of_forall_fiber f n
  intro s

  haveI hsm : Smooth (RelativeGroupLaw.fibreStr f s) := by
    dsimp only [RelativeGroupLaw.fibreStr]
    infer_instance
  obtain ⟨d, hd⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing (G.fibre s)
  haveI := hd

  have hx₀ : (G.one (𝟙 (Spec (CommRingCat.of R)))).1.base s ∈ f.base ⁻¹' {s} := by
    show f.base ((G.one (𝟙 (Spec (CommRingCat.of R)))).1.base s) = s
    have h := (G.one (𝟙 (Spec (CommRingCat.of R)))).2
    have := congrArg (fun φ => φ.base s) h
    simpa using this
  let e₁ : ↥(RelativeGroupLaw.fibreScheme f s) ≃ₜ ↥(f.base ⁻¹' {s}) := f.fiberHomeo s
  let x₁ : ↥(RelativeGroupLaw.fibreScheme f s) := e₁.symm ⟨_, hx₀⟩

  have hK : topologicalKrullDim ↥(RelativeGroupLaw.fibreScheme f s) = n := by
    rw [← hdim s]
    exact IsHomeomorph.topologicalKrullDim_eq e₁ e₁.isHomeomorph

  set y : ↥(Spec (CommRingCat.of (RelativeGroupLaw.baseResidueField s))) := (RelativeGroupLaw.fibreStr f s).base x₁ with hy
  have huniv : (RelativeGroupLaw.fibreStr f s).base ⁻¹' {y} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    show (RelativeGroupLaw.fibreStr f s).base x = y
    exact Subsingleton.elim _ _
  have hK' : topologicalKrullDim ↥((RelativeGroupLaw.fibreStr f s).base ⁻¹' {y}) = n := by
    rw [← hK]
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)).isHomeomorph
  have hd' := AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq
    (RelativeGroupLaw.fibreStr f s) d y ⟨x₁, rfl⟩
  rw [hK'] at hd'
  have hdn : ((n : ℕ∞) : WithBot ℕ∞) = ((d : ℕ) : ℕ∞) := hd'
  have hdn' : d = n := by
    have : (n : ℕ∞) = (d : ℕ∞) := by exact_mod_cast hdn
    exact_mod_cast this.symm
  subst hdn'
  exact hd
end S_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry~smoothOfRelativeDimension_of_smooth_of_forall_fiber NeronModelInfra GoodReductionJacobian Topology"

theorem GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f]
    (G : RelativeGroupLaw R f) (n : ℕ)
    (hdim : ∀ s : ↥(Spec (CommRingCat.of R)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = n) :
    SmoothOfRelativeDimension n f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq.solution
end
