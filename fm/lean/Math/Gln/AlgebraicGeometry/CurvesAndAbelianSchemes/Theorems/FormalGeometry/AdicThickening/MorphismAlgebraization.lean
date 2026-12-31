import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.AdicThickening
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FormalFunctions.UniqueLiftOfHomomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FormalFunctions.GrothendieckExistenceProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Projective.SegreEmbedding
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.AdicThickenings.IsomorphismCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.AdicThickening.MorphismUniqueness
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_pushforwardUnit_and_exists_affHom_of_forall_isFinite_isPullback

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace AdicSystemPushforwardCoherent

open AlgebraicGeometry.OModulePresheaf

section PushoutSurj

variable {A B C P : CommRingCat.{u}} {f : A ⟶ C} {q : A ⟶ B} {inl : C ⟶ P} {inr : B ⟶ P}

theorem surjective_and_ker_eq_of_isPushout (h : IsPushout f q inl inr) (hq : Function.Surjective q.hom) :
    Function.Surjective inl.hom ∧ RingHom.ker inl.hom = Ideal.map f.hom (RingHom.ker q.hom) := by
  classical
  set J : Ideal C := Ideal.map f.hom (RingHom.ker q.hom) with hJ

  have hJle : J ≤ RingHom.ker inl.hom := by
    rw [hJ, Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    have hw := congrArg (fun φ : A ⟶ P => φ.hom a) h.w
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hw
    rw [hw, RingHom.mem_ker.mp ha, map_zero]

  let toQ : C ⟶ CommRingCat.of (C ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hker : RingHom.ker q.hom ≤ RingHom.ker ((Ideal.Quotient.mk J).comp f.hom) := by
    intro a ha
    simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  let k₀ : B →+* C ⧸ J := RingHom.liftOfSurjective q.hom hq ⟨(Ideal.Quotient.mk J).comp f.hom, hker⟩
  have hk₀ : ∀ a, k₀ (q.hom a) = Ideal.Quotient.mk J (f.hom a) := fun a =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ a
  let k : B ⟶ CommRingCat.of (C ⧸ J) := CommRingCat.ofHom k₀
  have w : f ≫ toQ = q ≫ k := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, toQ, k, CommRingCat.hom_ofHom]
    exact (hk₀ a).symm
  let d : P ⟶ CommRingCat.of (C ⧸ J) := h.desc toQ k w
  have hd : inl ≫ d = toQ := h.inl_desc toQ k w
  let u₀ : C ⧸ J →+* P := Ideal.Quotient.lift J inl.hom fun c hc => hJle hc
  have hu₀ : ∀ c, u₀ (Ideal.Quotient.mk J c) = inl.hom c := fun c => Ideal.Quotient.lift_mk J _ _
  let u : CommRingCat.of (C ⧸ J) ⟶ P := CommRingCat.ofHom u₀
  have hu : toQ ≫ u = inl := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, toQ, u, CommRingCat.hom_ofHom]
    exact hu₀ c

  have hdu : d ≫ u = 𝟙 P := by
    apply h.hom_ext
    · rw [← Category.assoc, hd, hu, Category.comp_id]
    · rw [Category.comp_id, ← Category.assoc, h.inr_desc toQ k w]
      refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
      obtain ⟨a, rfl⟩ := hq b
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, k, u, CommRingCat.hom_ofHom]
      rw [hk₀ a, hu₀]
      have hw := congrArg (fun φ : A ⟶ P => φ.hom a) h.w
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hw
      exact hw

  have hud : u ≫ d = 𝟙 _ := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id, RingHom.id_apply,
      u, CommRingCat.hom_ofHom]
    rw [hu₀]
    have := congrArg (fun φ : C ⟶ _ => φ.hom c) hd
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, toQ, CommRingCat.hom_ofHom] at this
    exact this
  have hu_surj : Function.Surjective u.hom := by
    intro p
    refine ⟨d.hom p, ?_⟩
    have := congrArg (fun φ : P ⟶ P => φ.hom p) hdu
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at this
    exact this
  have hu_inj : Function.Injective u.hom := by
    intro x y hxy
    have hx := congrArg (fun φ : CommRingCat.of (C ⧸ J) ⟶ _ => φ.hom x) hud
    have hy := congrArg (fun φ : CommRingCat.of (C ⧸ J) ⟶ _ => φ.hom y) hud
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  have hinl : ∀ c, inl.hom c = u.hom (Ideal.Quotient.mk J c) := fun c => (hu₀ c).symm
  refine ⟨?_, ?_⟩
  · intro p
    obtain ⟨x, hx⟩ := hu_surj p
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨c, (hinl c).trans hx⟩
  · ext c
    rw [RingHom.mem_ker, hinl, ← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hc
      exact hu_inj (hc.trans (map_zero u.hom).symm)
    · intro hc
      rw [hc, map_zero]

end PushoutSurj

section PushUnit

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (π : V ⟶ Spec (.of R)) (ι : Z ⟶ V)

theorem res_rfl (W : Z.Opens) (x : Γ(Z, W)) : Z.presheaf.map (homOfLE (le_refl W)).op x = x := by
  rw [Subsingleton.elim (homOfLE (le_refl W)).op (𝟙 (op W)), Z.presheaf.map_id]; rfl

theorem appLE_rfl_apply (U : V.Opens) (a : Γ(V, U)) : ι.appLE U (ι ⁻¹ᵁ U) le_rfl a = ι.app U a := by
  show Z.presheaf.map (homOfLE (le_refl _)).op (ι.app U a) = _
  exact res_rfl (ι ⁻¹ᵁ U) _

theorem isCoherent_pushforwardUnit [IsFinite ι] : (pushforwardUnit π ι).IsCoherent := by
  intro U
  have hfin : (ι.app U.1).hom.Finite := IsFinite.finite_app ι U.1 U.2

  have hmod : (pushforwardUnit π ι).moduleSections U.1 =
      (ι.app U.1).hom.toAlgebra.toModule := by
    refine Module.ext' _ _ fun a x => ?_
    show ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl a * (show Γ(Z, ι ⁻¹ᵁ U.1) from x) =
      ι.app U.1 a * (show Γ(Z, ι ⁻¹ᵁ U.1) from x)
    rw [appLE_rfl_apply]
  rw [hmod]
  exact hfin

theorem loc_core [IsAffineHom ι] (U : V.affineOpens) (g : Γ(Z, ι ⁻¹ᵁ U.1)) (W' : Z.Opens) (hle : W' ≤ ι ⁻¹ᵁ U.1)
    (hW' : W' = Z.basicOpen g) :
    (∀ x : Γ(Z, W'), ∃ (n : ℕ) (y : Γ(Z, ι ⁻¹ᵁ U.1)),
        Z.presheaf.map (homOfLE hle).op y = Z.presheaf.map (homOfLE hle).op (g ^ n) * x) ∧
      (∀ y : Γ(Z, ι ⁻¹ᵁ U.1), Z.presheaf.map (homOfLE hle).op y = 0 → ∃ n : ℕ, g ^ n * y = 0) := by
  subst hW'
  have hW : IsAffineOpen (ι ⁻¹ᵁ U.1) := U.2.preimage ι
  haveI : IsLocalization.Away g Γ(Z, Z.basicOpen g) := hW.isLocalization_basicOpen g
  have halg : ∀ y : Γ(Z, ι ⁻¹ᵁ U.1),
      algebraMap Γ(Z, ι ⁻¹ᵁ U.1) Γ(Z, Z.basicOpen g) y = Z.presheaf.map (homOfLE hle).op y := fun y => by
    rw [Subsingleton.elim (homOfLE hle) (homOfLE (Z.basicOpen_le g))]; rfl
  constructor
  · intro x
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) x
    refine ⟨n, y, ?_⟩
    rw [← halg, ← halg, ← h, mul_comm]
  · intro y hy
    rw [← halg] at hy
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).mp hy
    exact ⟨n, hn⟩

theorem preimage_basicOpen_eq (U : V.affineOpens) (f : Γ(V, U.1)) :
    ι ⁻¹ᵁ V.basicOpen f = Z.basicOpen (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl f) := by
  rw [appLE_rfl_apply]; exact Scheme.preimage_basicOpen ι f

theorem pre_le (U : V.affineOpens) (f : Γ(V, U.1)) : ι ⁻¹ᵁ V.basicOpen f ≤ ι ⁻¹ᵁ U.1 :=
  fun _ hx => V.basicOpen_le f hx

theorem smul_basicOpen (U : V.affineOpens) (f : Γ(V, U.1)) (a : Γ(V, U.1)) (x : Γ(Z, ι ⁻¹ᵁ V.basicOpen f)) :
    ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom a •
        (show (pushforwardUnit π ι).obj (V.basicOpen f) from x)) =
      (show (pushforwardUnit π ι).obj (V.basicOpen f) from
        Z.presheaf.map (homOfLE (pre_le ι U f)).op (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl a) * x) := by
  show ι.appLE (V.basicOpen f) (ι ⁻¹ᵁ V.basicOpen f) le_rfl ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op) a) * x
    = _
  congr 1
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem smul_top (U : V.affineOpens) (a : Γ(V, U.1)) (y : Γ(Z, ι ⁻¹ᵁ U.1)) :
    (a • (show (pushforwardUnit π ι).obj U.1 from y)) =
      (show (pushforwardUnit π ι).obj U.1 from ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl a * y) := rfl

theorem res_eq (U : V.affineOpens) (f : Γ(V, U.1)) (y : Γ(Z, ι ⁻¹ᵁ U.1)) :
    (pushforwardUnit π ι).res (V.basicOpen_le f) (show (pushforwardUnit π ι).obj U.1 from y) =
      (show (pushforwardUnit π ι).obj (V.basicOpen f) from Z.presheaf.map (homOfLE (pre_le ι U f)).op y) := by
  show Z.presheaf.map _ y = _
  rw [Subsingleton.elim (homOfLE ((Opens.map ι.base).monotone (V.basicOpen_le f))) (homOfLE (pre_le ι U f))]

theorem isQuasicoherent_pushforwardUnit [IsAffineHom ι] : (pushforwardUnit π ι).IsQuasicoherent := by
  intro U f
  set g : Γ(Z, ι ⁻¹ᵁ U.1) := ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl f with hg
  obtain ⟨h1, h2⟩ := loc_core ι U g (ι ⁻¹ᵁ V.basicOpen f) (pre_le ι U f) (preimage_basicOpen_eq ι U f)
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := h1 x
    refine ⟨n, y, ?_⟩
    rw [res_eq, smul_basicOpen]
    show Z.presheaf.map (homOfLE (pre_le ι U f)).op y =
      Z.presheaf.map (homOfLE (pre_le ι U f)).op (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl (f ^ n)) *
        (show Γ(Z, ι ⁻¹ᵁ V.basicOpen f) from x)
    rw [map_pow (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom]
    exact hy
  · intro y hy
    rw [res_eq] at hy
    obtain ⟨n, hn⟩ := h2 y hy
    refine ⟨n, ?_⟩
    rw [smul_top]
    show ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl (f ^ n) * (show Γ(Z, ι ⁻¹ᵁ U.1) from y) = 0
    rw [map_pow (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom]
    exact hn

end PushUnit

section Torsion

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (π : V ⟶ Spec (.of R)) (ι : Z ⟶ V)

theorem appLE_congr_hom {X Y : Scheme.{u}} {k k' : X ⟶ Y} (e : k = k') (U : Y.Opens) (W : X.Opens)
    (h : W ≤ k ⁻¹ᵁ U) (h' : W ≤ k' ⁻¹ᵁ U) : k.appLE U W h = k'.appLE U W h' := by
  subst e; rfl

theorem algebraMap_eq_of_fac {A : Type u} [CommRing A] [Algebra R A] (p : Z ⟶ Spec (.of A))
    (hp : ι ≫ π = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) (W : Z.Opens) (r : R) :
    (Scheme.TwoAffineOpenCover.algebraOfHom (ι ≫ π) W).algebraMap r =
      (p.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap R A r)) := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
  rw [appLE_congr_hom hp ⊤ W le_top le_top]
  have h1 : (Spec.map (CommRingCat.ofHom (algebraMap R A))).appLE ⊤ ⊤ le_top ≫ p.appLE ⊤ W le_top =
      (p ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))).appLE ⊤ W le_top :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  rw [← h1, CommRingCat.comp_apply]
  congr 1
  have h2 : CommRingCat.ofHom (algebraMap R A) ≫ (Scheme.ΓSpecIso (.of A)).inv =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have h3 : (Spec.map (CommRingCat.ofHom (algebraMap R A))).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [h3, ← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
  rfl

theorem smul_top_eq_bot_of_fac {A : Type u} [CommRing A] [Algebra R A] (p : Z ⟶ Spec (.of A))
    (hp : ι ≫ π = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) (J : Ideal R)
    (hJ : ∀ r ∈ J, algebraMap R A r = 0) (U : V.Opens) :
    J • (⊤ : Submodule R ((pushforwardUnit π ι).obj U)) = ⊥ := by
  refine le_bot_iff.mp (Submodule.smul_le.mpr fun r hr x _ => ?_)
  rw [Submodule.mem_bot]
  show (Scheme.TwoAffineOpenCover.algebraOfHom (ι ≫ π) (ι ⁻¹ᵁ U)).algebraMap r * (show Γ(Z, ι ⁻¹ᵁ U) from x) = 0
  rw [algebraMap_eq_of_fac π ι p hp, hJ r hr, map_zero, map_zero, zero_mul]

end Torsion

section Transition

variable {R : Type u} [CommRing R] {V Z₀ Z₁ : Scheme.{u}} (π : V ⟶ Spec (.of R)) (ι₁ : Z₁ ⟶ V) (ι₀ : Z₀ ⟶ V)
  (y : Z₀ ⟶ Z₁) (hy : y ≫ ι₁ = ι₀)

include hy in
theorem preimage_le (U : V.Opens) : ι₀ ⁻¹ᵁ U ≤ y ⁻¹ᵁ ι₁ ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, hy]

noncomputable def tauLin (U : V.Opens) : (pushforwardUnit π ι₁).obj U →ₗ[R] (pushforwardUnit π ι₀).obj U where
  toFun x := show Γ(Z₀, ι₀ ⁻¹ᵁ U) from y.appLE (ι₁ ⁻¹ᵁ U) (ι₀ ⁻¹ᵁ U) (preimage_le ι₁ ι₀ y hy U) x
  map_add' a b := map_add _ _ _
  map_smul' r x := by
    show y.appLE (ι₁ ⁻¹ᵁ U) (ι₀ ⁻¹ᵁ U) (preimage_le ι₁ ι₀ y hy U)
        ((Scheme.TwoAffineOpenCover.algebraOfHom (ι₁ ≫ π) (ι₁ ⁻¹ᵁ U)).algebraMap r * (show Γ(Z₁, ι₁ ⁻¹ᵁ U) from x)) =
      (Scheme.TwoAffineOpenCover.algebraOfHom (ι₀ ≫ π) (ι₀ ⁻¹ᵁ U)).algebraMap r *
        y.appLE (ι₁ ⁻¹ᵁ U) (ι₀ ⁻¹ᵁ U) (preimage_le ι₁ ι₀ y hy U) (show Γ(Z₁, ι₁ ⁻¹ᵁ U) from x)
    rw [map_mul]
    congr 1
    rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    congr 2
    exact appLE_congr_hom (by rw [← Category.assoc, hy]) ⊤ _ _ le_top

theorem tauLin_apply (U : V.Opens) (x : (pushforwardUnit π ι₁).obj U) :
    tauLin π ι₁ ι₀ y hy U x =
      (show Γ(Z₀, ι₀ ⁻¹ᵁ U) from y.appLE (ι₁ ⁻¹ᵁ U) (ι₀ ⁻¹ᵁ U) (preimage_le ι₁ ι₀ y hy U) x) := rfl

noncomputable def tau : AffHom (pushforwardUnit π ι₁) (pushforwardUnit π ι₀) where
  app U := tauLin π ι₁ ι₀ y hy U.1
  app_smul U a x := by
    show y.appLE (ι₁ ⁻¹ᵁ U.1) (ι₀ ⁻¹ᵁ U.1) (preimage_le ι₁ ι₀ y hy U.1)
        (ι₁.appLE U.1 (ι₁ ⁻¹ᵁ U.1) le_rfl a * (show Γ(Z₁, ι₁ ⁻¹ᵁ U.1) from x)) =
      ι₀.appLE U.1 (ι₀ ⁻¹ᵁ U.1) le_rfl a *
        y.appLE (ι₁ ⁻¹ᵁ U.1) (ι₀ ⁻¹ᵁ U.1) (preimage_le ι₁ ι₀ y hy U.1) (show Γ(Z₁, ι₁ ⁻¹ᵁ U.1) from x)
    rw [map_mul]
    congr 1
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rw [appLE_congr_hom hy U.1 (ι₀ ⁻¹ᵁ U.1) _ le_rfl]
  naturality {U U'} h := by
    refine LinearMap.ext fun x => ?_
    show y.appLE (ι₁ ⁻¹ᵁ U.1) (ι₀ ⁻¹ᵁ U.1) (preimage_le ι₁ ι₀ y hy U.1)
        (Z₁.presheaf.map (homOfLE ((Opens.map ι₁.base).monotone h)).op (show Γ(Z₁, ι₁ ⁻¹ᵁ U'.1) from x)) =
      Z₀.presheaf.map (homOfLE ((Opens.map ι₀.base).monotone h)).op
        (y.appLE (ι₁ ⁻¹ᵁ U'.1) (ι₀ ⁻¹ᵁ U'.1) (preimage_le ι₁ ι₀ y hy U'.1) (show Γ(Z₁, ι₁ ⁻¹ᵁ U'.1) from x))
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem tau_app (U : V.affineOpens) (x : (pushforwardUnit π ι₁).obj U.1) :
    (tau π ι₁ ι₀ y hy).app U x =
      (show Γ(Z₀, ι₀ ⁻¹ᵁ U.1) from y.appLE (ι₁ ⁻¹ᵁ U.1) (ι₀ ⁻¹ᵁ U.1) (preimage_le ι₁ ι₀ y hy U.1) x) := rfl

end Transition

section RingCat

variable {X Y Z : CommRingCat.{u}}

theorem surj_hom_of_isIso (a : X ⟶ Y) [IsIso a] : Function.Surjective a.hom := fun y =>
  ⟨(inv a).hom y, by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl⟩

theorem inj_hom_of_isIso (a : X ⟶ Y) [IsIso a] : Function.Injective a.hom := fun x x' h => by
  have := congrArg (inv a).hom h
  rwa [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, IsIso.hom_inv_id] at this

theorem ker_comp_of_injective (b : X ⟶ Y) (c : Y ⟶ Z) (hc : Function.Injective c.hom) :
    RingHom.ker (b ≫ c).hom = RingHom.ker b.hom := by
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  constructor
  · intro h
    exact hc (h.trans (map_zero c.hom).symm)
  · intro h
    rw [h, map_zero]

theorem ker_comp_eq_comap (a : X ⟶ Y) (b : Y ⟶ Z) :
    RingHom.ker (a ≫ b).hom = (RingHom.ker b.hom).comap a.hom := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker, CommRingCat.hom_comp, RingHom.coe_comp,
    Function.comp_apply]

theorem surjective_comp_iff_of_isIso_right (b : X ⟶ Y) (c : Y ⟶ Z) [IsIso c] :
    Function.Surjective (b ≫ c).hom ↔ Function.Surjective b.hom := by
  rw [CommRingCat.hom_comp, RingHom.coe_comp]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (c.hom y)
    exact ⟨x, inj_hom_of_isIso c hx⟩
  · intro h
    exact (surj_hom_of_isIso c).comp h

theorem surjective_comp_iff_of_isIso_left (a : X ⟶ Y) (b : Y ⟶ Z) [IsIso a] :
    Function.Surjective (a ≫ b).hom ↔ Function.Surjective b.hom := by
  rw [CommRingCat.hom_comp, RingHom.coe_comp]
  constructor
  · intro h
    exact Function.Surjective.of_comp h
  · intro h
    exact h.comp (surj_hom_of_isIso a)

theorem comap_hom_eq_map_inv (e : X ≅ Y) (K : Ideal Y) : K.comap e.hom.hom = K.map e.inv.hom := by
  apply le_antisymm
  · intro x hx
    have hx' : x = e.inv.hom (e.hom.hom x) := by rw [← CommRingCat.comp_apply, e.hom_inv_id]; rfl
    rw [hx']
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_comap, ← CommRingCat.comp_apply, e.inv_hom_id]
    exact hz

theorem map_hom_comap_hom (e : X ≅ Y) (K : Ideal Y) : (K.comap e.hom.hom).map e.hom.hom = K :=
  Ideal.map_comap_of_surjective _ (surj_hom_of_isIso e.hom) K

theorem map_inv_map_hom (e : X ≅ Y) (K : Ideal X) : (K.map e.hom.hom).map e.inv.hom = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem map_hom_map_inv (e : X ≅ Y) (K : Ideal Y) : (K.map e.inv.hom).map e.hom.hom = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

end RingCat

section Kernel

variable {R : Type u} [CommRing R] {V Z₀ Z₁ : Scheme.{u}} (π : V ⟶ Spec (.of R)) (ι₁ : Z₁ ⟶ V) (ι₀ : Z₀ ⟶ V)
  (y : Z₀ ⟶ Z₁) (hy : y ≫ ι₁ = ι₀)
  {A' A : Type u} [CommRing A'] [CommRing A] [Algebra R A'] (φ : A' →+* A) (hφ : Function.Surjective φ)
  (p₁ : Z₁ ⟶ Spec (.of A')) (p₀ : Z₀ ⟶ Spec (.of A))
  (H : IsPullback y p₀ p₁ (Spec.map (CommRingCat.ofHom φ)))
  (hp₁ : ι₁ ≫ π = p₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A')))

theorem appTop_SpecMap :
    (Spec.map (CommRingCat.ofHom φ)).appTop =
      (Scheme.ΓSpecIso (.of A')).hom ≫ CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of A)).inv := by
  rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem appLE_top_top {S T : Scheme.{u}} (t : T ⟶ S) : t.appLE ⊤ ⊤ le_top = t.appTop := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

include hφ H in

theorem surjective_and_ker_appLE_core (W₁ : Z₁.Opens) (hW₁ : IsAffineOpen W₁) :
    Function.Surjective (y.appLE W₁ (y ⁻¹ᵁ W₁ ⊓ p₀ ⁻¹ᵁ ⊤) (by simp)) ∧
      RingHom.ker (y.appLE W₁ (y ⁻¹ᵁ W₁ ⊓ p₀ ⁻¹ᵁ ⊤) (by simp)).hom =
        ((RingHom.ker φ).map (Scheme.ΓSpecIso (.of A')).inv.hom).map (p₁.appLE ⊤ W₁ le_top).hom := by
  set UY : Z₀.Opens := y ⁻¹ᵁ W₁ ⊓ p₀ ⁻¹ᵁ ⊤ with hUY
  have Hres := Scheme.Hom.isPullback_resLE H (US := ⊤) (UT := ⊤) (UX := W₁) le_top le_top (UY := UY) hUY
  haveI : IsAffine W₁ := hW₁
  haveI : IsAffine (⊤ : (Spec (CommRingCat.of A')).Opens) := isAffineOpen_top _
  haveI : IsAffine (⊤ : (Spec (CommRingCat.of A)).Opens) := isAffineOpen_top _
  have hpo := isPushout_appTop_of_isPullback Hres

  have hg' : Function.Surjective ((Spec.map (CommRingCat.ofHom φ)).resLE ⊤ ⊤ le_top).appTop.hom := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, appLE_top_top, appTop_SpecMap,
      surjective_comp_iff_of_isIso_left, surjective_comp_iff_of_isIso_right, surjective_comp_iff_of_isIso_left,
      surjective_comp_iff_of_isIso_right]
    exact hφ
  obtain ⟨hsurj, hker⟩ := surjective_and_ker_eq_of_isPushout hpo hg'
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top] at hsurj hker
  rw [surjective_comp_iff_of_isIso_left, surjective_comp_iff_of_isIso_right] at hsurj
  refine ⟨hsurj, ?_⟩
  rw [ker_comp_eq_comap, ker_comp_of_injective _ _ (inj_hom_of_isIso _)] at hker

  have hker' := congrArg (Ideal.map (W₁.topIso.hom.hom)) hker
  rw [map_hom_comap_hom] at hker'
  rw [hker']

  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, appLE_top_top,
    appTop_SpecMap]
  rw [ker_comp_eq_comap, ker_comp_of_injective _ _ (inj_hom_of_isIso _), ker_comp_eq_comap,
    ker_comp_of_injective _ _ (inj_hom_of_isIso _), CommRingCat.hom_ofHom]
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.map_map]
  rw [map_hom_comap_hom, comap_hom_eq_map_inv, map_hom_map_inv]

include hy in
theorem preimage_eq_inf (U : V.Opens) : ι₀ ⁻¹ᵁ U = y ⁻¹ᵁ ι₁ ⁻¹ᵁ U ⊓ p₀ ⁻¹ᵁ ⊤ := by
  rw [← Scheme.Hom.comp_preimage, hy]
  ext1
  simp

include hy in
theorem appLE_eq_comp (U : V.Opens) :
    y.appLE (ι₁ ⁻¹ᵁ U) (ι₀ ⁻¹ᵁ U) (preimage_le ι₁ ι₀ y hy U) =
      y.appLE (ι₁ ⁻¹ᵁ U) (y ⁻¹ᵁ ι₁ ⁻¹ᵁ U ⊓ p₀ ⁻¹ᵁ ⊤) (by simp) ≫
        Z₀.presheaf.map (eqToHom (preimage_eq_inf ι₁ ι₀ y hy p₀ U)).op :=
  (Scheme.Hom.appLE_map y _ _).symm

include hφ H hp₁ in

theorem surjective_and_ker_tau_app [IsAffineHom ι₁] (J : Ideal R)
    (hJ : RingHom.ker φ = J.map (algebraMap R A')) (U : V.affineOpens) :
    Function.Surjective ((tau π ι₁ ι₀ y hy).app U) ∧
      LinearMap.ker ((tau π ι₁ ι₀ y hy).app U) = J • (⊤ : Submodule R ((pushforwardUnit π ι₁).obj U.1)) := by
  have hW₁ : IsAffineOpen (ι₁ ⁻¹ᵁ U.1) := U.2.preimage ι₁
  obtain ⟨hs, hk⟩ := surjective_and_ker_appLE_core y φ hφ p₁ p₀ H (ι₁ ⁻¹ᵁ U.1) hW₁
  have hfun : ∀ x : (pushforwardUnit π ι₁).obj U.1, (tau π ι₁ ι₀ y hy).app U x =
      (y.appLE (ι₁ ⁻¹ᵁ U.1) (y ⁻¹ᵁ ι₁ ⁻¹ᵁ U.1 ⊓ p₀ ⁻¹ᵁ ⊤) (by simp) ≫
        Z₀.presheaf.map (eqToHom (preimage_eq_inf ι₁ ι₀ y hy p₀ U.1)).op) x := by
    intro x
    rw [tau_app, appLE_eq_comp ι₁ ι₀ y hy p₀ U.1]
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := (surjective_comp_iff_of_isIso_right _
      (Z₀.presheaf.map (eqToHom (preimage_eq_inf ι₁ ι₀ y hy p₀ U.1)).op)).mpr hs z
    exact ⟨x, (hfun x).trans hx⟩
  · letI := Scheme.TwoAffineOpenCover.algebraOfHom (ι₁ ≫ π) (ι₁ ⁻¹ᵁ U.1)
    have halg : algebraMap R Γ(Z₁, ι₁ ⁻¹ᵁ U.1) =
        ((p₁.appLE ⊤ (ι₁ ⁻¹ᵁ U.1) le_top).hom.comp (Scheme.ΓSpecIso (.of A')).inv.hom).comp (algebraMap R A') :=
      RingHom.ext fun r => algebraMap_eq_of_fac π ι₁ p₁ hp₁ (ι₁ ⁻¹ᵁ U.1) r
    have hker : RingHom.ker (y.appLE (ι₁ ⁻¹ᵁ U.1) (y ⁻¹ᵁ ι₁ ⁻¹ᵁ U.1 ⊓ p₀ ⁻¹ᵁ ⊤) (by simp) ≫
        Z₀.presheaf.map (eqToHom (preimage_eq_inf ι₁ ι₀ y hy p₀ U.1)).op).hom =
        J.map (algebraMap R Γ(Z₁, ι₁ ⁻¹ᵁ U.1)) := by
      rw [ker_comp_of_injective _ _ (inj_hom_of_isIso _), hk, hJ, Ideal.map_map, Ideal.map_map, halg]
    have hsm : (SetLike.coe (J • (⊤ : Submodule R ((pushforwardUnit π ι₁).obj U.1))) :
        Set (Z₁.presheaf.obj (op (ι₁ ⁻¹ᵁ U.1)))) =
        (J.map (algebraMap R (Z₁.presheaf.obj (op (ι₁ ⁻¹ᵁ U.1)))) : Set (Z₁.presheaf.obj (op (ι₁ ⁻¹ᵁ U.1)))) := by
      have := Ideal.smul_top_eq_map (R := R) (S := (Z₁.presheaf.obj (op (ι₁ ⁻¹ᵁ U.1)))) J
      exact congrArg (fun N : Submodule R (Z₁.presheaf.obj (op (ι₁ ⁻¹ᵁ U.1))) =>
        (N : Set (Z₁.presheaf.obj (op (ι₁ ⁻¹ᵁ U.1))))) this
    refine Submodule.ext fun x => ?_
    have hx := Set.ext_iff.mp hsm x
    rw [SetLike.mem_coe, SetLike.mem_coe] at hx
    rw [LinearMap.mem_ker]
    refine Iff.trans ?_ hx.symm
    rw [← hker, RingHom.mem_ker, ← hfun]
    exact Iff.rfl

end Kernel

section Main

variable (R : Type u) [CommRing R] (I : Ideal R) (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
  (sR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R))
  (hsR : ∀ n : ℕ, sR n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))))
  (tR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))))
  (htR : ∀ n : ℕ, tR n ≫ sR (n + 1) = sR n)
  (xn : ∀ n : ℕ, Limits.pullback f (sR n) ⟶ Limits.pullback f (sR (n + 1)))
  (transition_comp_pullback_fst : ∀ n : ℕ, xn n ≫ Limits.pullback.fst f (sR (n + 1)) = Limits.pullback.fst f (sR n))
  (transition_comp_pullback_snd : ∀ n : ℕ, xn n ≫ Limits.pullback.snd f (sR (n + 1)) = Limits.pullback.snd f (sR n) ≫ tR n)
  (Y : ℕ → Scheme.{u}) (g : ∀ n : ℕ, Y n ⟶ Limits.pullback f (sR n))
  (yn : ∀ n : ℕ, Y n ⟶ Y (n + 1))
  (hY : ∀ n : ℕ, IsPullback (yn n) (g n) (g (n + 1)) (xn n))

abbrev q (n : ℕ) : R ⧸ I ^ (n + 1 + 1) →+* R ⧸ I ^ (n + 1) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ _))

theorem q_surjective (n : ℕ) : Function.Surjective (q R I n) := Ideal.Quotient.factor_surjective _

theorem ker_q (n : ℕ) : RingHom.ker (q R I n) = (I ^ (n + 1)).map (algebraMap R (R ⧸ I ^ (n + 1 + 1))) := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.algebraMap_eq,
    Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr (Ideal.pow_le_pow_right (Nat.le_succ _))]

include hsR in
theorem isFinite_sR (n : ℕ) : IsFinite (sR n) := by
  rw [hsR n, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, Ideal.Quotient.algebraMap_eq]
  exact RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective

include hsR htR in
theorem tR_eq (n : ℕ) : tR n = Spec.map (CommRingCat.ofHom (q R I n)) := by
  haveI : IsClosedImmersion (sR (n + 1)) := by
    rw [hsR (n + 1)]
    exact IsClosedImmersion.spec_of_surjective _ (by
      show Function.Surjective (algebraMap R (R ⧸ I ^ (n + 1 + 1)))
      rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
  have e1 : Spec.map (CommRingCat.ofHom (q R I n)) ≫ sR (n + 1) = sR n := by
    rw [hsR (n + 1), hsR n, ← Spec.map_comp]
    rfl
  exact (cancel_mono (sR (n + 1))).mp ((htR n).trans e1.symm)

include hsR in

theorem fac (n : ℕ) :
    (g n ≫ pullback.fst f (sR n)) ≫ f =
      (g n ≫ pullback.snd f (sR n)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))) := by
  simp only [Category.assoc, pullback.condition]
  exact congrArg (g n ≫ pullback.snd f (sR n) ≫ ·) (hsR n)

include transition_comp_pullback_fst hY in
theorem comm (n : ℕ) : yn n ≫ g (n + 1) ≫ pullback.fst f (sR (n + 1)) = g n ≫ pullback.fst f (sR n) := by
  rw [← Category.assoc, (hY n).w, Category.assoc, transition_comp_pullback_fst]

include hsR htR transition_comp_pullback_fst transition_comp_pullback_snd hY in

theorem isPullback_yn (n : ℕ) :
    IsPullback (yn n) (g n ≫ pullback.snd f (sR n)) (g (n + 1) ≫ pullback.snd f (sR (n + 1)))
      (Spec.map (CommRingCat.ofHom (q R I n))) := by
  have t : IsPullback (pullback.fst f (sR (n + 1))) (pullback.snd f (sR (n + 1))) f (sR (n + 1)) :=
    IsPullback.of_hasPullback f (sR (n + 1))
  have outer : IsPullback (xn n ≫ pullback.fst f (sR (n + 1))) (pullback.snd f (sR n)) f (tR n ≫ sR (n + 1)) := by
    convert IsPullback.of_hasPullback f (sR n) using 1
    · exact transition_comp_pullback_fst n
    · exact htR n
  have Xsq : IsPullback (xn n) (pullback.snd f (sR n)) (pullback.snd f (sR (n + 1))) (tR n) :=
    IsPullback.of_right outer (transition_comp_pullback_snd n) t
  have Hsq := (hY n).paste_vert Xsq
  rwa [tR_eq R I sR hsR tR htR n] at Hsq

include hsR htR transition_comp_pullback_fst transition_comp_pullback_snd hY in
theorem main [IsNoetherianRing R] [IsAdicComplete I R] [IsProper f] [∀ n : ℕ, IsFinite (g n)] :
    (∀ n : ℕ, (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).IsCoherent ∧
      (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).IsQuasicoherent) ∧
    (∀ (n : ℕ) (U : X.Opens),
      I ^ (n + 1) • (⊤ : Submodule R ((OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).obj U)) = ⊥) ∧
    ∃ τ : ∀ n : ℕ, OModulePresheaf.AffHom
        (OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1))))
        (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))),
      (∀ (n : ℕ) (U : X.affineOpens)
        (x : (OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1)))).obj U.1),
        (τ n).app U x =
          ((yn n).appLE ((g (n + 1) ≫ pullback.fst f (sR (n + 1))) ⁻¹ᵁ U.1)
            ((g n ≫ pullback.fst f (sR n)) ⁻¹ᵁ U.1)
            (by rw [← Scheme.Hom.comp_preimage, ← Category.assoc, (hY n).w, Category.assoc, transition_comp_pullback_fst])).hom x) ∧
      (∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((τ n).app U)) ∧
      (∀ (n : ℕ) (U : X.affineOpens),
        LinearMap.ker ((τ n).app U) =
          I ^ (n + 1) • (⊤ : Submodule R
            ((OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1)))).obj U.1))) := by
  have hfin : ∀ n : ℕ, IsFinite (g n ≫ pullback.fst f (sR n)) := fun n => by
    haveI := isFinite_sR R I sR hsR n
    infer_instance
  refine ⟨fun n => ?_, fun n U => ?_, ?_⟩
  · haveI := hfin n
    exact ⟨isCoherent_pushforwardUnit f _, isQuasicoherent_pushforwardUnit f _⟩
  · refine smul_top_eq_bot_of_fac f _ (g n ≫ pullback.snd f (sR n)) (fac R I X f sR hsR Y g n) (I ^ (n + 1))
      (fun r hr => ?_) U
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  · refine ⟨fun n => tau f (g (n + 1) ≫ pullback.fst f (sR (n + 1))) (g n ≫ pullback.fst f (sR n)) (yn n)
      (comm R I X f sR xn transition_comp_pullback_fst Y g yn hY n), fun n U x => rfl, fun n U => ?_, fun n U => ?_⟩
    · haveI := hfin (n + 1)
      exact (surjective_and_ker_tau_app f _ _ (yn n) (comm R I X f sR xn transition_comp_pullback_fst Y g yn hY n) (q R I n)
        (q_surjective R I n) _ _ (isPullback_yn R I X f sR hsR tR htR xn transition_comp_pullback_fst transition_comp_pullback_snd Y g yn hY n)
        (fac R I X f sR hsR Y g (n + 1)) (I ^ (n + 1)) (ker_q R I n) U).1
    · haveI := hfin (n + 1)
      exact (surjective_and_ker_tau_app f _ _ (yn n) (comm R I X f sR xn transition_comp_pullback_fst Y g yn hY n) (q R I n)
        (q_surjective R I n) _ _ (isPullback_yn R I X f sR hsR tR htR xn transition_comp_pullback_fst transition_comp_pullback_snd Y g yn hY n)
        (fac R I X f sR hsR Y g (n + 1)) (I ^ (n + 1)) (ker_q R I n) U).2

end Main

end AdicSystemPushforwardCoherent

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]

    (sR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R))
    (hsR : ∀ n : ℕ, sR n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))))
    (tR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))))
    (htR : ∀ n : ℕ, tR n ≫ sR (n + 1) = sR n)

    (xn : ∀ n : ℕ, Limits.pullback f (sR n) ⟶ Limits.pullback f (sR (n + 1)))
    (transition_comp_pullback_fst : ∀ n : ℕ, xn n ≫ Limits.pullback.fst f (sR (n + 1)) = Limits.pullback.fst f (sR n))
    (transition_comp_pullback_snd : ∀ n : ℕ, xn n ≫ Limits.pullback.snd f (sR (n + 1)) = Limits.pullback.snd f (sR n) ≫ tR n)

    (Y : ℕ → Scheme.{u}) (g : ∀ n : ℕ, Y n ⟶ Limits.pullback f (sR n)) [∀ n : ℕ, IsFinite (g n)]
    (yn : ∀ n : ℕ, Y n ⟶ Y (n + 1))
    (hY : ∀ n : ℕ, IsPullback (yn n) (g n) (g (n + 1)) (xn n)) :
    (∀ n : ℕ, (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).IsCoherent ∧
      (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).IsQuasicoherent) ∧
    (∀ (n : ℕ) (U : X.Opens),
      I ^ (n + 1) • (⊤ : Submodule R ((OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).obj U)) = ⊥) ∧
    ∃ τ : ∀ n : ℕ, OModulePresheaf.AffHom
        (OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1))))
        (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))),
      (∀ (n : ℕ) (U : X.affineOpens)
        (x : (OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1)))).obj U.1),
        (τ n).app U x =
          ((yn n).appLE ((g (n + 1) ≫ pullback.fst f (sR (n + 1))) ⁻¹ᵁ U.1)
            ((g n ≫ pullback.fst f (sR n)) ⁻¹ᵁ U.1)
            (by rw [← Scheme.Hom.comp_preimage, ← Category.assoc, (hY n).w, Category.assoc, transition_comp_pullback_fst])).hom x) ∧
      (∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((τ n).app U)) ∧
      (∀ (n : ℕ) (U : X.affineOpens),
        LinearMap.ker ((τ n).app U) =
          I ^ (n + 1) • (⊤ : Submodule R
            ((OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1)))).obj U.1))) :=
  AdicSystemPushforwardCoherent.main R I X f sR hsR tR htR xn transition_comp_pullback_fst transition_comp_pullback_snd Y g yn hY
end S_AlgebraicGeometry_OModulePresheaf_isCoherent_pushforwardUnit_and_exists_affHom_of_forall_isFinite_isPullback
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

theorem AlgebraicGeometry.OModulePresheaf.isCoherent_pushforwardUnit_and_exists_affHom_of_forall_isFinite_isPullback
    (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]

    (sR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R))
    (hsR : ∀ n : ℕ, sR n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))))
    (tR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))))
    (htR : ∀ n : ℕ, tR n ≫ sR (n + 1) = sR n)

    (xn : ∀ n : ℕ, Limits.pullback f (sR n) ⟶ Limits.pullback f (sR (n + 1)))
    (transition_comp_pullback_fst : ∀ n : ℕ, xn n ≫ Limits.pullback.fst f (sR (n + 1)) = Limits.pullback.fst f (sR n))
    (transition_comp_pullback_snd : ∀ n : ℕ, xn n ≫ Limits.pullback.snd f (sR (n + 1)) = Limits.pullback.snd f (sR n) ≫ tR n)

    (Y : ℕ → Scheme.{u}) (g : ∀ n : ℕ, Y n ⟶ Limits.pullback f (sR n)) [∀ n : ℕ, IsFinite (g n)]
    (yn : ∀ n : ℕ, Y n ⟶ Y (n + 1))
    (hY : ∀ n : ℕ, IsPullback (yn n) (g n) (g (n + 1)) (xn n)) :
    (∀ n : ℕ, (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).IsCoherent ∧
      (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).IsQuasicoherent) ∧
    (∀ (n : ℕ) (U : X.Opens),
      I ^ (n + 1) • (⊤ : Submodule R ((OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))).obj U)) = ⊥) ∧
    ∃ τ : ∀ n : ℕ, OModulePresheaf.AffHom
        (OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1))))
        (OModulePresheaf.pushforwardUnit f (g n ≫ pullback.fst f (sR n))),
      (∀ (n : ℕ) (U : X.affineOpens)
        (x : (OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1)))).obj U.1),
        (τ n).app U x =
          ((yn n).appLE ((g (n + 1) ≫ pullback.fst f (sR (n + 1))) ⁻¹ᵁ U.1)
            ((g n ≫ pullback.fst f (sR n)) ⁻¹ᵁ U.1)
            (by rw [← Scheme.Hom.comp_preimage, ← Category.assoc, (hY n).w, Category.assoc, transition_comp_pullback_fst])).hom x) ∧
      (∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((τ n).app U)) ∧
      (∀ (n : ℕ) (U : X.affineOpens),
        LinearMap.ker ((τ n).app U) =
          I ^ (n + 1) • (⊤ : Submodule R
            ((OModulePresheaf.pushforwardUnit f (g (n + 1) ≫ pullback.fst f (sR (n + 1)))).obj U.1))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_pushforwardUnit_and_exists_affHom_of_forall_isFinite_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_AffHom_surjective_app_of_range_sup_smul_top_eq_top_of_le_jacobson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SurjNakayamaAux

open AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}

abbrev A (U : X.affineOpens) : Type u := Γ(X, U.1)

theorem opens_eq_top (I : Ideal R) (hI : I ≤ (⊥ : Ideal R).jacobson) [UniversallyClosed f]
    (W : X.Opens) (hW : ∀ x : X, I ≤ (f.base x).asIdeal → x ∈ W) : W = ⊤ := by
  by_contra hne
  set Z : Set X := (W : Set X)ᶜ with hZ
  have hZc : IsClosed Z := W.2.isClosed_compl
  have hZne : Z.Nonempty := by
    by_contra h
    apply hne
    rw [Set.not_nonempty_iff_eq_empty, hZ, Set.compl_empty_iff] at h
    exact TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_top.symm)
  have himg : IsClosed (f.base '' Z) := f.isClosedMap Z hZc
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp himg
  have hJtop : J ≠ ⊤ := by
    intro hJtop
    have hempty : PrimeSpectrum.zeroLocus (J : Set R) = ∅ := PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr hJtop
    obtain ⟨z, hz⟩ := hZne
    have : f.base z ∈ f.base '' Z := ⟨z, hz, rfl⟩
    rw [hJ, hempty] at this
    exact this
  obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJtop
  have hMmem : (⟨M, hMmax.isPrime⟩ : PrimeSpectrum R) ∈ f.base '' Z := by
    rw [hJ]
    exact hJM
  obtain ⟨z, hz, hfz⟩ := hMmem
  have hIM : I ≤ (f.base z).asIdeal := by
    rw [hfz]
    intro r hr
    have hr' : r ∈ (⊥ : Ideal R).jacobson := hI hr
    rw [Ideal.jacobson, Submodule.mem_sInf] at hr'
    exact hr' M ⟨bot_le, hMmax⟩
  exact hz (hW z hIM)

theorem mem_basicOpen_of_sub_one_mem (I : Ideal R) (W : X.affineOpens) (s : A W)
    (hs : letI := Scheme.TwoAffineOpenCover.algebraOfHom f W.1; s - 1 ∈ I.map (algebraMap R (A W)))
    (x : X) (hxW : x ∈ W.1) (hx : I ≤ (f.base x).asIdeal) : x ∈ X.basicOpen s := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f W.1
  rw [Scheme.mem_basicOpen (hx := hxW)]

  have key : ∀ a ∈ I.map (algebraMap R (A W)),
      X.presheaf.germ W.1 x hxW a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ =>
      X.presheaf.germ W.1 x hxW a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨r, hr, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen (hx := hxW)]

      intro hmem
      have e : (algebraMap R (A W)) r =
          (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom (f.appTop ((Scheme.ΓSpecIso (.of R)).inv.hom r)) := rfl
      rw [e, Scheme.basicOpen_res] at hmem
      have h2 : x ∈ X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv.hom r)) := hmem.2
      rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine] at h2
      exact (PrimeSpectrum.mem_basicOpen _ _).mp h2 (hx hr)
    · show X.presheaf.germ W.1 x hxW 0 ∈ _
      rw [map_zero]
      exact Ideal.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb
    · intro c a _ ha
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ ha
  have h1 : X.presheaf.germ W.1 x hxW s = 1 - (-(X.presheaf.germ W.1 x hxW (s - 1))) := by
    rw [map_sub, map_one]; ring
  rw [h1]
  refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ?_
  rw [← IsLocalRing.mem_maximalIdeal]
  exact neg_mem (key _ hs)

variable {F G : OModulePresheaf f} (φ : AffHom F G)

def N (U : X.affineOpens) : Submodule (A U) (G.obj U.1) where
  carrier := {g | ∃ x, φ.app U x = g}
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨a • x, φ.app_smul U a x⟩

theorem mem_N {U : X.affineOpens} {g : G.obj U.1} : g ∈ N φ U ↔ ∃ x, φ.app U x = g := Iff.rfl

theorem exists_sub_one_mem (I : Ideal R) (W : X.affineOpens) [Module.Finite (A W) (G.obj W.1)]
    (h : LinearMap.range (φ.app W) ⊔ I • (⊤ : Submodule R (G.obj W.1)) = ⊤) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f W.1
    ∃ s : A W, s - 1 ∈ I.map (algebraMap R (A W)) ∧ ∀ g : G.obj W.1, ∃ x, φ.app W x = s • g := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f W.1
  haveI := G.isScalarTower W.1
  set I' : Ideal (A W) := I.map (algebraMap R (A W)) with hI'

  have hle : (⊤ : Submodule (A W) (G.obj W.1 ⧸ N φ W)) ≤ I' • ⊤ := by
    rintro q -
    induction q using Submodule.Quotient.induction_on with
    | H g =>
      have hg : g ∈ LinearMap.range (φ.app W) ⊔ I • (⊤ : Submodule R (G.obj W.1)) := by rw [h]; trivial
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hg
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      have h0 : (Submodule.Quotient.mk (φ.app W x) : G.obj W.1 ⧸ N φ W) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      rw [Submodule.Quotient.mk_add, h0, zero_add]
      refine Submodule.smul_induction_on hz (fun r hr g' _ => ?_) (fun a b ha hb => ?_)
      · rw [← algebraMap_smul (A W) r g', Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
      · rw [Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ ha hb
  obtain ⟨s, hs1, hs0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I' (⊤ : Submodule (A W) (G.obj W.1 ⧸ N φ W))
      Module.Finite.fg_top hle
  refine ⟨s, hs1, fun g => ?_⟩
  have := hs0 (Submodule.Quotient.mk g) Submodule.mem_top
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  exact this

theorem algebraMap_basicOpen (U : X.affineOpens) (t : A U) :
    algebraMap (A U) Γ(X, X.basicOpen t) = (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom := rfl

theorem surj_basicOpen_of_smul_mem (hGq : G.IsQuasicoherent) (W : X.affineOpens) (s : A W)
    (hs : ∀ g : G.obj W.1, ∃ x, φ.app W x = s • g) :
    Function.Surjective (φ.app (X.affineBasicOpen s)) := by
  haveI := W.2.isLocalization_basicOpen s
  have hD : (X.affineBasicOpen s).1 ≤ W.1 := X.basicOpen_le s
  let ρ : A W →+* A (X.affineBasicOpen s) := (X.presheaf.map (homOfLE hD).op).hom
  intro g
  obtain ⟨n, y, hy⟩ := (hGq W s).1 g
  obtain ⟨x, hx⟩ := hs y
  have hy' : G.res hD y = ρ (s ^ n) • g := hy

  have h1 : φ.app (X.affineBasicOpen s) (F.res hD x) = ρ (s ^ (n + 1)) • g := by
    rw [φ.naturality_apply (U := X.affineBasicOpen s) (U' := W) hD x, hx, G.res_smul, hy', smul_smul]
    change (ρ s * ρ (s ^ n)) • g = _
    rw [← map_mul, pow_succ']
  have hu : IsUnit (ρ (s ^ (n + 1))) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(X, X.basicOpen s) ⟨s ^ (n + 1), n + 1, rfl⟩
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨v • F.res hD x, ?_⟩
  rw [φ.app_smul, h1, smul_smul, hv, one_smul]

theorem surj_basicOpen (hGq : G.IsQuasicoherent) (U : X.affineOpens) (t : A U)
    (hU : Function.Surjective (φ.app U)) : Function.Surjective (φ.app (X.affineBasicOpen t)) := by
  refine surj_basicOpen_of_smul_mem φ hGq U t fun g => ?_
  obtain ⟨x, hx⟩ := hU (t • g)
  exact ⟨x, hx⟩

theorem surj_of_span_eq_top (hF : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : X.affineOpens)
    (S : Finset (A U)) (hS : Ideal.span (S : Set (A U)) = ⊤)
    (hD : ∀ t : S, Function.Surjective (φ.app (X.affineBasicOpen t.1))) : Function.Surjective (φ.app U) := by
  classical
  intro g

  have hpow : ∀ t : S, ∃ k : ℕ, (t.1 ^ k) • g ∈ N φ U := by
    intro t
    have hDle : (X.affineBasicOpen t.1).1 ≤ U.1 := X.basicOpen_le t.1
    let ρ : A U →+* A (X.affineBasicOpen t.1) := (X.presheaf.map (homOfLE hDle).op).hom
    obtain ⟨xt, hxt⟩ := hD t (G.res hDle g)
    obtain ⟨n, x', hx'⟩ := (hF U t.1).1 xt
    have hx'' : F.res hDle x' = ρ (t.1 ^ n) • xt := hx'

    have h0 : G.res hDle (φ.app U x' - t.1 ^ n • g) = 0 := by
      rw [map_sub, sub_eq_zero, G.res_smul,
        ← φ.naturality_apply (U := X.affineBasicOpen t.1) (U' := U) hDle x', hx'', φ.app_smul, hxt]
    obtain ⟨m, hm⟩ := (hGq U t.1).2 _ h0
    refine ⟨m + n, ?_⟩
    rw [smul_sub, smul_smul, ← pow_add, sub_eq_zero] at hm
    rw [← hm]
    exact ⟨t.1 ^ m • x', φ.app_smul U _ _⟩
  choose k hk using hpow

  set K : ℕ := Finset.univ.sup k with hK
  have hpowK : ∀ t : S, (t.1 ^ K) • g ∈ N φ U := by
    intro t
    have hle : k t ≤ K := Finset.le_sup (Finset.mem_univ t)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (hk t)

  have hspan : Ideal.span ((fun a : A U => a ^ K) '' (S : Set (A U))) = ⊤ := Ideal.span_pow_eq_top _ hS K
  let 𝔠 : Ideal (A U) := (N φ U).comap (LinearMap.toSpanSingleton (A U) (G.obj U.1) g)
  have hsub : ((fun a : A U => a ^ K) '' (S : Set (A U))) ⊆ 𝔠 := by
    rintro _ ⟨t, ht, rfl⟩
    change (t ^ K) • g ∈ N φ U
    exact hpowK ⟨t, ht⟩
  have h1 : (1 : A U) ∈ 𝔠 := by
    have := Ideal.span_le.mpr hsub
    rw [hspan] at this
    exact this Submodule.mem_top
  have : (1 : A U) • g ∈ N φ U := h1
  rw [one_smul] at this
  exact this

end SurjNakayamaAux

open SurjNakayamaAux AlgebraicGeometry.OModulePresheaf in

theorem solution
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ≤ (⊥ : Ideal R).jacobson)
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [UniversallyClosed f]
    {F G : OModulePresheaf f} (hF : F.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent)
    (φ : OModulePresheaf.AffHom F G)
    (h : ∀ U : X.affineOpens, LinearMap.range (φ.app U) ⊔ I • (⊤ : Submodule R (G.obj U.1)) = ⊤)
    (U : X.affineOpens) : Function.Surjective (φ.app U) := by

  have hnak : ∀ W : X.affineOpens,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom f W.1
      ∃ s : A W, s - 1 ∈ I.map (algebraMap R (A W)) ∧ ∀ g : G.obj W.1, ∃ x, φ.app W x = s • g := fun W => by
    haveI : Module.Finite (A W) (G.obj W.1) := hGc W
    exact exists_sub_one_mem φ I W (h W)
  choose s hs1 hs2 using hnak

  have hcov : (⨆ W : X.affineOpens, (X.affineBasicOpen (s W) : X.Opens)) = ⊤ := by
    refine opens_eq_top (f := f) I hI _ fun x hx => ?_
    obtain ⟨W, hxW⟩ : ∃ W : X.affineOpens, x ∈ W.1 := by
      have : x ∈ (⨆ W : X.affineOpens, (W : X.Opens)) := by rw [iSup_affineOpens_eq_top]; trivial
      exact Opens.mem_iSup.mp this
    exact Opens.mem_iSup.mpr ⟨W, mem_basicOpen_of_sub_one_mem I W (s W) (hs1 W) x hxW hx⟩

  refine of_affine_open_cover (P := fun V : X.affineOpens => Function.Surjective (φ.app V))
    (fun W : X.affineOpens => X.affineBasicOpen (s W)) hcov U ?_ ?_ ?_
  · exact fun V t hV => surj_basicOpen φ hGq V t hV
  · exact fun V S hS hD => surj_of_span_eq_top φ hF hGq V S hS hD
  · exact fun W => surj_basicOpen_of_smul_mem φ hGq W (s W) (hs2 W)
end
end S_AlgebraicGeometry_OModulePresheaf_AffHom_surjective_app_of_range_sup_smul_top_eq_top_of_le_jacobson
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.AffHom.surjective_app_of_range_sup_smul_top_eq_top_of_le_jacobson
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ≤ (⊥ : Ideal R).jacobson)
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [UniversallyClosed f]
    {F G : OModulePresheaf f} (hF : F.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent)
    (φ : OModulePresheaf.AffHom F G)
    (h : ∀ U : X.affineOpens, LinearMap.range (φ.app U) ⊔ I • (⊤ : Submodule R (G.obj U.1)) = ⊤)
    (U : X.affineOpens) : Function.Surjective (φ.app U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_AffHom_surjective_app_of_range_sup_smul_top_eq_top_of_le_jacobson.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj
attribute [-instance] AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GraphAlgAux

open AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}

abbrev A (U : X.affineOpens) : Type u := X.presheaf.obj (op U.1)

section MkAffHom

variable {M N : OModulePresheaf f}

def linR (U : X.affineOpens) (g : M.obj U.1 →ₗ[A U] N.obj U.1) : M.obj U.1 →ₗ[R] N.obj U.1 where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := by
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U.1
    haveI := M.isScalarTower U.1
    haveI := N.isScalarTower U.1
    change g (r • x) = r • g x
    rw [← algebraMap_smul (A := A U) r x, g.map_smul, algebraMap_smul]

@[scoped simp] theorem restrictScalarsLinear_apply₂ (U : X.affineOpens) (g : M.obj U.1 →ₗ[A U] N.obj U.1) (x : M.obj U.1) :
    linR U g x = g x := rfl

def mkAffHom (app : ∀ U : X.affineOpens, M.obj U.1 →ₗ[A U] N.obj U.1)
    (nat : ∀ (U U' : X.affineOpens) (h : U.1 ≤ U'.1) (x : M.obj U'.1), app U (M.res h x) = N.res h (app U' x)) :
    AffHom M N where
  app U := linR U (app U)
  app_smul U a x := (app U).map_smul a x
  naturality h := LinearMap.ext fun x => nat _ _ h x

@[scoped simp] theorem mkAffHom_app (app : ∀ U : X.affineOpens, M.obj U.1 →ₗ[A U] N.obj U.1) (nat) (U : X.affineOpens)
    (x : M.obj U.1) : (mkAffHom app nat).app U x = app U x := rfl

theorem affHom_ext (a b : AffHom M N) (h : ∀ (W : X.affineOpens) (x : M.obj W.1), a.app W x = b.app W x) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have : a1 = b1 := funext fun W => LinearMap.ext (h W)
  subst this
  rfl

end MkAffHom

theorem unit_isCoherent : (unit f).IsCoherent := fun U => Module.Finite.self (A U)

theorem unit_isQuasicoherent : (unit f).IsQuasicoherent := by
  intro U r
  haveI := U.2.isLocalization_basicOpen r
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨⟨y, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers r) (show Γ(X, X.basicOpen r) from x)
    obtain ⟨n, hn⟩ := s.2
    refine ⟨n, y, ?_⟩
    change (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom y =
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom (r ^ n) * (show Γ(X, X.basicOpen r) from x)
    have e : algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) = (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom := rfl
    have hn' : r ^ n = s.1 := hn
    rw [← e, hn', mul_comm]
    exact hs.symm
  · have hy' : algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) (show Γ(X, U.1) from y) = 0 := hy
    obtain ⟨⟨m, k, hk⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) Γ(X, X.basicOpen r) _).mp hy'
    refine ⟨k, ?_⟩
    have hk' : r ^ k = m := hk
    change r ^ k * (show Γ(X, U.1) from y) = 0
    rw [hk']
    exact hm

structure Sys {R : Type u} [CommRing R] (I : Ideal R) {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) where
  sR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R)
  hsR : ∀ n : ℕ, sR n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1))))
  tR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1)))
  htR : ∀ n : ℕ, tR n ≫ sR (n + 1) = sR n
  xn : ∀ n : ℕ, Limits.pullback f (sR n) ⟶ Limits.pullback f (sR (n + 1))
  transition_comp_pullback_fst : ∀ n : ℕ, xn n ≫ Limits.pullback.fst f (sR (n + 1)) = Limits.pullback.fst f (sR n)
  transition_comp_pullback_snd : ∀ n : ℕ, xn n ≫ Limits.pullback.snd f (sR (n + 1)) = Limits.pullback.snd f (sR n) ≫ tR n
  Y : ℕ → Scheme.{u}
  g : ∀ n : ℕ, Y n ⟶ Limits.pullback f (sR n)
  hg : ∀ n : ℕ, IsFinite (g n)
  yn : ∀ n : ℕ, Y n ⟶ Y (n + 1)
  hY : ∀ n : ℕ, IsPullback (yn n) (g n) (g (n + 1)) (xn n)

variable [IsNoetherianRing R] {I : Ideal R} [IsAdicComplete I R] [IsProper f] (S : Sys I f)

namespace Sys

abbrev h (n : ℕ) : S.Y n ⟶ X := S.g n ≫ pullback.fst f (S.sR n)

abbrev B (n : ℕ) : OModulePresheaf f := pushforwardUnit f (S.h n)

abbrev BΓ (n : ℕ) (U : X.Opens) : Type u := (S.Y n).presheaf.obj (op ((S.h n) ⁻¹ᵁ U))

abbrev structureApp (n : ℕ) (U : X.Opens) : Γ(X, U) →+* S.BΓ n U := ((S.h n).appLE U ((S.h n) ⁻¹ᵁ U) le_rfl).hom

theorem yn_comp_h (n : ℕ) : S.yn n ≫ S.h (n + 1) = S.h n := by
  change S.yn n ≫ S.g (n + 1) ≫ pullback.fst f (S.sR (n + 1)) = S.g n ≫ pullback.fst f (S.sR n)
  rw [← Category.assoc, (S.hY n).w, Category.assoc, S.transition_comp_pullback_fst]

theorem pre_le (n : ℕ) (U : X.Opens) : (S.h n) ⁻¹ᵁ U ≤ (S.yn n) ⁻¹ᵁ ((S.h (n + 1)) ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, S.yn_comp_h]

abbrev transitionApp (n : ℕ) (U : X.Opens) : S.BΓ (n + 1) U →+* S.BΓ n U :=
  ((S.yn n).appLE ((S.h (n + 1)) ⁻¹ᵁ U) ((S.h n) ⁻¹ᵁ U) (S.pre_le n U)).hom

scoped instance isFinite_g (n : ℕ) : IsFinite (S.g n) := S.hg n

theorem B_smul (n : ℕ) (U : X.Opens) (a : Γ(X, U)) (z : (S.B n).obj U) :
    (a • z : (S.B n).obj U) = (show (S.B n).obj U from S.structureApp n U a * (show S.BΓ n U from z)) := rfl

theorem B_res (n : ℕ) {U U' : X.Opens} (hU : U ≤ U') (z : (S.B n).obj U') :
    ((S.B n).res hU z : S.BΓ n U) =
      ((S.Y n).presheaf.map (homOfLE ((Opens.map (S.h n).base).monotone hU)).op).hom (show S.BΓ n U' from z) := rfl

theorem B_coh_qc (n : ℕ) : (S.B n).IsCoherent ∧ (S.B n).IsQuasicoherent :=
  (AlgebraicGeometry.OModulePresheaf.isCoherent_pushforwardUnit_and_exists_affHom_of_forall_isFinite_isPullback
    R I X f S.sR S.hsR S.tR S.htR S.xn S.transition_comp_pullback_fst S.transition_comp_pullback_snd S.Y S.g S.yn S.hY).1 n

theorem B_coh (n : ℕ) : (S.B n).IsCoherent := (S.B_coh_qc n).1
theorem B_qc (n : ℕ) : (S.B n).IsQuasicoherent := (S.B_coh_qc n).2

theorem exists_τ : ∃ τ : ∀ n : ℕ, AffHom (S.B (n + 1)) (S.B n),
    (∀ (n : ℕ) (U : X.affineOpens) (z : (S.B (n + 1)).obj U.1),
      (τ n).app U z = (show (S.B n).obj U.1 from S.transitionApp n U.1 (show S.BΓ (n + 1) U.1 from z))) ∧
    (∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((τ n).app U)) ∧
    (∀ (n : ℕ) (U : X.affineOpens),
      LinearMap.ker ((τ n).app U) = I ^ (n + 1) • (⊤ : Submodule R ((S.B (n + 1)).obj U.1))) := by
  obtain ⟨τ, hτ, hs, hk⟩ :=
    (AlgebraicGeometry.OModulePresheaf.isCoherent_pushforwardUnit_and_exists_affHom_of_forall_isFinite_isPullback
      R I X f S.sR S.hsR S.tR S.htR S.xn S.transition_comp_pullback_fst S.transition_comp_pullback_snd S.Y S.g S.yn S.hY).2.2
  exact ⟨τ, hτ, hs, hk⟩

def τ : ∀ n : ℕ, AffHom (S.B (n + 1)) (S.B n) := S.exists_τ.choose

theorem τ_app (n : ℕ) (U : X.affineOpens) (z : (S.B (n + 1)).obj U.1) :
    ((S.τ n).app U z : S.BΓ n U.1) = S.transitionApp n U.1 (show S.BΓ (n + 1) U.1 from z) :=
  S.exists_τ.choose_spec.1 n U z

theorem τ_surj (n : ℕ) (U : X.affineOpens) : Function.Surjective ((S.τ n).app U) :=
  S.exists_τ.choose_spec.2.1 n U

theorem τ_ker (n : ℕ) (U : X.affineOpens) :
    LinearMap.ker ((S.τ n).app U) = I ^ (n + 1) • (⊤ : Submodule R ((S.B (n + 1)).obj U.1)) :=
  S.exists_τ.choose_spec.2.2 n U

def u (n : ℕ) : AffHom (unit f) (S.B n) :=
  mkAffHom
    (fun U =>
      { toFun := fun a => show (S.B n).obj U.1 from S.structureApp n U.1 (show A U from a)
        map_add' := fun a b => map_add _ _ _
        map_smul' := fun a b => by
          change S.structureApp n U.1 (a * (show A U from b)) = a • (show (S.B n).obj U.1 from S.structureApp n U.1 (show A U from b))
          rw [B_smul, map_mul] })
    (fun U U' hU a => by
      change S.structureApp n U.1 ((X.presheaf.map (homOfLE hU).op).hom a) =
        (S.B n).res hU (show (S.B n).obj U'.1 from S.structureApp n U'.1 a)
      rw [B_res, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map])

theorem u_app (n : ℕ) (U : X.affineOpens) (a : A U) :
    ((S.u n).app U (show (unit f).obj U.1 from a) : S.BΓ n U.1) = S.structureApp n U.1 a := rfl

theorem transitionApp_structureApp (n : ℕ) (U : X.Opens) (a : Γ(X, U)) : S.transitionApp n U (S.structureApp (n + 1) U a) = S.structureApp n U a := by
  change ((S.h (n + 1)).appLE U _ le_rfl ≫ (S.yn n).appLE _ _ (S.pre_le n U)).hom a = _
  rw [Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (k : S.Y n ⟶ X) (hk : k = S.h n) (e : (S.h n) ⁻¹ᵁ U ≤ k ⁻¹ᵁ U),
      (k.appLE U ((S.h n) ⁻¹ᵁ U) e).hom a = S.structureApp n U a := by
    rintro k rfl e; rfl
  exact key _ (S.yn_comp_h n) _

theorem hτu (n : ℕ) : (S.τ n).comp (S.u (n + 1)) = S.u n :=
  affHom_ext _ _ fun U a => by
    rw [AffHom.comp_app]
    exact (S.τ_app n U _).trans (S.transitionApp_structureApp n U.1 a)

theorem k42 (F : OModulePresheaf f) (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (ρ : ∀ n : ℕ, AffHom F (S.B n))
    (hρs : ∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((ρ n).app U))
    (hρk : ∀ (n : ℕ) (U : X.affineOpens), LinearMap.ker ((ρ n).app U) = I ^ (n + 1) • (⊤ : Submodule R (F.obj U.1)))
    (hτρ : ∀ n : ℕ, (S.τ n).comp (ρ (n + 1)) = ρ n)
    (M : OModulePresheaf f) (hMc : M.IsCoherent) (hMq : M.IsQuasicoherent)
    (ψ : ∀ n : ℕ, AffHom M (S.B n)) (hψ : ∀ n : ℕ, (S.τ n).comp (ψ (n + 1)) = ψ n) :
    ∃ φ : AffHom M F, (∀ n : ℕ, (ρ n).comp φ = ψ n) ∧
      ∀ φ' : AffHom M F, (∀ n : ℕ, (ρ n).comp φ' = ψ n) → φ' = φ :=
  AlgebraicGeometry.OModulePresheaf.existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper I f M F hMc hMq
    hFc hFq S.B S.τ ρ hρs hρk hτρ ψ hψ

end Sys
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj.GraphAlgAux.Sys"

section IdealLemmas

p2m_open "AlgebraicGeometry.Scheme.IdealSheafData"

theorem comap_map_of_isClosedImmersion {Z W : Scheme.{u}} (ι : Z ⟶ W) [IsClosedImmersion ι]
    (K : Z.IdealSheafData) : (K.map ι).comap ι = K := by
  have h1 : K.map ι = (K.subschemeι ≫ ι).ker := by
    rw [← Scheme.IdealSheafData.map_ker, ker_subschemeι]
  rw [h1, ← ker_fst_of_isClosedImmersion]
  have h2 : pullback.fst ι (K.subschemeι ≫ ι) = pullback.snd ι (K.subschemeι ≫ ι) ≫ K.subschemeι := by
    rw [← cancel_mono ι, Category.assoc, pullback.condition]
  rw [h2, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]

theorem comap_sup_ker {Z W : Scheme.{u}} (ι : Z ⟶ W) (J : W.IdealSheafData) :
    (J ⊔ ι.ker).comap ι = J.comap ι := by
  have h : ι.ker.comap ι = ⊥ :=
    le_bot_iff.mp (by rw [← Scheme.IdealSheafData.map_bot]; exact comap_map_le _ _)
  rw [Scheme.IdealSheafData.comap_sup, h, sup_bot_eq]

end IdealLemmas
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj.GraphAlgAux.Sys"

theorem appLE_ΓSpecIso_inv_eq_zero {Zn : Scheme.{u}} (𝔞 : Ideal R) (t : Zn ⟶ Spec (.of (R ⧸ 𝔞)))
    (W : Zn.Opens) (r : R) (hr : r ∈ 𝔞)
    (k : Zn ⟶ Spec (.of R)) (hk : k = t ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔞)))
    (e : W ≤ k ⁻¹ᵁ ⊤) :
    (k.appLE ⊤ W e).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) = 0 := by
  subst hk
  rw [← Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ W le_top le_top, CommRingCat.comp_apply]
  have : ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔞))).appLE ⊤ ⊤ le_top).hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom r) =
      (Scheme.ΓSpecIso (.of (R ⧸ 𝔞))).inv.hom (Ideal.Quotient.mk 𝔞 r) := by
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔞))).appTop).hom r = _
    rw [← Scheme.ΓSpecIso_inv_naturality]
    rfl
  rw [this, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, map_zero]

end GraphAlgAux
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj.GraphAlgAux.Sys FermatProofs.S_AlgebraicGeometry_exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj.GraphAlgAux"

open GraphAlgAux AlgebraicGeometry.OModulePresheaf _root_.AlgebraicGeometry.Scheme.IdealSheafData in

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R))
    (N : ℕ) (ιP : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hιP : IsClosedImmersion ιP)
    (hιPp : ιP ≫ ProjSpace.π R N = p)
    (Jn : ∀ n : ℕ, (adicThickening p I n).IdealSheafData)
    (hJn : ∀ n : ℕ, (Jn (n + 1)).comap (adicThickeningTransition p I n) = Jn n) :
    ∃ J : P.IdealSheafData, ∀ n : ℕ, J.comap (adicThickeningι p I n) = Jn n := by
  haveI : IsProper p := by rw [← hιPp]; infer_instance

  have Hle : ∀ n : ℕ, Jn (n + 1) ≤ (Jn n).map (adicThickeningTransition p I n) := fun n =>
    le_map_iff_comap_le.mpr (hJn n).le
  let S : Sys I p :=
    { sR := fun n => adicThickeningBase I n
      hsR := fun n => rfl
      tR := fun n => Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) : I ^ (n + 1 + 1) ≤ I ^ (n + 1))))
      htR := fun n => adicThickeningBase_succ_comp I n
      xn := fun n => adicThickeningTransition p I n
      transition_comp_pullback_fst := fun n => adicThickeningTransition_ι p I n
      transition_comp_pullback_snd := fun n => adicThickeningTransition_toBase p I n
      Y := fun n => (Jn n).subscheme
      g := fun n => (Jn n).subschemeι
      hg := fun n => (inferInstance : IsFinite (Jn n).subschemeι)
      yn := fun n => subschemeMap (Jn n) (Jn (n + 1)) (adicThickeningTransition p I n) (Hle n)
      hY := fun n => (isPullback_of_isClosedImmersion (Jn n).subschemeι (Jn (n + 1)).subschemeι
        (subschemeMap (Jn n) (Jn (n + 1)) (adicThickeningTransition p I n) (Hle n))
        (adicThickeningTransition p I n) (by rw [subschemeMap_subschemeι])
        (by rw [ker_subschemeι, ker_subschemeι, hJn])).flip }

  haveI := hιP
  obtain ⟨G, ψ, hGc, hGq, hψs, hψk, hψc⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_isCoherent_forall_ker_eq_pow_smul_top_of_isClosedImmersion_proj_of_isAdicComplete
      I ιP hιPp S.B S.B_coh S.B_qc S.τ S.τ_surj S.τ_ker
  have hτψ : ∀ n : ℕ, (S.τ n).comp (ψ (n + 1)) = ψ n := fun n =>
    affHom_ext _ _ fun U x => by
      rw [AffHom.comp_app]
      exact congrFun (congrArg DFunLike.coe (hψc n U)) x

  obtain ⟨η, hη, -⟩ := S.k42 G hGc hGq ψ hψs hψk hτψ (unit p) unit_isCoherent unit_isQuasicoherent S.u S.hτu

  have hbapp : ∀ (n : ℕ) (U : P.affineOpens), Function.Surjective (S.structureApp n U.1) := fun n U => by
    haveI : IsClosedImmersion (S.h n) :=
      (inferInstance : IsClosedImmersion ((Jn n).subschemeι ≫ adicThickeningι p I n))
    have e : (S.h n).app U.1 = (S.h n).appLE U.1 _ le_rfl := Scheme.Hom.app_eq_appLE _
    have := (S.h n).app_surjective U.1 U.2
    rw [e] at this
    exact this
  have hηs : ∀ U : P.affineOpens, Function.Surjective (η.app U) := fun U =>
    AlgebraicGeometry.OModulePresheaf.AffHom.surjective_app_of_range_sup_smul_top_eq_top_of_le_jacobson
      I (IsAdicComplete.le_jacobson_bot I) unit_isQuasicoherent hGc hGq η (fun U => by
        refine eq_top_iff.mpr fun m _ => ?_
        obtain ⟨a, ha⟩ := hbapp 0 U ((ψ 0).app U m : S.BΓ 0 U.1)
        have h1 : (ψ 0).app U (η.app U (show (unit p).obj U.1 from a)) = (ψ 0).app U m := by
          have := congrArg (fun θ : AffHom (unit p) (S.B 0) => θ.app U (show (unit p).obj U.1 from a)) (hη 0)
          dsimp only at this
          rw [AffHom.comp_app] at this
          rw [this]
          exact ha
        have h2 : m - η.app U (show (unit p).obj U.1 from a) ∈ LinearMap.ker ((ψ 0).app U) := by
          rw [LinearMap.mem_ker, map_sub, h1, sub_self]
        rw [hψk 0 U, pow_one] at h2
        have : m = η.app U (show (unit p).obj U.1 from a) + (m - η.app U (show (unit p).obj U.1 from a)) := by
          abel
        rw [this]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) h2) U

  have hnat : ∀ (U U' : P.affineOpens) (hU : U.1 ≤ U'.1) (a : Γ(P, U'.1)),
      η.app U (show (unit p).obj U.1 from (P.presheaf.map (homOfLE hU).op).hom a) =
        G.res hU (η.app U' (show (unit p).obj U'.1 from a)) := fun U U' hU a =>
    η.naturality_apply (U := U) (U' := U') hU _
  have hmul : ∀ (U : P.affineOpens) (a b : Γ(P, U.1)),
      η.app U (show (unit p).obj U.1 from a * b) = a • η.app U (show (unit p).obj U.1 from b) := fun U a b =>
    η.app_smul U a (show (unit p).obj U.1 from b)
  let Jideal : ∀ U : P.affineOpens, Ideal Γ(P, U.1) := fun U =>
    { carrier := {a | η.app U (show (unit p).obj U.1 from a) = 0}
      add_mem' := fun {a b} ha hb => by
        change η.app U (show (unit p).obj U.1 from a + b) = 0
        rw [show (show (unit p).obj U.1 from a + b) = (show (unit p).obj U.1 from a) + (show (unit p).obj U.1 from b)
          from rfl, map_add]
        rw [Set.mem_setOf_eq] at ha hb
        rw [ha, hb, add_zero]
      zero_mem' := map_zero (η.app U)
      smul_mem' := fun a b hb => by
        rw [Set.mem_setOf_eq] at hb ⊢
        rw [smul_eq_mul, hmul, hb, smul_zero] }
  have hJmem : ∀ (U : P.affineOpens) (a : Γ(P, U.1)),
      a ∈ Jideal U ↔ η.app U (show (unit p).obj U.1 from a) = 0 := fun U a => Iff.rfl
  have hJbasic : ∀ (U : P.affineOpens) (r : Γ(P, U.1)),
      (Jideal U).map (P.presheaf.map (homOfLE <| P.basicOpen_le r).op).hom = Jideal (P.affineBasicOpen r) := by
    intro U r
    haveI := U.2.isLocalization_basicOpen r
    have eρ : algebraMap Γ(P, U.1) Γ(P, P.basicOpen r) = (P.presheaf.map (homOfLE (P.basicOpen_le r)).op).hom := rfl
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
      rw [Ideal.mem_comap]
      refine (hJmem (P.affineBasicOpen r) _).mpr ?_
      rw [hJmem] at ha
      exact (hnat (P.affineBasicOpen r) U (P.basicOpen_le r) a).trans (by rw [ha, map_zero])
    · intro x hx
      replace hx := (hJmem (P.affineBasicOpen r) x).mp hx
      obtain ⟨⟨y, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers r) x
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
      simp only at hs hn

      have hy0 : η.app (P.affineBasicOpen r)
          (show (unit p).obj (P.basicOpen r) from algebraMap Γ(P, U.1) Γ(P, P.basicOpen r) y) = 0 := by
        rw [← hs, mul_comm]
        exact (hmul (P.affineBasicOpen r) _ x).trans (by rw [hx, smul_zero])
      have hy1 : G.res (P.basicOpen_le r) (η.app U (show (unit p).obj U.1 from y)) = 0 :=
        (hnat (P.affineBasicOpen r) U (P.basicOpen_le r) y).symm.trans hy0
      obtain ⟨k, hk⟩ := (hGq U r).2 _ hy1

      have hmem : r ^ k * y ∈ Jideal U := by rw [hJmem, hmul]; exact hk
      have hunit : IsUnit (algebraMap Γ(P, U.1) Γ(P, P.basicOpen r) (r ^ k * (s : Γ(P, U.1)))) :=
        IsLocalization.map_units (M := Submonoid.powers r) _
          ⟨r ^ k * (s : Γ(P, U.1)), (Submonoid.mem_powers_iff _ _).mpr ⟨k + n, by rw [pow_add, hn]⟩⟩
      obtain ⟨v, hv⟩ := hunit.exists_left_inv
      have hx' : x = v * algebraMap Γ(P, U.1) Γ(P, P.basicOpen r) (r ^ k * y) := by
        calc x = v * algebraMap Γ(P, U.1) Γ(P, P.basicOpen r) (r ^ k * (s : Γ(P, U.1))) * x := by
                rw [hv, one_mul]
          _ = v * algebraMap Γ(P, U.1) Γ(P, P.basicOpen r) (r ^ k * y) := by
                rw [map_mul, map_mul, mul_assoc, mul_assoc, ← hs, mul_comm x]
      rw [hx', eρ]
      exact Ideal.mul_mem_left _ v (Ideal.mem_map_of_mem _ hmem)
  let J : P.IdealSheafData := ⟨Jideal, hJbasic, _, rfl⟩
  have hJideal : ∀ U : P.affineOpens, J.ideal U = Jideal U := fun U => rfl
  refine ⟨J, fun n => ?_⟩

  haveI : IsClosedImmersion (S.h n) :=
    (inferInstance : IsClosedImmersion ((Jn n).subschemeι ≫ adicThickeningι p I n))
  have step3 : J ⊔ (adicThickeningι p I n).ker = (Jn n).map (adicThickeningι p I n) := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, hJideal, Scheme.Hom.ker_apply, ideal_map_of_isAffineHom]

    have hJn : (Jn n).ideal ⟨_, U.2.preimage (adicThickeningι p I n)⟩ =
        RingHom.ker ((Jn n).subschemeι.app ((adicThickeningι p I n) ⁻¹ᵁ U.1)).hom := by
      conv_lhs => rw [← ker_subschemeι (Jn n)]
      rw [Scheme.Hom.ker_apply]
    have hcomp : ∀ a : Γ(P, U.1), ((Jn n).subschemeι.app ((adicThickeningι p I n) ⁻¹ᵁ U.1)).hom
        (((adicThickeningι p I n).app U.1).hom a) = S.structureApp n U.1 a := by
      intro a
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_app]
      change ((S.h n).app U.1).hom a = _
      rw [Scheme.Hom.app_eq_appLE]

    have hR : ∀ a : Γ(P, U.1), a ∈ ((Jn n).ideal ⟨_, U.2.preimage (adicThickeningι p I n)⟩).comap
        ((adicThickeningι p I n).app U.1).hom ↔
        η.app U (show (unit p).obj U.1 from a) ∈ I ^ (n + 1) • (⊤ : Submodule R (G.obj U.1)) := by
      intro a
      rw [Ideal.mem_comap, hJn, RingHom.mem_ker, hcomp, ← hψk n U, LinearMap.mem_ker]
      have := congrArg (fun θ : AffHom (unit p) (S.B n) => θ.app U (show (unit p).obj U.1 from a)) (hη n)
      dsimp only at this
      rw [AffHom.comp_app] at this
      rw [this]
      exact Iff.rfl
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · rw [hR]; rw [hJmem] at ha; rw [ha]; exact Submodule.zero_mem _
      · rw [Ideal.mem_comap, hJn, RingHom.mem_ker]
        rw [RingHom.mem_ker] at ha
        rw [ha, map_zero]
    · intro a ha
      rw [hR] at ha

      have hrange : (I ^ (n + 1) • (⊤ : Submodule R (G.obj U.1))) =
          (I ^ (n + 1) • (⊤ : Submodule R ((unit p).obj U.1))).map (η.app U) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr (hηs U)]
      rw [hrange] at ha
      obtain ⟨b, hb, hηb⟩ := ha
      have hab : (show Γ(P, U.1) from a) - (show Γ(P, U.1) from b) ∈ Jideal U := by
        rw [hJmem]
        change η.app U ((show (unit p).obj U.1 from a) - b) = 0
        rw [map_sub, hηb, sub_self]
      have hbker : (show Γ(P, U.1) from b) ∈ RingHom.ker ((adicThickeningι p I n).app U.1).hom := by
        refine Submodule.smul_induction_on hb (fun r hr c _ => ?_) (fun x y hx hy => ?_)
        · rw [RingHom.mem_ker]
          letI := Scheme.TwoAffineOpenCover.algebraOfHom p U.1
          letI := Scheme.TwoAffineOpenCover.algebraOfHom (adicThickeningι p I n ≫ p) ((adicThickeningι p I n) ⁻¹ᵁ U.1)
          change ((adicThickeningι p I n).app U.1).hom (algebraMap R Γ(P, U.1) r * (show Γ(P, U.1) from c)) = 0
          rw [map_mul, Scheme.Hom.app_eq_appLE, appLE_algebraMap]
          rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom,
            appLE_ΓSpecIso_inv_eq_zero (I ^ (n + 1)) (adicThickeningToBase p I n) _ r hr _
              (adicThickeningι_comp p I n), zero_mul]
        · exact Ideal.add_mem _ hx hy
      have : a = ((show Γ(P, U.1) from a) - (show Γ(P, U.1) from b)) + (show Γ(P, U.1) from b) := by
        change a = a - _ + _; abel
      rw [this]
      exact Submodule.add_mem_sup hab hbker
  calc J.comap (adicThickeningι p I n)
      = (J ⊔ (adicThickeningι p I n).ker).comap (adicThickeningι p I n) := (comap_sup_ker _ J).symm
    _ = ((Jn n).map (adicThickeningι p I n)).comap (adicThickeningι p I n) := by rw [step3]
    _ = Jn n := comap_map_of_isClosedImmersion _ _
end
end S_AlgebraicGeometry_exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-instance] AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding OModulePresheaf

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R))
    (N : ℕ) (ιP : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hιP : IsClosedImmersion ιP)
    (hιPp : ιP ≫ ProjSpace.π R N = p)
    (Jn : ∀ n : ℕ, (adicThickening p I n).IdealSheafData)
    (hJn : ∀ n : ℕ, (Jn (n + 1)).comap (adicThickeningTransition p I n) = Jn n) :
    ∃ J : P.IdealSheafData, ∀ n : ℕ, J.comap (adicThickeningι p I n) = Jn n := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_and_adicThickening_comp_eq_of_comap_eq_ker_of_comp_eq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type u} [CommRing R] (I : Ideal R) {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (J : (pullback f g).IdealSheafData)
    (γ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening (pullback.fst f g ≫ f) I n)
    (hγ : ∀ n : ℕ, IsClosedImmersion (γ n))
    (hγJ : ∀ n : ℕ, J.comap (adicThickeningι (pullback.fst f g ≫ f) I n) = (γ n).ker)
    (hγX : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.fst f g = adicThickeningι f I n)
    (n : ℕ)
    (ζ : adicThickening (J.subschemeι ≫ pullback.fst f g ≫ f) I n ⟶ adicThickening f I n)
    (hζ : ζ ≫ adicThickeningι f I n = adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι ≫ pullback.fst f g) :
    IsIso ζ ∧ adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι =
      ζ ≫ γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n := by
  haveI := hγ n

  have hw : (adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι) ≫ (pullback.fst f g ≫ f) =
      adicThickeningToBase (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ adicThickeningBase I n := by
    rw [Category.assoc, adicThickeningι_comp]
  obtain ⟨θ, hθdef⟩ : ∃ θ : adicThickening (J.subschemeι ≫ pullback.fst f g ≫ f) I n ⟶ adicThickening (pullback.fst f g ≫ f) I n,
      θ = pullback.lift (adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι)
        (adicThickeningToBase (J.subschemeι ≫ pullback.fst f g ≫ f) I n) hw := ⟨_, rfl⟩
  have hθ : θ ≫ adicThickeningι (pullback.fst f g ≫ f) I n = adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι := by
    rw [hθdef]; exact pullback.lift_fst _ _ _

  have H2 : (γ n).ker ≤ θ.ker := by
    rw [← hγJ n]
    refine Scheme.IdealSheafData.le_map_iff_comap_le.mp ?_
    rw [Scheme.IdealSheafData.map_ker, hθ]
    conv_lhs => rw [← J.ker_subschemeι]
    exact Scheme.Hom.le_ker_comp _ _
  have hζ' : IsClosedImmersion.lift (γ n) θ H2 = ζ := by
    rw [← cancel_mono (adicThickeningι f I n), hζ, ← hγX n, IsClosedImmersion.lift_fac_assoc, reassoc_of% hθ]
  have hfac : adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι =
      ζ ≫ γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n := by
    rw [← hθ, ← hζ', IsClosedImmersion.lift_fac_assoc]
  refine ⟨?_, hfac⟩

  have H6 : J.subschemeι.ker ≤ (γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n).ker := by
    rw [J.ker_subschemeι, ← Scheme.IdealSheafData.map_ker]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr (hγJ n).le
  have hwξ : IsClosedImmersion.lift J.subschemeι _ H6 ≫ (J.subschemeι ≫ pullback.fst f g ≫ f) =
      adicThickeningToBase f I n ≫ adicThickeningBase I n := by
    rw [IsClosedImmersion.lift_fac_assoc, Category.assoc, reassoc_of% (hγX n), adicThickeningι_comp]
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : adicThickening f I n ⟶ adicThickening (J.subschemeι ≫ pullback.fst f g ≫ f) I n,
      ξ = pullback.lift (IsClosedImmersion.lift J.subschemeι _ H6) (adicThickeningToBase f I n) hwξ := ⟨_, rfl⟩
  have hξ : ξ ≫ adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n = IsClosedImmersion.lift J.subschemeι _ H6 := by
    rw [hξdef]; exact pullback.lift_fst _ _ _
  refine ⟨⟨ξ, ?_, ?_⟩⟩
  · rw [← cancel_mono (adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n), ← cancel_mono J.subschemeι, Category.id_comp,
      Category.assoc, Category.assoc, reassoc_of% hξ, IsClosedImmersion.lift_fac, ← hfac]
  · rw [← cancel_mono (adicThickeningι f I n), Category.id_comp, Category.assoc, hζ, reassoc_of% hξ,
      IsClosedImmersion.lift_fac_assoc, Category.assoc, hγX n]
end S_AlgebraicGeometry_isIso_and_adicThickening_comp_eq_of_comap_eq_ker_of_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.isIso_and_adicThickening_comp_eq_of_comap_eq_ker_of_comp_eq
    {R : Type u} [CommRing R] (I : Ideal R) {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (J : (pullback f g).IdealSheafData)
    (γ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening (pullback.fst f g ≫ f) I n)
    (hγ : ∀ n : ℕ, IsClosedImmersion (γ n))
    (hγJ : ∀ n : ℕ, J.comap (adicThickeningι (pullback.fst f g ≫ f) I n) = (γ n).ker)
    (hγX : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.fst f g = adicThickeningι f I n)
    (n : ℕ)
    (ζ : adicThickening (J.subschemeι ≫ pullback.fst f g ≫ f) I n ⟶ adicThickening f I n)
    (hζ : ζ ≫ adicThickeningι f I n = adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι ≫ pullback.fst f g) :
    IsIso ζ ∧ adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι =
      ζ ≫ γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_and_adicThickening_comp_eq_of_comap_eq_ker_of_comp_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isPullback_adicThickening_pullback

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type u} [CommRing R] (I : Ideal R) {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    (prX : adicThickening (pullback.fst f g ≫ f) I n ⟶ adicThickening f I n)
    (hprX₁ : prX ≫ adicThickeningι f I n = adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.fst f g)
    (hprX₂ : prX ≫ adicThickeningToBase f I n = adicThickeningToBase (pullback.fst f g ≫ f) I n)
    (prY : adicThickening (pullback.fst f g ≫ f) I n ⟶ adicThickening g I n)
    (hprY₁ : prY ≫ adicThickeningι g I n = adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.snd f g)
    (hprY₂ : prY ≫ adicThickeningToBase g I n = adicThickeningToBase (pullback.fst f g ≫ f) I n) :
    IsPullback prX prY (adicThickeningToBase f I n) (adicThickeningToBase g I n) := by

  have sqX : IsPullback (adicThickeningι f I n) (adicThickeningToBase f I n) f (adicThickeningBase I n) :=
    IsPullback.of_hasPullback _ _
  have sqY : IsPullback (adicThickeningι g I n) (adicThickeningToBase g I n) g (adicThickeningBase I n) :=
    IsPullback.of_hasPullback _ _
  have sqP : IsPullback (adicThickeningι (pullback.fst f g ≫ f) I n) (adicThickeningToBase (pullback.fst f g ≫ f) I n)
      (pullback.fst f g ≫ f) (adicThickeningBase I n) := IsPullback.of_hasPullback _ _
  have sqXY : IsPullback (pullback.snd f g) (pullback.fst f g) g f := (IsPullback.of_hasPullback f g).flip

  have L2 : IsPullback prX (adicThickeningι (pullback.fst f g ≫ f) I n) (adicThickeningι f I n) (pullback.fst f g) := by
    refine IsPullback.of_right ?_ hprX₁ sqX.flip
    rw [hprX₂]
    exact sqP.flip

  have O3 : IsPullback (adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.snd f g) prX g (adicThickeningι f I n ≫ f) :=
    L2.flip.paste_horiz sqXY

  have comm : prY ≫ adicThickeningToBase g I n = prX ≫ adicThickeningToBase f I n := by rw [hprY₂, hprX₂]
  refine (IsPullback.of_right ?_ comm sqY).flip
  rw [hprY₁, ← adicThickeningι_comp]
  exact O3
end S_AlgebraicGeometry_isPullback_adicThickening_pullback
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.isPullback_adicThickening_pullback
    {R : Type u} [CommRing R] (I : Ideal R) {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    (prX : adicThickening (pullback.fst f g ≫ f) I n ⟶ adicThickening f I n)
    (hprX₁ : prX ≫ adicThickeningι f I n = adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.fst f g)
    (hprX₂ : prX ≫ adicThickeningToBase f I n = adicThickeningToBase (pullback.fst f g ≫ f) I n)
    (prY : adicThickening (pullback.fst f g ≫ f) I n ⟶ adicThickening g I n)
    (hprY₁ : prY ≫ adicThickeningι g I n = adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.snd f g)
    (hprY₂ : prY ≫ adicThickeningToBase g I n = adicThickeningToBase (pullback.fst f g ≫ f) I n) :
    IsPullback prX prY (adicThickeningToBase f I n) (adicThickeningToBase g I n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isPullback_adicThickening_pullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isClosedImmersion_and_comap_ker_eq_ker_of_adicThickening_graph

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GraphKer

variable {R : Type u} [CommRing R] (I : Ideal R)

noncomputable abbrev baseStep (n : ℕ) : Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) : I ^ (n + 1 + 1) ≤ I ^ (n + 1))))

scoped instance instIsClosedImmersionAdicThickeningBase (n : ℕ) : IsClosedImmersion (adicThickeningBase I n) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem isPullback_transition {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (n : ℕ) :
    IsPullback (adicThickeningToBase f I n) (adicThickeningTransition f I n) (baseStep I n)
      (adicThickeningToBase f I (n + 1)) := by
  have hbot : IsPullback (adicThickeningToBase f I (n + 1)) (adicThickeningι f I (n + 1)) (adicThickeningBase I (n + 1)) f :=
    (IsPullback.of_hasPullback f (adicThickeningBase I (n + 1))).flip
  have htop : IsPullback (adicThickeningToBase f I n) (adicThickeningTransition f I n ≫ adicThickeningι f I (n + 1))
      (baseStep I n ≫ adicThickeningBase I (n + 1)) f := by
    rw [adicThickeningTransition_ι, show baseStep I n ≫ adicThickeningBase I (n + 1) = adicThickeningBase I n from
      adicThickeningBase_succ_comp I n]
    exact (IsPullback.of_hasPullback f (adicThickeningBase I n)).flip
  exact IsPullback.of_bot htop (adicThickeningTransition_toBase f I n).symm hbot

end GraphKer
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isClosedImmersion_and_comap_ker_eq_ker_of_adicThickening_graph.GraphKer"

open GraphKer in
theorem solution
    {R : Type u} [CommRing R] (I : Ideal R) {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated g]
    (φ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening g I n)
    (hφ : ∀ n : ℕ, φ n ≫ adicThickeningToBase g I n = adicThickeningToBase f I n)
    (hφt : ∀ n : ℕ, adicThickeningTransition f I n ≫ φ (n + 1) = φ n ≫ adicThickeningTransition g I n)
    (γ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening (pullback.fst f g ≫ f) I n)
    (hγ₁ : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.fst f g = adicThickeningι f I n)
    (hγ₂ : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.snd f g = φ n ≫ adicThickeningι g I n) :
    ∀ n : ℕ, IsClosedImmersion (γ n) ∧
      ((γ (n + 1)).ker).comap (adicThickeningTransition (pullback.fst f g ≫ f) I n) = (γ n).ker := by
  intro n

  let p : pullback f g ⟶ Spec (CommRingCat.of R) := pullback.fst f g ≫ f
  have hp : pullback.snd f g ≫ g = p := pullback.condition.symm

  have wX : ∀ m : ℕ, (adicThickeningι p I m ≫ pullback.fst f g) ≫ f = adicThickeningToBase p I m ≫ adicThickeningBase I m :=
    fun m => by rw [Category.assoc]; exact adicThickeningι_comp p I m
  have wY : ∀ m : ℕ, (adicThickeningι p I m ≫ pullback.snd f g) ≫ g = adicThickeningToBase p I m ≫ adicThickeningBase I m :=
    fun m => by rw [Category.assoc, hp]; exact adicThickeningι_comp p I m
  let prX : ∀ m : ℕ, adicThickening p I m ⟶ adicThickening f I m := fun m =>
    pullback.lift (adicThickeningι p I m ≫ pullback.fst f g) (adicThickeningToBase p I m) (wX m)
  let prY : ∀ m : ℕ, adicThickening p I m ⟶ adicThickening g I m := fun m =>
    pullback.lift (adicThickeningι p I m ≫ pullback.snd f g) (adicThickeningToBase p I m) (wY m)
  have prX₁ : ∀ m, prX m ≫ adicThickeningι f I m = adicThickeningι p I m ≫ pullback.fst f g := fun m => pullback.lift_fst _ _ _
  have prX₂ : ∀ m, prX m ≫ adicThickeningToBase f I m = adicThickeningToBase p I m := fun m => pullback.lift_snd _ _ _
  have prY₁ : ∀ m, prY m ≫ adicThickeningι g I m = adicThickeningι p I m ≫ pullback.snd f g := fun m => pullback.lift_fst _ _ _
  have prY₂ : ∀ m, prY m ≫ adicThickeningToBase g I m = adicThickeningToBase p I m := fun m => pullback.lift_snd _ _ _

  have hγb : ∀ m : ℕ, γ m ≫ adicThickeningToBase p I m = adicThickeningToBase f I m := by
    intro m
    rw [← cancel_mono (adicThickeningBase I m), Category.assoc, ← adicThickeningι_comp p I m,
      show adicThickeningι p I m ≫ p = (adicThickeningι p I m ≫ pullback.fst f g) ≫ f by rw [Category.assoc],
      ← Category.assoc, hγ₁, adicThickeningι_comp]

  have hsec : ∀ m : ℕ, γ m ≫ prX m = 𝟙 _ := by
    intro m
    apply (IsPullback.of_hasPullback f (adicThickeningBase I m)).hom_ext
    · show (γ m ≫ prX m) ≫ adicThickeningι f I m = 𝟙 _ ≫ adicThickeningι f I m
      rw [Category.assoc, prX₁, hγ₁, Category.id_comp]
    · show (γ m ≫ prX m) ≫ adicThickeningToBase f I m = 𝟙 _ ≫ adicThickeningToBase f I m
      rw [Category.assoc, prX₂, hγb, Category.id_comp]
  have hci : ∀ m : ℕ, IsClosedImmersion (γ m) := by
    intro m
    have hsq := AlgebraicGeometry.isPullback_adicThickening_pullback I f g m (prX m) (prX₁ m) (prX₂ m) (prY m) (prY₁ m) (prY₂ m)
    haveI : IsSeparated (adicThickeningToBase g I m) := by
      rw [adicThickeningToBase_def]; exact MorphismProperty.pullback_snd _ _ inferInstance
    haveI : IsSeparated (prX m) := MorphismProperty.of_isPullback hsq.flip inferInstance
    haveI : IsClosedImmersion (γ m ≫ prX m) := by rw [hsec]; infer_instance
    exact IsClosedImmersion.of_comp (γ m) (prX m)
  refine ⟨hci n, ?_⟩

  have hcomm : γ n ≫ adicThickeningTransition p I n = adicThickeningTransition f I n ≫ γ (n + 1) := by
    rw [← cancel_mono (adicThickeningι p I (n + 1))]
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [reassoc_of% (adicThickeningTransition_ι p I n), hγ₁, hγ₁, adicThickeningTransition_ι]
    · simp only [Category.assoc]
      rw [reassoc_of% (adicThickeningTransition_ι p I n), hγ₂, hγ₂ (n + 1), reassoc_of% (hφt n),
        adicThickeningTransition_ι]

  have hcart : IsPullback (γ n) (adicThickeningTransition f I n) (adicThickeningTransition p I n) (γ (n + 1)) := by
    refine IsPullback.of_right ?_ hcomm (isPullback_transition I p n)
    rw [hγb n, hγb (n + 1)]
    exact isPullback_transition I f n

  haveI := hci (n + 1)
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (γ (n + 1)) (adicThickeningTransition p I n),
    ← hcart.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
end S_AlgebraicGeometry_isClosedImmersion_and_comap_ker_eq_ker_of_adicThickening_graph
end FermatProofs
end
section

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~isPullback_adicThickening_pullback"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.isClosedImmersion_and_comap_ker_eq_ker_of_adicThickening_graph
    {R : Type u} [CommRing R] (I : Ideal R) {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated g]
    (φ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening g I n)
    (hφ : ∀ n : ℕ, φ n ≫ adicThickeningToBase g I n = adicThickeningToBase f I n)
    (hφt : ∀ n : ℕ, adicThickeningTransition f I n ≫ φ (n + 1) = φ n ≫ adicThickeningTransition g I n)
    (γ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening (pullback.fst f g ≫ f) I n)
    (hγ₁ : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.fst f g = adicThickeningι f I n)
    (hγ₂ : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.snd f g = φ n ≫ adicThickeningι g I n) :
    ∀ n : ℕ, IsClosedImmersion (γ n) ∧
      ((γ (n + 1)).ker).comap (adicThickeningTransition (pullback.fst f g ≫ f) I n) = (γ n).ker := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isClosedImmersion_and_comap_ker_eq_ker_of_adicThickening_graph.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_existsUnique_hom_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-instance] AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (N : ℕ) (ιX : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hιX : IsClosedImmersion ιX)
    (hιXf : ιX ≫ ProjSpace.π R N = f)
    (N' : ℕ) (ιY : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) R)) (hιY : IsClosedImmersion ιY)
    (hιYg : ιY ≫ ProjSpace.π R N' = g)
    (φ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening g I n)
    (hφ : ∀ n : ℕ, φ n ≫ adicThickeningToBase g I n = adicThickeningToBase f I n)
    (hφt : ∀ n : ℕ, adicThickeningTransition f I n ≫ φ (n + 1) = φ n ≫ adicThickeningTransition g I n) :
    ∃! ψ : X ⟶ Y, ψ ≫ g = f ∧ ∀ n : ℕ, adicThickeningι f I n ≫ ψ = φ n ≫ adicThickeningι g I n := by
  haveI := hιX; haveI := hιY
  haveI : IsSeparated g := by rw [← hιYg]; infer_instance

  obtain ⟨K, ιP, -, hιP, hιPp⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion f g N ιX hιX hιXf N' ιY hιY hιYg

  have hgr : ∀ n : ℕ, adicThickeningι f I n ≫ f = (φ n ≫ adicThickeningι g I n) ≫ g := by
    intro n
    rw [adicThickeningι_comp, Category.assoc, adicThickeningι_comp, ← Category.assoc, hφ n]
  have hgrp : ∀ n : ℕ, pullback.lift (adicThickeningι f I n) (φ n ≫ adicThickeningι g I n) (hgr n) ≫ (pullback.fst f g ≫ f) =
      adicThickeningToBase f I n ≫ adicThickeningBase I n := by
    intro n
    rw [← Category.assoc, pullback.lift_fst, adicThickeningι_comp]
  obtain ⟨γ, hγdef⟩ : ∃ γ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening (pullback.fst f g ≫ f) I n, ∀ n, γ n =
      pullback.lift (pullback.lift (adicThickeningι f I n) (φ n ≫ adicThickeningι g I n) (hgr n)) (adicThickeningToBase f I n) (hgrp n) :=
    ⟨_, fun n => rfl⟩
  have hγ0 : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n =
      pullback.lift (adicThickeningι f I n) (φ n ≫ adicThickeningι g I n) (hgr n) := fun n => by
    rw [hγdef]; exact pullback.lift_fst _ _ _
  have hγ₁ : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.fst f g = adicThickeningι f I n := by
    intro n
    rw [← Category.assoc, hγ0, pullback.lift_fst]
  have hγ₂ : ∀ n : ℕ, γ n ≫ adicThickeningι (pullback.fst f g ≫ f) I n ≫ pullback.snd f g = φ n ≫ adicThickeningι g I n := by
    intro n
    rw [← Category.assoc, hγ0, pullback.lift_snd]
  have hGK := AlgebraicGeometry.isClosedImmersion_and_comap_ker_eq_ker_of_adicThickening_graph I f g φ hφ hφt γ hγ₁ hγ₂

  obtain ⟨J, hJ⟩ := AlgebraicGeometry.exists_idealSheafData_forall_comap_adicThickening_eq_of_isAdicComplete_of_isClosedImmersion_proj I
    (pullback.fst f g ≫ f) K ιP hιP hιPp (fun n => (γ n).ker) (fun n => (hGK n).2)

  have hζw : ∀ n : ℕ, (adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι ≫ pullback.fst f g) ≫ f =
      adicThickeningToBase (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ adicThickeningBase I n := by
    intro n
    rw [Category.assoc, Category.assoc, adicThickeningι_comp]
  let ζ : ∀ n : ℕ, adicThickening (J.subschemeι ≫ pullback.fst f g ≫ f) I n ⟶ adicThickening f I n := fun n =>
    pullback.lift (adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι ≫ pullback.fst f g)
      (adicThickeningToBase (J.subschemeι ≫ pullback.fst f g ≫ f) I n) (hζw n)
  have hζ : ∀ n : ℕ, ζ n ≫ adicThickeningι f I n =
      adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫ J.subschemeι ≫ pullback.fst f g := fun n => by
    rw [adicThickeningι_def]; exact pullback.lift_fst _ _ _
  have hζ' : ∀ n : ℕ, ζ n ≫ adicThickeningToBase f I n = adicThickeningToBase (J.subschemeι ≫ pullback.fst f g ≫ f) I n := fun n => by
    rw [adicThickeningToBase_def]; exact pullback.lift_snd _ _ _
  have hGT := fun n : ℕ => AlgebraicGeometry.isIso_and_adicThickening_comp_eq_of_comap_eq_ker_of_comp_eq I f g J γ
    (fun n => (hGK n).1) hJ hγ₁ n (ζ n) (hζ n)

  have hzι : IsClosedImmersion (J.subschemeι ≫ ιP) := inferInstance
  have hiso : IsIso (J.subschemeι ≫ pullback.fst f g) :=
    AlgebraicGeometry.isIso_of_forall_isIso_adicThickening_of_isAdicComplete_of_isClosedImmersion_proj I
      (J.subschemeι ≫ pullback.fst f g ≫ f) f K (J.subschemeι ≫ ιP) hzι (by rw [Category.assoc, hιPp]) N ιX hιX hιXf
      (J.subschemeι ≫ pullback.fst f g) (Category.assoc _ _ _) ζ hζ hζ' (fun n => (hGT n).1)

  refine ⟨inv (J.subschemeι ≫ pullback.fst f g) ≫ J.subschemeι ≫ pullback.snd f g, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (J.subschemeι), IsIso.inv_hom_id_assoc]
  · intro n
    haveI := (hGT n).1
    have e1 : adicThickeningι f I n = inv (ζ n) ≫ adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫
        (J.subschemeι ≫ pullback.fst f g) := by
      rw [IsIso.eq_inv_comp, hζ n]
    rw [e1, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc (adicThickeningι _ I n), (hGT n).2,
      Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, hγ₂ n]
  · rintro ψ' ⟨hψ'g, hψ'n⟩
    apply AlgebraicGeometry.eq_of_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj I f g N ιX hιX hιXf N' ιY hιY hιYg ψ' _ hψ'g
    · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (J.subschemeι), IsIso.inv_hom_id_assoc]
    · intro n
      haveI := (hGT n).1
      have e1 : adicThickeningι f I n = inv (ζ n) ≫ adicThickeningι (J.subschemeι ≫ pullback.fst f g ≫ f) I n ≫
          (J.subschemeι ≫ pullback.fst f g) := by
        rw [IsIso.eq_inv_comp, hζ n]
      rw [hψ'n n]
      conv_rhs => rw [e1, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc (adicThickeningι _ I n), (hGT n).2,
        Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, hγ₂ n]
end S_AlgebraicGeometry_existsUnique_hom_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-instance] AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding isIso_of_forall_isIso_adicThickening_of_isAdicComplete_of_isClosedImmersion_proj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.existsUnique_hom_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (N : ℕ) (ιX : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hιX : IsClosedImmersion ιX)
    (hιXf : ιX ≫ ProjSpace.π R N = f)
    (N' : ℕ) (ιY : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) R)) (hιY : IsClosedImmersion ιY)
    (hιYg : ιY ≫ ProjSpace.π R N' = g)
    (φ : ∀ n : ℕ, adicThickening f I n ⟶ adicThickening g I n)
    (hφ : ∀ n : ℕ, φ n ≫ adicThickeningToBase g I n = adicThickeningToBase f I n)
    (hφt : ∀ n : ℕ, adicThickeningTransition f I n ≫ φ (n + 1) = φ n ≫ adicThickeningTransition g I n) :
    ∃! ψ : X ⟶ Y, ψ ≫ g = f ∧ ∀ n : ℕ, adicThickeningι f I n ≫ ψ = φ n ≫ adicThickeningι g I n := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_existsUnique_hom_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj.solution
end
