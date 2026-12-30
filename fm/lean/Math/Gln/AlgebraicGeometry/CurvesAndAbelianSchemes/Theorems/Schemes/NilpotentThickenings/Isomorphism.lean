import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.Homeomorphism
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_map_germ_ker_ideal_eq_ker_stalkMap

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace PtGerm

theorem map_germ_ker_ideal_eq_ker_stalkMap {X Y : Scheme.{u}} (σ : Y ⟶ X) [IsClosedImmersion σ] (y : Y)
    (U : X.affineOpens) (hx : σ.base y ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ (U : X.Opens) (σ.base y) hx).hom (σ.ker.ideal U) = RingHom.ker (σ.stalkMap y).hom := by
  classical
  have hU : IsAffineOpen (U : X.Opens) := U.2
  have hV : IsAffineOpen (σ ⁻¹ᵁ (U : X.Opens)) := hU.preimage σ
  have hy : y ∈ σ ⁻¹ᵁ (U : X.Opens) := hx

  letI algX := X.presheaf.algebra_section_stalk (⟨σ.base y, hx⟩ : (U : X.Opens))
  haveI locX := hU.isLocalization_stalk ⟨σ.base y, hx⟩
  letI algY := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : σ ⁻¹ᵁ (U : X.Opens))
  haveI locY := hV.isLocalization_stalk ⟨y, hy⟩
  set φ := (σ.app (U : X.Opens)).hom with hφ
  have hφsurj : Function.Surjective φ := σ.app_surjective U hU
  have hker : σ.ker.ideal U = RingHom.ker φ := Scheme.Hom.ker_apply σ U

  have hcomm : ∀ a : Γ(X, U), (σ.stalkMap y).hom (algebraMap Γ(X, U) (X.presheaf.stalk (σ.base y)) a) =
      algebraMap Γ(Y, σ ⁻¹ᵁ (U : X.Opens)) (Y.presheaf.stalk y) (φ a) := by
    intro a
    exact Scheme.Hom.germ_stalkMap_apply σ (U : X.Opens) y hy a

  have happ : σ.appLE (U : X.Opens) (σ ⁻¹ᵁ (U : X.Opens)) le_rfl = σ.app (U : X.Opens) :=
    (Scheme.Hom.app_eq_appLE σ).symm
  have hcomap : (hV.primeIdealOf ⟨y, hy⟩).comap φ = hU.primeIdealOf ⟨σ.base y, hx⟩ := by
    have := IsAffineOpen.comap_primeIdealOf_appLE (f := σ) (U : X.Opens) hU (σ ⁻¹ᵁ (U : X.Opens)) hV le_rfl hy
    rwa [happ] at this
  apply le_antisymm
  ·
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [hker] at ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (σ.stalkMap y).hom (algebraMap Γ(X, U) (X.presheaf.stalk (σ.base y)) a) = 0
    rw [hcomm, RingHom.mem_ker.mp ha, map_zero]
  ·
    intro s hs
    rw [RingHom.mem_ker] at hs
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective (hU.primeIdealOf ⟨σ.base y, hx⟩).asIdeal.primeCompl s
    simp only at hat
    subst hat

    have h1 : (σ.stalkMap y).hom (IsLocalization.mk' (X.presheaf.stalk (σ.base y)) a t) *
        (σ.stalkMap y).hom (algebraMap Γ(X, U) (X.presheaf.stalk (σ.base y)) (t : Γ(X, U))) =
        algebraMap Γ(Y, σ ⁻¹ᵁ (U : X.Opens)) (Y.presheaf.stalk y) (φ a) := by
      rw [← map_mul, IsLocalization.mk'_spec, hcomm]
    rw [hs, zero_mul] at h1
    have h2 : algebraMap Γ(Y, σ ⁻¹ᵁ (U : X.Opens)) (Y.presheaf.stalk y) (φ a) = 0 := h1.symm
    rw [IsLocalization.map_eq_zero_iff (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl] at h2
    obtain ⟨⟨u, hu⟩, hua⟩ := h2
    obtain ⟨r, rfl⟩ := hφsurj u

    have hr : r ∈ (hU.primeIdealOf ⟨σ.base y, hx⟩).asIdeal.primeCompl := by
      intro hr'
      apply hu
      rw [← hcomap] at hr'
      exact hr'
    have hra : a * r ∈ σ.ker.ideal U := by
      rw [hker, RingHom.mem_ker, map_mul, mul_comm]
      exact hua

    rw [← IsLocalization.mk'_cancel a t ⟨r, hr⟩, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hra)

end PtGerm

theorem solution {X Y : Scheme.{u}} (σ : Y ⟶ X) [IsClosedImmersion σ]
    (y : Y) (U : X.affineOpens) (hx : σ.base y ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ (U : X.Opens) (σ.base y) hx).hom (σ.ker.ideal U) = RingHom.ker (σ.stalkMap y).hom :=
  PtGerm.map_germ_ker_ideal_eq_ker_stalkMap σ y U hx
end S_AlgebraicGeometry_Scheme_Hom_map_germ_ker_ideal_eq_ker_stalkMap
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.Hom.map_germ_ker_ideal_eq_ker_stalkMap {X Y : Scheme.{u}} (σ : Y ⟶ X) [IsClosedImmersion σ]
    (y : Y) (U : X.affineOpens) (hx : σ.base y ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ (U : X.Opens) (σ.base y) hx).hom (σ.ker.ideal U) = RingHom.ker (σ.stalkMap y).hom := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_map_germ_ker_ideal_eq_ker_stalkMap.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective.AlgebraicGeometry"

universe u

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Spec.map_comp Surjective Scheme.toSpecΓ_naturality_assoc Scheme.Hom Scheme.Hom.app SurjectiveOnStalks.stalkMap_surjective Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Scheme.Hom.comp_appTop IsClosedImmersion.spec_of_surjective IsClosedImmersion Scheme.Hom.comp_app exists_isAffineOpen_mem_and_subset SurjectiveOnStalks toSpecΓ_SpecMap_ΓSpecIso_inv IsAffineOpen Scheme.Hom.ker_apply Scheme.ΓSpecIso Scheme.Hom.map_germ_ker_ideal_eq_ker_stalkMap" namespace IsAffineOpen p2m_export "AlgebraicGeometry.IsAffineOpen" "fromSpec_preimage_self fromSpec_app_self fromSpec fromSpec_toSpecΓ_assoc" end AlgebraicGeometry.IsAffineOpen
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.IsAffineOpen" in

theorem AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_specMap_of_hom_spec
    {O : Type u} [CommRing O] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
      ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom))) := by
  simp only [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp]
  rw [← hU.fromSpec_toSpecΓ_assoc, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem solution
    {O κ : Type u} [CommRing O] [CommRing κ] (q : O →+* κ) (hq : Function.Surjective q)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (g : Y ⟶ X) (t : Y ⟶ Spec (CommRingCat.of κ))
    (H : IsPullback g t f (Spec.map (CommRingCat.ofHom q))) (y : Y) :
    Function.Surjective (g.stalkMap y).hom ∧
      RingHom.ker (g.stalkMap y).hom =
        Ideal.map ((X.presheaf.germ ⊤ (g.base y) trivial).hom.comp
          ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom)) (RingHom.ker q) := by
  classical
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom q)) := IsClosedImmersion.spec_of_surjective _ hq
  haveI : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  refine ⟨SurjectiveOnStalks.stalkMap_surjective g y, ?_⟩

  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := g.base y) (U := ⊤) trivial
  have h272 := AlgebraicGeometry.Scheme.Hom.map_germ_ker_ideal_eq_ker_stalkMap g y ⟨U, hU⟩ hxU
  rw [← h272, Scheme.Hom.ker_apply]

  set φU : O →+* Γ(X, U) := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom) with hφU

  have hKJ : RingHom.ker (g.app U).hom = Ideal.map φU (RingHom.ker q) := by
    apply le_antisymm
    ·
      intro a ha
      rw [RingHom.mem_ker] at ha
      set J : Ideal Γ(X, U) := Ideal.map φU (RingHom.ker q) with hJ

      let πJ : Γ(X, U) →+* Γ(X, U) ⧸ J := Ideal.Quotient.mk J
      let ψ₀ : O ⧸ RingHom.ker q →+* Γ(X, U) ⧸ J :=
        Ideal.Quotient.lift (RingHom.ker q) (πJ.comp φU) (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φU hb))
      let e : O ⧸ RingHom.ker q ≃+* κ := RingHom.quotientKerEquivOfSurjective hq
      let ψ : κ →+* Γ(X, U) ⧸ J := ψ₀.comp e.symm.toRingHom
      have hψ : ψ.comp q = πJ.comp φU := by
        ext b
        have heb : e.symm (q b) = Ideal.Quotient.mk (RingHom.ker q) b := by
          apply e.injective
          rw [RingEquiv.apply_symm_apply]
          rfl
        show ψ₀ (e.symm (q b)) = πJ (φU b)
        rw [heb]
        rfl

      let h : Spec (CommRingCat.of (Γ(X, U) ⧸ J)) ⟶ X := Spec.map (CommRingCat.ofHom πJ) ≫ hU.fromSpec
      have hcomm : h ≫ f = Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom q) := by
        show (Spec.map (CommRingCat.ofHom πJ) ≫ hU.fromSpec) ≫ f = _
        rw [Category.assoc, AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_specMap_of_hom_spec f hU, ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← hφU, hψ]
      let l := H.lift h (Spec.map (CommRingCat.ofHom ψ)) hcomm
      have hl : l ≫ g = h := H.lift_fst h (Spec.map (CommRingCat.ofHom ψ)) hcomm

      have hha : (h.app U).hom a = 0 := by
        rw [← hl, Scheme.Hom.comp_app]
        show (l.app _).hom ((g.app U).hom a) = 0
        rw [ha, map_zero]

      obtain ⟨ε, hε⟩ : ∃ ε : hU.fromSpec ⁻¹ᵁ U ⟶ ⊤, hU.fromSpec.app U = (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map ε.op :=
        ⟨_, hU.fromSpec_app_self⟩
      have hnat2 := (Spec.map (CommRingCat.ofHom πJ)).naturality ε.op
      have hread : (h.app U).hom a =
          ((Spec (CommRingCat.of (Γ(X, U) ⧸ J))).presheaf.map ((TopologicalSpace.Opens.map (Spec.map (CommRingCat.ofHom πJ)).base).map ε.op.unop).op).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ J))).inv.hom (πJ a)) := by
        show ((Spec.map (CommRingCat.ofHom πJ) ≫ hU.fromSpec).app U).hom a = _
        rw [Scheme.Hom.comp_app, hε]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        have h4 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso Γ(X, U)).inv.hom a)) hnat2
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h4
        erw [h4]
        congr 1
        have h5 := congrArg (fun φ => φ.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom πJ))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h5
        exact h5.symm

      have htop : (Spec.map (CommRingCat.ofHom πJ)) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) = ⊤ := by
        rw [hU.fromSpec_preimage_self]; rfl
      let m : (Spec.map (CommRingCat.ofHom πJ)) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) ⟶ (⊤ : (Spec (CommRingCat.of (Γ(X, U) ⧸ J))).Opens) :=
        (TopologicalSpace.Opens.map (Spec.map (CommRingCat.ofHom πJ)).base).map ε.op.unop
      let m' : (⊤ : (Spec (CommRingCat.of (Γ(X, U) ⧸ J))).Opens) ⟶ (Spec.map (CommRingCat.ofHom πJ)) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) :=
        eqToHom htop.symm
      have hmm : m' ≫ m = 𝟙 _ := Subsingleton.elim _ _
      have hinj : ∀ z, ((Spec (CommRingCat.of (Γ(X, U) ⧸ J))).presheaf.map m.op).hom z = 0 → z = 0 := by
        intro z hz
        have h3 : ((Spec (CommRingCat.of (Γ(X, U) ⧸ J))).presheaf.map m'.op).hom
            (((Spec (CommRingCat.of (Γ(X, U) ⧸ J))).presheaf.map m.op).hom z) = z := by
          rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, hmm, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
        rw [← h3, hz, map_zero]
      have hz : (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ J))).inv.hom (πJ a) = 0 :=
        hinj _ (hread ▸ hha)
      have hπ : πJ a = 0 := by
        apply (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ J))).commRingCatIsoToRingEquiv.symm.injective
        rw [map_zero]
        exact hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp hπ
    ·
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hφU, RingHom.comp_apply, RingHom.comp_apply]
      have hnat := g.naturality (homOfLE (le_top : U ≤ ⊤)).op
      have h1 : (g.app U).hom ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom ((f.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom a))) =
          (Y.presheaf.map ((TopologicalSpace.Opens.map g.base).map (homOfLE (le_top : U ≤ ⊤)).op.unop).op).hom
            ((g.appTop).hom ((f.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom a))) := by
        rw [← CommRingCat.comp_apply, hnat, CommRingCat.comp_apply]
        rfl
      rw [h1, ← CommRingCat.comp_apply _ g.appTop, ← Scheme.Hom.comp_appTop, H.w, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← CommRingCat.comp_apply _ (Spec.map (CommRingCat.ofHom q)).appTop, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
      have hqa : q a = 0 := RingHom.mem_ker.mp ha
      have hqa' : (ConcreteCategory.hom (CommRingCat.ofHom q)) a = 0 := hqa
      rw [hqa', map_zero, map_zero]
      exact map_zero _
  have hcomp : (X.presheaf.germ U (g.base y) hxU).hom.comp φU =
      (X.presheaf.germ ⊤ (g.base y) trivial).hom.comp ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom) := by
    ext a
    simp only [hφU, RingHom.comp_apply]
    exact TopCat.Presheaf.germ_res_apply X.presheaf _ _ _ _
  rw [show (Scheme.Hom.app g U) = g.app U from rfl, hKJ, Ideal.map_map, hcomp]
end S_AlgebraicGeometry_stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective
    {O κ : Type u} [CommRing O] [CommRing κ] (q : O →+* κ) (hq : Function.Surjective q)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (g : Y ⟶ X) (t : Y ⟶ Spec (CommRingCat.of κ))
    (H : IsPullback g t f (Spec.map (CommRingCat.ofHom q))) (y : Y) :
    Function.Surjective (g.stalkMap y).hom ∧
      RingHom.ker (g.stalkMap y).hom =
        Ideal.map ((X.presheaf.germ ⊤ (g.base y) trivial).hom.comp
          ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom)) (RingHom.ker q) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_of_isPullback_of_isIso_of_isNilpotent_ker

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace K6IsoLiftAux

section Algebra

open TensorProduct

variable {T : Type*} [CommRing T]

theorem submodule_eq_bot_of_le_smul_of_isNilpotent {M : Type*} [AddCommGroup M] [Module T M]
    (N : Ideal T) (hN : IsNilpotent N) (P : Submodule T M) (h : P ≤ N • P) : P = ⊥ := by
  obtain ⟨k, hk⟩ := hN
  have key : ∀ n : ℕ, P ≤ N ^ n • P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc P ≤ N • P := h
        _ ≤ N • (N ^ n • P) := Submodule.smul_mono le_rfl ih
        _ = (N * N ^ n) • P := (Submodule.mul_smul _ _ _).symm
        _ = N ^ (n + 1) • P := by rw [pow_succ']
  have := key k
  rw [hk, Ideal.zero_eq_bot, Submodule.bot_smul] at this
  exact le_bot_iff.mp this

theorem submodule_eq_top_of_le_sup_smul_of_isNilpotent {M : Type*} [AddCommGroup M] [Module T M]
    (N : Ideal T) (hN : IsNilpotent N) (P : Submodule T M) (h : (⊤ : Submodule T M) ≤ P ⊔ N • ⊤) :
    P = ⊤ := by
  obtain ⟨k, hk⟩ := hN
  have key : ∀ n : ℕ, (⊤ : Submodule T M) ≤ P ⊔ N ^ n • ⊤ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (⊤ : Submodule T M) ≤ P ⊔ N • ⊤ := h
        _ ≤ P ⊔ N • (P ⊔ N ^ n • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl ih) _
        _ = P ⊔ (N • P ⊔ (N * N ^ n) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
        _ ≤ P ⊔ N ^ (n + 1) • ⊤ := by
          rw [pow_succ']
          exact sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)
  have := key k
  rw [hk, Ideal.zero_eq_bot, Submodule.bot_smul, sup_bot_eq] at this
  exact top_le_iff.mp this

noncomputable def smulMap (N : Ideal T) (M : Type*) [AddCommGroup M] [Module T M] :
    N ⊗[T] M →ₗ[T] M :=
  (TensorProduct.lid T M).toLinearMap ∘ₗ (N.subtype.rTensor M)

theorem smulMap_tmul (N : Ideal T) {M : Type*} [AddCommGroup M] [Module T M] (n : N) (m : M) :
    smulMap N M (n ⊗ₜ m) = (n : T) • m := by
  simp [smulMap]

theorem smulMap_injective_of_flat (N : Ideal T) (M : Type*) [AddCommGroup M] [Module T M]
    [Module.Flat T M] : Function.Injective (smulMap N M) := by
  unfold smulMap
  exact (TensorProduct.lid T M).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype)

theorem smul_top_le_range_smulMap (N : Ideal T) (M : Type*) [AddCommGroup M] [Module T M] :
    (N • ⊤ : Submodule T M) ≤ LinearMap.range (smulMap N M) := by
  refine Submodule.smul_le.mpr fun n hn m _ => ?_
  exact ⟨⟨n, hn⟩ ⊗ₜ m, smulMap_tmul N ⟨n, hn⟩ m⟩

theorem ker_inf_smul_top_le_smul_ker {A B : Type*} [AddCommGroup A] [Module T A] [AddCommGroup B]
    [Module T B] [Module.Flat T A] (u : B →ₗ[T] A) (hu : Function.Surjective u) (N : Ideal T) :
    LinearMap.ker u ⊓ (N • ⊤ : Submodule T B) ≤ N • LinearMap.ker u := by
  intro b hb
  obtain ⟨hbK, hbN⟩ := hb
  obtain ⟨β, hβ⟩ := smul_top_le_range_smulMap N B hbN

  have hnat : ∀ γ : N ⊗[T] B, smulMap N A (LinearMap.lTensor N u γ) = u (smulMap N B γ) := by
    intro γ
    induction γ using TensorProduct.induction_on with
    | zero => simp
    | tmul n b' => simp [smulMap_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hβ0 : LinearMap.lTensor N u β = 0 := by
    apply smulMap_injective_of_flat N A
    rw [hnat, hβ, map_zero]
    exact hbK
  have hex : Function.Exact (LinearMap.lTensor N (LinearMap.ker u).subtype) (LinearMap.lTensor N u) :=
    lTensor_exact N (by rw [LinearMap.exact_iff]; exact (Submodule.range_subtype _).symm) hu
  obtain ⟨γ, hγ⟩ := (hex β).mp hβ0
  have hrange : ∀ δ : N ⊗[T] LinearMap.ker u,
      smulMap N B (LinearMap.lTensor N (LinearMap.ker u).subtype δ) ∈ N • LinearMap.ker u := by
    intro δ
    induction δ using TensorProduct.induction_on with
    | zero => simp
    | tmul n k =>
      simp only [LinearMap.lTensor_tmul, smulMap_tmul, Submodule.coe_subtype]
      exact Submodule.smul_mem_smul n.2 k.2
    | add x y hx hy =>
      simp only [map_add]
      exact Submodule.add_mem _ hx hy
  rw [← hβ, ← hγ]
  exact hrange γ

variable {A B A₀ B₀ : Type*} [CommRing A] [CommRing B] [CommRing A₀] [CommRing B₀]

theorem bijective_of_bijective_reduction
    (iA : T →+* A) (iB : T →+* B) (u : B →+* A) (hu : u.comp iB = iA)
    (sA : A →+* A₀) (sB : B →+* B₀) (hsB : Function.Surjective sB) (u₀ : B₀ →+* A₀)
    (hsq : sA.comp u = u₀.comp sB)
    (N : Ideal T) (hN : IsNilpotent N)
    (hkA : RingHom.ker sA ≤ N.map iA) (hkB : RingHom.ker sB ≤ N.map iB)
    (hA : iA.Flat) (hu₀ : Function.Bijective u₀) :
    Function.Bijective u := by
  letI algA : Algebra T A := iA.toAlgebra
  letI algB : Algebra T B := iB.toAlgebra
  haveI : Module.Flat T A := hA

  let uₗ : B →ₗ[T] A :=
    { toFun := u
      map_add' := fun x y => map_add u x y
      map_smul' := fun t b => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact congrArg (fun h : T →+* A => h t) hu }
  have huₗ : ∀ b, uₗ b = u b := fun _ => rfl
  have hsq' : ∀ b, sA (u b) = u₀ (sB b) := fun b => congrArg (fun h : B →+* A₀ => h b) hsq
  have hNA : (N.map iA : Ideal A).restrictScalars T = N • (⊤ : Submodule T A) := by
    rw [Ideal.smul_top_eq_map]; rfl
  have hNB : (N.map iB : Ideal B).restrictScalars T = N • (⊤ : Submodule T B) := by
    rw [Ideal.smul_top_eq_map]; rfl

  have hsurj : Function.Surjective u := by
    have hrange : LinearMap.range uₗ = ⊤ := by
      apply submodule_eq_top_of_le_sup_smul_of_isNilpotent N hN
      intro a _
      obtain ⟨b₀, hb₀⟩ := hu₀.2 (sA a)
      obtain ⟨b, rfl⟩ := hsB b₀
      have hmem : a - u b ∈ RingHom.ker sA := by
        rw [RingHom.mem_ker, map_sub, hsq' b, hb₀, sub_self]
      have hmem' : a - u b ∈ N • (⊤ : Submodule T A) := by
        rw [← hNA]; exact hkA hmem
      have : a = uₗ b + (a - u b) := by simp [huₗ]
      rw [this]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) hmem'
    intro a
    have : a ∈ LinearMap.range uₗ := hrange ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb⟩

  have hinj : Function.Injective u := by
    have hker : LinearMap.ker uₗ = ⊥ := by
      apply submodule_eq_bot_of_le_smul_of_isNilpotent N hN
      intro b hb
      refine ker_inf_smul_top_le_smul_ker uₗ hsurj N ⟨hb, ?_⟩
      have hb' : u b = 0 := hb
      have : sB b = 0 := by
        apply hu₀.1
        rw [← hsq' b, hb', map_zero, map_zero]
      rw [← hNB]
      exact hkB this
    intro b₁ b₂ h
    have : b₁ - b₂ ∈ LinearMap.ker uₗ := by
      rw [LinearMap.mem_ker, map_sub]; simp [huₗ, h]
    rw [hker] at this
    exact sub_eq_zero.mp this
  exact ⟨hinj, hsurj⟩

end Algebra

end K6IsoLiftAux

open K6IsoLiftAux in
theorem solution
    (T' T : Type u) [CommRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {X Y X₀ Y₀ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of T')) (q : Y ⟶ Spec (CommRingCat.of T'))
    [Flat p] [LocallyOfFinitePresentation p] [Flat q] [LocallyOfFinitePresentation q]
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (p₀ : X₀ ⟶ Spec (CommRingCat.of T)) (q₀ : Y₀ ⟶ Spec (CommRingCat.of T))
    (gX : X₀ ⟶ X) (hX : IsPullback gX p₀ p (Spec.map (CommRingCat.ofHom π)))
    (gY : Y₀ ⟶ Y) (hY : IsPullback gY q₀ q (Spec.map (CommRingCat.ofHom π)))
    (φ₀ : X₀ ⟶ Y₀) (hφ₀ : φ₀ ≫ gY = gX ≫ φ) (hφ₀q : φ₀ ≫ q₀ = p₀) [IsIso φ₀] :
    IsIso φ := by
  obtain ⟨_, hXsurj, hXhomeo⟩ :=
    AlgebraicGeometry.isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker π hπ hker p p₀ gX hX
  obtain ⟨_, hYsurj, hYhomeo⟩ :=
    AlgebraicGeometry.isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker π hπ hker q q₀ gY hY
  have hcomm : gX ≫ φ = φ₀ ≫ gY := hφ₀.symm
  rw [isIso_iff_isIso_stalkMap]
  refine ⟨?_, ?_⟩
  ·
    rw [TopCat.isIso_iff_isHomeomorph]
    have hφ₀h : IsHomeomorph φ₀.base := (TopCat.isIso_iff_isHomeomorph _).mp inferInstance
    have h1 : IsHomeomorph (φ.base ∘ gX.base) := by
      have : (φ.base : X → Y) ∘ gX.base = gY.base ∘ φ₀.base := by
        funext x
        change (gX ≫ φ) x = (φ₀ ≫ gY) x
        rw [hcomm]
      rw [this]
      exact hYhomeo.comp hφ₀h
    have h2 : (φ.base : X → Y) = (φ.base ∘ gX.base) ∘ hXhomeo.homeomorph.symm := by
      funext x
      simp only [Function.comp_apply]
      congr 1
      exact (hXhomeo.homeomorph.apply_symm_apply x).symm
    rw [h2]
    exact h1.comp hXhomeo.homeomorph.symm.isHomeomorph
  · intro x
    obtain ⟨x₀, rfl⟩ := gX.surjective x

    obtain ⟨_, hkX⟩ :=
      AlgebraicGeometry.stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective
        π hπ p gX p₀ hX x₀
    obtain ⟨hsYsurj, hkY⟩ :=
      AlgebraicGeometry.stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective
        π hπ q gY q₀ hY (φ₀ x₀)
    have hpt : φ (gX x₀) = gY (φ₀ x₀) := by
      change (gX ≫ φ) x₀ = (φ₀ ≫ gY) x₀
      rw [hcomm]

    have key := Scheme.Hom.stalkMap_congr_hom (gX ≫ φ) (φ₀ ≫ gY) hcomm x₀
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at key
    obtain ⟨ι, hι, hιgerm⟩ : ∃ ι : Y.presheaf.stalk (φ (gX x₀)) ≅ Y.presheaf.stalk (gY (φ₀ x₀)),
        φ.stalkMap (gX x₀) ≫ gX.stalkMap x₀ = ι.hom ≫ gY.stalkMap (φ₀ x₀) ≫ φ₀.stalkMap x₀ ∧
        ∀ s, ι.hom (Y.presheaf.germ ⊤ (φ (gX x₀)) trivial s) =
          Y.presheaf.germ ⊤ (gY (φ₀ x₀)) trivial s :=
      ⟨_, key, fun s => by
        change (Y.presheaf.germ ⊤ _ trivial ≫ Y.presheaf.stalkSpecializes
          (specializes_of_eq hpt.symm : (φ₀ ≫ gY) x₀ ⤳ (gX ≫ φ) x₀)) s = _
        rw [TopCat.Presheaf.germ_stalkSpecializes]
        rfl⟩
    have hιbij : Function.Bijective ι.hom := ConcreteCategory.bijective_of_isIso ι.hom

    let e := (Scheme.ΓSpecIso (CommRingCat.of T')).inv
    let iA : T' →+* X.presheaf.stalk (gX x₀) :=
      (X.presheaf.germ ⊤ (gX x₀) trivial).hom.comp (p.appTop.hom.comp e.hom)
    let iB : T' →+* Y.presheaf.stalk (φ (gX x₀)) :=
      (Y.presheaf.germ ⊤ (φ (gX x₀)) trivial).hom.comp (q.appTop.hom.comp e.hom)

    have hA : iA.Flat := by
      let j : T' →+* (Spec (CommRingCat.of T')).presheaf.stalk (p (gX x₀)) :=
        ((Spec (CommRingCat.of T')).presheaf.germ ⊤ (p (gX x₀)) trivial).hom.comp e.hom
      have hj : iA = (p.stalkMap (gX x₀)).hom.comp j := by
        ext t
        simp only [iA, j, RingHom.comp_apply]
        rw [Scheme.Hom.germ_stalkMap_apply]
        rfl
      have hjflat : j.Flat := by
        have : j = algebraMap T' ((Spec.structureSheaf T').presheaf.stalk (p (gX x₀))) := rfl
        rw [this]
        exact (RingHom.flat_algebraMap_iff
          (S := (Spec.structureSheaf T').presheaf.stalk (p (gX x₀)))).mpr
          (IsLocalization.flat ((Spec.structureSheaf T').presheaf.stalk (p (gX x₀)))
            (p (gX x₀)).asIdeal.primeCompl)
      rw [hj]
      exact RingHom.Flat.comp hjflat (Flat.stalkMap p (gX x₀))
    have hbij : Function.Bijective (φ.stalkMap (gX x₀)).hom := by
      refine bijective_of_bijective_reduction (T := T') iA iB (φ.stalkMap (gX x₀)).hom ?_
        (gX.stalkMap x₀).hom ((gY.stalkMap (φ₀ x₀)).hom.comp ι.hom.hom) ?_ (φ₀.stalkMap x₀).hom ?_
        (RingHom.ker π) hker hkX.le ?_ hA ?_
      ·
        ext t
        simp only [iA, iB, RingHom.comp_apply]
        rw [Scheme.Hom.germ_stalkMap_apply]
        subst hφ
        rfl
      · exact hsYsurj.comp hιbij.2
      · ext b
        change (φ.stalkMap (gX x₀) ≫ gX.stalkMap x₀) b = (ι.hom ≫ gY.stalkMap (φ₀ x₀) ≫ φ₀.stalkMap x₀) b
        rw [hι]
      ·
        intro b hb
        have hb' : ι.hom b ∈ RingHom.ker (gY.stalkMap (φ₀ x₀)).hom := hb
        rw [hkY] at hb'
        have hiB : ((Y.presheaf.germ ⊤ (gY (φ₀ x₀)) trivial).hom.comp (q.appTop.hom.comp e.hom)) =
            ι.hom.hom.comp iB := by
          ext t
          simp only [iB, RingHom.comp_apply]
          exact (hιgerm _).symm
        rw [hiB, ← Ideal.map_map] at hb'
        have := Ideal.mem_comap.mpr hb'
        rwa [Ideal.comap_map_of_bijective _ hιbij] at this
      · exact ConcreteCategory.bijective_of_isIso (φ₀.stalkMap x₀)
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
end S_AlgebraicGeometry_isIso_of_isPullback_of_isIso_of_isNilpotent_ker
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.isIso_of_isPullback_of_isIso_of_isNilpotent_ker
    (T' T : Type u) [CommRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {X Y X₀ Y₀ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of T')) (q : Y ⟶ Spec (CommRingCat.of T'))
    [Flat p] [LocallyOfFinitePresentation p] [Flat q] [LocallyOfFinitePresentation q]
    (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    (p₀ : X₀ ⟶ Spec (CommRingCat.of T)) (q₀ : Y₀ ⟶ Spec (CommRingCat.of T))
    (gX : X₀ ⟶ X) (hX : IsPullback gX p₀ p (Spec.map (CommRingCat.ofHom π)))
    (gY : Y₀ ⟶ Y) (hY : IsPullback gY q₀ q (Spec.map (CommRingCat.ofHom π)))
    (φ₀ : X₀ ⟶ Y₀) (hφ₀ : φ₀ ≫ gY = gX ≫ φ) (hφ₀q : φ₀ ≫ q₀ = p₀) [IsIso φ₀] :
    IsIso φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_of_isPullback_of_isIso_of_isNilpotent_ker.solution
end
