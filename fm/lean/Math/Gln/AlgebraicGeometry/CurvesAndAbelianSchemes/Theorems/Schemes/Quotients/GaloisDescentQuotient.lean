import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.ProjectiveImmersionFiniteFree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FiniteGroupQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.QuasiCompactSeparatedFaithfullyFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FiniteQuotientQuasiProjective
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

universe u v

namespace OpensFiniteInf

open TopologicalSpace

theorem mem_iInf_iff {X : Scheme.{u}} {ι : Type v} [Finite ι] (U : ι → X.Opens) (x : X) :
    x ∈ (⨅ i, U i) ↔ ∀ i, x ∈ U i := by
  constructor
  · intro h i; exact (iInf_le U i) h
  · intro h
    haveI := Fintype.ofFinite ι
    rw [← Finset.inf_univ_eq_iInf]
    simp only [← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    simpa using h

end OpensFiniteInf

theorem solution
    {B : Type u} [CommRing B] {X : Scheme.{u}} (πX : X ⟶ Spec (CommRingCat.of B)) (hsep : IsSeparated πX)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X) :
    ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U := by
  classical
  intro x
  haveI : Fintype G := Fintype.ofFinite G

  haveI : X.IsSeparated := by
    have : IsSeparated (πX ≫ Limits.terminal.from _) := inferInstance
    rw [Limits.terminal.comp_from] at this
    exact ⟨this⟩

  obtain ⟨U₀, hU₀, hmem⟩ := hAF (Finset.univ.image fun g : G => (ρ g).hom.base x)
  refine ⟨⨅ g : G, (ρ g).hom ⁻¹ᵁ U₀, ?_, ?_, ?_⟩
  · exact IsAffineOpen.iInf (fun g => hU₀.preimage_of_isIso (ρ g).hom)
  · rw [OpensFiniteInf.mem_iInf_iff]
    intro g
    exact hmem _ (Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩)
  · intro h
    ext y
    constructor
    · intro hy
      change (ρ h).hom.base y ∈ (⨅ g : G, (ρ g).hom ⁻¹ᵁ U₀) at hy
      rw [OpensFiniteInf.mem_iInf_iff] at hy
      rw [SetLike.mem_coe, OpensFiniteInf.mem_iInf_iff]
      intro g

      have := hy (g * h⁻¹)
      change (ρ (g * h⁻¹)).hom.base ((ρ h).hom.base y) ∈ U₀ at this
      rw [← Scheme.Hom.comp_apply, show (ρ h).hom ≫ (ρ (g * h⁻¹)).hom = (ρ g).hom by
        rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]] at this
      exact this
    · intro hy
      rw [SetLike.mem_coe, OpensFiniteInf.mem_iInf_iff] at hy
      change (ρ h).hom.base y ∈ (⨅ g : G, (ρ g).hom ⁻¹ᵁ U₀)
      rw [OpensFiniteInf.mem_iInf_iff]
      intro g
      change ((ρ h).hom ≫ (ρ g).hom).base y ∈ U₀
      rw [show (ρ h).hom ≫ (ρ g).hom = (ρ (g * h)).hom by rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul]]
      exact hy (g * h)
end S_AlgebraicGeometry_Scheme_forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset
end FermatProofs
end
section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

universe u v

theorem AlgebraicGeometry.Scheme.forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset
    {B : Type u} [CommRing B] {X : Scheme.{u}} (πX : X ⟶ Spec (CommRingCat.of B)) (hsep : IsSeparated πX)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X) :
    ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset.solution
end
section
namespace FermatProofs.S_Algebra_bijective_tensorProduct_lift_of_forall_iff_mem_range_of_galois

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace GaloisDescentAux

variable {𝒪 : Type u} [CommRing 𝒪] {B : Type u} [CommRing B] [Algebra 𝒪 B]
  {G : Type v} [Group G] (τ : G →* (B ≃ₐ[𝒪] B))

noncomputable def galComp (σ : G) : B ⊗[𝒪] B →ₗ[B] B :=
  (Algebra.TensorProduct.lmul'' (S := B) 𝒪).toLinearMap ∘ₗ
    (Algebra.TensorProduct.map (AlgHom.id B B) ((τ σ : B ≃ₐ[𝒪] B) : B →ₐ[𝒪] B)).toLinearMap

noncomputable def galLin : B ⊗[𝒪] B →ₗ[B] (G → B) :=
  LinearMap.pi fun σ => galComp τ σ

theorem galLin_tmul (a b : B) (σ : G) : galLin τ (a ⊗ₜ b) σ = a * τ σ b := by
  simp only [galLin, galComp, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
  rfl

theorem galLin_eq (x : B ⊗[𝒪] B) (σ : G) :
    galLin τ x σ = Algebra.TensorProduct.lmul' (S := B) 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 B) ((τ σ : B ≃ₐ[𝒪] B) : B →ₐ[𝒪] B) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [galLin_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]; rfl
  | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, map_add, map_add]

end GaloisDescentAux

open GaloisDescentAux in
theorem solution
    (𝒪 : Type u) [CommRing 𝒪] (𝒪' : Type u) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Flat 𝒪 𝒪']
    (G : Type v) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (A : Type u) [CommRing A] [Algebra 𝒪' A] [Algebra 𝒪 A] [IsScalarTower 𝒪 𝒪' A]
    (θ : G → (A ≃+* A)) (hθ1 : θ 1 = RingEquiv.refl A) (hθmul : ∀ σ σ' : G, θ (σ * σ') = (θ σ').trans (θ σ))
    (hθτ : ∀ (σ : G) (l : 𝒪') (a : A), θ σ (algebraMap 𝒪' A l * a) = algebraMap 𝒪' A (τ σ l) * θ σ a)
    (C : Type u) [CommRing C] [Algebra 𝒪 C] (ι : C →ₐ[𝒪] A) (hι : Function.Injective ι)
    (hιG : ∀ a : A, (∀ σ : G, θ σ a = a) ↔ a ∈ Set.range ι) :
    Function.Bijective (Algebra.TensorProduct.lift (ι : C →ₐ[𝒪] A) (IsScalarTower.toAlgHom 𝒪 𝒪' A)
      (fun c l => Commute.all _ _) : C ⊗[𝒪] 𝒪' →ₐ[𝒪] A) := by
  classical
  letI : Fintype G := Fintype.ofFinite G

  have hgal' : Function.Bijective (galLin τ) := by
    have : (⇑(galLin τ) : 𝒪' ⊗[𝒪] 𝒪' → G → 𝒪') = fun x σ =>
        Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
          (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x) := by
      funext x; funext σ; exact galLin_eq τ x σ
    rw [this]; exact hgal
  let galE : 𝒪' ⊗[𝒪] 𝒪' ≃ₗ[𝒪'] (G → 𝒪') := LinearEquiv.ofBijective (galLin τ) hgal'
  let Ψ : A ⊗[𝒪] 𝒪' ≃ₗ[𝒪'] (G → A) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange 𝒪 𝒪' 𝒪' A 𝒪').symm ≪≫ₗ
      (TensorProduct.congr (LinearEquiv.refl 𝒪' A) galE) ≪≫ₗ (TensorProduct.piScalarRight 𝒪' 𝒪' A G)
  have Ψ_tmul : ∀ (a : A) (b : 𝒪') (g : G), Ψ (a ⊗ₜ b) g = algebraMap 𝒪' A (τ g b) * a := by
    intro a b g
    simp only [Ψ, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    change (galLin τ (1 ⊗ₜ b) g) • a = _
    rw [galLin_tmul, one_mul, Algebra.smul_def]

  have hΦ : ∀ (c : C) (b : 𝒪'), Algebra.TensorProduct.lift (ι : C →ₐ[𝒪] A) (IsScalarTower.toAlgHom 𝒪 𝒪' A)
      (fun c l => Commute.all _ _) (c ⊗ₜ b) = ι c * algebraMap 𝒪' A b := fun c b => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl

  have hθlin : ∀ (σ : G) (r : 𝒪) (a : A), θ σ (r • a) = r • θ σ a := by
    intro σ r a
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply 𝒪 𝒪' A, hθτ, AlgEquiv.commutes]
  let θl : G → (A →ₗ[𝒪] A) := fun σ =>
    { toFun := θ σ, map_add' := fun x y => map_add (θ σ) x y, map_smul' := fun r a => hθlin σ r a }
  have θl_apply : ∀ σ a, θl σ a = θ σ a := fun _ _ => rfl

  have hθmul' : ∀ (σ σ' : G) (a : A), θ (σ * σ') a = θ σ (θ σ' a) := by
    intro σ σ' a; rw [hθmul]; rfl

  have key : ∀ (w : A ⊗[𝒪] 𝒪') (σ g : G), Ψ (LinearMap.rTensor 𝒪' (θl σ) w) g = θ σ (Ψ w (σ⁻¹ * g)) := by
    intro w σ g
    induction w using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, θl_apply, Ψ_tmul, Ψ_tmul, hθτ, ← AlgEquiv.mul_apply, ← map_mul,
        mul_inv_cancel_left]
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, map_add, Pi.add_apply, map_add, hy]
  constructor
  ·
    have hzero : ∀ z : C ⊗[𝒪] 𝒪', Algebra.TensorProduct.lift (ι : C →ₐ[𝒪] A) (IsScalarTower.toAlgHom 𝒪 𝒪' A)
        (fun c l => Commute.all _ _) z = 0 → z = 0 := by
      intro z hz
      let w : A ⊗[𝒪] 𝒪' := LinearMap.rTensor 𝒪' (ι : C →ₐ[𝒪] A).toLinearMap z

      have hfix : ∀ σ : G, LinearMap.rTensor 𝒪' (θl σ) w = w := by
        intro σ
        have hcomp : (θl σ).comp (ι : C →ₐ[𝒪] A).toLinearMap = (ι : C →ₐ[𝒪] A).toLinearMap := by
          ext c
          change θ σ (ι c) = ι c
          exact (hιG (ι c)).mpr ⟨c, rfl⟩ σ
        change LinearMap.rTensor 𝒪' (θl σ) (LinearMap.rTensor 𝒪' (ι : C →ₐ[𝒪] A).toLinearMap z) = _
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]

      have hΦΨ : ∀ z : C ⊗[𝒪] 𝒪', Algebra.TensorProduct.lift (ι : C →ₐ[𝒪] A) (IsScalarTower.toAlgHom 𝒪 𝒪' A)
          (fun c l => Commute.all _ _) z = Ψ (LinearMap.rTensor 𝒪' (ι : C →ₐ[𝒪] A).toLinearMap z) 1 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul c b => rw [hΦ, LinearMap.rTensor_tmul, Ψ_tmul, map_one, AlgEquiv.one_apply, mul_comm]; rfl
        | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, Pi.add_apply]
      have h1 : Ψ w 1 = 0 := by rw [← hΦΨ z]; exact hz
      have hΨw : Ψ w = 0 := by
        funext g
        rw [Pi.zero_apply, ← hfix g, key, inv_mul_cancel, h1, map_zero]
      have hw : w = 0 := by simpa using hΨw
      have hinjT : Function.Injective (LinearMap.rTensor 𝒪' (ι : C →ₐ[𝒪] A).toLinearMap) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ hι
      exact hinjT (by rw [map_zero]; exact hw)
    intro x y hxy
    have := hzero (x - y) (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp this
  ·
    intro a
    obtain ⟨u, hu⟩ := hgal'.2 (Pi.single (1 : G) (1 : 𝒪'))
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset u

    have hinv : ∀ (y : 𝒪') (ρ : G), θ ρ (∑ σ, θ σ (algebraMap 𝒪' A y * a)) = ∑ σ, θ σ (algebraMap 𝒪' A y * a) := by
      intro y ρ
      rw [map_sum]
      simp_rw [← hθmul']
      exact Fintype.sum_bijective (ρ * ·) (Group.mulLeft_bijective ρ) _ _ fun _ => rfl
    have hc : ∀ i : 𝒪' × 𝒪', ∃ c : C, ι c = ∑ σ, θ σ (algebraMap 𝒪' A i.2 * a) := fun i => by
      obtain ⟨c, hc⟩ := (hιG _).mp (hinv i.2); exact ⟨c, hc⟩
    choose c hc using hc
    refine ⟨∑ i ∈ S, c i ⊗ₜ i.1, ?_⟩
    rw [map_sum]
    simp_rw [hΦ, hc]

    have hgu : ∀ σ : G, ∑ i ∈ S, i.1 * τ σ i.2 = (Pi.single (1 : G) (1 : 𝒪') : G → 𝒪') σ := by
      intro σ
      rw [← hu, hS, map_sum, Finset.sum_apply]
      simp_rw [galLin_tmul]
    calc ∑ i ∈ S, (∑ σ, θ σ (algebraMap 𝒪' A i.2 * a)) * algebraMap 𝒪' A i.1
        = ∑ σ, algebraMap 𝒪' A (∑ i ∈ S, i.1 * τ σ i.2) * θ σ a := by
          simp_rw [hθτ, Finset.sum_mul, map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]; ring
      _ = ∑ σ, algebraMap 𝒪' A ((Pi.single (1 : G) (1 : 𝒪') : G → 𝒪') σ) * θ σ a := by simp_rw [hgu]
      _ = a := by
          rw [Finset.sum_eq_single (1 : G)]
          · rw [Pi.single_eq_same, map_one, one_mul, hθ1]; rfl
          · intro σ _ hσ; rw [Pi.single_eq_of_ne hσ, map_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
end S_Algebra_bijective_tensorProduct_lift_of_forall_iff_mem_range_of_galois
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u v

theorem Algebra.bijective_tensorProduct_lift_of_forall_iff_mem_range_of_galois
    (𝒪 : Type u) [CommRing 𝒪] (𝒪' : Type u) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Flat 𝒪 𝒪']
    (G : Type v) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (A : Type u) [CommRing A] [Algebra 𝒪' A] [Algebra 𝒪 A] [IsScalarTower 𝒪 𝒪' A]
    (θ : G → (A ≃+* A)) (hθ1 : θ 1 = RingEquiv.refl A) (hθmul : ∀ σ σ' : G, θ (σ * σ') = (θ σ').trans (θ σ))
    (hθτ : ∀ (σ : G) (l : 𝒪') (a : A), θ σ (algebraMap 𝒪' A l * a) = algebraMap 𝒪' A (τ σ l) * θ σ a)
    (C : Type u) [CommRing C] [Algebra 𝒪 C] (ι : C →ₐ[𝒪] A) (hι : Function.Injective ι)
    (hιG : ∀ a : A, (∀ σ : G, θ σ a = a) ↔ a ∈ Set.range ι) :
    Function.Bijective (Algebra.TensorProduct.lift (ι : C →ₐ[𝒪] A) (IsScalarTower.toAlgHom 𝒪 𝒪' A)
      (fun c l => Commute.all _ _) : C ⊗[𝒪] 𝒪' →ₐ[𝒪] A) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_bijective_tensorProduct_lift_of_forall_iff_mem_range_of_galois.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_isPullback_of_quotient_of_galois_of_finite_action

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u v

namespace GaloisQuotientCartesian

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

noncomputable def φ (U : X.affineOpens) : CommRingCat.of R ⟶ Γ(X, U.1) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U.1 (by simp)

lemma fromSpec_comp (U : X.affineOpens) : U.2.fromSpec ≫ f = Spec.map (φ f U) := by
  rw [φ, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.2 (by simp)).symm

lemma φ_comp_appLE_eq {Y : Scheme.{u}} {S : Type u} [CommRing S] (g : Y ⟶ X) (h : Y ⟶ Spec (CommRingCat.of S))
    (t : CommRingCat.of R ⟶ CommRingCat.of S) (hsq : g ≫ f = h ≫ Spec.map t)
    (U : X.affineOpens) (W : Y.affineOpens) (e : W.1 ≤ g ⁻¹ᵁ U.1) :
    φ f U ≫ g.appLE U.1 W.1 e = t ≫ φ h W := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, ← fromSpec_comp, ← fromSpec_comp, ← Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec g U.2 W.2 e, Category.assoc, hsq, Category.assoc]

lemma appLE_self_of_eq_id {Y : Scheme.{u}} (g : Y ⟶ Y) (hg : g = 𝟙 Y) (W : Y.Opens) (e : W ≤ g ⁻¹ᵁ W) :
    g.appLE W W e = 𝟙 _ := by
  subst hg
  have he : homOfLE e = 𝟙 W := Subsingleton.elim _ _
  rw [Scheme.Hom.appLE, he]
  erw [op_id, Y.presheaf.map_id, Category.comp_id]
  simp

lemma appLE_self_of_eq_comp {Y : Scheme.{u}} (g g₁ g₂ : Y ⟶ Y) (hg : g = g₁ ≫ g₂) (W : Y.Opens)
    (e : W ≤ g ⁻¹ᵁ W) (e₁ : W ≤ g₁ ⁻¹ᵁ W) (e₂ : W ≤ g₂ ⁻¹ᵁ W) :
    g.appLE W W e = g₂.appLE W W e₂ ≫ g₁.appLE W W e₁ := by
  subst hg
  rw [Scheme.Hom.appLE_comp_appLE]

lemma isPullback_fromSpec_appLE {Y : Scheme.{u}} (q : Y ⟶ X) (V : X.affineOpens) (hV : IsAffineOpen (q ⁻¹ᵁ V.1)) :
    IsPullback hV.fromSpec (Spec.map (q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl)) q V.2.fromSpec := by
  refine (IsOpenImmersion.isPullback (Spec.map (q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl)) hV.fromSpec V.2.fromSpec q ?_ ?_).flip
  · exact (IsAffineOpen.SpecMap_appLE_fromSpec q V.2 hV le_rfl).symm
  · rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]

end GaloisQuotientCartesian

open GaloisQuotientCartesian in
theorem solution
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪'] [Module.Free 𝒪 𝒪']
    [Module.FaithfullyFlat 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (ρ : G → (M' ≅ M')) (hρ1 : (ρ 1).hom = 𝟙 M') (hρmul : ∀ σ σ' : G, (ρ (σ * σ')).hom = (ρ σ).hom ≫ (ρ σ').hom)
    (hρπ : ∀ σ : G, (ρ σ).hom ≫ πM' = πM' ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')))
    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : M' ⟶ M)
    (hq : ∀ σ : G, (ρ σ).hom ≫ q = q)
    (hqπ : q ≫ πM = πM' ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
    (isAffineOpen_coverInter : IsAffineHom q)
    (hinj : ∀ V : M.Opens, Function.Injective (q.app V))
    (hrange : ∀ V : M.Opens, Set.range (q.app V) =
      {t | ∀ σ : G, (ρ σ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, hq σ]) t = t}) :
    CategoryTheory.IsPullback q πM' πM (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))) := by
  classical
  haveI := isAffineOpen_coverInter

  let 𝒰 : M.OpenCover := Scheme.Cover.mkOfCovers M.affineOpens (fun V => Spec Γ(M, V.1)) (fun V => V.2.fromSpec)
    (fun x => by
      have hx : x ∈ (⨆ U : M.affineOpens, (U : M.Opens)) := by rw [iSup_affineOpens_eq_top]; trivial
      obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      obtain ⟨y, hy⟩ := V.2.range_fromSpec.ge hV
      exact ⟨V, y, hy⟩)
  refine Scheme.isPullback_of_openCover q πM' πM _ 𝒰 fun V => ?_

  have hU' : IsAffineOpen (q ⁻¹ᵁ V.1) := V.2.preimage q
  let U' : M'.affineOpens := ⟨q ⁻¹ᵁ V.1, hU'⟩
  letI algC : Algebra 𝒪 Γ(M, V.1) := (φ πM V).hom.toAlgebra
  letI algBA : Algebra 𝒪' Γ(M', q ⁻¹ᵁ V.1) := (φ πM' U').hom.toAlgebra
  letI algA : Algebra 𝒪 Γ(M', q ⁻¹ᵁ V.1) := ((φ πM' U').hom.comp (algebraMap 𝒪 𝒪')).toAlgebra
  haveI : IsScalarTower 𝒪 𝒪' Γ(M', q ⁻¹ᵁ V.1) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have algC_def : ∀ r : 𝒪, algebraMap 𝒪 Γ(M, V.1) r = (φ πM V).hom r := fun _ => rfl
  have algBA_def : ∀ b : 𝒪', algebraMap 𝒪' Γ(M', q ⁻¹ᵁ V.1) b = (φ πM' U').hom b := fun _ => rfl
  have algA_def : ∀ r : 𝒪, algebraMap 𝒪 Γ(M', q ⁻¹ᵁ V.1) r = (φ πM' U').hom (algebraMap 𝒪 𝒪' r) := fun _ => rfl

  let ιr : Γ(M, V.1) ⟶ Γ(M', q ⁻¹ᵁ V.1) := q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl
  have hιcomm : ∀ r : 𝒪, ιr.hom (algebraMap 𝒪 Γ(M, V.1) r) = algebraMap 𝒪 Γ(M', q ⁻¹ᵁ V.1) r := by
    intro r
    rw [algC_def, algA_def, ← CommRingCat.comp_apply,
      φ_comp_appLE_eq πM q πM' (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) hqπ V U' le_rfl]
    rfl
  let ι : Γ(M, V.1) →ₐ[𝒪] Γ(M', q ⁻¹ᵁ V.1) := ⟨ιr.hom, hιcomm⟩
  have ι_apply : ∀ c, ι c = ιr.hom c := fun _ => rfl

  have hle : ∀ σ : G, q ⁻¹ᵁ V.1 ≤ (ρ σ).hom ⁻¹ᵁ (q ⁻¹ᵁ V.1) := fun σ => by
    rw [← Scheme.Hom.comp_preimage, hq σ]
  let θr : G → (Γ(M', q ⁻¹ᵁ V.1) →+* Γ(M', q ⁻¹ᵁ V.1)) := fun σ =>
    ((ρ σ).hom.appLE (q ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1) (hle σ)).hom
  have θr_one : θr 1 = RingHom.id _ := by
    change ((ρ 1).hom.appLE (q ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1) (hle 1)).hom = _
    rw [appLE_self_of_eq_id _ hρ1]
    rfl
  have θr_mul : ∀ σ σ' : G, θr (σ * σ') = (θr σ).comp (θr σ') := by
    intro σ σ'
    change ((ρ (σ * σ')).hom.appLE _ _ (hle (σ * σ'))).hom =
      ((ρ σ').hom.appLE _ _ (hle σ') ≫ (ρ σ).hom.appLE _ _ (hle σ)).hom
    rw [appLE_self_of_eq_comp _ _ _ (hρmul σ σ')]
  let θ : G → (Γ(M', q ⁻¹ᵁ V.1) ≃+* Γ(M', q ⁻¹ᵁ V.1)) := fun σ =>
    RingEquiv.ofRingHom (θr σ) (θr σ⁻¹) (by rw [← θr_mul, mul_inv_cancel, θr_one])
      (by rw [← θr_mul, inv_mul_cancel, θr_one])
  have θ_apply : ∀ σ a, θ σ a = θr σ a := fun _ _ => rfl
  have hθ1 : θ 1 = RingEquiv.refl _ := by
    ext a; rw [θ_apply, θr_one]; rfl
  have hθmul : ∀ σ σ' : G, θ (σ * σ') = (θ σ').trans (θ σ) := by
    intro σ σ'; ext a; rw [θ_apply, θr_mul]; rfl
  have hθτ : ∀ (σ : G) (l : 𝒪') (a : Γ(M', q ⁻¹ᵁ V.1)),
      θ σ (algebraMap 𝒪' _ l * a) = algebraMap 𝒪' _ (τ σ l) * θ σ a := by
    intro σ l a
    rw [map_mul]
    congr 1
    rw [θ_apply, algBA_def, algBA_def]
    change (φ πM' U' ≫ (ρ σ).hom.appLE (q ⁻¹ᵁ V.1) (q ⁻¹ᵁ V.1) (hle σ)).hom l = _
    rw [φ_comp_appLE_eq πM' (ρ σ).hom πM' (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) (hρπ σ) U' U' (hle σ)]
    rfl

  have hι : Function.Injective ι := by
    intro x y hxy
    rw [ι_apply, ι_apply] at hxy
    apply hinj V.1
    change (q.app V.1).hom x = (q.app V.1).hom y
    rwa [Scheme.Hom.app_eq_appLE]
  have hιG : ∀ a : Γ(M', q ⁻¹ᵁ V.1), (∀ σ : G, θ σ a = a) ↔ a ∈ Set.range ι := by
    intro a
    have hr := Set.ext_iff.mp (hrange V.1) a
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hr.mpr (fun σ => h σ)
      refine ⟨c, ?_⟩
      rw [ι_apply, ← hc]
      change (q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl).hom c = (q.app V.1).hom c
      rw [Scheme.Hom.appLE_eq_app]
    · rintro ⟨c, rfl⟩ σ
      have : ι c ∈ Set.range (q.app V.1) := ⟨c, by rw [ι_apply]; change (q.app V.1).hom c = (q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl).hom c; rw [Scheme.Hom.appLE_eq_app]⟩
      exact (Set.ext_iff.mp (hrange V.1) (ι c)).mp this σ

  have hbij := Algebra.bijective_tensorProduct_lift_of_forall_iff_mem_range_of_galois 𝒪 𝒪' G τ hgal
    Γ(M', q ⁻¹ᵁ V.1) θ hθ1 hθmul hθτ Γ(M, V.1) ι hι hιG
  let Φ := Algebra.TensorProduct.lift (ι : Γ(M, V.1) →ₐ[𝒪] Γ(M', q ⁻¹ᵁ V.1))
    (IsScalarTower.toAlgHom 𝒪 𝒪' Γ(M', q ⁻¹ᵁ V.1)) (fun c l => Commute.all _ _)
  let eΦ : Γ(M, V.1) ⊗[𝒪] 𝒪' ≃+* Γ(M', q ⁻¹ᵁ V.1) := RingEquiv.ofBijective Φ.toRingHom hbij
  have eΦ_tmul : ∀ c b, eΦ (c ⊗ₜ b) = ιr.hom c * (φ πM' U').hom b := fun c b => by
    change Φ (c ⊗ₜ b) = _
    rw [Algebra.TensorProduct.lift_tmul]; rfl

  have hpo : IsPushout (CommRingCat.ofHom (algebraMap 𝒪 Γ(M, V.1))) (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))
      ιr (φ πM' U') := by
    refine (CommRingCat.isPushout_tensorProduct 𝒪 Γ(M, V.1) 𝒪').of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      eΦ.toCommRingCatIso ?_ ?_ ?_ ?_
    · simp
    · simp
    · ext c
      change eΦ (c ⊗ₜ 1) = ιr.hom c
      rw [eΦ_tmul, map_one, mul_one]
    · ext b
      change eΦ (1 ⊗ₜ b) = (φ πM' U').hom b
      rw [eΦ_tmul, map_one, one_mul]
  have hSpec := isPullback_SpecMap_of_isPushout _ _ _ _ hpo

  have P0 := isPullback_fromSpec_appLE q V hU'
  refine hSpec.of_iso P0.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · erw [Iso.refl_hom, Category.comp_id]
    exact (P0.isoPullback_hom_snd).symm
  · erw [Iso.refl_hom, Category.comp_id]
    change Spec.map (φ πM' U') = P0.isoPullback.hom ≫ pullback.fst q V.2.fromSpec ≫ πM'
    rw [P0.isoPullback_hom_fst_assoc]
    exact (fromSpec_comp πM' U').symm
  · erw [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (fromSpec_comp πM V).symm
  · simp
end S_AlgebraicGeometry_Scheme_isPullback_of_quotient_of_galois_of_finite_action
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u v

theorem AlgebraicGeometry.Scheme.isPullback_of_quotient_of_galois_of_finite_action
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪'] [Module.Free 𝒪 𝒪']
    [Module.FaithfullyFlat 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (ρ : G → (M' ≅ M')) (hρ1 : (ρ 1).hom = 𝟙 M') (hρmul : ∀ σ σ' : G, (ρ (σ * σ')).hom = (ρ σ).hom ≫ (ρ σ').hom)
    (hρπ : ∀ σ : G, (ρ σ).hom ≫ πM' = πM' ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')))
    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : M' ⟶ M)
    (hq : ∀ σ : G, (ρ σ).hom ≫ q = q)
    (hqπ : q ≫ πM = πM' ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
    (isAffineOpen_coverInter : IsAffineHom q)
    (hinj : ∀ V : M.Opens, Function.Injective (q.app V))
    (hrange : ∀ V : M.Opens, Set.range (q.app V) =
      {t | ∀ σ : G, (ρ σ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, hq σ]) t = t}) :
    CategoryTheory.IsPullback q πM' πM (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_isPullback_of_quotient_of_galois_of_finite_action.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_forall_mem_forall_preimage_eq_of_isSeparated_of_finset

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

namespace OpensFinsetInf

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

end OpensFinsetInf

theorem solution
    {B : Type} [CommRing B] {X : Scheme.{0}} (πX : X ⟶ Spec (CommRingCat.of B)) (hsep : IsSeparated πX)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    {G : Type} [Group G] [Finite G] (ρ : G →* Aut X) (F : Finset X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (∀ x ∈ F, x ∈ U) ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U  := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  haveI : IsSeparated πX := hsep
  haveI : IsSeparated (terminal.from X) := by rw [← terminal.comp_from πX]; infer_instance
  haveI : X.IsSeparated := ⟨inferInstance⟩

  obtain ⟨W, hW, hFW⟩ := hAF (Finset.univ.biUnion fun g : G => F.image fun x => (ρ g).hom.base x)
  refine ⟨Finset.univ.inf fun g : G => (ρ g).hom ⁻¹ᵁ W, ?_, ?_, ?_⟩
  · rw [Finset.inf_univ_eq_iInf]
    exact IsAffineOpen.iInf fun g => hW.preimage (ρ g).hom
  · intro x hx
    rw [OpensFinsetInf.mem_finset_inf]
    intro g _
    show (ρ g).hom.base x ∈ W
    exact hFW _ (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g, Finset.mem_image_of_mem _ hx⟩)
  · intro h
    rw [OpensFinsetInf.preimage_finset_inf]
    apply le_antisymm
    · apply Finset.le_inf
      intro g _
      have hmul : (ρ h).hom ⁻¹ᵁ ((ρ (g * h⁻¹)).hom ⁻¹ᵁ W) = (ρ g).hom ⁻¹ᵁ W := by
        have e : (ρ h).hom ≫ (ρ (g * h⁻¹)).hom = (ρ g).hom := by
          rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul, inv_mul_cancel_right]
        rw [← Scheme.Hom.comp_preimage, e]
      rw [← hmul]
      exact Finset.inf_le (Finset.mem_univ (g * h⁻¹))
    · apply Finset.le_inf
      intro g _
      have hmul : (ρ h).hom ⁻¹ᵁ ((ρ g).hom ⁻¹ᵁ W) = (ρ (g * h)).hom ⁻¹ᵁ W := by
        have e : (ρ h).hom ≫ (ρ g).hom = (ρ (g * h)).hom := by
          rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul]
        rw [← Scheme.Hom.comp_preimage, e]
      rw [hmul]
      exact Finset.inf_le (Finset.mem_univ (g * h))
end S_AlgebraicGeometry_Scheme_exists_isAffineOpen_forall_mem_forall_preimage_eq_of_isSeparated_of_finset
end FermatProofs
end
section

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.Scheme.exists_isAffineOpen_forall_mem_forall_preimage_eq_of_isSeparated_of_finset
    {B : Type} [CommRing B] {X : Scheme.{0}} (πX : X ⟶ Spec (CommRingCat.of B)) (hsep : IsSeparated πX)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    {G : Type} [Group G] [Finite G] (ρ : G →* Aut X) (F : Finset X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (∀ x ∈ F, x ∈ U) ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_forall_mem_forall_preimage_eq_of_isSeparated_of_finset.solution
end
section

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.Scheme.exists_isImmersion_proj_comp_of_isImmersion_proj_of_finite_free
    (S : Type) [CommRing S] (S' : Type) [CommRing S'] [Algebra S S'] [Module.Finite S S'] [Module.Free S S']
    (X : Scheme.{0}) (πX : X ⟶ Spec (CommRingCat.of S'))
    (hQP : ∃ (qpa : ℕ) (qpι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpa + 1)) S')),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π S' qpa = πX) :
    ∃ (qpn : ℕ) (qpι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) S)),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π S qpn = πX ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isImmersion_proj_comp_of_isImmersion_proj_of_finite_free.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_quotient_isPullback_of_galois_of_finite_action
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem iso_appLE_congr {X : Scheme.{0}} {e₁ e₂ : X ≅ X} (h : e₁ = e₂)
    (V U : X.Opens) (p₁ : U ≤ e₁.hom ⁻¹ᵁ V) (p₂ : U ≤ e₂.hom ⁻¹ᵁ V) (t : Γ(X, V)) :
    e₁.hom.appLE V U p₁ t = e₂.hom.appLE V U p₂ t := by
  subst h; rfl

theorem solution
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪'] [Module.Free 𝒪 𝒪']
    [Module.FaithfullyFlat 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (hsep : IsSeparated πM') (hqc : QuasiCompact πM') (hfp : LocallyOfFinitePresentation πM')
    (hAF : ∀ F : Finset M', ∃ U : M'.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : ∃ (qpn : ℕ) (qpι : M' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪')),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪' qpn = πM')
    (ρ : G → (M' ≅ M')) (hρ1 : (ρ 1).hom = 𝟙 M') (hρmul : ∀ σ σ' : G, (ρ (σ * σ')).hom = (ρ σ).hom ≫ (ρ σ').hom)
    (hρπ : ∀ σ : G, (ρ σ).hom ≫ πM' = πM' ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : M' ⟶ M),
      (∀ σ : G, (ρ σ).hom ≫ q = q) ∧
      CategoryTheory.IsPullback q πM' πM (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))) ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πM)  := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let s : Spec (CommRingCat.of 𝒪') ⟶ Spec (CommRingCat.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))

  let ρ' : G →* Aut M' :=
    { toFun := fun σ => ρ σ⁻¹
      map_one' := by ext; simp only [inv_one, hρ1]; rfl
      map_mul' := fun a b => by
        ext
        change (ρ (a * b)⁻¹).hom = ((ρ b⁻¹) ≪≫ (ρ a⁻¹)).hom
        rw [mul_inv_rev, hρmul, Iso.trans_hom] }
  have hρ' : ∀ σ : G, (ρ' σ).hom = (ρ σ⁻¹).hom := fun σ => rfl

  have hτs : ∀ σ : G, Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) ≫ s = s := by
    intro σ
    simp only [s, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun x => (τ σ).commutes x

  have hadm := AlgebraicGeometry.Scheme.forall_exists_isAffineOpen_invariant_of_isSeparated_of_finset πM' hsep hAF ρ'
  obtain ⟨M, q, hqinv, hint, isAffineOpen_coverInter, hsurj, horb, hinj, hrange, hdesc, huniv⟩ :=
    AlgebraicGeometry.Scheme.exists_quotient_of_finite_of_forall_exists_isAffineOpen_invariant ρ' hadm
  have hq : ∀ σ : G, (ρ σ).hom ≫ q = q := fun σ => by
    have := hqinv σ⁻¹; rwa [hρ', inv_inv] at this

  have hinvπ : ∀ g : G, (ρ' g).hom ≫ (πM' ≫ s) = πM' ≫ s := fun g => by
    rw [hρ', ← Category.assoc, hρπ, Category.assoc, hτs]
  obtain ⟨πM, hqπ, -⟩ := huniv (Spec (CommRingCat.of 𝒪)) (πM' ≫ s) hinvπ

  have hrange' : ∀ V : M.Opens, Set.range (q.app V) =
      {t | ∀ σ : G, (ρ σ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq σ]) t = t} := by
    intro V
    rw [hrange V]
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h σ
      have e : (ρ' σ⁻¹ : M' ≅ M') = ρ σ := by change ρ (σ⁻¹)⁻¹ = ρ σ; rw [inv_inv]
      exact (iso_appLE_congr e.symm _ _ _ _ t).trans (h σ⁻¹)
    · intro h g
      have e : (ρ' g : M' ≅ M') = ρ g⁻¹ := rfl
      exact (iso_appLE_congr e _ _ _ _ t).trans (h g⁻¹)

  have hcart : CategoryTheory.IsPullback q πM' πM s :=
    AlgebraicGeometry.Scheme.isPullback_of_quotient_of_galois_of_finite_action 𝒪 𝒪' G τ hgal M' πM' ρ hρ1 hρmul hρπ
      M πM q hq hqπ isAffineOpen_coverInter hinj hrange'

  haveI : QuasiCompact πM' := hqc
  haveI : IsSeparated πM' := hsep
  obtain ⟨hqcM, hsepM⟩ := AlgebraicGeometry.quasiCompact_and_isSeparated_of_isPullback_of_faithfullyFlat 𝒪' πM πM' q hcart

  have hfpM : LocallyOfFinitePresentation πM := by
    have hs : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) s := by
      have hff : (CommRingCat.ofHom (algebraMap 𝒪 𝒪')).hom.FaithfullyFlat := by
        rw [CommRingCat.hom_ofHom, RingHom.faithfullyFlat_algebraMap_iff]; infer_instance
      obtain ⟨hfl, hsu⟩ := (AlgebraicGeometry.flat_and_surjective_SpecMap_iff _).2 hff
      exact ⟨⟨hsu, hfl⟩, inferInstance⟩
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hcart.flip hs hfp

  have hAFM : ∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
    intro F
    choose lift hlift using fun x : M => hsurj x
    obtain ⟨U, hU, hFU, hUinv⟩ := AlgebraicGeometry.Scheme.exists_isAffineOpen_forall_mem_forall_preimage_eq_of_isSeparated_of_finset πM' hsep hAF ρ' (F.image lift)
    obtain ⟨V, hV, hVU⟩ := hdesc U hU hUinv
    refine ⟨V, hV, fun x hx => ?_⟩
    have h1 : lift x ∈ q ⁻¹ᵁ V := by rw [hVU]; exact hFU _ (Finset.mem_image_of_mem lift hx)
    simpa [hlift x] using h1

  have hQP𝒪 := AlgebraicGeometry.Scheme.exists_isImmersion_proj_comp_of_isImmersion_proj_of_finite_free 𝒪 𝒪' M' πM' hQP
  have hQPM := AlgebraicGeometry.Scheme.exists_isImmersion_proj_of_isIntegralHom_of_quotient_of_finite_of_isImmersion_proj
    𝒪 M' M (πM' ≫ s) πM hQP𝒪 G ρ' hinvπ q hqinv hqπ hint isAffineOpen_coverInter hsurj horb hinj hrange hdesc hsepM hqcM hfpM
  exact ⟨M, πM, q, hq, hcart, hsepM, hqcM, hfpM, hAFM, hQPM⟩
end S_AlgebraicGeometry_Scheme_exists_quotient_isPullback_of_galois_of_finite_action
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.Scheme.exists_quotient_isPullback_of_galois_of_finite_action
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.Finite 𝒪 𝒪'] [Module.Free 𝒪 𝒪']
    [Module.FaithfullyFlat 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (hsep : IsSeparated πM') (hqc : QuasiCompact πM') (hfp : LocallyOfFinitePresentation πM')
    (hAF : ∀ F : Finset M', ∃ U : M'.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : ∃ (qpn : ℕ) (qpι : M' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪')),
      IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪' qpn = πM')
    (ρ : G → (M' ≅ M')) (hρ1 : (ρ 1).hom = 𝟙 M') (hρmul : ∀ σ σ' : G, (ρ (σ * σ')).hom = (ρ σ).hom ≫ (ρ σ').hom)
    (hρπ : ∀ σ : G, (ρ σ).hom ≫ πM' = πM' ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : M' ⟶ M),
      (∀ σ : G, (ρ σ).hom ≫ q = q) ∧
      CategoryTheory.IsPullback q πM' πM (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))) ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πM) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_quotient_isPullback_of_galois_of_finite_action.solution
end
