import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SubalgebraStages
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.SubalgebraStagesLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

open _root_.AlgebraicGeometry.SubalgebraStages in
theorem solution
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {W : Scheme.{u}} (f : W ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [QuasiSeparated f]
    [IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by
  classical

  let ι : Type u := {T : Subalgebra A₀ A // T.FG ∧ (↑s : Set A) ⊆ T}
  haveI : Nonempty ι := ⟨⟨Algebra.adjoin A₀ ↑s, Subalgebra.fg_adjoin_finset s, Algebra.subset_adjoin⟩⟩
  haveI : IsDirected ι (· ≤ ·) := ⟨fun T₁ T₂ =>
    ⟨⟨T₁.1 ⊔ T₂.1, T₁.2.1.sup T₂.2.1, T₁.2.2.trans (SetLike.coe_subset_coe.mpr le_sup_left)⟩,
      (le_sup_left : T₁.1 ≤ T₁.1 ⊔ T₂.1), (le_sup_right : T₂.1 ≤ T₁.1 ⊔ T₂.1)⟩⟩
  let S : ι →o Subalgebra A₀ A := ⟨fun T => T.1, fun _ _ h => h⟩
  have hS : ∀ a : A, ∃ i, a ∈ S i := fun a =>
    ⟨⟨Algebra.adjoin A₀ ↑(insert a s), Subalgebra.fg_adjoin_finset _,
        fun x hx => Algebra.subset_adjoin (by simp [hx])⟩,
      Algebra.subset_adjoin (by simp)⟩
  obtain ⟨hc⟩ := SubalgebraStages.nonempty_isLimit_cone S hS f
  haveI : IsAffine (cone S f).pt :=
    ‹IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))›
  obtain ⟨i, hi⟩ := Scheme.exists_isAffine_of_isLimit (diagram S f) (cone S f) hc
  exact ⟨(Opposite.unop i).1, (Opposite.unop i).2.1, (Opposite.unop i).2.2, hi⟩
end S_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {W : Scheme.{u}} (f : W ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [QuasiSeparated f]
    [IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback.solution
end
section
namespace FermatProofs.S_Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map

set_option autoImplicit false

open TensorProduct

universe u

namespace SurjectivityDescentFG

variable {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C] [Algebra R A] [Algebra R D] [Algebra R C]
  (φ : D →ₐ[R] C)

theorem rTensor_comp_map (T : Subalgebra R A) (w : ↥T ⊗[R] D) :
    (LinearMap.rTensor C T.val.toLinearMap) (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ w) =
      Algebra.TensorProduct.map (AlgHom.id A A) φ (LinearMap.rTensor D T.val.toLinearMap w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul t d => simp
  | add x y hx hy => simp [map_add, hx, hy]

theorem rTensor_incl_map {T T' : Subalgebra R A} (h : T ≤ T') (w : ↥T ⊗[R] D) :
    (LinearMap.rTensor C (Subalgebra.inclusion h).toLinearMap) (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ w) =
      Algebra.TensorProduct.map (AlgHom.id ↥T' ↥T') φ (LinearMap.rTensor D (Subalgebra.inclusion h).toLinearMap w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul t d => simp
  | add x y hx hy => simp [map_add, hx, hy]

theorem step (hA : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) φ))
    (T₀ : Subalgebra R A) (hT₀ : T₀.FG) (c : C) :
    ∃ (T : Subalgebra R A) (_ : T₀ ≤ T), T.FG ∧
      (1 : ↥T) ⊗ₜ[R] c ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ) := by
  classical
  obtain ⟨w, hw⟩ := hA ((1 : A) ⊗ₜ[R] c)
  obtain ⟨T₁, hT₁, ⟨w₁, hw₁⟩⟩ := TensorProduct.Algebra.exists_of_fg w

  let T₂ := T₀ ⊔ T₁
  have hT₂ : T₂.FG := hT₀.sup hT₁
  let w₂ : ↥T₂ ⊗[R] D := LinearMap.rTensor D (Subalgebra.inclusion (le_sup_right : T₁ ≤ T₂)).toLinearMap w₁

  have heq : LinearMap.rTensor C T₂.val.toLinearMap (Algebra.TensorProduct.map (AlgHom.id ↥T₂ ↥T₂) φ w₂) =
      LinearMap.rTensor C T₂.val.toLinearMap ((1 : ↥T₂) ⊗ₜ[R] c) := by
    rw [rTensor_comp_map]
    have : LinearMap.rTensor D T₂.val.toLinearMap w₂ = w := by
      rw [← hw₁]; show (LinearMap.rTensor D T₂.val.toLinearMap) ((LinearMap.rTensor D _) w₁) = _
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
    rw [this, hw]
    simp
  obtain ⟨T, hT₂T, hT, h⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hT₂ heq
  refine ⟨T, le_sup_left.trans hT₂T, hT, ⟨LinearMap.rTensor D (Subalgebra.inclusion hT₂T).toLinearMap w₂, ?_⟩⟩
  rw [← rTensor_incl_map, h]
  simp

end SurjectivityDescentFG

theorem solution
    {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C] [Algebra R A] [Algebra R D] [Algebra R C]
    (φ : D →ₐ[R] C) (hφ : φ.toRingHom.FiniteType)
    (hA : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) φ)) (s : Finset A) :
    ∃ (T : Subalgebra R A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Function.Surjective (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ) := by
  classical
  letI algDC : Algebra D C := φ.toRingHom.toAlgebra
  have hft : Algebra.FiniteType D C := hφ
  obtain ⟨gens, hgens⟩ := hft.out

  have key : ∀ (l : List C), ∃ (T : Subalgebra R A), Algebra.adjoin R (↑s : Set A) ≤ T ∧ T.FG ∧
      ∀ c ∈ l, (1 : ↥T) ⊗ₜ[R] c ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ) := by
    intro l
    induction l with
    | nil => exact ⟨Algebra.adjoin R (↑s : Set A), le_rfl, Subalgebra.fg_adjoin_finset _, fun c hc => by simp at hc⟩
    | cons c l ih =>
      obtain ⟨T₀, hsT₀, hT₀, hl⟩ := ih
      obtain ⟨T, hT₀T, hT, hc⟩ := SurjectivityDescentFG.step φ hA T₀ hT₀ c
      refine ⟨T, hsT₀.trans hT₀T, hT, fun c' hc' => ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hmem
      · exact hc
      · obtain ⟨w, hw⟩ := hl c' hmem
        refine ⟨LinearMap.rTensor D (Subalgebra.inclusion hT₀T).toLinearMap w, ?_⟩
        rw [← SurjectivityDescentFG.rTensor_incl_map, hw]; simp
  obtain ⟨T, hsT, hT, hgen⟩ := key gens.toList
  refine ⟨T, hT, fun a ha => hsT (Algebra.subset_adjoin ha), ?_⟩

  let ψ := Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ
  have h1c : ∀ c : C, (1 : ↥T) ⊗ₜ[R] c ∈ Set.range ψ := by
    intro c
    have hc : c ∈ Algebra.adjoin D (↑gens : Set C) := by rw [hgens]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact hgen x (Finset.mem_toList.mpr hx)
    | algebraMap d => exact ⟨(1 : ↥T) ⊗ₜ[R] d, by simp [ψ]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.tmul_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul t c =>
    obtain ⟨a, ha⟩ := h1c c
    refine ⟨(t ⊗ₜ[R] (1 : D)) * a, ?_⟩
    rw [map_mul, ha]
    simp [ψ, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
end S_Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct

universe u

theorem Algebra.TensorProduct.exists_fg_subalgebra_surjective_map_of_surjective_map
    {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C] [Algebra R A] [Algebra R D] [Algebra R C]
    (φ : D →ₐ[R] C) (hφ : φ.toRingHom.FiniteType)
    (hA : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) φ)) (s : Finset A) :
    ∃ (T : Subalgebra R A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Function.Surjective (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_IsClosedImmersion_exists_fg_subalgebra_of_isClosedImmersion_pullback_map
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace ClosedImmersionDescentFG

section GammaBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {X₀ X₁ : Scheme.{u}} [IsAffine X₀] (x₀ : X₀ ⟶ Spec (CommRingCat.of R))
  (a : X₁ ⟶ X₀) (b : X₁ ⟶ Spec (CommRingCat.of S))
  (H : IsPullback a b x₀ (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  [Algebra R Γ(X₀, ⊤)]
  (halg : algebraMap R Γ(X₀, ⊤) =
    (Scheme.Hom.appTop x₀).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

include H halg in

theorem exists_ringEquiv_tmul :
    ∃ e : S ⊗[R] Γ(X₀, ⊤) ≃+* Γ(X₁, ⊤), ∀ (s : S) (c : Γ(X₀, ⊤)),
      e (s ⊗ₜ c) = b.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) * a.appTop.hom c := by
  have hpo := isPushout_appTop_of_isPullback H
  letI iS : Algebra S Γ(X₁, ⊤) :=
    (b.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra
  letI i01 : Algebra Γ(X₀, ⊤) Γ(X₁, ⊤) := a.appTop.hom.toAlgebra
  letI iR : Algebra R Γ(X₁, ⊤) :=
    ((algebraMap Γ(X₀, ⊤) Γ(X₁, ⊤)).comp (algebraMap R Γ(X₀, ⊤))).toAlgebra
  haveI : IsScalarTower R Γ(X₀, ⊤) Γ(X₁, ⊤) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hnat : ∀ r : R, (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (algebraMap R S r) =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) := fun r => by
    have n1 := congrArg (fun φ => φ.hom r)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S)))
    dsimp only at n1
    rwa [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
      CommRingCat.hom_ofHom] at n1
  have hsq : ∀ r : R, algebraMap R Γ(X₁, ⊤) r = algebraMap S Γ(X₁, ⊤) (algebraMap R S r) := by
    intro r
    change a.appTop.hom (algebraMap R Γ(X₀, ⊤) r) =
      b.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (algebraMap R S r))
    rw [halg, hnat, RingHom.comp_apply]
    change ((x₀.appTop ≫ a.appTop).hom) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) =
      (((Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop ≫ b.appTop).hom)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
    rw [hpo.w]
  haveI : IsScalarTower R S Γ(X₁, ⊤) := IsScalarTower.of_algebraMap_eq hsq
  have commf : x₀.appTop ≫ (Iso.refl _).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom (algebraMap R Γ(X₀, ⊤)) := by
    rw [halg, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
      Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
  have commg : (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom (algebraMap R S) :=
    Scheme.ΓSpecIso_naturality _
  have comminl : a.appTop ≫ (Iso.refl _).hom =
      (Iso.refl _).hom ≫ CommRingCat.ofHom (algebraMap Γ(X₀, ⊤) Γ(X₁, ⊤)) := by
    change a.appTop ≫ 𝟙 _ = 𝟙 _ ≫ CommRingCat.ofHom a.appTop.hom
    rw [Category.comp_id, Category.id_comp, CommRingCat.ofHom_hom]
  have comminr : b.appTop ≫ (Iso.refl _).hom =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫ CommRingCat.ofHom (algebraMap S Γ(X₁, ⊤)) := by
    change b.appTop ≫ 𝟙 _ = (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫
      CommRingCat.ofHom (b.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom)
    rw [Category.comp_id, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
      Iso.hom_inv_id_assoc]
  have hpo' : IsPushout (CommRingCat.ofHom (algebraMap R Γ(X₀, ⊤))) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap Γ(X₀, ⊤) Γ(X₁, ⊤))) (CommRingCat.ofHom (algebraMap S Γ(X₁, ⊤))) :=
    hpo.of_iso (Scheme.ΓSpecIso (CommRingCat.of R)) (Iso.refl _) (Scheme.ΓSpecIso (CommRingCat.of S))
      (Iso.refl _) commf commg comminl comminr
  have hA : Algebra.IsPushout R Γ(X₀, ⊤) S Γ(X₁, ⊤) := CommRingCat.isPushout_iff_isPushout.mp hpo'
  haveI : Algebra.IsPushout R S Γ(X₀, ⊤) Γ(X₁, ⊤) := hA.symm
  refine ⟨(Algebra.IsPushout.equiv R S Γ(X₀, ⊤) Γ(X₁, ⊤)).toRingEquiv, fun s c => ?_⟩
  exact Algebra.IsPushout.equiv_tmul (R := R) (S := S) (R' := Γ(X₀, ⊤)) (S' := Γ(X₁, ⊤)) s c

end GammaBaseChange

theorem surjective_iff_of_tmul {R S D C D₁ C₁ : Type u} [CommRing R] [CommRing S] [CommRing D]
    [CommRing C] [CommRing D₁] [CommRing C₁] [Algebra R S] [Algebra R D] [Algebra R C]
    (φ : D →ₐ[R] C) (eD : S ⊗[R] D ≃+* D₁) (eC : S ⊗[R] C ≃+* C₁)
    (βD : S →+* D₁) (αD : D →+* D₁) (βC : S →+* C₁) (αC : C →+* C₁)
    (heD : ∀ s d, eD (s ⊗ₜ d) = βD s * αD d) (heC : ∀ s c, eC (s ⊗ₜ c) = βC s * αC c)
    (ψ : D₁ →+* C₁) (hβ : ∀ s, ψ (βD s) = βC s) (hα : ∀ d, ψ (αD d) = αC (φ d)) :
    Function.Surjective ψ ↔ Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S) φ) := by
  have key : ∀ x, ψ (eD x) = eC (Algebra.TensorProduct.map (AlgHom.id S S) φ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s d => rw [heD, map_mul, hβ, hα, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, heC]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  constructor
  · intro hψ y
    obtain ⟨x1, hx1⟩ := hψ (eC y)
    obtain ⟨x, rfl⟩ := eD.surjective x1
    rw [key] at hx1
    exact ⟨x, eC.injective hx1⟩
  · intro hφ y
    obtain ⟨z, rfl⟩ := eC.surjective y
    obtain ⟨x, rfl⟩ := hφ z
    exact ⟨eD x, key x⟩

section Stage

noncomputable abbrev ι (R₀ S : Type u) [CommRing R₀] [CommRing S] [Algebra R₀ S] :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R₀) :=
  Spec.map (CommRingCat.ofHom (algebraMap R₀ S))

noncomputable scoped instance algebraPullback {R₀ : Type u} [CommRing R₀] (S : Type u) [CommRing S] [Algebra R₀ S]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R₀)) :
    Algebra S Γ(pullback y (ι R₀ S), ⊤) :=
  ((pullback.snd y (ι R₀ S)).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom).toAlgebra

variable {R₀ R : Type u} [CommRing R₀] [CommRing R] [Algebra R₀ R]
  {W V : Scheme.{u}} (m : W ⟶ V) (v : V ⟶ Spec (CommRingCat.of R₀))

noncomputable def immersionBaseChangeMap : pullback (m ≫ v) (ι R₀ R) ⟶ pullback v (ι R₀ R) :=
  (pullbackRightPullbackFstIso v (ι R₀ R) m).inv ≫ pullback.snd m (pullback.fst v (ι R₀ R))

theorem immersionBaseChangeMap_fst : immersionBaseChangeMap (R := R) m v ≫ pullback.fst v (ι R₀ R) = pullback.fst (m ≫ v) (ι R₀ R) ≫ m := by
  rw [immersionBaseChangeMap, Category.assoc, pullbackRightPullbackFstIso_inv_snd_fst]

theorem immersionBaseChangeMap_snd : immersionBaseChangeMap (R := R) m v ≫ pullback.snd v (ι R₀ R) = pullback.snd (m ≫ v) (ι R₀ R) := by
  rw [immersionBaseChangeMap, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]

scoped instance [LocallyOfFiniteType m] : LocallyOfFiniteType (immersionBaseChangeMap (R := R) m v) := by
  dsimp only [immersionBaseChangeMap]; infer_instance

noncomputable def phi : Γ(pullback v (ι R₀ R), ⊤) →ₐ[R] Γ(pullback (m ≫ v) (ι R₀ R), ⊤) where
  toRingHom := (immersionBaseChangeMap (R := R) m v).appTop.hom
  commutes' r := by
    change (immersionBaseChangeMap (R := R) m v).appTop.hom ((pullback.snd v (ι R₀ R)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) =
        (pullback.snd (m ≫ v) (ι R₀ R)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, immersionBaseChangeMap_snd]

theorem phi_apply (d : Γ(pullback v (ι R₀ R), ⊤)) : phi (R := R) m v d = (immersionBaseChangeMap (R := R) m v).appTop.hom d := rfl

theorem phi_finiteType [IsAffine V] [IsAffine (pullback (m ≫ v) (ι R₀ R))] [LocallyOfFiniteType m] :
    (phi (R := R) m v).toRingHom.FiniteType :=
  (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    (inferInstance : LocallyOfFiniteType (immersionBaseChangeMap (R := R) m v))

theorem stage [IsAffine V] [IsAffine (pullback (m ≫ v) (ι R₀ R))]
    (S : Type u) [CommRing S] [Algebra R₀ S] [Algebra R S] [IsScalarTower R₀ R S]
    (mS : pullback (m ≫ v) (ι R₀ S) ⟶ pullback v (ι R₀ S))
    (h1 : mS ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m) (h2 : mS ≫ pullback.snd _ _ = pullback.snd _ _) :
    IsAffine (pullback (m ≫ v) (ι R₀ S)) ∧ IsAffine (pullback v (ι R₀ S)) ∧
      (Function.Surjective mS.appTop.hom ↔
        Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S) (phi (R := R) m v))) := by
  have hj : Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ ι R₀ R = ι R₀ S := by
    rw [ι, ι, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have sq : ∀ {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R₀)),
      ∃ aY : pullback y (ι R₀ S) ⟶ pullback y (ι R₀ R),
        aY ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        aY ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) ∧
        IsPullback aY (pullback.snd y (ι R₀ S)) (pullback.snd y (ι R₀ R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    intro Y y
    refine ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (by rw [Category.assoc, hj]; exact pullback.condition), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
    refine IsPullback.of_right (h₁₂ := pullback.fst y (ι R₀ R)) (v₁₃ := y) (h₂₂ := ι R₀ R) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback y (ι R₀ R))
    rw [pullback.lift_fst, hj]
    exact IsPullback.of_hasPullback y (ι R₀ S)
  obtain ⟨aW, haW1, haW2, HW⟩ := sq (m ≫ v)
  obtain ⟨aV, haV1, haV2, HV⟩ := sq v
  have affW : IsAffine (pullback (m ≫ v) (ι R₀ S)) := IsAffine.of_isPullback HW
  have affV : IsAffine (pullback v (ι R₀ S)) := IsAffine.of_isPullback HV
  obtain ⟨eC, heC⟩ := exists_ringEquiv_tmul (pullback.snd (m ≫ v) (ι R₀ R)) aW (pullback.snd _ (ι R₀ S)) HW rfl
  obtain ⟨eD, heD⟩ := exists_ringEquiv_tmul (pullback.snd v (ι R₀ R)) aV (pullback.snd _ (ι R₀ S)) HV rfl
  refine ⟨affW, affV, ?_⟩
  have heq : mS ≫ aV = aW ≫ immersionBaseChangeMap (R := R) m v := by
    apply pullback.hom_ext
    · rw [Category.assoc, haV1, h1, Category.assoc, immersionBaseChangeMap_fst, ← Category.assoc, haW1]
    · rw [Category.assoc, haV2, ← Category.assoc, h2, Category.assoc, immersionBaseChangeMap_snd, haW2]
  refine surjective_iff_of_tmul (phi (R := R) m v) eD eC (algebraMap S _) aV.appTop.hom (algebraMap S _)
    aW.appTop.hom heD heC mS.appTop.hom ?_ ?_
  · intro s
    change mS.appTop.hom ((pullback.snd v (ι R₀ S)).appTop.hom _) = (pullback.snd (m ≫ v) (ι R₀ S)).appTop.hom _
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, h2]
  · intro d
    rw [phi_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, heq,
      Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

end Stage

end ClosedImmersionDescentFG
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_IsClosedImmersion_exists_fg_subalgebra_of_isClosedImmersion_pullback_map.ClosedImmersionDescentFG"

open ClosedImmersionDescentFG in
theorem solution
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {W V : Scheme.{u}} (m : W ⟶ V) (v : V ⟶ Spec (CommRingCat.of A₀)) [IsAffine V]
    [QuasiCompact m] [QuasiSeparated m] [LocallyOfFiniteType m]
    (hA : ∀ mA : pullback (m ≫ v) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
        pullback v (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))),
      mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mA ≫ pullback.snd _ _ = pullback.snd _ _ →
      IsClosedImmersion mA)
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∀ mT : pullback (m ≫ v) (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ⟶
          pullback v (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
        mT ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mT ≫ pullback.snd _ _ = pullback.snd _ _ →
        IsClosedImmersion mT := by
  classical

  let mA : pullback (m ≫ v) (ι A₀ A) ⟶ pullback v (ι A₀ A) :=
    pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
  have hmA1 : mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m := pullback.lift_fst _ _ _
  have hmA2 : mA ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  haveI : IsClosedImmersion mA := hA mA hmA1 hmA2
  haveI : IsAffine (pullback (m ≫ v) (ι A₀ A)) := isAffine_of_isAffineHom mA

  obtain ⟨T₀, hT₀fg, hsT₀, hT₀aff⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback (m ≫ v) s
  haveI := hT₀aff

  have hsurjA : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) (phi (R := ↥T₀) m v)) := by
    obtain ⟨-, -, hiff⟩ := stage (R := ↥T₀) m v A mA hmA1 hmA2
    exact hiff.mp (IsClosedImmersion.isAffine_surjective_of_isAffine mA).2

  obtain ⟨T', hT'fg, -, hsurjT'⟩ :=
    Algebra.TensorProduct.exists_fg_subalgebra_surjective_map_of_surjective_map (R := ↥T₀) (A := A)
      (phi (R := ↥T₀) m v) (phi_finiteType (R := ↥T₀) m v) hsurjA ∅

  have key : ∀ mT : pullback (m ≫ v) (ι A₀ ↥T') ⟶ pullback v (ι A₀ ↥T'),
      mT ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mT ≫ pullback.snd _ _ = pullback.snd _ _ →
      IsClosedImmersion mT := by
    intro mT h1 h2
    obtain ⟨hW, hV, hiff⟩ := stage (R := ↥T₀) m v (↥T') mT h1 h2
    haveI := hW
    haveI := hV
    exact IsClosedImmersion.of_surjective_of_isAffine mT (hiff.mpr hsurjT')
  obtain ⟨s₀, rfl⟩ := hT₀fg
  obtain ⟨t, rfl⟩ := hT'fg
  refine ⟨(Algebra.adjoin (↥(Algebra.adjoin A₀ (↑s₀ : Set A))) (↑t : Set A)).restrictScalars A₀, ?_, ?_, ?_⟩
  · exact ⟨s₀ ∪ t, by rw [Finset.coe_union, Algebra.adjoin_union_eq_adjoin_adjoin]⟩
  · intro x hx
    exact (Algebra.adjoin (↥(Algebra.adjoin A₀ (↑s₀ : Set A))) (↑t : Set A)).algebraMap_mem
      (⟨x, hsT₀ hx⟩ : ↥(Algebra.adjoin A₀ (↑s₀ : Set A)))
  · exact key
end S_AlgebraicGeometry_IsClosedImmersion_exists_fg_subalgebra_of_isClosedImmersion_pullback_map
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.IsClosedImmersion.exists_fg_subalgebra_of_isClosedImmersion_pullback_map
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {W V : Scheme.{u}} (m : W ⟶ V) (v : V ⟶ Spec (CommRingCat.of A₀)) [IsAffine V]
    [QuasiCompact m] [QuasiSeparated m] [LocallyOfFiniteType m]
    (hA : ∀ mA : pullback (m ≫ v) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
        pullback v (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))),
      mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mA ≫ pullback.snd _ _ = pullback.snd _ _ →
      IsClosedImmersion mA)
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∀ mT : pullback (m ≫ v) (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ⟶
          pullback v (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
        mT ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mT ≫ pullback.snd _ _ = pullback.snd _ _ →
        IsClosedImmersion mT := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IsClosedImmersion_exists_fg_subalgebra_of_isClosedImmersion_pullback_map.solution
end
