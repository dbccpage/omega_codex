import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.HomotopyEquivalence
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open CategoryTheory CategoryTheory.Limits Rep groupCohomology Finsupp
namespace ArtinGaloisProofs.ShapiroLemmaBarResolutions

variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S)

def barResolutionComparison (n : ℕ) : free k S (Fin n → S) ⟶ (resFunctor S.subtype).obj (free k G (Fin n → G)) :=
  freeLift k S _ fun x => single (fun i => ((x i : S) : G)) (MonoidAlgebra.single (1 : G) (1 : k))

lemma barResolutionComparison_single (n : ℕ) (x : Fin n → S) (s : S) (r : k) :
    (barResolutionComparison (k := k) S n).hom (single x (MonoidAlgebra.single s r)) =
      single (fun i => ((x i : S) : G)) (MonoidAlgebra.single (s : G) r) := by
  simp [barResolutionComparison]

def cmp : barComplex k S ⟶ ((resFunctor S.subtype).mapHomologicalComplex _).obj (barComplex k G) where
  f n := barResolutionComparison S n
  comm' i j h := by
    have h' : j + 1 = i := h
    subst h'
    simp only [Functor.mapHomologicalComplex_obj_d]
    simp only [ChainComplex.of.d, dite_true, eqToHom_refl, Category.id_comp]
    refine free_ext k S _ _ _ fun x => ?_
    show (barComplex.d k G j).hom ((barResolutionComparison S (j+1)).hom (single x (MonoidAlgebra.single 1 1))) =
      (barResolutionComparison S j).hom ((barComplex.d k S j).hom (single x (MonoidAlgebra.single 1 1)))
    rw [barResolutionComparison_single, barComplex.d_single, map_add, map_sum, barResolutionComparison_single, OneMemClass.coe_one, barComplex.d_single]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [barResolutionComparison_single, OneMemClass.coe_one]
    congr 1
    exact .symm <| Fin.comp_contractNth (· * ·) (· * ·) (f := fun s : S => (s : G)) (fun _ _ => rfl) _ _

abbrev resBar : ProjectiveResolution ((resFunctor S.subtype).obj (Rep.trivial k G k)) :=
  (resFunctor S.subtype).mapProjectiveResolution (barResolution k G)

lemma π_single (H : Type) [Group H] (x : Fin 0 → H) :
    ((barResolution k H).π.f 0).hom (single x (MonoidAlgebra.single 1 1)) = (1 : k) := by
  show (standardComplex.ε k H).hom ((diagonalSuccIsoFree k H 0).inv.hom (single x (MonoidAlgebra.single 1 1))) = 1
  obtain ⟨y, e⟩ : ∃ y, (diagonalSuccIsoFree k H 0).inv.hom (single x (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single y 1 := by
    simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    have step1 : (Hom.hom (leftRegularTensorTrivialIsoFree k H (Fin 0 → H)).inv)
        (single x (.single 1 1)) = MonoidAlgebra.single (1 : H) (1 : k) ⊗ₜ[k] MonoidAlgebra.single x (1 : k) :=
      Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x 1 1
    rw [step1]
    simp only [mkIso_inv, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
      LinearEquiv.refl_symm, ConcreteCategory.hom_ofHom, Action.tensorObj_V, Action.trivial_V,
      Functor.mapIso_inv, tensor_V, tensor_ρ, Iso.symm_inv, Functor.Monoidal.μIso_hom, μ_hom,
      MonoidalCategory.tensorIso_inv, Representation.linearizeTrivialIso, hom_tensorHom,
      Representation.IntertwiningMap.tensor_apply, Representation.Equiv.coe_toIntertwiningMap,
      Representation.Equiv.mk_apply, LinearEquiv.refl_apply]
    have key₁ := Representation.linearizeMap_single (k := k)
      (Action.diagonalSuccIsoTensorTrivial H 0).inv ((1 : H), x) ((1 : k) * 1)
    have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
      (X := Action.leftRegular H) (Y := Action.trivial H (Fin 0 → H)) (1 : H) x 1 1
    exact ⟨_, ((congrArg (fun z => (Representation.linearizeMap
      (Action.diagonalSuccIsoTensorTrivial H 0).inv) z) key₂).trans key₁).trans (by rw [one_mul])⟩
  rw [e]
  simp [standardComplex.ε]

lemma cmp_π : (cmp S : (barResolution k S).complex ⟶ (resBar (k := k) S).complex) ≫ (resBar S).π =
    (barResolution k S).π ≫ (ChainComplex.single₀ _).map (𝟙 (Rep.trivial k S k)) := by
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  refine HomologicalComplex.to_single_hom_ext (free_ext k S _ _ _ fun x => ?_)
  show ((barResolution k G).π.f 0).hom ((barResolutionComparison S 0).hom (single x (MonoidAlgebra.single 1 1))) =
    ((barResolution k S).π.f 0).hom (single x (MonoidAlgebra.single 1 1))
  rw [barResolutionComparison_single, OneMemClass.coe_one, π_single, π_single]

def barComparisonHomotopyEquiv₂ : HomotopyEquiv (barResolution k S).complex (resBar (k := k) S).complex :=
  let e := ProjectiveResolution.homotopyEquiv (barResolution k S) (resBar (k := k) S)
  let h : Homotopy (cmp S) e.hom := ProjectiveResolution.liftHomotopy (P := barResolution k S) (Q := resBar (k := k) S)
    (𝟙 _) _ _ (cmp_π S) (ProjectiveResolution.lift_commutes _ _ _)
  { hom := cmp S
    inv := e.inv
    homotopyHomInvId := (h.compRight e.inv).trans e.homotopyHomInvId
    homotopyInvHomId := (h.compLeft e.inv).trans e.homotopyInvHomId }

def ev1 : res S.subtype (coind S.subtype A) ⟶ A :=
  (resCoindHomEquiv.{0} S.subtype (coind S.subtype A) A).symm (𝟙 _)

lemma evalAtOne_apply (ψ : coind S.subtype A) : (ev1 S A).hom ψ = ψ.1 1 := rfl

def shapiroCochainHomotopyEquiv : HomotopyEquiv (inhomogeneousCochains (coind S.subtype A)) (inhomogeneousCochains A) :=
  (HomotopyEquiv.ofIso (inhomogeneousCochainsIso (coind S.subtype A) ≪≫
    (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).symm)).trans
  ((ArtinGaloisProofs.ShapiroCochainLevel.homotopyEquivUnop ((((linearYoneda k (Rep k S)).obj A).rightOp).mapHomotopyEquiv (barComparisonHomotopyEquiv₂ S))).trans
    (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A).symm))

lemma shapiroCochainHomotopyEquiv_hom : (shapiroCochainHomotopyEquiv S A).hom = cochainsMap S.subtype (ev1 S A) := by
  ext i c x
  show ((((freeLiftLEquiv k G (Fin i → G) (coind S.subtype A)).symm c).hom
      ((barResolutionComparison S i).hom (single x (MonoidAlgebra.single 1 1))) : coind S.subtype A).1 1) =
    (c fun j => (x j : G) : coind S.subtype A).1 1
  rw [barResolutionComparison_single]
  simp [homEquiv]

attribute [irreducible] shapiroCochainHomotopyEquiv

end ArtinGaloisProofs.ShapiroLemmaBarResolutions
