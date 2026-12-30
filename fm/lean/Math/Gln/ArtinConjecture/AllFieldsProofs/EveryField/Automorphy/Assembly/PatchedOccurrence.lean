import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory
open ArtinSoluble ArtinSoluble.L

namespace OccurringLiftPresence

variable {F : Type} [CommRing F] {C : ArtinAllFields.OperatorCalculus.Cx F}

theorem homologyMap_smul (r : F) (f : C ⟶ C) (n : ℤ) :
    HomologicalComplex.homologyMap (r • f) n = r • HomologicalComplex.homologyMap f n :=
  ShortComplex.homologyMap_smul ((HomologicalComplex.shortComplexFunctor (ModuleCat F) _ n).map f) r

theorem lift_eigen {κ : Type} (a : κ → End C) (t : κ → F) (n : ℤ) (h : C.homology n)
    (e : ∀ i, (HomologicalComplex.homologyMap (a i) n).hom h = t i • h) (T : FreeAlgebra F κ) :
    (HomologicalComplex.homologyMap (FreeAlgebra.lift F a T) n).hom h = FreeAlgebra.lift F t T • h := by
  induction T using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rw [End.one_def, homologyMap_smul, HomologicalComplex.homologyMap_id]
    simp
  | grade1 i => simpa using e i
  | mul u v hu hv =>
    rw [map_mul, map_mul, End.mul_def, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hv,
      map_smul, hu, smul_smul, mul_comm]
  | add u v hu hv =>
    rw [map_add, map_add, HomologicalComplex.homologyMap_add, ModuleCat.hom_add, LinearMap.add_apply, hu, hv, add_smul]

theorem not_absent {K : Type} [Field K] {C : ArtinAllFields.OperatorCalculus.Cx K} {κ : Type} (n : ℤ) (h : C.homology n) (hne : h ≠ 0)
    (a : κ → End C) (t : κ → K) (e : ∀ i, (HomologicalComplex.homologyMap (a i) n).hom h = t i • h) :
    ¬ Absent C (FreeAlgebra.lift K a) (FreeAlgebra.lift K t) := fun habs => by
  obtain ⟨T, hT, h0⟩ := habs n
  have q := lift_eigen a t n h e T
  rw [h0, ModuleCat.hom_zero, LinearMap.zero_apply] at q
  exact hne ((smul_eq_zero.mp q.symm).resolve_left hT)

end OccurringLiftPresence

theorem occurringLiftIsPresent_holds : OccurringLiftIsPresent := by
  intro p _ D 𝔫 V S δ ρ η L 𝒱' hocc habs
  obtain ⟨n, h, hne, hh⟩ := hocc
  delta AbsentP patched heckeP tower θx at habs
  have q := OccurringLiftPresence.not_absent n h hne _ _ (fun i : FixedTameHeckeIndex S => hh (D.K.prime (Place.ofQ p i.1.1)) i.1.2 i.2)
  with_reducible exact absurd habs q

end ArtinAllFieldsProofs.EfAuto
