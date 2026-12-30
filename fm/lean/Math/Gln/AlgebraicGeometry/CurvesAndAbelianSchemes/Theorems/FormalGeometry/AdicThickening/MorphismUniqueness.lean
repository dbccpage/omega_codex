import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.AdicThickening
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.AdicThickenings.IsomorphismCriterion
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isClosedImmersion_iff_comp_eq_of_isSeparated

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {H S T : Scheme.{u}} (q : H ⟶ S) [IsSeparated q] (t : T ⟶ S) (u v : T ⟶ H) (hu : u ≫ q = t) (hv : v ≫ q = t) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ T), IsClosedImmersion j ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T), ψ ≫ u = ψ ≫ v ↔ ∃ ψ' : T' ⟶ Z, ψ' ≫ j = ψ := by
  refine ⟨pullback (pullback.lift u v (hu.trans hv.symm)) (pullback.diagonal q),
    pullback.fst (pullback.lift u v (hu.trans hv.symm)) (pullback.diagonal q), inferInstance, fun ψ => ⟨fun h => ?_, fun ⟨ψ', hψ'⟩ => ?_⟩⟩
  · refine ⟨pullback.lift ψ (ψ ≫ u) ?_, pullback.lift_fst _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id, h]
  · have hc := pullback.condition (f := pullback.lift u v (hu.trans hv.symm)) (g := pullback.diagonal q)
    have h1 := congrArg (fun φ => φ ≫ pullback.fst q q) hc
    have h2 := congrArg (fun φ => φ ≫ pullback.snd q q) hc
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd,
      Category.comp_id] at h1 h2
    rw [← hψ', Category.assoc, Category.assoc, h1, h2]
end S_AlgebraicGeometry_exists_isClosedImmersion_iff_comp_eq_of_isSeparated
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isClosedImmersion_iff_comp_eq_of_isSeparated
    {H S T : Scheme.{u}} (q : H ⟶ S) [IsSeparated q] (t : T ⟶ S) (u v : T ⟶ H) (hu : u ≫ q = t) (hv : v ≫ q = t) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ T), IsClosedImmersion j ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T), ψ ≫ u = ψ ≫ v ↔ ∃ ψ' : T' ⟶ Z, ψ' ≫ j = ψ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isClosedImmersion_iff_comp_eq_of_isSeparated.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_eq_of_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AdicThickeningPullback

theorem isPullback_adicThickening {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (I : Ideal R) (n : ℕ) :
    IsPullback (adicThickeningι f I n) (adicThickeningToBase f I n) f (adicThickeningBase I n) :=
  IsPullback.of_hasPullback f (adicThickeningBase I n)

end AdicThickeningPullback

open AdicThickeningPullback in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (N : ℕ) (ιX : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hιX : IsClosedImmersion ιX)
    (hιXf : ιX ≫ ProjSpace.π R N = f)
    (N' : ℕ) (ιY : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) R)) (hιY : IsClosedImmersion ιY)
    (hιYg : ιY ≫ ProjSpace.π R N' = g)
    (ψ ψ' : X ⟶ Y) (hψ : ψ ≫ g = f) (hψ' : ψ' ≫ g = f)
    (h : ∀ n : ℕ, adicThickeningι f I n ≫ ψ = adicThickeningι f I n ≫ ψ') :
    ψ = ψ' := by
  haveI := hιX
  haveI := hιY
  haveI : IsSeparated g := by rw [← hιYg]; infer_instance

  obtain ⟨E, j, hj, hE⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_iff_comp_eq_of_isSeparated g f ψ ψ' hψ hψ'
  haveI := hj

  have hs : ∀ n : ℕ, ∃ s : adicThickening f I n ⟶ E, s ≫ j = adicThickeningι f I n :=
    fun n => (hE (adicThickeningι f I n)).mp (h n)
  choose s hs using hs

  have hPX : ∀ n : ℕ, IsPullback (adicThickeningι f I n) (adicThickeningToBase f I n) f (adicThickeningBase I n) :=
    fun n => isPullback_adicThickening f I n
  have hPE : ∀ n : ℕ, IsPullback (adicThickeningι (j ≫ f) I n) (adicThickeningToBase (j ≫ f) I n) (j ≫ f)
      (adicThickeningBase I n) :=
    fun n => isPullback_adicThickening (j ≫ f) I n

  have hw : ∀ n : ℕ, (adicThickeningι (j ≫ f) I n ≫ j) ≫ f =
      adicThickeningToBase (j ≫ f) I n ≫ adicThickeningBase I n := fun n => by
    rw [Category.assoc]; exact (hPE n).w
  let jn : ∀ n : ℕ, adicThickening (j ≫ f) I n ⟶ adicThickening f I n := fun n =>
    (hPX n).lift (adicThickeningι (j ≫ f) I n ≫ j) (adicThickeningToBase (j ≫ f) I n) (hw n)
  have hjn : ∀ n : ℕ, jn n ≫ adicThickeningι f I n = adicThickeningι (j ≫ f) I n ≫ j := fun n =>
    (hPX n).lift_fst _ _ _
  have hjn' : ∀ n : ℕ, jn n ≫ adicThickeningToBase f I n = adicThickeningToBase (j ≫ f) I n := fun n =>
    (hPX n).lift_snd _ _ _

  have hiso : ∀ n : ℕ, IsIso (jn n) := fun n => by
    haveI : Mono (jn n) := mono_of_mono_fac (hjn n)
    have hσw : s n ≫ (j ≫ f) = adicThickeningToBase f I n ≫ adicThickeningBase I n := by
      rw [← Category.assoc, hs, (hPX n).w]
    let σ : adicThickening f I n ⟶ adicThickening (j ≫ f) I n :=
      (hPE n).lift (s n) (adicThickeningToBase f I n) hσw
    have hσ₁ : σ ≫ adicThickeningι (j ≫ f) I n = s n := (hPE n).lift_fst _ _ _
    have hσ₂ : σ ≫ adicThickeningToBase (j ≫ f) I n = adicThickeningToBase f I n := (hPE n).lift_snd _ _ _
    have hsec : σ ≫ jn n = 𝟙 _ := by
      apply (hPX n).hom_ext
      · rw [Category.assoc, hjn, ← Category.assoc, hσ₁, hs, Category.id_comp]
      · rw [Category.assoc, hjn', hσ₂, Category.id_comp]
    haveI : IsSplitEpi (jn n) := IsSplitEpi.mk' ⟨σ, hsec⟩
    exact isIso_of_mono_of_isSplitEpi (jn n)

  haveI : IsIso j :=
    AlgebraicGeometry.isIso_of_forall_isIso_adicThickening_of_isAdicComplete_of_isClosedImmersion_proj
      I (j ≫ f) f N (j ≫ ιX) inferInstance (by rw [Category.assoc, hιXf]) N ιX hιX hιXf j rfl jn hjn hjn' hiso

  have hEq : j ≫ ψ = j ≫ ψ' := (hE j).mpr ⟨𝟙 E, Category.id_comp j⟩
  exact (cancel_epi j).mp hEq
end S_AlgebraicGeometry_eq_of_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.eq_of_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (N : ℕ) (ιX : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hιX : IsClosedImmersion ιX)
    (hιXf : ιX ≫ ProjSpace.π R N = f)
    (N' : ℕ) (ιY : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) R)) (hιY : IsClosedImmersion ιY)
    (hιYg : ιY ≫ ProjSpace.π R N' = g)
    (ψ ψ' : X ⟶ Y) (hψ : ψ ≫ g = f) (hψ' : ψ' ≫ g = f)
    (h : ∀ n : ℕ, adicThickeningι f I n ≫ ψ = adicThickeningι f I n ≫ ψ') :
    ψ = ψ' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_eq_of_forall_adicThickening_comp_eq_of_isAdicComplete_of_isClosedImmersion_proj.solution
end
