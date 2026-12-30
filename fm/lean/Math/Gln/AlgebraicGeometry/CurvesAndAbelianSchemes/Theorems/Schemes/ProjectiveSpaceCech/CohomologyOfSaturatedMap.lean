import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.CechTwist
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.CechGradedModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.SectionMapInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.CohomologyOfCochainIsomorphism
section
namespace FermatProofs.S_ProjSpaceCech_GradedModule_Hom_secMap_bijective_of_saturated

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "GradedModule GradedModule.monMul GradedModule.monMul_add_apply GradedModule.monMul_single GradedModule.Frac GradedModule.sec GradedModule.sec.mk GradedModule.sec_mk_eq GradedModule.Hom GradedModule.Hom.secMap GradedModule.Hom.secMap_injective"
p2m_open "ProjSpaceCech"

section SecMapSat

variable {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : GradedModule R n}

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "monMul monMul_add_apply monMul_single Frac sec sec.mk sec_mk_eq Hom Hom.secMap mk xMul grade Hom.secMap_injective" namespace Hom p2m_export "ProjSpaceCech.GradedModule.Hom" "secMap mem_grade mk toLinearMap secMap_injective" end GradedModule.Hom
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Hom" in
theorem GradedModule.Hom.secMap_mk (φ : GradedModule.Hom D₁ D₂) (I : Finset (Fin (n + 1)))
    (x : GradedModule.Frac D₁ I) :
    GradedModule.Hom.secMap φ I (GradedModule.sec.mk D₁ I x)
      = GradedModule.sec.mk D₂ I ⟨x.denExp, x.hden, φ.toLinearMap x.num, φ.mem_grade _ _ x.hnum⟩ := rfl

p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Hom" in

theorem GradedModule.Hom.secMap_surjective_of_saturated (φ : GradedModule.Hom D₁ D₂)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Function.Surjective (GradedModule.Hom.secMap φ I) := by
  classical
  obtain ⟨j, hj⟩ := hI
  intro q
  obtain ⟨⟨a, ha, m, hm⟩, rfl⟩ := Quotient.exists_rep q
  obtain ⟨k, m', hm', hφ⟩ := hsat j _ m hm
  let b : Fin (n + 1) → ℕ := a + Pi.single j k
  have hb : ∀ l, b l = a l + (Pi.single j k : Fin (n + 1) → ℕ) l := fun l => rfl
  have ha' : ∀ l ∉ I, b l = 0 := fun l hl => by
    have hlj : l ≠ j := fun h => hl (h ▸ hj)
    rw [hb, ha l hl, Pi.single_eq_of_ne hlj, add_zero]
  have hsum : (∑ l, (b l : ℤ)) = (∑ l, (a l : ℤ)) + k := by
    simp only [hb, Nat.cast_add, Finset.sum_add_distrib, add_right_inj]
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, Nat.cast_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
  refine ⟨GradedModule.sec.mk D₁ I ⟨b, ha', m', by rw [hsum]; exact hm'⟩, ?_⟩
  rw [GradedModule.Hom.secMap_mk]
  refine (GradedModule.sec_mk_eq D₂ I).mpr ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul D₂ (0 + a) (φ.toLinearMap m') = GradedModule.monMul D₂ (0 + b) m
  rw [zero_add, zero_add, hφ, show b = a + Pi.single j k from rfl, GradedModule.monMul_add_apply,
    GradedModule.monMul_single]

p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Hom" in

theorem GradedModule.Hom.secMap_bijective_of_saturated' (φ : GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Function.Bijective (GradedModule.Hom.secMap φ I) :=
  ⟨GradedModule.Hom.secMap_injective φ hinj I, GradedModule.Hom.secMap_surjective_of_saturated φ hsat I hI⟩

end SecMapSat

end ProjSpaceCech

theorem solution {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.secMap φ I) :=
  ProjSpaceCech.GradedModule.Hom.secMap_bijective_of_saturated' φ hinj hsat I hI

end
end S_ProjSpaceCech_GradedModule_Hom_secMap_bijective_of_saturated
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.Hom.secMap_bijective_of_saturated {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.secMap φ I) := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_GradedModule_Hom_secMap_bijective_of_saturated.solution
end
section
namespace FermatProofs.S_ProjSpaceCech_GradedModule_Hom_cochainMap_bijective_of_saturated

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Idx Idx.img Idx.card_img GradedModule GradedModule.Hom GradedModule.Hom.secMap GradedModule.Hom.cochainMap GradedModule.Hom.secMap_bijective_of_saturated"
p2m_open "ProjSpaceCech"

section CochainSat

variable {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : GradedModule R n}

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "Hom Hom.secMap Hom.cochainMap xMul grade Hom.secMap_bijective_of_saturated" namespace Hom p2m_export "ProjSpaceCech.GradedModule.Hom" "secMap cochainMap toLinearMap secMap_bijective_of_saturated" end GradedModule.Hom
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Hom" in

theorem GradedModule.Hom.cochainMap_bijective_of_saturated' (φ : GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (GradedModule.Hom.cochainMap φ i) := by
  have hb : ∀ s : Idx n i, Function.Bijective (GradedModule.Hom.secMap φ (Idx.img n s)) := fun s =>
    GradedModule.Hom.secMap_bijective_of_saturated φ hinj hsat _
      (by rw [← Finset.card_pos, Idx.card_img]; exact Nat.succ_pos i)
  constructor
  · intro f g h
    funext s
    exact (hb s).1 (congrFun h s)
  · intro g
    choose f hf using fun s => (hb s).2 (g s)
    exact ⟨f, funext hf⟩

end CochainSat

end ProjSpaceCech

theorem solution {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.cochainMap φ i) :=
  ProjSpaceCech.GradedModule.Hom.cochainMap_bijective_of_saturated' φ hinj hsat i

end
end S_ProjSpaceCech_GradedModule_Hom_cochainMap_bijective_of_saturated
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.Hom.cochainMap_bijective_of_saturated {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.cochainMap φ i) := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_GradedModule_Hom_cochainMap_bijective_of_saturated.solution
end
section
namespace FermatProofs.S_ProjSpaceCech_GradedModule_Hom_HMap_bijective_of_saturated

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "GradedModule GradedModule.Hom GradedModule.Hom.HMap GradedModule.Hom.cochainMap_bijective_of_saturated GradedModule.cohomologyMap_bijective_of_cochainMap_bijective"
p2m_open "ProjSpaceCech"

section HMapSat

variable {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : GradedModule R n}

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "Hom Hom.HMap xMul grade Hom.cochainMap_bijective_of_saturated cohomologyMap_bijective_of_cochainMap_bijective" namespace Hom p2m_export "ProjSpaceCech.GradedModule.Hom" "HMap toLinearMap cochainMap_bijective_of_saturated" end GradedModule.Hom
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Hom" in

theorem GradedModule.Hom.bijective_cohomologyMap_of_saturated (φ : GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (GradedModule.Hom.HMap φ i) :=
  GradedModule.cohomologyMap_bijective_of_cochainMap_bijective φ
    (GradedModule.Hom.cochainMap_bijective_of_saturated φ hinj hsat) i

end HMapSat

end ProjSpaceCech

theorem solution {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.HMap φ i) :=
  ProjSpaceCech.GradedModule.Hom.bijective_cohomologyMap_of_saturated φ hinj hsat i

end
end S_ProjSpaceCech_GradedModule_Hom_HMap_bijective_of_saturated
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.Hom.cohomologyMap_bijective_of_saturated {R : Type u} [CommRing R] {n : ℕ} {D₁ D₂ : ProjSpaceCech.GradedModule R n} (φ : ProjSpaceCech.GradedModule.Hom D₁ D₂)
    (hinj : Function.Injective φ.toLinearMap)
    (hsat : ∀ (j : Fin (n + 1)) (e : ℤ), ∀ m ∈ D₂.grade e,
      ∃ k : ℕ, ∃ m' ∈ D₁.grade (e + k), φ.toLinearMap m' = (D₂.xMul j ^ k) m) (i : ℕ) :
    Function.Bijective (ProjSpaceCech.GradedModule.Hom.HMap φ i) := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_GradedModule_Hom_HMap_bijective_of_saturated.solution
end
