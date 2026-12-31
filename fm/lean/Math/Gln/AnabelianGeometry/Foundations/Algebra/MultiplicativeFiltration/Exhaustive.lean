import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.FiltrationStability

noncomputable section

namespace PadicSections
namespace G
namespace FiltrationMulBasic

open Polynomial PadicSections.G.StableImageTrace PadicSections.G.PsiOnFractions

variable {R : Type} [CommRing R] {Y : Finset R}

theorem phi_mul (m n : ℕ) (g h : R[X]) : Phi Y m g * Phi Y n h = Phi Y (m + n) (g * h) := by
  rw [phi_apply, phi_apply, phi_apply, map_mul, pow_add]; ring

theorem fn_mul {m n : ℕ} {x y : A0 R Y} (hx : x ∈ PoleOrderFiltrationStep R Y m) (hy : y ∈ PoleOrderFiltrationStep R Y n) :
    x * y ∈ PoleOrderFiltrationStep R Y (m + n) := by
  obtain ⟨g, hg, rfl⟩ := exists_of_mem_fn m x hx
  obtain ⟨h, hh, rfl⟩ := exists_of_mem_fn n y hy
  rw [phi_mul]
  apply mem_fn_of
  refine (natDegree_mul_le).trans ?_
  simp only [PoleFiltrationDimension] at hg hh ⊢
  nlinarith

theorem fn_mono' {m n : ℕ} (h : m ≤ n) : PoleOrderFiltrationStep R Y m ≤ PoleOrderFiltrationStep R Y n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact fn_mono m j

theorem exists_mem_filtration_FN (z : A0 R Y) : ∃ N, z ∈ PoleOrderFiltrationStep R Y N := by
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj (VanishingPolyWithZero Y) z
  have hz' : z = Phi Y n a := by
    rw [phi_apply, ← hz, mul_assoc, ← mul_pow, e_mul_w, one_pow, mul_one]
  refine ⟨n + a.natDegree, ?_⟩
  rw [hz', phi_shift n a.natDegree]
  apply mem_fn_of
  refine (natDegree_mul_le).trans ?_
  have h1 : (VanishingPolyWithZero Y ^ a.natDegree).natDegree ≤ a.natDegree * (Y.card + 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_Ep_le_card_add_one Y))
  simp only [PoleFiltrationDimension]
  nlinarith

end FiltrationMulBasic
end G
end PadicSections
