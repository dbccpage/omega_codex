import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeFiltration.Exhaustive
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace BlkA4

open Polynomial StableImageTrace

theorem psi_iterate_mem_filtration {R : Type} [CommRing R] {Y : Finset R} {Q : ℕ} [NeZero Q]
    (D : PsiSemilinearData.Dat (A0 R Y) Q) (hQ : 2 ≤ Q) (C a0 : ℕ)
    (hC : ∀ N, ∀ x ∈ PoleOrderFiltrationStep R Y N, PsiSemilinearData.psi D x ∈ PoleOrderFiltrationStep R Y (N / Q + C)) (N : ℕ) (hN : a0 + 2 * C ≤ N)
    (m : ℕ) (hm : 1 ≤ m) (x : A0 R Y) (hx : x ∈ PoleOrderFiltrationStep R Y (N + a0)) :
    (PsiSemilinearData.psi D)^[m] x ∈ PoleOrderFiltrationStep R Y N := by
  have hd : ∀ L, L / Q ≤ L / 2 := fun L => Nat.div_le_div_left hQ two_pos
  have stay : ∀ j, ∀ z ∈ PoleOrderFiltrationStep R Y N, (PsiSemilinearData.psi D)^[j] z ∈ PoleOrderFiltrationStep R Y N := by
    intro j
    induction j with
    | zero => exact fun z hz => hz
    | succ j ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      refine FiltrationMulBasic.fn_mono' ?_ (hC _ _ (ih z hz))
      have := hd N
      omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Function.iterate_succ_apply]
  refine stay j _ (FiltrationMulBasic.fn_mono' ?_ (hC _ _ hx))
  have := hd (N + a0)
  omega

theorem tr_sub {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Subsingleton M]
    (P : Submodule R M) (T : Module.End R M) (h : ∀ x ∈ P, T x ∈ P) :
    LinearMap.trace R P (T.restrict h) = 0 := by
  have e : T.restrict h = 0 := LinearMap.ext fun x => Subtype.ext (Subsingleton.elim _ _)
  rw [e, map_zero]

end BlkA4
end G
end PadicSections
