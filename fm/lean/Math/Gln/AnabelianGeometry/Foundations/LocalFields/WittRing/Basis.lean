import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.RootOfUnityRing

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

theorem algebraMap_padicInt_padicAlgCl_apply (x : ℤ_[p]) :
    algebraMap ℤ_[p] (PadicAlgCl p) x = ((x : ℚ_[p]) : PadicAlgCl p) := rfl

theorem adjoin_toSubring_eq_padicIntAdjoin (ζ : PadicAlgCl p) :
    (Algebra.adjoin ℤ_[p] {ζ}).toSubring = PadicIntAdjoin ζ := by
  rw [Algebra.adjoin_eq_ring_closure, PadicIntAdjoin, Set.image_univ]
  rfl

theorem fg_adjoin_padicInt_of_pow_eq_one (ζ : PadicAlgCl p) (N : ℕ) (hN : 0 < N) (hζ : ζ ^ N = 1) :
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ_[p] {ζ})).FG := by
  apply IsIntegral.fg_adjoin_singleton
  exact IsIntegral.of_pow hN (by rw [hζ]; exact isIntegral_one)

def PadicSubringSubmodule (R : Subring (PadicAlgCl p)) (hR : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ R) :
    Submodule ℤ_[p] (PadicAlgCl p) where
  carrier := R
  add_mem' := R.add_mem
  zero_mem' := R.zero_mem
  smul_mem' c x hx := by
    rw [Algebra.smul_def]
    exact R.mul_mem (hR c) hx

instance padicAlgClIsTorsionFree : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · left
      rw [algebraMap_padicInt_padicAlgCl_apply] at h
      have h2 : (r : ℚ_[p]) = 0 := (map_eq_zero_iff _ (algebraMap ℚ_[p] (PadicAlgCl p)).injective).mp h
      exact PadicInt.coe_eq_zero.mp h2
    · exact Or.inr h

theorem exists_padicInt_basis_of_pow_eq_one (ζ : PadicAlgCl p) (N : ℕ) (hN : 0 < N) (hζ : ζ ^ N = 1)
    (R : Subring (PadicAlgCl p)) (hR : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ R)
    (hle : R ≤ PadicIntAdjoin ζ) :
    ∃ (f : ℕ) (b : Fin f → R), ∀ x : R,
      ∃! a : Fin f → ℤ_[p], (x : PadicAlgCl p) = ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p) := by
  set M := PadicSubringSubmodule R hR
  set A := Subalgebra.toSubmodule (Algebra.adjoin ℤ_[p] {ζ})
  have hMA : M ≤ A := by
    intro x hx
    have h1 : x ∈ PadicIntAdjoin ζ := hle hx
    rw [← adjoin_toSubring_eq_padicIntAdjoin] at h1
    exact h1
  have : IsNoetherian ℤ_[p] A := isNoetherian_of_fg_of_noetherian _ (fg_adjoin_padicInt_of_pow_eq_one ζ N hN hζ)
  have : Module.Finite ℤ_[p] M :=
    Module.Finite.of_injective (Submodule.inclusion hMA) (Submodule.inclusion_injective hMA)
  have : Module.IsTorsionFree ℤ_[p] M :=
    Function.Injective.moduleIsTorsionFree (fun y : M => (y : PadicAlgCl p)) Subtype.val_injective
      (fun _ _ => rfl)
  have : Module.Free ℤ_[p] M := Module.free_of_finite_type_torsion_free'
  let bs := (Module.Free.chooseBasis ℤ_[p] M).reindex (Fintype.equivFin _)
  have hcoe : ∀ a : Fin _ → ℤ_[p], ((∑ i, a i • bs i : M) : PadicAlgCl p) =
      ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * ((bs i : M) : PadicAlgCl p) := by
    intro a
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, algebraMap_padicInt_padicAlgCl_apply]
  refine ⟨_, fun i => ⟨((bs i : M) : PadicAlgCl p), (bs i).2⟩, fun x => ?_⟩
  let y : M := ⟨x, x.2⟩
  refine ⟨bs.equivFun y, ?_, ?_⟩
  · show (x : PadicAlgCl p) = _
    rw [← hcoe, bs.sum_equivFun y]
  · intro a ha
    have : y = ∑ i, a i • bs i := Subtype.ext (by rw [hcoe]; exact ha)
    rw [this, ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

end Hzk
end G
end PadicSections
