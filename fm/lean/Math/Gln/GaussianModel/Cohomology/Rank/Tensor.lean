import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.Cohomology.Rank.Product

namespace GaussianCohomology
open RamanujanBound
variable {R S M M' : Type} [Ring R] [Norm R] [Neumann R] [Ring S] [Norm S] [Neumann S] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']

theorem Balanced.isLength (ρ : Rᵐᵒᵖ →+* Module.End S M') : IsLength (R := R) fun M _ _ => moduleLength S (Balanced M ρ) where
  add e i s := moduleLength_eq_add_of_exact (map_exact ρ e) (map_injective ρ i) (map_surjective ρ s)
  le M _ _ := by
    rw [← moduleLength_top]
    refine (moduleLength_mono (B := ⨆ A : {A : Submodule R M // A.FG}, (map ρ A.1.subtype).range) fun z _ =>
      let ⟨A, a, m⟩ := exists_fg ρ z; Submodule.mem_iSup_of_mem ⟨A, a⟩ m).trans ?_
    rw [moduleLength_iSup_of_directed fun A B => ⟨⟨_, A.2.sup B.2⟩, range_mono ρ le_sup_left, range_mono ρ le_sup_right⟩]
    exact iSup_le fun A => le_iSup₂_of_le A.1 A.2 (moduleLength_range_le _)

theorem Balanced.moduleLength_balanced [FinDim S M'] (ρ : Rᵐᵒᵖ →+* Module.End S M') : moduleLength S (Balanced M ρ) = moduleLength S M' * moduleLength R M := by
  rw [moduleLength_congr (self ρ)]; exact (isLength ρ).eq (moduleLength_congr (self ρ) ▸ FinDim.ne_top)

variable {φ : R →+* S} {j : M →ₛₗ[φ] M'}

@[simp] theorem Induced.moduleLength_induced : moduleLength S (Induced φ M) = moduleLength R M := by simp [Balanced.moduleLength_balanced, moduleDim_eq_realDim S S]
@[simp] theorem Induced.realModuleDim_induced : rdim S (Induced φ M) = rdim R M := by simp [rdim]
theorem IsInduced.moduleLength_eq_of_isInduced (h : IsInduced j) : moduleLength S M' = moduleLength R M := (moduleLength_congr h.equiv).symm.trans Induced.moduleLength_induced
theorem IsInduced.realModuleDim_eq_of_isInduced (h : IsInduced j) : rdim S M' = rdim R M := congrArg _ h.moduleLength_eq_of_isInduced

instance [FinDim R M] : FinDim S (Induced φ M) := ⟨Induced.moduleLength_induced.trans_ne FinDim.ne_top⟩

variable {k N : Type} [CommRing k] [Ring N] [Norm N] [Neumann N] [Algebra k R] [Algebra k S] [Algebra k N] (P : Pairing k R S N)

@[simp] theorem Pairing.mlen_tensor_eq_mul : moduleLength N (P.Tensor M M') = moduleLength R M * moduleLength S M' := (Balanced.isLength (P.action M)).eq_of_fg fun A _ => by
  rw [moduleLength_congr (P.swap M A), Balanced.moduleLength_balanced, Induced.moduleLength_induced, mul_comm]
@[simp] theorem Pairing.realModuleDim_tensor : rdim N (P.Tensor M M') = rdim R M * rdim S M' := by simp [rdim]

end GaussianCohomology
