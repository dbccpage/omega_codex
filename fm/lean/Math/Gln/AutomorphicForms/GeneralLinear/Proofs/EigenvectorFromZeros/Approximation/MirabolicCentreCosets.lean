import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.ColumnLemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicCentreCosets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.GluingUnipotentInvariance

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_inv → MirabolicWeakApproximation → AutomorphicGluingAgreement := by
  intro _ cmp inv wapP k _ _ m X Φ' hB AB hI hL hO g hg
  have C := cmp k (m + 1)
  have I := inv k m X hB
  obtain ⟨γ, hZ, hC⟩ := wapP k m X.S X.M g hg
  obtain ⟨κ, i3, f3⟩ := C.ex 1 (fun u => if u ∈ X.S then gv u (rat γ * g) else 1) (by
    filter_upwards [X.S.finite_toSet.compl_mem_cofinite] with u hu
    rw [if_neg (by simpa using hu)]; exact one_mem _)
  have n : Near X.S 0 X.M κ := ⟨by rw [i3, Units.val_one, sub_self, norm_zero], fun u hu => by rw [f3, if_neg (by simpa using hu)], fun u => by
    by_cases hu : u ∈ X.S
    · rw [f3, if_pos hu]; exact hC u hu
    · rw [f3, if_neg hu]; exact ⟨one_mem _, fun a b => by simp⟩⟩
  have n' : Near Set.univ 0 X.M κ := ⟨n.1, fun u hu => absurd (Set.mem_univ u) hu, n.2.2⟩
  have zi : HasLastRowZeroOffDiagonal (glInfiniteComponent (rat γ)) := fun c hc => by rw [infiniteComponent_rational_entry, hZ c hc, map_zero, map_zero]
  have zv : ∀ u, HasLastRowZeroOffDiagonal (gv u (rat γ)) := fun u c hc => by rw [localComponent_rational_entry, hZ c hc, map_zero, map_zero]
  have hy : rat γ * g * κ⁻¹ ∈ Y1 X.S := by
    refine ⟨?_, fun u hu => ?_⟩
    · rw [map_mul, map_mul, map_inv, i3, inv_one, mul_one]; exact centreMirabolic_mul₂ zi hg.1
    · rw [map_mul, map_inv, f3, if_pos hu, mul_inv_cancel]
  have e : rat γ * g = rat γ * g * κ⁻¹ * κ := (inv_mul_cancel_right _ _).symm
  calc Φ' g = Φ' (rat γ * g) := (hI γ g fun a _ h => absurd a.isLt (by omega)).symm
    _ = Φ' (rat γ * g * κ⁻¹) := by rw [e, hL κ _ n', inv_mul_cancel_right]
    _ = X.B (rat γ * g * κ⁻¹) := hO _ hy.2
    _ = X.A (rat γ * g * κ⁻¹) := (AB _ hy).symm
    _ = X.A (rat γ * g * κ⁻¹ * κ) := ((I.2 _ κ n).1 (by rw [f3, if_pos hB.mem, map_mul]; exact centreMirabolic_mul₂ (zv _) (hg.2 _ hB.mem))).symm
    _ = X.A g := by rw [← e, (I.1 _ _).1]

end GeneralLinearForms.Proofs₂.MirabolicCentreCosets
