import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.ValuationRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Dual
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.PoleSeparation
open ArtinSoluble.L.Op (Witt)

variable {p : ℕ} [hp : Fact p.Prime]

theorem witt_closed : IsClosed ((Witt p : Subring ℂ_[p]) : Set ℂ_[p]) := ArtinSoluble.Z.WittSubring.isClosed

theorem norm_le_one {x : ℂ_[p]} (h : x ∈ Witt p) : ‖x‖ ≤ 1 := by
  have := ArtinSoluble.L.Op.Ker.witt_le h
  simpa [ArtinSoluble.C.Rec.padicComplexIntegers₄] using this

theorem norm_le_p {x : ℂ_[p]} (h : x ∈ Witt p) (l : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : ℂ_[p])‖ := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have m : x / p ∈ Witt p := ArtinSoluble.L.Fam.IsClosedDiscreteValuationRing.dvd_small (R := Witt p) (S := {x | ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1}) rfl
    (p : Witt p) (by simpa using p0) dvd_rfl (fun y ⟨n, hn, e⟩ => .inr ⟨n, (Nat.coprime_comm.1
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn)), ⟨0, Subtype.ext (by simp [e])⟩⟩) h l
  have := norm_le_one m
  rw [norm_div] at this
  exact (div_le_one (norm_pos_iff.2 p0)).1 this

theorem isUnit_of_norm (x : Witt p) (h : ‖(x : ℂ_[p])‖ = 1) : IsUnit x := by
  have : CompleteSpace (Witt p) := witt_closed.completeSpace_coe
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (ArtinSoluble.C.Rec.tendsto_pow_factorial h)).eventually_lt_const
    one_pos).exists
  have u := isUnit_one_sub_of_norm_lt_one (x := 1 - x ^ n.factorial) (by
    rw [← norm_neg]; simpa using hn)
  rw [sub_sub_cancel, isUnit_pow_iff n.factorial_ne_zero] at u
  exact u

theorem norm_of_isUnit {x : Witt p} (h : IsUnit x) : ‖(x : ℂ_[p])‖ = 1 := by
  obtain ⟨v, e⟩ := h.exists_right_inv
  have a := norm_le_one x.2
  have b := norm_le_one v.2
  have c : ‖(x : ℂ_[p])‖ * ‖(v : ℂ_[p])‖ = 1 := by rw [← norm_mul, ← Subring.coe_mul, e]; simp
  nlinarith [norm_nonneg (x : ℂ_[p]), norm_nonneg (v : ℂ_[p])]

theorem isUnit_iff_norm {x : Witt p} : IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := ⟨norm_of_isUnit, isUnit_of_norm x⟩

end ArtinAllFieldsProofs.PoleSeparation
