import Gln.GaussianModel.AllRanks.Twisted.OscillatingProfiles
import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates
import Gln.GaussianModel.AllRanks.Twisted.DualTwist

noncomputable section

namespace Grand.Twisted
open Maass MeasureTheory Filter Topology 𝔸 ComplexConjugate

variable {n : ℕ}

abbrev Addr (n : ℕ) : HaarGroup := Shift (Fin n → 𝔸)

theorem exists_char : ∃ c : AddChar 𝕋 Circle, Continuous c ∧ ∀ x, c (phase x) = psi x :=
  ⟨AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift _ psi.toAddMonoidHom fun _ ⟨q, h⟩ => h ▸ psi_algebraMap q),
    isOpenQuotientMap_phase.isQuotientMap.continuous_iff.2 continuous_psi, fun _ => rfl⟩

theorem PhaseProfile.hasCompactSupport (χ : PhaseProfile (Addr n)) (c : 𝕋 → Circle) : HasCompactSupport fun x : (Fin n → 𝔸) × 𝕋 => χ (shift x.1) (c x.2) :=
  χ.bounded.elim fun B b => .intro ((shift.isCompact_preimage.2 B.hasCompactSupport).prod isCompact_univ) fun x n =>
    le_antisymm ((b ..).trans (image_eq_zero_of_notMem_tsupport fun m => n ⟨m, trivial⟩).le) (by simp)

theorem tendsto_integral_psi (χ : PhaseProfile (Addr n)) :
    Tendsto (fun ξ : Addr n => ∫ u, χ u (psi (shift.symm ξ ⬝ᵥ shift.symm u))) (cocompact _) (𝓝 χ.mass) := by
  obtain ⟨c, cont, e⟩ := exists_char
  have mean (u) : ∫ t, χ u (c t) = ∫ z, χ u z ∂phases := by
    have := integral_integral_swap_of_hasCompactSupport (f := fun t z => χ u (c t * z)) (μ := volume) (ν := phases) (by fun_prop) (.of_compactSpace _)
    have k (z : Circle) : ∫ t, χ u (c t * z) = ∫ t, χ u (c t) := by
      obtain ⟨s, rfl⟩ : ∃ s, c s = z := ⟨phase ((z : ℂ).arg / (2 * Real.pi), 0), by
        rw [e, psi_of_mem (zero_mem _), Real.fourierChar_apply', mul_div_cancel₀ _ (by positivity), z.exp_arg]⟩
      simpa only [c.map_add_eq_mul] using integral_add_right_eq_self (fun t => χ u (c t)) s
    simpa [k, integral_mul_left_eq_self (χ u)] using this.symm
  have f : Continuous fun x : (Fin n → 𝔸) × 𝕋 => χ (shift x.1) (c x.2) := by fun_prop
  have s := χ.hasCompactSupport c
  have := tendsto_integral_phase f s
  rw [Measure.volume_eq_prod, integral_prod _ (f.integrable_of_hasCompactSupport s)] at this
  simp only [e, mean] at this; exact this

variable [HasField n]

def twAddr : Addr n ≃ₜ Addr n := shift.symm.trans (tw.toHomeomorph.trans shift)

def dualProfile (ψ : Profile (Addr n)) : Profile (Addr n) :=
  .ofFun (fun g => ψ (twAddr g)) (fun _ => ψ.nonneg _) (ψ.continuous.comp twAddr.continuous) (ψ.hasCompactSupport.comp_homeomorph twAddr)

@[simp] theorem dualProfile_apply (ψ : Profile (Addr n)) (u : Fin n → 𝔸) : dualProfile ψ (shift u) = ψ (shift (tw u)) := rfl

@[simp] theorem mass_dualProfile (ψ : Profile (Addr n)) : (dualProfile ψ).mass = ψ.mass := by
  simp only [Divisor.mass_eq_integral, ← integral_shift]; exact integral_tw (ψ <| shift ·)

instance : Waves (Addr n) where
  wave ξ u := psi (tw (shift.symm ξ) ⬝ᵥ shift.symm u)
  comm := add_comm (G := Fin n → 𝔸)
  continuousCircleCharacter ξ := by fun_prop
  circleCharacterMul ξ u v := (congrArg psi (dotProduct_add _ (shift.symm u) (shift.symm v))).trans (psi.map_add_eq_mul ..)
  mul_character₂ ξ η u := (congrArg psi ((congrArg (· ⬝ᵥ shift.symm u) (map_add tw (shift.symm ξ) (shift.symm η))).trans (add_dotProduct ..))).trans (psi.map_add_eq_mul ..)
  tendsto χ := (tendsto_integral_psi χ).comp twAddr.map_cocompact.le

@[simp] theorem wave_shift_shift_eq_psi (ξ u : Fin n → 𝔸) : wave (shift ξ) (shift u) = psi (tw ξ ⬝ᵥ u) := rfl

end Grand.Twisted
