import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LineLeadingTerm
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S') (W : DoubleSeries S S')

theorem exists_inv_leadingCoeff_coordinate_sub (T' : Subring S.K) (hcT : ∀ c : ℂ_[l], S.C.c c ∈ T') (s : S.K)
    (hs0 : ∀ j, T.e j = 0 → ∃ v ∈ T', (s - S.C.c (S'.C.co T.x j 0)) * v = 1 ∧ ‖v‖ ≤ 1) :
    ∀ j, ∃ v ∈ T', W.C.co (W.ψ T.x - W.C.c s) j (-(2 * (T.e j : ℤ))) * v = 1 ∧ ‖v‖ ≤ 1 := by
  obtain ⟨-, -, -, -, -, hj⟩ := T.sh.1
  intro j
  have hco' : ∀ i, W.C.co (W.ψ T.x - W.C.c s) j i = S.C.c (S'.C.co T.x j i) - (if i = 0 then s else 0) := by
    intro i
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_psi_eq_const_coeff, W.C.cs]
  rw [hco']
  by_cases he : 0 < T.e j
  · rw [if_neg (by omega), sub_zero]
    have h1 := (hj j).2 he
    have hne : S'.C.co T.x j (-(2 * (T.e j : ℤ))) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨S.C.c (S'.C.co T.x j (-(2 * (T.e j : ℤ))))⁻¹, hcT _, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel₀ hne, map_one]
    · refine (norm_laurent_const_le S.C.toLr _).trans ?_
      rw [norm_inv, h1, inv_one]
  · have he0 : T.e j = 0 := by omega
    have hidx : -(2 * (T.e j : ℤ)) = 0 := by simp [he0]
    rw [hidx, if_pos rfl]
    obtain ⟨v, hvT, hv, hvn⟩ := hs0 j he0
    exact ⟨-v, Subring.neg_mem _ hvT, by linear_combination hv, by rw [norm_neg]; exact hvn⟩
end D

end PadicSections.G.LocalCurveModels
