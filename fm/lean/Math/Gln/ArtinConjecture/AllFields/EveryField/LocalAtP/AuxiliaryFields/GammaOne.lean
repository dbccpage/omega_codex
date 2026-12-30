import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_gamma₁ {D₁ D' : Setting p} (hD : ∃ h : D₁.IsExt D'.F, D' = D₁.extend h) :
    ∃ γ₁ : 𝔾 p → ℤ_[p], Anti D' D₁.F ∅ γ₁ ∧ (∀ w ∈ pPlaces p, ∃ g ∈ w.I ⊓ D₁.F, γ₁ g ≠ 0) ∧
      ∃ g ∈ D'.Γ, γ₁ g ≠ 0 := by
  let B := D'.B
  obtain ⟨R, hR⟩ := (isCompact_range B.continuous_ell).isBounded.exists_norm_le
  have p1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ x, ‖(p : ℚ_[p]) ^ k * B.ell x‖ ≤ 1 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (max R 1)⁻¹ by positivity) p1
    refine ⟨k, fun x => ?_⟩
    rw [norm_mul, norm_pow]
    calc ‖(p : ℚ_[p])‖ ^ k * ‖B.ell x‖ ≤ (max R 1)⁻¹ * max R 1 :=
          mul_le_mul hk.le ((hR _ ⟨x, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let γ : 𝔾 p → ℤ_[p] := fun x => ⟨(p : ℚ_[p]) ^ k * B.ell x, hk x⟩
  have coe (x : 𝔾 p) : (γ x : ℚ_[p]) = (p : ℚ_[p]) ^ k * B.ell x := rfl
  have pk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have ne (x : 𝔾 p) (h : B.ell x ≠ 0) : γ x ≠ 0 := fun e =>
    mul_ne_zero pk h ((coe x).symm.trans (by rw [e]; rfl))
  have memE {x : 𝔾 p} (h : x ∈ D'.E.E) : x ∈ B.LimitFieldOfE := D'.E_eq ▸ h
  have sc : B.sign (complexConjugation p) = -1 := if_neg fun h => by
    have := D'.E.complex 1
    simp [D'.E_eq] at this
    exact this h
  have odd (x : 𝔾 p) : B.ell (complexConjugation p * x * (complexConjugation p)⁻¹) = -B.ell x := by
    rw [B.ell_conj, sc]; simp
  refine ⟨γ, ⟨fun g hg h hh => ?_, ?_, fun g _ => ?_, fun w hw g _ hI => ?_⟩, fun w hw => ?_, ?_⟩
  · exact Subtype.ext (by push_cast; rw [coe, coe, coe, B.ell_mul (memE hg.2) (memE hh.2), mul_add])
  · exact ((continuous_const.mul B.continuous_ell).subtype_mk _).continuousOn
  · exact Subtype.ext (by push_cast; rw [coe, coe, odd, mul_neg])
  · exact Subtype.ext (by push_cast; rw [coe, B.ell_unr (by simpa using hw) hI, mul_zero])
  · obtain ⟨x, hI, hx, h⟩ := B.exists_ell_ne D₁.F hw
    exact ⟨x, ⟨hI, hx⟩, ne x h⟩
  · by_contra hc
    push Not at hc
    have z (x : 𝔾 p) (hx : x ∈ D'.Γ) : B.ell x = 0 := by_contra fun h => ne x h (hc x hx)
    obtain ⟨x, -, hx, h⟩ := B.exists_ell_ne D'.L₀ (B.place_mem 1)
    have E' {y : 𝔾 p} (hy : y ∈ D'.L₀) : y ∈ B.LimitFieldOfE := memE (D'.L₀_le_E hy)
    have hm : complexConjugation p * x * (complexConjugation p)⁻¹ ∈ D'.L₀ := D'.galois.conj_mem _ D'.c_mem x hx
    have e := z _ (D'.central hx D'.c_mem)
    rw [B.ell_mul (E' hm) (E' (inv_mem hx)), odd] at e
    have i : B.ell x⁻¹ = -B.ell x := by
      have one : B.ell 1 = 0 := by simpa using B.ell_mul (one_mem B.LimitFieldOfE) (one_mem B.LimitFieldOfE)
      have := B.ell_mul (E' hx) (E' (inv_mem hx))
      rw [mul_inv_cancel, one] at this
      linear_combination -this
    exact h (by linear_combination (-(1 : ℚ_[p]) / 2) * e + (1 / 2 : ℚ_[p]) * i)

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
