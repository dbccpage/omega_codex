import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Induction
import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.TerminalConfiguration
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KeptTermsContourShift
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem matching_empty {M : Set B.Form} {m : ℕ} (π : Fin m → B.Form) : IsReachedMatchingState W c i M π ∅ (fun _ => none) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp

theorem per_pi {M : Set B.Form} (hCh : Choice W c i M) (Φ : List (KindPoint B) → ℂ) {k : ℕ} (π : Fin k → B.Form) (ε : ℝ)
    (hε : 0 ≤ ε) (hst : ∀ S mt bb, IsReachedMatchingState W c i M π S mt → bb ∉ S → π bb ∈ M → mt bb = none →
      ‖Ist W c i Φ π S mt - Ist W c i Φ π (insert bb S) mt -
        ∑ a ∈ MatchableIndices W c i π mt bb, Ist W c i Φ π (insert bb S) (Function.update mt bb (some a))‖ ≤ ε) :
    ‖Ist W c i Φ π ∅ (fun _ => none) - ∑ mt, if Matching W c i M π mt then
        Ist W c i Φ π (Finset.univ.filter (π · ∈ M)) mt else 0‖ ≤ ((k : ℝ) + 2) ^ k * ε := by
  have h := induct hCh π (Ist W c i Φ π) ε hε hst _ ∅ (fun _ => none) (matching_empty π) rfl
  rw [ext_empty] at h
  refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) ?_) hε)
  exact (Finset.card_le_univ _).trans (by simp)

theorem fs_eq {α : Type} {P : α → Prop} (f : α → ℂ) (h : {x | P x}.Finite) :
    (∑ᶠ (x) (_ : P x), f x) = ∑ x ∈ h.toFinset, f x :=
  finsum_mem_eq_finite_toFinset_sum f h

theorem fin_bound (T C₁ C : ℝ) (N R q m : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) (hq : C₁ * C * R ≤ q) :
    ((T ^ C₁) ^ C) ^ R * (T ^ N) ^ (-((m + q : ℕ) : ℝ)) ≤ (T ^ N) ^ (-(m : ℝ)) := by
  have hT0 : 0 < T := by linarith
  have hX : 0 < T ^ N := pow_pos hT0 N
  have e1 : ((T ^ C₁) ^ C) ^ R = T ^ (C₁ * C * R) := by
    rw [← Real.rpow_mul hT0.le, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
  have e2 : (T ^ N) ^ (-((m + q : ℕ) : ℝ)) = (T ^ N) ^ (-(m : ℝ)) * (T ^ N) ^ (-(q : ℝ)) := by
    rw [← Real.rpow_add hX]; push_cast; ring_nf
  have e3 : (T ^ N) ^ (q : ℝ) = T ^ ((N : ℝ) * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
  have h4 : T ^ (C₁ * C * R) ≤ (T ^ N) ^ (q : ℝ) := by
    rw [e3]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    have : (q : ℝ) ≤ (N : ℝ) * q := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    linarith
  rw [e1, e2, Real.rpow_neg hX.le (q : ℝ)]
  have h5 : 0 < (T ^ N) ^ (q : ℝ) := Real.rpow_pos_of_pos hX _
  have h6 : 0 ≤ (T ^ N) ^ (-(m : ℝ)) := (Real.rpow_pos_of_pos hX _).le
  calc T ^ (C₁ * C * R) * ((T ^ N) ^ (-(m : ℝ)) * ((T ^ N) ^ (q : ℝ))⁻¹)
      = (T ^ N) ^ (-(m : ℝ)) * (T ^ (C₁ * C * R) / (T ^ N) ^ (q : ℝ)) := by ring
    _ ≤ (T ^ N) ^ (-(m : ℝ)) * 1 := by
        gcongr
        exact (div_le_one h5).2 h4
    _ = _ := mul_one _

end ArtinGaloisProofs.KeptTermsContourShift
