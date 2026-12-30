import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.GaloisAction
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.MinpolyCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem valuation_lt_one_iff_mem_and_inv_notMem {L : Type} [Field L] (A : ValuationSubring L) (x : L) (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x ∈ A ∧ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff x, ← A.valuation_le_one_iff x⁻¹, map_inv₀]
  have h0 : 0 < A.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rw [inv_le_one₀ h0, not_le]
  exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩
theorem valuation_pow_char_pow_sub_one_le {L : Type} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] (A : ValuationSubring L) (x π : L)
    (h : A.valuation (x - 1) ≤ A.valuation π) (c : ℕ) :
    A.valuation (x ^ (p ^ c) - 1) ≤ A.valuation π ^ (p ^ c) := by
  have e : x ^ (p ^ c) - 1 = (x - 1) ^ (p ^ c) := by rw [sub_pow_char_pow, one_pow]
  rw [e, map_pow]
  exact pow_le_pow_left' h _
section RDbD
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem isDivOf_mul_add₂ {f g : L} {D E : HDiv K L} (hD : IsDivOf K L f D) (hE : IsDivOf K L g E) :
    IsDivOf K L (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (valuation_ne_zero_of_isUnif₄ ht)]
theorem isDivOf_inv_neg {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) : IsDivOf K L f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
theorem isDivOf_pow_nsmul₂ {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) (n : ℕ) : IsDivOf K L (f ^ n) (n • D) := by
  induction n with
  | zero => intro V t ht; simp
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul_add₂ ih hD
theorem isDivOf_apply_push (s : ConstantPreservingAut₃ K L) {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) :
    IsDivOf K L (s.σ f) (HDiv.push s D) := fun W t ht => by
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀, RingEquiv.symm_apply_apply]
  exact hD V _ (IsUnif.of_push s V ht)
end RDbD
section RDbF
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)
theorem residue_eq_pow_of_frobenius {σ : Au l} {f : ℕ} (hFr : ∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ l ^ f‖ < 1) (c0 c' : b.O)
    (h : b.j c' = σ (b.j c0)) : b.r c' = (b.r c0) ^ (l ^ f) := by
  have hc0 : ‖b.j c0‖ ≤ 1 := (b.ok.2.2.1 c0).1 c0.2
  have e : b.r (c' - c0 ^ (l ^ f)) = 0 := by
    apply residue_eq_zero_of_norm_lt_one₂
    have e2 : b.j ((c' - c0 ^ (l ^ f) : b.O) : Ω) = σ (b.j c0) - b.j c0 ^ (l ^ f) := by
      push_cast; rw [map_sub, map_pow, h]
    rw [e2]; exact hFr _ hc0
  rw [map_sub, map_pow, sub_eq_zero] at e
  exact e
end RDbF
end PadicSections.G.LocalCurveModels
