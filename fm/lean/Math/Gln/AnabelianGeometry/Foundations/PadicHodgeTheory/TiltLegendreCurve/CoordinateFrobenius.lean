import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.CurveOverSubring
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.ReadingInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R]
    [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem odd_prime_sq (hl2 : l ≠ 2) : Odd (l ^ 2) := ((Fact.out : l.Prime).odd_of_ne_two hl2).pow

theorem norm_pow_sq_sub_self_le_of_mem_closure (E : El P b a ε) (c : IntegerSubring₃ k) (hc : c ∈ Subring.closure ({E.la} : Set (IntegerSubring₃ k))) :
    ‖(c : ℂ_[l])‖ ≤ 1 ∧ ‖(c : ℂ_[l]) ^ l ^ 2 - c‖ ≤ (l : ℝ)⁻¹ := by
  obtain ⟨hl2, -, hlaq, -⟩ := E.ok
  have hodd := odd_prime_sq hl2
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  have hq0 : l ^ 2 ≠ 0 := (pow_pos (Fact.out : l.Prime).pos 2).ne'
  induction hc using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    refine ⟨(norm_la_and_sub_one_and_two_eq_one E).1.le, ?_⟩
    have : ((E.la ^ l ^ 2 : IntegerSubring₃ k) : ℂ_[l]) = (E.la : ℂ_[l]) := by rw [hlaq]
    push_cast at this; rw [this, sub_self, norm_zero]; exact h0
  | zero => simp [zero_pow hq0, h0]
  | one => simp [h0]
  | add x y _ _ hx hy =>
    push_cast
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.1 hy.1), ?_⟩
    have e : ((x : ℂ_[l]) + y) ^ l ^ 2 - (x + y) = (((x : ℂ_[l]) + y) ^ l ^ 2 - (x : ℂ_[l]) ^ l ^ 2 - (y : ℂ_[l]) ^ l ^ 2) +
        (((x : ℂ_[l]) ^ l ^ 2 - x) + ((y : ℂ_[l]) ^ l ^ 2 - y)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_add_pow_sq_sub_sub_le _ _ hx.1 hy.1)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)))
  | neg x _ hx =>
    push_cast
    rw [norm_neg, hodd.neg_pow, show -(x : ℂ_[l]) ^ l ^ 2 - -(x : ℂ_[l]) = -((x : ℂ_[l]) ^ l ^ 2 - x) by ring, norm_neg]
    exact hx
  | mul x y _ _ hx hy =>
    push_cast
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hx.1 (norm_nonneg _) hy.1, ?_⟩
    have e : ((x : ℂ_[l]) * y) ^ l ^ 2 - x * y = (x : ℂ_[l]) ^ l ^ 2 * ((y : ℂ_[l]) ^ l ^ 2 - y) +
        (y : ℂ_[l]) * ((x : ℂ_[l]) ^ l ^ 2 - x) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      calc ‖(x : ℂ_[l])‖ ^ l ^ 2 * ‖(y : ℂ_[l]) ^ l ^ 2 - y‖ ≤ 1 * (l : ℝ)⁻¹ :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hx.1) hy.2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [norm_mul]
      calc ‖(y : ℂ_[l])‖ * ‖(x : ℂ_[l]) ^ l ^ 2 - x‖ ≤ 1 * (l : ℝ)⁻¹ :=
            mul_le_mul hy.1 hx.2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _

end C

theorem local_parameter_eq_neg_div {K : Type} [Field K] {t : K} {p : Pt t} {X Y : K} (h : HasAffineCoordinates₂ p X Y) : tc p = -X / Y := by
  have hex : ∃ q : K × K, HasAffineCoordinates₂ p q.1 q.2 := ⟨(X, Y), h⟩
  unfold tc; rw [dif_pos hex]
  obtain ⟨e1, e2⟩ := coords_unique₂ hex.choose_spec h
  rw [e1, e2]

theorem local_parameter_zero {K : Type} [Field K] {t : K} : tc (0 : Pt t) = 0 := by
  unfold tc; rw [dif_neg]; rintro ⟨q, h, e⟩; cases e

section C1
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type} [NormedCommRing R]
    [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    {E : El P b a ε}

theorem cover_component_zsmul (x : E.toSv.Z) (n : ℕ) (c : ℤ) : E.C.toCe.at (c • x) n = c • E.C.toCe.at x n := rfl

theorem local_parameter_smul_eq_pow_sq (hch : CharP κ l) (hS : IsSupersingularParameter l ε a) (p : Pt (algebraMap κ B a)) (hl2 : l ≠ 2) :
    tc (((ε : ℤ) * l) • p) = tc p ^ l ^ 2 := by
  have hq0 : l ^ 2 ≠ 0 := (pow_pos (Fact.out : l.Prime).pos 2).ne'
  rcases p with _ | ⟨X, Y, h⟩
  · show tc (((ε : ℤ) * l) • (0 : Pt _)) = tc (0 : Pt _) ^ l ^ 2
    rw [smul_zero, local_parameter_zero, zero_pow hq0]
  · have hco : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some X Y h) X Y := ⟨h, rfl⟩
    have := hS.2.2 B _ X Y hco
    rw [local_parameter_eq_neg_div this, local_parameter_eq_neg_div hco, div_pow, (odd_prime_sq hl2).neg_pow]

end C1
end PadicSections.G.LocalCurveModels
