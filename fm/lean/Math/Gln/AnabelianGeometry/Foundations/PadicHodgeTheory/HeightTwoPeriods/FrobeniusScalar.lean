import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ApproximateHomomorphism
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.InertiaInvariants
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {r : ℕ} {k : FinitePadicSubfield l} {K : Type} [NormedCommRing K] {D : PolarGapData r (IntegerSubring₃ k)}

theorem lf_pow_smul_id_iterate (hN1 : N1) (C : PolarGapLaurentChart D ℂ_[l] K) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hlρ : ‖(l : ℂ_[l])‖ ≤ ρ)
    (c : ℤ) (h : C.LiftsCoefficientMap C (· ^ l ^ 2) ρ (c • AddMonoidHom.id (C.toCe.Z l))) :
    ∀ n, 1 ≤ n → C.LiftsCoefficientMap C (· ^ l ^ (2 * n)) ρ ((c ^ n) • AddMonoidHom.id (C.toCe.Z l)) := by
  have : IsUltrametricDist ℂ_[l] := C.ul.1
  have hl := (Fact.out : l.Prime)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n hn ih =>
    have h2 := lifts_comp₂ hN1 C C C (· ^ l ^ (2 * n)) (· ^ l ^ 2) hρ0 hρ
      (isApproximateHom_pow_prime_pow₂ hl hρ0.le hlρ) (isApproximateHom_pow_prime_pow₂ hl hρ0.le hlρ) _ _ ih h
    have e1 : ((· ^ l ^ 2) ∘ (· ^ l ^ (2 * n)) : ℂ_[l] → ℂ_[l]) = (· ^ l ^ (2 * (n + 1))) := by
      funext x
      simp only [Function.comp]
      rw [← pow_mul, ← pow_add, show 2 * (n + 1) = 2 * n + 2 by ring]
    have e2 : (c • AddMonoidHom.id (C.toCe.Z l)).comp ((c ^ n) • AddMonoidHom.id (C.toCe.Z l)) =
        (c ^ (n + 1)) • AddMonoidHom.id (C.toCe.Z l) := by
      ext x
      simp [pow_succ', mul_smul]
    rw [e1, e2] at h2
    exact h2

theorem cover_frobenius_eq_scalar (hN1 : N1) (hW2 : W2) {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
    (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) (ε : ℤˣ)
    (h : C.LiftsCoefficientMap C (· ^ l ^ 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id (C.toCe.Z l))) :
    ∀ x, V.π x = ((ε : ℤ) * l) ^ f • x := by
  have hl := (Fact.out : l.Prime)
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by rw [PadicSections.G.CyclotomicUniformizerNorm.norm_l]; exact P.ul.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by rw [PadicSections.G.CyclotomicUniformizerNorm.norm_l]; exact inv_pos.mpr (by exact_mod_cast hl.pos)) hlρ
  have hρ : ρ < 1 := P.ul.2.2.2.1
  have hlC : ‖(l : ℂ_[l])‖ < 1 := lt_of_le_of_lt hlρ hρ
  have hit := lf_pow_smul_id_iterate hN1 C hρ0 hρ hlρ _ h f P.ul.2.1
  have hcι : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖(fun z : ℂ_[l] => z ^ l ^ (2 * f)) (C.ι c) - C.ι c‖ ≤ ρ := by
    intro c hc
    rw [V.md.1]
    exact ((P.cs ⟨c, coe_integerSubring_mem c⟩).2.2.2.2.1 hc).2.2
  obtain ⟨ψ, -, hu⟩ := hW2 l r (IntegerSubring₃ k) ℂ_[l] K ℂ_[l] K D C C (· ^ l ^ (2 * f)) ρ hl hlC hlC hρ0 hρ
    (isApproximateHom_pow_prime_pow₂ hl hρ0.le hlρ) hcι
  have e := (hu _ V.md.2.2.2.1).trans (hu _ hit).symm
  intro x
  have := DFunLike.congr_fun e x
  simpa using this

end PadicSections.G.LocalCurveModels
