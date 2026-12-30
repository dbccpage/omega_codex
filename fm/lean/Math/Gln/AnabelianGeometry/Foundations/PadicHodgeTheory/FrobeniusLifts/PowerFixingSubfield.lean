import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem pow_fixes_padic {l : ℕ} [Fact l.Prime] {σ : Au l} (hQ : ∀ q : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q) :
    ∀ n : ℕ, ∀ q : ℚ_[l], (σ ^ n) (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ n ih => intro q; rw [pow_succ, RingAut.mul_apply, hQ, ih]

theorem norm_pow_apply_of_isometry {l : ℕ} [Fact l.Prime] {σ : Au l} (hiso : ∀ z, ‖σ z‖ = ‖z‖) :
    ∀ n : ℕ, ∀ z, ‖(σ ^ n) z‖ = ‖z‖ := by
  intro n
  induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; rw [pow_succ, RingAut.mul_apply, ih, hiso]

theorem pow_mul_apply_of_pow_fixed {l : ℕ} [Fact l.Prime] {σ : Au l} {x : ℂ_[l]} {n : ℕ} (h : (σ ^ n) x = x) :
    ∀ t : ℕ, (σ ^ (n * t)) x = x := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, pow_add, RingAut.mul_apply, h, ih]

theorem exists_pow_mem_fixingGroup {l : ℕ} [Fact l.Prime] (k'' : FinitePadicSubfield l) (σ : Au l) (hiso : ∀ z, ‖σ z‖ = ‖z‖)
    (hQ : ∀ q : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q) : ∃ N > 0, IsIsometryFixingField k'' (σ ^ N) := by
  have hfd := k''.2
  have hQn := pow_fixes_padic hQ
  let ψ : ℕ → (ℂ_[l] ≃ₐ[ℚ_[l]] ℂ_[l]) := fun n => AlgEquiv.ofRingEquiv (f := σ ^ n) (hQn n)
  have hψ : ∀ n x, ψ n x = (σ ^ n) x := fun _ _ => rfl
  have hper : ∀ x : ℂ_[l], x ∈ k''.1 → ∃ n > 0, (σ ^ n) x = x := by
    intro x hx
    have hint : IsIntegral ℚ_[l] x := by
      have := Algebra.IsIntegral.isIntegral (R := ℚ_[l]) (⟨x, hx⟩ : k''.1)
      exact this.map (IsScalarTower.toAlgHom ℚ_[l] k''.1 ℂ_[l])
    have hp0 : minpoly ℚ_[l] x ≠ 0 := minpoly.ne_zero hint
    have hmem : ∀ n : ℕ, (σ ^ n) x ∈ (minpoly ℚ_[l] x).rootSet ℂ_[l] := by
      intro n
      rw [Polynomial.mem_rootSet]
      refine ⟨hp0, ?_⟩
      rw [← hψ]
      have h := Polynomial.aeval_algHom_apply (ψ n).toAlgHom x (minpoly ℚ_[l] x)
      rw [minpoly.aeval, map_zero] at h
      exact h
    obtain ⟨a, c, hac, heq⟩ := (Polynomial.rootSet_finite (minpoly ℚ_[l] x) ℂ_[l]).exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => (σ ^ n) x) hmem
    refine ⟨c - a, by omega, ?_⟩
    have h2 : (σ ^ a) ((σ ^ (c - a)) x) = (σ ^ a) x := by
      rw [← RingAut.mul_apply, ← pow_add, show a + (c - a) = c by omega]; exact heq.symm
    exact (σ ^ a).injective h2
  let bs := Module.finBasis ℚ_[l] k''.1
  choose n hn hnx using fun m => hper (bs m) (bs m).2
  refine ⟨∏ m, n m, Finset.prod_pos fun m _ => hn m, norm_pow_apply_of_isometry hiso _, fun a ha => ?_⟩
  have hfix : ∀ m, (σ ^ (∏ m, n m)) (bs m) = bs m := fun m => by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ m)
    rw [ht]; exact pow_mul_apply_of_pow_fixed (hnx m) t
  have hsum := congrArg (fun y : k''.1 => (y : ℂ_[l])) (bs.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hsum
  rw [← hsum, ← hψ, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hψ, hfix, ← Algebra.smul_def]
end PadicSections.G.LocalCurveModels
