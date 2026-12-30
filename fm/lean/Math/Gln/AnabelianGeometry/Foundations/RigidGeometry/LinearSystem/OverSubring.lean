import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.EvaluationConstants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LevelBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Cm3
theorem coeff_section_mul_eq_zero_of_lt {r d : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    {t : Fin (d + 1) → K} {u s : K} {n : ℕ} (h : IsTwistedSectionAtLevel C t u n s) (j : Fin (r + 1)) (i : ℤ) (hi : i < -(n : ℤ)) : C.co (s * u) j i = 0 := by
  have hB := (mul_monomial_mem_B_iff_coeff_eq_zero C (s * u) n).1 h.2 j (-i - n - 1).toNat
  have hN : (((-i - n - 1).toNat + n + 1 : ℕ) : ℤ) = -i := by
    have h0 : (0 : ℤ) ≤ -i - n - 1 := by omega
    push_cast [Int.toNat_of_nonneg h0]; ring
  rw [hN, neg_neg] at hB
  exact hB

theorem norm_prime_lt_one_and_pos (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 ∧ 0 < ‖(l : ℂ_[l])‖ := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  have hc : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := map_natCast (algebraMap ℚ_[l] ℂ_[l]) l
  rw [hc] at h
  rw [h]
  refine ⟨Padic.norm_p_lt_one, ?_⟩
  rw [Padic.norm_p]; exact inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)

theorem infinite_open_unit_disc {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) : Infinite {z : Ω // ‖b.j z‖ < 1} := by
  obtain ⟨h1, h0⟩ := norm_prime_lt_one_and_pos l
  have hn : ∀ n : ℕ, ‖b.j ((l : Ω) ^ (n + 1))‖ = ‖(l : ℂ_[l])‖ ^ (n + 1) := fun n => by rw [map_pow, map_natCast, norm_pow]
  refine Infinite.of_injective (fun n : ℕ => (⟨(l : Ω) ^ (n + 1), by rw [hn]; exact pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero n)⟩ : {z : Ω // ‖b.j z‖ < 1})) ?_
  intro a c hac
  have h2 := congrArg (fun z : {z : Ω // ‖b.j z‖ < 1} => ‖b.j z.1‖) hac
  simp only [hn] at h2
  have := pow_right_injective₀ h0 h1.ne h2
  omega

variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r}
def SystemOverSubring (U : Subring S.K) {I : Type} (E : Set (I → S.K)) : Set (I → U) := {e | (fun p => (e p : S.K)) ∈ E}

theorem systemOverSubring_solution_iff (U : Subring S.K) {I : Type} [Fintype I] (E : Set (I → S.K)) (hE : ∀ e ∈ E, ∀ p, e p ∈ U) (v : I → U) :
    (∀ e ∈ SystemOverSubring U E, ∑ p, e p * v p = 0) ↔ ∀ e ∈ E, ∑ p, e p * (v p : S.K) = 0 := by
  constructor
  · intro h e he
    have := congrArg Subtype.val (h (fun p => ⟨e p, hE e he p⟩) he)
    simpa using this
  · intro h e he
    apply Subtype.ext
    have := h _ he
    simpa using this
end Cm3
end PadicSections.G.LocalCurveModels.Q
