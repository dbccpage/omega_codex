import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.TeichmullerBijection
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.TeichmullerApproximation
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.PadicComplexField
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem pow_one_add_mul_eq_self {R : Type} [Monoid R] {z : R} {N : ℕ} (h : z ^ (N + 1) = z) (t : ℕ) : z ^ (1 + N * t) = z := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, ← add_assoc, pow_add, ih, ← pow_succ', h]

theorem isTeichmuller_of_pow_eq_self {R : Type} [Monoid R] {l : ℕ} [Fact l.Prime] {z : R} {n : ℕ} (h : z ^ (n + 2) = z)
    (hl : ¬ l ∣ n + 1) : IsPowerPeriodic l z := by
  have hcop : Nat.Coprime l (n + 1) := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hl
  have hmod := Nat.ModEq.pow_totient hcop
  have hpos : 0 < Nat.totient (n + 1) := Nat.totient_pos.mpr (Nat.succ_pos n)
  have h1 : 1 ≤ l ^ Nat.totient (n + 1) := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h1).mp hmod.symm
  refine ⟨_, hpos, ?_⟩
  have e : l ^ Nat.totient (n + 1) = 1 + (n + 1) * t := by omega
  rw [e]
  exact pow_one_add_mul_eq_self h t
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) {B : Type} [Field B] [CharP B l]
  (sh : B →*₀ ℂ_[l])

def IsTeichmullerRootOver (x : κ) (u : B) : Prop := IsPowerPeriodic l u ∧ ∀ c : b.O, b.r c = x → ‖sh u - b.j c‖ < 1

theorem padicComplex_norm_prime_lt_one₈ : ‖(l : ℂ_[l])‖ < 1 := by
  rw [(PadicSections.G.PadicComplexField.big l).2.2.2]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem norm_sub_lt_one_of_reduction_eq {c c' : b.O} (h : b.r c = b.r c') : ‖b.j c - b.j c'‖ < 1 := by
  have e : b.j c - b.j c' = b.j ((c - c' : b.O) : Ω) := by simp
  rw [e]; exact norm_lt_one_of_residue_eq_zero₄ b _ (by rw [map_sub, h, sub_self])

theorem norm_sharp_le_one_of_isPowerPeriodic {u : B} (h : IsPowerPeriodic l u) : ‖sh u‖ ≤ 1 := by
  obtain ⟨F, hF, e⟩ := isPowerPeriodic_map sh h
  exact norm_le_one_of_pow_pow_eq_self (Fact.out : l.Prime).one_lt hF e

theorem norm_j_le_one (c : b.O) : ‖b.j c‖ ≤ 1 := (b.ok.2.2.1 c).1 c.2

variable (hp : Function.Surjective fun a : B => a ^ l)
  (hsys : ∀ ξ : ℕ → ℂ_[l], (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n)
include hp hsys

theorem exists_teichmuller_root (x : κ) : ∃ u, IsTeichmullerRootOver b sh x u := by
  obtain ⟨c0, rfl⟩ := b.ok.2.1 x
  obtain ⟨F, hF, ζ, hζ, hd⟩ := exists_pow_fixed_norm_sub_lt_one b c0
  have hT : IsPowerPeriodic l (b.j ζ) := ⟨F, hF, by rw [← map_pow, hζ]⟩
  obtain ⟨u, hu, hsu⟩ := exists_isPowerPeriodic_sharp_eq sh hp hsys hT
  refine ⟨u, hu, fun c hc => ?_⟩
  rw [hsu]
  have e : b.j ζ - b.j c = (b.j ζ - b.j c0) + (b.j c0 - b.j c) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (norm_sub_lt_one_of_reduction_eq b hc.symm))
  rw [norm_sub_rev]; exact hd

theorem teichmuller_root_unique {x : κ} {u u' : B} (h : IsTeichmullerRootOver b sh x u) (h' : IsTeichmullerRootOver b sh x u') : u = u' := by
  obtain ⟨c0, rfl⟩ := b.ok.2.1 x
  have hd : ‖sh u - sh u'‖ < 1 := by
    have e : sh u - sh u' = (sh u - b.j c0) + -(sh u' - b.j c0) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h.2 c0 rfl) ?_)
    rw [norm_neg]; exact h'.2 c0 rfl
  have hs := eq_of_isPowerPeriodic_of_norm_sub_lt_one (Fact.out : l.Prime).one_lt (padicComplex_norm_prime_lt_one₈ (l := l)) (isPowerPeriodic_map sh h.1) (isPowerPeriodic_map sh h'.1) hd
  exact eq_of_isPowerPeriodic_of_sharp_eq sh hp hsys h.1 h'.1 hs
end
end PadicSections.G.LocalCurveModels
