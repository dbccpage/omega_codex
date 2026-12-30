import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem T3a_root {l : ℕ} [Fact l.Prime] (M : ℕ) (z : ℂ_[l]) (hz : z ^ l ^ M = 1) :
    z ∈ PadicCyclotomicLayer l M :=
  IntermediateField.subset_adjoin _ _ hz

def isometricAlgHom {l : ℕ} [Fact l.Prime] (σ : Au l) (h : Iso σ) : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l] :=
  { σ.toRingHom with commutes' := fun a => G0_A_fixQ σ h a }

theorem isometricAlgHom_apply {l : ℕ} [Fact l.Prime] (σ : Au l) (h : Iso σ) (x : ℂ_[l]) :
    isometricAlgHom σ h x = σ x := rfl

theorem T3a_stab {l : ℕ} [Fact l.Prime] (σ : Au l) (h : Iso σ) (M : ℕ) (a : ℂ_[l])
    (ha : a ∈ PadicCyclotomicLayer l M) : σ a ∈ PadicCyclotomicLayer l M := by
  have h1 : (PadicCyclotomicLayer l M).map (isometricAlgHom σ h) ≤ PadicCyclotomicLayer l M := by
    unfold PadicCyclotomicLayer
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨y, hy, rfl⟩
    apply IntermediateField.subset_adjoin
    show (σ y) ^ l ^ M = 1
    rw [← map_pow, show y ^ l ^ M = 1 from hy, map_one]
  exact h1 ⟨a, ha, rfl⟩

variable {l : ℕ} [Fact l.Prime]

theorem T3a_l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem T3a_P (hG1 : G1) (M : ℕ) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1))) :
    ‖z - 1‖ = (l : ℝ) ^ (-(1 / ((l : ℝ) ^ M * (l - 1)))) :=
  ((hG1 l).1 M z hz).1

theorem T3a_Pbd (hG1 : G1) (M : ℕ) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1))) :
    0 < ‖z - 1‖ ∧ ‖z - 1‖ < 1 := by
  rw [T3a_P hG1 M z hz]
  have hl := T3a_l1 (l := l)
  have hpos : 0 < (l : ℝ) ^ M * (l - 1) := by
    apply mul_pos (pow_pos (by linarith) _); linarith
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  apply Real.rpow_lt_one_of_one_lt_of_neg hl
  have : 0 < 1 / ((l : ℝ) ^ M * (l - 1)) := by positivity
  linarith

theorem T3a_Ppow (hG1 : G1) (M j : ℕ) (hj : j ≤ M) (z : ℂ_[l])
    (hz : IsPrimitiveRoot z (l ^ (M + 1))) : ‖z ^ l ^ j - 1‖ = ‖z - 1‖ ^ l ^ j := by
  have hl := T3a_l1 (l := l)
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have h1 : IsPrimitiveRoot (z ^ l ^ j) (l ^ ((M - j) + 1)) := by
    have := hz.pow_of_dvd (pow_ne_zero j hl0) (pow_dvd_pow l (by omega : j ≤ M + 1))
    rwa [Nat.pow_div (by omega) (Nat.pos_of_ne_zero hl0), show M + 1 - j = M - j + 1 by omega] at this
  rw [T3a_P hG1 _ _ h1, T3a_P hG1 M z hz, ← Real.rpow_mul_natCast (by linarith)]
  congr 1
  have hM : (l : ℝ) ^ M = (l : ℝ) ^ (M - j) * (l : ℝ) ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [hM]
  have : (0 : ℝ) < l - 1 := by linarith
  have : (0 : ℝ) < (l : ℝ) ^ j := by positivity
  have : (0 : ℝ) < (l : ℝ) ^ (M - j) := by positivity
  push_cast
  field_simp

theorem norm_primitiveRoot_sub_one_pow (hG1 : G1) (M : ℕ) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1))) :
    ‖z - 1‖ ^ (l ^ M * (l - 1)) = (l : ℝ)⁻¹ := by
  have hl := T3a_l1 (l := l)
  rw [T3a_P hG1 M z hz, ← Real.rpow_mul_natCast (by linarith), ← Real.rpow_neg_one]
  congr 1
  have h1 : ((l ^ M * (l - 1) : ℕ) : ℝ) = (l : ℝ) ^ M * (l - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Fact.out : l.Prime).one_lt.le, Nat.cast_one]
  rw [h1]
  have : (0 : ℝ) < l - 1 := by linarith
  have : (0 : ℝ) < (l : ℝ) ^ M := by positivity
  field_simp

theorem exists_norm_algebraMap_eq_zpow (hG1 : G1) (M : ℕ) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    (c : ℚ_[l]) (hc : c ≠ 0) :
    ∃ t : ℤ, ‖(algebraMap ℚ_[l] ℂ_[l] c)‖ = ‖z - 1‖ ^ (((l ^ M * (l - 1) : ℕ) : ℤ) * t) := by
  refine ⟨c.valuation, ?_⟩
  have h1 : ‖(algebraMap ℚ_[l] ℂ_[l] c)‖ = ‖c‖ := PadicComplex.norm_extends' l c
  rw [h1, Padic.norm_eq_zpow_neg_valuation hc, zpow_mul, zpow_natCast, norm_primitiveRoot_sub_one_pow hG1 M z hz,
    inv_zpow', ]

theorem T3a_fval (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l])
    (hz : IsPrimitiveRoot z (l ^ (M + 1))) (a : ℂ_[l]) (ha : a ∈ PadicCyclotomicLayer l M) (ha0 : a ≠ 0) :
    ∃ t : ℤ, ‖a‖ = ‖z - 1‖ ^ ((l : ℤ) * t) := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have h1 : IsPrimitiveRoot (z ^ l ^ 1) (l ^ ((M - 1) + 1)) := by
    have := hz.pow_of_dvd (pow_ne_zero 1 hl0) (pow_dvd_pow l (by omega : 1 ≤ M + 1))
    rwa [Nat.pow_div (by omega) (Nat.pos_of_ne_zero hl0), show M + 1 - 1 = M - 1 + 1 by omega] at this
  have hM' : PadicCyclotomicLayer l M = PadicCyclotomicLayer l ((M - 1) + 1) := by congr 1; omega
  rw [hM'] at ha
  obtain ⟨i, hi⟩ := ((hG1 l).1 (M - 1) _ h1).2.1 a ha ha0
  refine ⟨i, ?_⟩
  rw [hi, T3a_Ppow hG1 M 1 hM z hz, pow_one, zpow_mul, zpow_natCast]

end PadicSections.G.SectionDatumSenTheory
