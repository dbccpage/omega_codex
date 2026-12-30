import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.Statement
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.PadicExponentialRadius
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)
include C

def IsLevelDatum (z : C.toCe.Z l) (n : ℕ) (u x y : K) : Prop := x ∈ C.A ∧ y ∈ C.B ∧ U1 u ∧ U1 x ∧ U1 y ∧
  C.toCe.at z n = C.toCe.cl u ∧ u ^ l ^ n = x * y

theorem prime_smul_level_succ (z : C.toCe.Z l) (n : ℕ) : l • C.toCe.at z (n + 1) = C.toCe.at z n := by
  have h := congrArg Subtype.val (smul_succ_eq_of_mem_system z.1 z.2 n)
  simpa [Ce.at] using h

theorem prime_pow_smul_level_add (z : C.toCe.Z l) (n k : ℕ) : (l ^ k) • C.toCe.at z (n + k) = C.toCe.at z n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ← add_assoc, prime_smul_level_succ C z, ih]

theorem unit_class_mul (hN1 : N1) (u v : K) (hu : IsUnit u) (hv : IsUnit v) :
    C.toCe.cl (u * v) = C.toCe.cl u + C.toCe.cl v := ((hN1 K C.toCe).2.1 u v hu hv).1

theorem unit_class_pow (hN1 : N1) (u : K) (hu : IsUnit u) (m : ℕ) : C.toCe.cl (u ^ m) = m • C.toCe.cl u := by
  induction m with
  | zero => simp [Ce.cl]
  | succ m ih => rw [pow_succ, unit_class_mul C hN1 _ _ (hu.pow m) hu, ih, succ_nsmul]

theorem norm_laurent_const_le₂ (s : ℂ_[l]) : ‖C.c s‖ ≤ ‖s‖ :=
  (C.nr (C.c s) ‖s‖ (norm_nonneg _)).mpr (fun j i => by rw [C.cs]; split_ifs <;> simp)

theorem norm_prime_pow_natCast_le (n : ℕ) : ‖((l ^ n : ℕ) : K)‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
  rw [← map_natCast C.c]
  refine (norm_laurent_const_le₂ C _).trans (le_of_eq ?_)
  rw [Nat.cast_pow, norm_pow, PadicSections.G.PadicExpConvergenceBall.norm_l, inv_pow]


theorem unitClass_one_eq_zero : C.toCe.cl (1 : K) = 0 := by simp [Ce.cl]

theorem exists_levelDatum (hN1 : N1) (z : C.toCe.Z l) (hz : C.toCe.at z 0 = 0) (n : ℕ) :
    ∃ u x y, IsLevelDatum C z n u x y := by
  have hg : C.toCe.at z n ∈ C.toCe.G 1 := (z.1 n).2
  obtain ⟨w, -, hw1, -, hgw⟩ := (((hN1 K C.toCe).2.2 1 zero_le_one).1 (C.toCe.at z n)).mp hg
  have hu : U1 (1 + w) := by simpa [U1] using hw1
  have uu : IsUnit (1 + w) := isUnit_of_oneUnit₂ C _ hu
  have hc : C.toCe.cl ((1 + w) ^ l ^ n) = C.toCe.cl 1 := by
    rw [unit_class_pow C hN1 _ uu, ← hgw, unitClass_one_eq_zero C]
    have := prime_pow_smul_level_add C z 0 n
    rw [zero_add] at this
    rw [this, hz]
  obtain ⟨x, hx, y, hy, ux, uy, he⟩ := ((hN1 K C.toCe).2.1 _ 1 (uu.pow _) isUnit_one).2.mp hc
  exact ⟨1 + w, x, y, hx, hy, hu, ux, uy, hgw, by rw [he, one_mul]⟩


theorem levelDatum_pow_of_add (hN1 : N1) (z : C.toCe.Z l) (n k : ℕ) (v x y : K) (h : IsLevelDatum C z (n + k) v x y) :
    IsLevelDatum C z n (v ^ l ^ k) x y := by
  obtain ⟨hx, hy, hv, ux, uy, hc, he⟩ := h
  refine ⟨hx, hy, oneUnit_pow₂ C v hv _, ux, uy, ?_, ?_⟩
  · rw [unit_class_pow C hN1 _ (isUnit_of_oneUnit₂ C v hv), ← hc, prime_pow_smul_level_add C z n k]
  · rw [← pow_mul, ← pow_add, add_comm k n, he]

theorem norm_logDeriv_sub_le_of_levelDatum (hN1 : N1) (hL1 : L1) (hL3 : L3) (z : C.toCe.Z l) (n : ℕ) (u x y u' x' y' : K)
    (h : IsLevelDatum C z n u x y) (h' : IsLevelDatum C z n u' x' y') :
    ‖LaurentLogarithmicDerivative C x - LaurentLogarithmicDerivative C x'‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
  obtain ⟨hx, hy, hu, ux, uy, hc, he⟩ := h
  obtain ⟨hx', hy', hu', ux', uy', hc', he'⟩ := h'
  obtain ⟨a, ha, b, hb, ua, ub, hab⟩ :=
    ((hN1 K C.toCe).2.1 u u' (isUnit_of_oneUnit₂ C u hu) (isUnit_of_oneUnit₂ C u' hu')).2.mp (hc.symm.trans hc')
  have e : x * y = (x' * a ^ l ^ n) * (y' * b ^ l ^ n) := by
    rw [← he, hab, mul_pow, mul_pow, he']; ring
  have uxa : U1 (x' * a ^ l ^ n) := oneUnit_mul₂ C _ _ ux' (oneUnit_pow₂ C a ua _)
  have hq := laurentLogarithmicDerivative_eq_of_mul_eq C hN1 hL1 hL3 x _ y _ hx (mul_mem hx' (pow_mem ha _)) hy (mul_mem hy' (pow_mem hb _))
    ux uxa uy e
  rw [hq, laurentLogarithmicDerivative_mul C hL1 _ _ (isUnit_of_oneUnit₂ C x' ux') ((isUnit_of_oneUnit₂ C a ua).pow _),
    laurentLogarithmicDerivative_pow C hL1 a (isUnit_of_oneUnit₂ C a ua), add_sub_cancel_left]
  calc ‖((l ^ n : ℕ) : K) * LaurentLogarithmicDerivative C a‖ ≤ ‖((l ^ n : ℕ) : K)‖ * ‖LaurentLogarithmicDerivative C a‖ := norm_mul_le _ _
    _ ≤ ((l : ℝ) ^ n)⁻¹ * 1 := by
        gcongr
        · exact norm_prime_pow_natCast_le C n
        · exact norm_laurentLogarithmicDerivative_le_one C hL1 a ua
    _ = ((l : ℝ) ^ n)⁻¹ := mul_one _

end D
end PadicSections.G.LocalCurveModels
