import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelLocalCharacters
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def LevelNormProduct (S : Finset (Pl E)) (n N : ℕ) : ℝ := ∏ᶠ w : SymplecticTransfer.Pf E S, ‖toV w.1 (N : E)‖ ^ n
theorem prod_all_nat {N : ℕ} (hN : N ≠ 0) :
    ∏ᶠ v : Pl E, ‖toV v (N : E)‖ = ((N : ℝ) ^ Module.finrank ℚ E)⁻¹ := by
  have hN' : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h := CellEstimates.prod_S_mul_finiteAbsOutside (F := E) ∅ hN'
  rw [Finset.prod_empty, one_mul, CellEstimates.finiteAbsOutside_eq_finprod] at h
  simp only [Finset.notMem_empty, if_false] at h
  simp only [norm_toV_eq_absv]
  rw [h]
  have : (N : E) = algebraMap ℚ E (N : ℚ) := by simp
  rw [this, Algebra.norm_algebraMap]
  simp
theorem nat_pos {N : ℕ} (hN : N ≠ 0) (v : Pl E) : 0 < ‖toV v (N : E)‖ :=
  norm_pos_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 hN))
theorem nat_le (N : ℕ) (v : Pl E) : ‖toV v (N : E)‖ ≤ 1 := by
  rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one _ N
theorem fp_nat_pos (S : Finset (Pl E)) {N : ℕ} (hN : N ≠ 0) : 0 < ∏ᶠ v : SymplecticTransfer.Pf E S, ‖toV v.1 (N : E)‖ :=
  fp_pos (f := fun v : SymplecticTransfer.Pf E S => ‖toV v.1 (N : E)‖) fun v => nat_pos hN v.1
theorem fp_nat_ge (S : Finset (Pl E)) {N : ℕ} (hN : N ≠ 0) :
    ((N : ℝ) ^ Module.finrank ℚ E)⁻¹ ≤ ∏ᶠ v : SymplecticTransfer.Pf E S, ‖toV v.1 (N : E)‖ := by
  rw [← prod_all_nat hN, fp_split S (hasFiniteMulSupport_norm_toCompletion (Nat.cast_ne_zero.2 hN))]
  exact mul_le_of_le_one_left (fp_nat_pos S hN).le
    (Finset.prod_le_one₀ (fun v _ => (nat_pos hN v).le) fun v _ => nat_le N v)
theorem VN_eq_finprod_norm_pow (S : Finset (Pl E)) (n : ℕ) {N : ℕ} (hN : N ≠ 0) :
    LevelNormProduct S n N = (∏ᶠ v : SymplecticTransfer.Pf E S, ‖toV v.1 (N : E)‖) ^ n := by
  unfold LevelNormProduct; rw [finprod_pow (fin_sub S (hasFiniteMulSupport_norm_toCompletion (Nat.cast_ne_zero.2 hN)))]
theorem hVN (S : Finset (Pl E)) (n N : ℕ) (hN : N ≠ 0) :
    0 < LevelNormProduct S n N ∧ (LevelNormProduct S n N)⁻¹ ≤ (N : ℝ) ^ (Module.finrank ℚ E * n) := by
  have h0 := fp_nat_pos S hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  refine ⟨VN_eq_finprod_norm_pow S n hN ▸ pow_pos h0 n, ?_⟩
  rw [VN_eq_finprod_norm_pow S n hN, ← inv_pow, pow_mul]
  gcongr
  rw [inv_le_comm₀ h0 (by positivity)]; exact fp_nat_ge S hN
end KernelLocalCharacters
end UnitaryConverseTheorem
