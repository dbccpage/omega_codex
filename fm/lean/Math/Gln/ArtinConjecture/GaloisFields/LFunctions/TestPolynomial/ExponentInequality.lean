import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.SupremumBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

theorem q_ge_two {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) : 2 ≤ RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have : 2 ≤ Ideal.absNorm w.asIdeal := by omega
  exact_mod_cast this

variable {k : Fld} [NumberField k] [IsCMField k]

theorem T_ge (Tw : Tower2 k) (e : ℕ) : (2 : ℝ) ^ e ≤ Tw.T e := by
  unfold Tower.T
  rw [Finset.prod_pow]
  refine pow_le_pow_left₀ (by norm_num) ?_ e
  calc (2 : ℝ) ≤ 2 ^ Tw.Sd.card := by
        have := Tw.ne.card_pos
        calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
          _ ≤ 2 ^ Tw.Sd.card := pow_le_pow_right₀ (by norm_num) this
    _ = ∏ w ∈ Tw.Sd, (2 : ℝ) := by simp
    _ ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun w _ => q_ge_two w

theorem T_inv_tendsto (Tw : Tower2 k) : Tendsto (fun i : Fam Tw => (Tw.T i.1)⁻¹) (GrowingLevelFilter Tw) (𝓝 0) := by
  have h2 : Tendsto (fun i : Fam Tw => ((1 : ℝ) / 2) ^ i.1) (GrowingLevelFilter Tw) (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp tendsto_comap
  refine squeeze_zero (fun i => inv_nonneg.2 (T_pos Tw i.1).le) (fun i => ?_) h2
  rw [div_pow, one_pow, one_div]
  exact inv_anti₀ (by positivity) (T_ge Tw i.1)

theorem exponent_le_neg_one (r n r' : ℕ) (O M : ℝ) (hn : 5 * (r + 2) ^ 2 + 5 ≤ n) (h1 : r + 2 ≤ r') (h2 : r' ≤ n)
    (hM : 2 * ((r + 3) * |O| + 2 * r + 3) ≤ M) :
    ((2 * n + 1 : ℕ) : ℝ) * (r + 11 / 5) * O +
      M * (((2 * n + 1 : ℕ) : ℝ) * (r + 6 / 5) - (r' * (((2 * n + 1 : ℕ) : ℝ) - r'))) +
        2 * ((2 * n + 1 : ℕ) : ℝ) * (r + 1) ≤ -1 := by
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNdef
  have hN : N = 2 * n + 1 := by rw [hNdef]; push_cast; ring
  have hr1 : (r : ℝ) + 2 ≤ r' := by exact_mod_cast h1
  have hr2 : (r' : ℝ) ≤ n := by exact_mod_cast h2
  have hn' : 5 * ((r : ℝ) + 2) ^ 2 + 5 ≤ n := by exact_mod_cast hn
  have hb : ((r : ℝ) + 2) * (N - (r + 2)) ≤ r' * (N - r') := by
    have : 0 ≤ ((r' : ℝ) - (r + 2)) * (N - r' - (r + 2)) := by
      apply mul_nonneg <;> [linarith; (rw [hN]; linarith)]
    nlinarith
  have hO : (r + 11 / 5 : ℝ) * O ≤ (r + 3) * |O| := by
    have := le_abs_self O
    have := abs_nonneg O
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hN0 : (1 : ℝ) ≤ N := by rw [hN]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hgap : N * (r + 6 / 5) - r' * (N - r') ≤ -(N / 2) := by
    have : N * (r + 6 / 5) - (r + 2) * (N - (r + 2)) ≤ -(N / 2) := by rw [hN]; nlinarith
    linarith
  have e1 : N * (r + 11 / 5) * O ≤ N * ((r + 3) * |O|) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hO (by linarith)
  have e2 : M * (N * (r + 6 / 5) - r' * (N - r')) ≤ M * (-(N / 2)) := mul_le_mul_of_nonneg_left hgap hM0
  have e3 : N * ((r + 3) * |O|) + M * (-(N / 2)) + 2 * N * (r + 1) = N * ((r + 3) * |O| + 2 * (r + 1) - M / 2) := by ring
  have e4 : (r + 3) * |O| + 2 * (r + 1) - M / 2 ≤ -1 := by linarith
  have e5 : N * ((r + 3) * |O| + 2 * (r + 1) - M / 2) ≤ N * (-1) := mul_le_mul_of_nonneg_left e4 (by linarith)
  linarith

end ArtinGaloisProofs.a12_s12
