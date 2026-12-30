import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWhittakerGauge
open SymplecticTransfer AdelicSymplecticBasics ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} {N : ℕ}

theorem q_ge : 1 ≤ RamanujanSelberg.q w := (one_lt_residueCard₇ w).le

theorem norm_modulus_half_le (b : Fin N → ℤ) : ‖dl w (1 / 2) b‖ ≤ (RamanujanSelberg.q w ^ N) ^ (∑ i, (b i).natAbs) := by
  unfold dl
  have hq : 1 ≤ RamanujanSelberg.q w := q_ge
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
    ← pow_mul, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hq
  have key : ∀ i : Fin N, -(1 / 2 : ℝ) * (((N : ℝ) - 1 - 2 * i.val) * b i) ≤ N * |(b i : ℝ)| := by
    intro i
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hc : |((N : ℝ) - 1 - 2 * i.val)| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [neg_abs_le (((N : ℝ) - 1 - 2 * i.val) * b i), abs_mul ((N : ℝ) - 1 - 2 * i.val) (b i : ℝ),
      mul_le_mul_of_nonneg_right hc (abs_nonneg (b i : ℝ)), abs_nonneg (b i : ℝ)]
  have e : ((N * ∑ i, (b i).natAbs : ℕ) : ℝ) = ∑ i : Fin N, N * |(b i : ℝ)| := by
    rw [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => key i

theorem abs_le_S (b : Fin N → ℤ) (i : Fin N) : |(b i : ℝ)| ≤ ((∑ j, (b j).natAbs : ℕ) : ℝ) := by
  have := Finset.single_le_sum (f := fun j => (b j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this

theorem schur_bd (b : Fin N → ℤ) (hb : Antitone b) (y : Fin N → ℂ) (hy : ∀ i, ‖y i‖ = 1) :
    ‖SymplecticTransfer.schur b y‖ ≤ ((4 : ℝ) ^ (N * N)) ^ (∑ i, (b i).natAbs) := by
  obtain ⟨π, h⟩ := WhittakerFunctionals.inSchurBd N b y hb (fun i h0 => by simpa [h0] using hy i)
  refine h.trans ?_
  simp only [hy, _root_.one_zpow, Finset.prod_const_one, mul_one]
  set S := ∑ i, (b i).natAbs
  have hf : ∀ i, ∀ j ∈ Finset.Ioi i, 1 + (b i : ℝ) - b j ≤ (4 : ℝ) ^ S := by
    intro i j _
    have h1 : ((2 * S + 1 : ℕ) : ℝ) ≤ ((2 ^ (2 * S) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at h1
    have e4 : (4 : ℝ) ^ S = 2 ^ (2 * S) := by rw [pow_mul]; norm_num
    rw [e4]
    have := abs_le_S b i; have := abs_le_S b j
    nlinarith [le_abs_self (b i : ℝ), neg_abs_le (b j : ℝ)]
  have hf0 : ∀ i, ∀ j ∈ Finset.Ioi i, 0 ≤ 1 + (b i : ℝ) - b j := by
    intro i j hj
    have h2 : b j ≤ b i := hb (Finset.mem_Ioi.1 hj).le
    have : (b j : ℝ) ≤ b i := by exact_mod_cast h2
    linarith
  calc ∏ i, ∏ j ∈ Finset.Ioi i, (1 + (b i : ℝ) - b j) ≤ ∏ _i : Fin N, ((4 : ℝ) ^ S) ^ N := by
        apply Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (hf0 i))
        intro i _
        calc ∏ j ∈ Finset.Ioi i, (1 + (b i : ℝ) - b j) ≤ ∏ _j ∈ Finset.Ioi i, (4 : ℝ) ^ S :=
              Finset.prod_le_prod₀ (hf0 i) (hf i)
          _ = ((4 : ℝ) ^ S) ^ (Finset.Ioi i).card := Finset.prod_const _
          _ ≤ ((4 : ℝ) ^ S) ^ N := pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
              (by simpa using Finset.card_le_univ (Finset.Ioi i))
    _ = ((4 : ℝ) ^ (N * N)) ^ S := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 1; ring

theorem norm_casselmanShalika_le (b : Fin N → ℤ) (y : Fin N → ℂ) (hy : ∀ i, ‖y i‖ = 1) :
    ‖casselmanShalikaValue₂ w b y‖ ≤ (RamanujanSelberg.q w ^ N * (4 : ℝ) ^ (N * N)) ^ (∑ i, (b i).natAbs) := by
  unfold casselmanShalikaValue₂
  split_ifs with hb
  · rw [norm_mul, mul_pow]
    exact mul_le_mul (norm_modulus_half_le b) (schur_bd b hb y hy) (norm_nonneg _) (by have := @q_ge k _ _ w; positivity)
  · rw [norm_zero]; have := @q_ge k _ _ w; positivity

theorem antitone_of_casselmanShalika_ne_zero {b : Fin N → ℤ} {y : Fin N → ℂ} (h : casselmanShalikaValue₂ w b y ≠ 0) : Antitone b := by
  unfold casselmanShalikaValue₂ at h
  split_ifs at h with hb
  · exact hb
  · exact absurd rfl h

end ArtinGaloisProofs.UnramifiedWhittakerGauge
