import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.DiagonalConjugation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.DeterminantsAndContinuity
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGaloisProofs.PrincipalSeriesFixedDimension
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section phi
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable {Q : QS G} {n : ℕ} {t : GL (Fin (2 * n + 1)) Q.x.K} {c : ℂ} {ω : Q.x.Kˣ →* ℂˣ}

theorem two_le_residueCard_splitPlace : (2 : ℝ) ≤ (Q.x.q : ℝ) := by
  have h0 : Q.x.q ≠ 0 := fun h => Q.w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Q.x.q ≠ 1 := fun h => Q.w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have : 2 ≤ Q.x.q := by omega
  exact_mod_cast this

theorem natCast_lt_q_pow (b : ℕ) : (b : ℝ) < (Q.x.q : ℝ) ^ b := by
  have h2 := two_le_residueCard_splitPlace (Q := Q)
  calc (b : ℝ) < 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self
    _ ≤ (Q.x.q : ℝ) ^ b := pow_le_pow_left₀ (by norm_num) h2 b

theorem corner_cong (ht : t.val.IsDiag) {r : ℕ} (hr : r ≤ 2 * n + 1) (b : ℕ) (hb : t = 1 ∨ ⌈rt t⌉₊ ≤ b)
    (u : Matrix (Fin r) (Fin r) Q.x.K) (hu : IsPrincipalCongruent u b) : IsPrincipalCongruent (ConjugatedMatrix₃ Q n t (upperLeftBlockEmbed (2 * n + 1) u)) 0 := by
  have hq0 : (0 : ℝ) < (Q.x.q : ℝ) := by linarith [two_le_residueCard_splitPlace (Q := Q)]
  have hs := ArtinGaloisProofs.TwistedLocalTestFunctions.norm_upperLeftBlockEmbed_sub_one_le (2 * n + 1) u b hu
  rcases hb with rfl | hb
  · have e : ConjugatedMatrix₃ Q n 1 (upperLeftBlockEmbed (2 * n + 1) u) = upperLeftBlockEmbed (2 * n + 1) u := by simp [ConjugatedMatrix₃]
    rw [e]
    have hδ : (Q.x.q : ℝ) ^ (-(b : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith [two_le_residueCard_splitPlace (Q := Q)]) (by omega)
    refine ⟨norm_entry_le_of_sub hδ hs, ?_, fun i j => ?_⟩
    · rw [ArtinGaloisProofs.SplitOrbitalConvergence.det_upperLeftBlockEmbed₂ (Q := Q) (by omega) u]; exact hu.2.1
    · simp only [Nat.cast_zero, neg_zero, zpow_zero]; exact (hs i j).trans hδ
  · have hpos : (0 : ℝ) ≤ rt t * (Q.x.q : ℝ) ^ (-(b : ℤ)) := by
      have := one_le_diagonalRatio t; positivity
    refine congruent_zero_of_norm_sub_one_le hpos ?_ fun i j => ?_
    · rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_one (by positivity)]
      have h1 : rt t ≤ (⌈rt t⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈rt t⌉₊ : ℝ) ≤ b := by exact_mod_cast hb
      linarith [natCast_lt_q_pow (Q := Q) b]
    · rw [ConjugatedMatrix₃, conj_sub_one]
      refine (conj_entry_le ht _ i j).trans ?_
      exact mul_le_mul_of_nonneg_left (hs i j) (by linarith [one_le_diagonalRatio t])

theorem conjugatedMatrix_inv_mul_mul (A₁ A₂ s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    ConjugatedMatrix₃ Q n t (A₁⁻¹ * s * A₂) = (ConjugatedMatrix₃ Q n t A₁)⁻¹ * ConjugatedMatrix₃ Q n t s * ConjugatedMatrix₃ Q n t A₂ := by
  simp only [ConjugatedMatrix₃]
  have hP : (t.val)⁻¹ = (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val := (Matrix.coe_units_inv t).symm
  have hP' : ((t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val)⁻¹ = t.val := by
    rw [← Matrix.coe_units_inv, inv_inv]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hP, hP']
  have e : t.val * (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc t.val (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val, e, Matrix.one_mul,
    ← Matrix.mul_assoc t.val (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val, e, Matrix.one_mul]

theorem basicFunction_corner_invariant (hω : IsUnramifiedLocalCharacter ω) (ht : t.val.IsDiag) {r : ℕ} (hr : r ≤ 2 * n + 1) (b : ℕ) (hb : t = 1 ∨ ⌈rt t⌉₊ ≤ b) :
    CornerLoc (conjugateMaximalCompactTestFunction Q n t c ω) r b := by
  intro s u₁ u₂ h₁ h₂
  obtain ⟨g₁, hg₁, e₁⟩ := exists_mem_KO_val_eq_of_CongO_zero (corner_cong ht hr b hb u₁ h₁)
  obtain ⟨g₂, hg₂, e₂⟩ := exists_mem_KO_val_eq_of_CongO_zero (corner_cong ht hr b hb u₂ h₂)
  refine basicFunction_congr_integralGL hω (inv_mem hg₁) hg₂ ?_
  rw [conjugatedMatrix_inv_mul_mul, Matrix.coe_units_inv, e₁, e₂]
end phi
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
