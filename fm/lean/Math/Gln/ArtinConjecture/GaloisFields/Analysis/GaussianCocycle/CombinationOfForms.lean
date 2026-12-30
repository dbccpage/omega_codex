import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.TermDerivative
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.DecayAtInfinity
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.DecayAtZero
set_option autoImplicit false
open Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianConvergence
open ArtinGalois.Z

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem comb_herm (H : J → Matrix J J ℂ) (s : J → ℝ) :
    Matrix.of (∑ r, (s r : ℂ) • H r : Matrix J J ℂ) + (Matrix.of (∑ r, (s r : ℂ) • H r : Matrix J J ℂ))ᴴ
      = ∑ r, (s r : ℂ) • (Matrix.of (H r : J → J → ℂ) + (Matrix.of (H r : J → J → ℂ))ᴴ) := by
  ext a b
  have h1 : ∀ c d, (Matrix.of (∑ r, (s r : ℂ) • H r : Matrix J J ℂ)) c d = ∑ r, (s r : ℂ) * H r c d := fun c d => by
    show (∑ r, (s r : ℂ) • H r : Matrix J J ℂ) c d = _
    rw [Matrix.sum_apply]; simp
  have h2 : ∀ r c d, (Matrix.of (H r : J → J → ℂ)) c d = H r c d := fun r c d => rfl
  simp only [Matrix.add_apply, Matrix.conjTranspose_apply, h1, h2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_add_distrib, mul_add]

theorem dom_comb (H : J → Matrix J J ℂ) (hH : ∀ r, (H r : J → J → ℂ) ∈ Dom J) (s : J → ℝ)
    (hs : ∀ r, 0 ≤ s r) (r0 : J) (hr0 : 0 < s r0) :
    ((∑ r, (s r : ℂ) • H r : Matrix J J ℂ) : J → J → ℂ) ∈ Dom J := by
  show (Matrix.of (∑ r, (s r : ℂ) • H r : Matrix J J ℂ) + (Matrix.of (∑ r, (s r : ℂ) • H r : Matrix J J ℂ))ᴴ).PosDef
  rw [comb_herm, ← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
  refine Matrix.PosDef.add_posSemidef ((hH r0).smul (Complex.zero_lt_real.mpr hr0)) ?_
  exact Matrix.posSemidef_sum _ fun r _ => (hH r).posSemidef.smul (Complex.zero_le_real.mpr (hs r))


omit [DecidableEq J] in
theorem S_compact : IsCompact ({s : J → ℝ | ∀ r, 0 ≤ s r} ∩ Metric.sphere 0 1) := by
  refine (isCompact_sphere (0 : J → ℝ) 1).inter_left ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)

omit [DecidableEq J] in
theorem S_pos {s : J → ℝ} (hs : s ∈ {s : J → ℝ | ∀ r, 0 ≤ s r} ∩ Metric.sphere 0 1) : ∃ r, 0 < s r := by
  by_contra h
  push Not at h
  have h0 : s = 0 := funext fun r => le_antisymm (h r) (hs.1 r)
  have h1 := hs.2
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at h1
  exact zero_ne_one h1

def comb (H : J → Matrix J J ℂ) (s : J → ℝ) : J → J → ℂ := fun a b => ∑ r, (s r : ℂ) * H r a b

omit [DecidableEq J] in
theorem comb_eq (H : J → Matrix J J ℂ) (s : J → ℝ) : Matrix.of (comb H s) = ∑ r, (s r : ℂ) • H r := by
  ext a b
  simp [comb, Matrix.sum_apply]

omit [DecidableEq J] in
theorem comb_cont (H : J → Matrix J J ℂ) : Continuous (comb H) := by
  unfold comb
  exact continuous_pi fun a => continuous_pi fun b => continuous_finsetSum _ fun r _ =>
    (Complex.continuous_ofReal.comp (continuous_apply r)).mul continuous_const

omit [DecidableEq J] in
theorem comb_smul (H : J → Matrix J J ℂ) (m : ℝ) (s : J → ℝ) : comb H (m • s) = m • comb H s := by
  funext a b
  simp only [comb, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum, Complex.ofReal_mul, mul_assoc]

omit [DecidableEq J] in
theorem weight_le (t : J → ℝ) :
    (if ‖t‖ ≤ 1 then ‖t‖ ^ (2 * Fintype.card J) else (‖t‖ ^ (2 * Fintype.card J))⁻¹) ≤
      2 ^ Fintype.card J * ∏ r, (1 + t r ^ 2)⁻¹ := by
  set m := ‖t‖ with hmdef
  set n := Fintype.card J
  have m0 : 0 ≤ m := norm_nonneg t
  have hprod : ∏ r, (1 + t r ^ 2) ≤ (1 + m ^ 2) ^ n := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset J)) (f := fun r => 1 + t r ^ 2) (g := fun _ => 1 + m ^ 2)
      (fun r _ => by positivity) fun r _ => by
      have h1 : |t r| ≤ m := by simpa [Real.norm_eq_abs] using norm_le_pi_norm t r
      have h2 : t r ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    simpa [Finset.prod_const, Finset.card_univ] using this
  have hpos : 0 < ∏ r, (1 + t r ^ 2) := Finset.prod_pos fun r _ => by positivity
  rw [Finset.prod_inv_distrib, le_mul_inv_iff₀ hpos]
  split_ifs with h
  · calc m ^ (2 * n) * ∏ r, (1 + t r ^ 2) ≤ 1 * ∏ r, (1 + t r ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ m0 h) hpos.le
      _ ≤ (1 + m ^ 2) ^ n := by rw [one_mul]; exact hprod
      _ ≤ 2 ^ n := by
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · push Not at h
    have hm2 : 0 < m ^ (2 * n) := by positivity
    rw [inv_mul_le_iff₀ hm2]
    calc ∏ r, (1 + t r ^ 2) ≤ (1 + m ^ 2) ^ n := hprod
      _ ≤ (2 * m ^ 2) ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith) n
      _ = m ^ (2 * n) * 2 ^ n := by rw [mul_pow, ← pow_mul, mul_comm]

end ArtinGaloisProofs.GaussianConvergence
