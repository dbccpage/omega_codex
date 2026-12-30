import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedZetaIntegral.SphericalIntegralSeries
import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.PowerSeriesIdentity
set_option autoImplicit false
open NumberField Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.z6sph
open RankinSelbergTheory.SphericalWhittaker SymplecticTransfer

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F}

theorem fib (c : HermiteFormIndex n v → ℂ) (z : ℂ) (hs : Summable fun i => ‖c i * z ^ dgr i‖) :
    HasSum (fun d : ℕ => (∑ i ∈ HermiteIndicesOfDegree v n d, c i) * z ^ d) (∑' i, c i * z ^ dgr i) := by
  have e : ∀ d : ℕ, ∀ G : HermiteFormIndex n v → ℂ, ∑' b : (dgr : HermiteFormIndex n v → ℕ) ⁻¹' {d}, G b = ∑ i ∈ HermiteIndicesOfDegree v n d, G i := by
    intro d G
    rw [show (dgr : HermiteFormIndex n v → ℕ) ⁻¹' {d} = (HermiteIndicesOfDegree v n d : Set (HermiteFormIndex n v)) by ext; simp [mem_Id]]
    exact Finset.tsum_subtype' (HermiteIndicesOfDegree v n d) G
  have h1 := hs.of_norm.hasSum.tsum_fiberwise (dgr : HermiteFormIndex n v → ℕ)
  refine Eq.subst (motive := fun G => HasSum G _) ?_ h1
  funext d
  rw [e d fun i => c i * z ^ dgr i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [mem_Id.1 hi]

theorem exists_s {q : ℝ} (hq : 1 < q) {X : ℂ} (hX : X ≠ 0) :
    ∃ s : ℂ, (q : ℂ) ^ (-s) = X ∧ s.re = -Real.log ‖X‖ / Real.log q := by
  have hl : 0 < Real.log q := Real.log_pos hq
  refine ⟨-(Complex.log X) / (Real.log q : ℂ), ?_, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (zero_lt_one.trans hq).ne'),
      ← Complex.ofReal_log (zero_lt_one.trans hq).le, neg_div, neg_neg,
      mul_div_cancel₀ _ (by exact_mod_cast hl.ne'), Complex.exp_log hX]
  · rw [Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]

theorem re_gt {q : ℝ} (hq : 1 < q) {X : ℂ} (hX : 0 < ‖X‖) {M : ℝ} (h : ‖X‖ < q ^ (-M)) :
    M < -Real.log ‖X‖ / Real.log q := by
  have hl : 0 < Real.log q := Real.log_pos hq
  have h1 : Real.log ‖X‖ < Real.log (q ^ (-M)) := Real.log_lt_log hX h
  rw [Real.log_rpow (zero_lt_one.trans hq)] at h1
  rw [lt_div_iff₀ hl]
  linarith

theorem rp2 {q : ℝ} (hq : 0 < q) (d : ℕ) (r : ℝ) : (q⁻¹ ^ d) ^ r = (q ^ (-r)) ^ d := by
  rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast q d, ← Real.rpow_mul hq.le,
    ← Real.rpow_natCast (q ^ (-r)) d, ← Real.rpow_mul hq.le, ← Real.rpow_neg hq.le]
  congr 1
  ring

theorem cpow_split (d : ℕ) (E s : ℂ) :
    ((((qv v)⁻¹ ^ d : ℝ)) : ℂ) ^ (E + s) = ((qv v : ℂ) ^ (-E)) ^ d * ((qv v : ℂ) ^ (-s)) ^ d := by
  have q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ v).ne'
  rw [ArtinGaloisProofs.SphericalGodementJacquet.cpow_deg, neg_add, Complex.cpow_add _ _ q0, mul_pow]

theorem coef_bd {e r : ℝ} (d : ℕ) {z : ℂ} (hz : ‖z‖ ≤ qv v ^ (e - r)) :
    ‖((qv v : ℂ) ^ (-(e : ℂ))) ^ d * z ^ d‖ ≤ (qv v ^ (-r)) ^ d := by
  have q0 := residueCard_pos₃ v
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos q0, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have : qv v ^ (-(e : ℂ)).re * qv v ^ (e - r) = qv v ^ (-r) := by
    rw [← Real.rpow_add q0]; congr 1; simp; ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

end ArtinGaloisProofs.z6sph
