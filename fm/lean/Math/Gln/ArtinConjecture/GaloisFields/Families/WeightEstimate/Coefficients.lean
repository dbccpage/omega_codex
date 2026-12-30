import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.AnticoncentrationTransfer
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.BasicEstimates
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

theorem conjPl_self_iff {k : Fld} [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace w w ↔ conjOf w = w := by
  constructor
  · intro h
    rw [ArtinGaloisProofs.g1true.conjOf_eq]
    exact (ArtinGaloisProofs.g1true.conjPl_eq h).symm
  · intro h
    have := ArtinGaloisProofs.g1true.isConjugatePlace_cv w
    rw [← ArtinGaloisProofs.g1true.conjOf_eq, h] at this
    exact this

theorem iota_toPlaceNat {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (p : (places k).P) (h : wOf p ∉ Tw.S) :
    iota (Tw := Tw) ((⟨wOf p, h⟩ : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}), ArtinGalois.AW.Places.deg p) = p := by
  have e := (Equiv.ofBijective _ (ArtinGaloisProofs.g1true.toPlaceNat_bij (k := k))).symm_apply_apply p
  simp only [Equiv.ofBijective_apply] at e
  exact e

theorem mu_iota {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (q : ArtinGalois.InducedDatumApproximation.PS Tw.toTower) (hq : 0 < q.2) :
    ArtinGalois.AW.Places.mu (B := places k) (iota q) = ArtinGalois.InducedDatumApproximation.mu q.1.1 q.2 := by
  have hs := iota_spec q hq
  unfold ArtinGalois.AW.Places.mu ArtinGalois.InducedDatumApproximation.mu
  rw [hs.2, conjPl_self_iff, ← hs.1]
  have key : (places k).split (ArtinGalois.AW.Places.pl (iota q)) ↔ conjOf (wOf (iota q)) ≠ wOf (iota q) := by
    show conjOf (iota q).1.1.1 ≠ (iota q).1.1.1 ↔ _
    unfold wOf
    split_ifs
    · rw [ArtinGaloisProofs.g1true.conjOf_conjOf]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
    · exact Iff.rfl
  by_cases h : (places k).split (ArtinGalois.AW.Places.pl (iota q))
  · have h' := key.1 h
    simp [h, h']
  · have h' : conjOf (wOf (iota q)) = wOf (iota q) := not_not.1 (fun e => h (key.2 e))
    simp [h, h']

theorem nm_of_towerPlace {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (q : ArtinGalois.InducedDatumApproximation.PS Tw.toTower) (hq : 0 < q.2) :
    ((ArtinGalois.AW.Places.nm (B := places k) (iota q) : ℕ) : ℝ) = RamanujanSelberg.q q.1.1 ^ q.2 := by
  rw [ArtinGaloisProofs.g1true.absNorm_wOf, (iota_spec q hq).1, (iota_spec q hq).2]
  unfold RamanujanSelberg.q
  push_cast
  rfl


def truncatedCoefficient {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (Δ : Dat k) (Y : ℝ) (u : ℂ) (p : (places k).P) : ℂ :=
  if wOf p ∉ Tw.S ∧ (ArtinGalois.AW.Places.nm (B := places k) p : ℝ) ≤ Y then
    Δ (wOf p) (ArtinGalois.AW.Places.deg p) * (Real.sqrt (ArtinGalois.AW.Places.deg p) : ℂ) /
      ((ArtinGalois.AW.Places.deg p : ℂ) * ((RamanujanSelberg.q (wOf p) : ℝ) : ℂ) ^ ((ArtinGalois.AW.Places.deg p : ℂ) * (1 / 2 + u)))
  else 0

theorem coef_mul (Δv s μ : ℂ) (Q : ℝ) (m : ℕ) (hm : 0 < m) (u : ℂ) :
    Δv * (Real.sqrt m : ℂ) / ((m : ℂ) * (Q : ℂ) ^ ((m : ℂ) * (1 / 2 + u))) * ((s - μ) / (Real.sqrt m : ℂ)) =
      Δv * (s - μ) / ((m : ℂ) * (Q : ℂ) ^ ((m : ℂ) * (1 / 2 + u))) := by
  have h : (Real.sqrt m : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
    exact_mod_cast hm.ne'
  rw [div_mul_div_comm, show Δv * (Real.sqrt m : ℂ) * (s - μ) = Δv * (s - μ) * (Real.sqrt m : ℂ) by ring]
  exact mul_div_mul_right _ _ h

theorem coef_norm (Δv : ℂ) (Q : ℝ) (hQ : 1 ≤ Q) (m : ℕ) (hm : 0 < m) (u : ℂ) (β θ : ℝ) (hu : u.re = -β)
    (hθ : θ ≤ 6 * β) :
    ‖Δv * (Real.sqrt m : ℂ) / ((m : ℂ) * (Q : ℂ) ^ ((m : ℂ) * (1 / 2 + u)))‖ ^ 2 * (Q ^ m) ^ θ ≤
      ‖Δv * star Δv / ((m : ℂ) * (Q : ℂ) ^ ((m : ℂ) * (1 + ((-(8 * β) : ℝ) : ℂ))))‖ := by
  have hQ0 : 0 < Q := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : ‖(Q : ℂ) ^ ((m : ℂ) * (1 / 2 + u))‖ = Q ^ ((m : ℝ) * (1 / 2 - β)) := by
    have hre : ((m : ℂ) * (1 / 2 + u)).re = (m : ℝ) * (1 / 2 - β) := by
      rw [show (1 / 2 : ℂ) + u = ((1 / 2 : ℝ) : ℂ) + u by push_cast; ring,
        show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, hu]
      ring
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0, hre]
  have e2 : ‖(Q : ℂ) ^ ((m : ℂ) * (1 + ((-(8 * β) : ℝ) : ℂ)))‖ = Q ^ ((m : ℝ) * (1 - 8 * β)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    congr 1
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    ring
  have hs : ‖(Real.sqrt m : ℂ)‖ = Real.sqrt m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [norm_div, norm_mul, norm_star, Complex.norm_natCast, e1, e2, hs]
  have hp1 : 0 < Q ^ ((m : ℝ) * (1 / 2 - β)) := Real.rpow_pos_of_pos hQ0 _
  have hp2 : 0 < Q ^ ((m : ℝ) * (1 - 8 * β)) := Real.rpow_pos_of_pos hQ0 _
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hQm : (Q ^ m) ^ θ = Q ^ ((m : ℝ) * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
  rw [hQm, div_pow, mul_pow, mul_pow, hsq]
  have hpow : (Q ^ ((m : ℝ) * (1 / 2 - β))) ^ 2 = Q ^ ((m : ℝ) * (1 - 2 * β)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; congr 1; push_cast; ring
  rw [hpow]
  have key : Q ^ ((m : ℝ) * θ) * Q ^ ((m : ℝ) * (1 - 8 * β)) ≤ Q ^ ((m : ℝ) * (1 - 2 * β)) := by
    rw [← Real.rpow_add hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith)
  have hΔ : 0 ≤ ‖Δv‖ := norm_nonneg _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖Δv‖ ^ 2 * m * Q ^ ((m : ℝ) * θ) * ((m : ℝ) * Q ^ ((m : ℝ) * (1 - 8 * β))) ≤
      ‖Δv‖ * ‖Δv‖ * ((m : ℝ) ^ 2 * Q ^ ((m : ℝ) * (1 - 2 * β))) := by
    have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ ‖Δv‖ ^ 2 * (m : ℝ) ^ 2)
    nlinarith [this]
  linarith [this]


end ArtinGaloisProofs.TraceWeightEstimate
