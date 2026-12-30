import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.ConstantSizes
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def Kf (N A R n P₀ : ℕ) (Kk y KM0 KV Km Kmax : ℝ) : ℝ :=
  Real.exp (N * (3 * ((A - 1 : ℕ) : ℝ))) * (Kk / y) * Real.pi * 4 ^ A * (Km * ((P₀ : ℝ) + 1) ^ n * Kmax ^ n) *
    ((2 * A + 1) * KV * ((KM0 + 1) * (Kk / (3 * y) + 1) * ((R : ℝ) + 2)) ^ (2 * A + 1) +
      ((KM0 + 1) * (Kk / (3 * y) + 1) * ((R : ℝ) + 2)) ^ (2 * A + 2))

lemma final_arith (hAx : W.Ax c) (he : ArtinGaloisProofs.IdlePieceBound.Env W c i) {e₂ C' KM0 KV Km Kk KA KL ε : ℝ} {r nB : ℕ}
    (he₂ : 0 ≤ e₂) (hKM0 : 0 ≤ KM0) (hKV : 0 ≤ KV) (hKm : 0 ≤ Km) (hKk : 0 ≤ Kk) (hε : 0 < ε)
    (hεn : ε * (((2 * c.A + 1) * c.R) ^ 2 + (2 * c.A + 1) * c.R + 2 * c.A + (nB + 2 * c.A) : ℕ) ≤ 1)
    (hr : r ≤ 2 * c.A)
    (hN1 : 2 + (max C' 0 + 3 * e₂ * c.y) * (2 * c.A + 1) ≤ W.N)
    (hN2 : 2 + (max C' 0 + 3 * e₂ * c.y) * (2 * c.A + 2) ≤ W.N * ((c.A + 3) * c.y)) :
    (W.X i ^ (c.A - 1)) ^ (c.y + 3 * W.ι i) * W.T i * (Kk / (c.y + 3 * W.ι i)) * Real.pi *
      ∑ s : Finset (Fin r), SignTermBound (KM0 * W.T i ^ C' + 1) (KV * W.X i ^ (-(c.A : ℝ))) (KM0 * W.T i ^ C') (W.X i)
        ((W.T i ^ e₂) ^ (3 * c.y) * (Kk / (3 * c.y)))
        (BdI Km (max 1 (max KA KL) * W.T i ^ ε) ((2 * c.A + 1) * c.R) (2 * c.A) (nB + 2 * c.A))
        (W.ι i + c.y) c.R s.card ≤
      Kf W.N c.A c.R (((2 * c.A + 1) * c.R) ^ 2 + (2 * c.A + 1) * c.R + 2 * c.A + (nB + 2 * c.A))
        ((2 * c.A + 1) * c.R) Kk c.y KM0 KV Km (max 1 (max KA KL)) := by
  have hy := ArtinGaloisProofs.IdlePieceBound.y_pos (c := c)
  have hι := he.hi
  have hT1 : 1 ≤ W.T i := by linarith [he.hT]
  have hT0 : 0 < W.T i := by linarith
  have hX1 : 1 ≤ W.X i := one_le_pow₀ hT1
  have hX0 : 0 < W.X i := by linarith
  set τ := W.T i with hτ
  set X := W.X i with hX
  set q := max C' 0 + 3 * e₂ * c.y with hq
  have hq0 : 0 ≤ q := by positivity
  set P₀ := (2 * c.A + 1) * c.R with hP₀
  set n := P₀ ^ 2 + P₀ + 2 * c.A + (nB + 2 * c.A) with hn
  set Kmax := max 1 (max KA KL) with hKmax
  have hKmax1 : 1 ≤ Kmax := le_max_left _ _
  set Qc := (KM0 + 1) * (Kk / (3 * c.y) + 1) * ((c.R : ℝ) + 2) with hQc
  have hQc0 : 0 ≤ Qc := by positivity
  obtain ⟨hQ1, hKνQ, hKMQ, hKLQ, hyp268, hRQ, hL30⟩ :=
    Q_facts (τ := τ) (R := c.R) (C' := C') hT1 hKM0 hKk hy he₂
  set Q := Qc * τ ^ q with hQ
  set εM := KV * X ^ (-(c.A : ℝ)) with hεM
  set XR := X ^ (-((c.R + 1 : ℕ) : ℝ) * (W.ι i + c.y)) with hXR
  set Bd := BdI Km (Kmax * τ ^ ε) P₀ (2 * c.A) (nB + 2 * c.A) with hBd
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]; unfold BdI; have : 0 ≤ Kmax * τ ^ ε := by positivity
    positivity
  set G := (2 * c.A + 1) * εM * Bd * Q ^ (2 * c.A + 1) + Bd * Q ^ (2 * c.A + 2) * XR with hG
  have hTB : ∀ s : Finset (Fin r), SignTermBound (KM0 * τ ^ C' + 1) εM (KM0 * τ ^ C') X
      ((τ ^ e₂) ^ (3 * c.y) * (Kk / (3 * c.y))) Bd (W.ι i + c.y) c.R s.card ≤ G := by
    intro s
    have hs : s.card ≤ 2 * c.A := (by simpa using Finset.card_le_univ s : s.card ≤ r).trans hr
    exact TB_le_add_pow hs hQ1 (by positivity) hKνQ (by positivity) (by positivity) hBd0 hL30 hKLQ hyp268 hRQ hKMQ
      (by positivity)
  have hG0 : 0 ≤ G := by positivity
  have hsum : ∑ s : Finset (Fin r), SignTermBound (KM0 * τ ^ C' + 1) εM (KM0 * τ ^ C') X
      ((τ ^ e₂) ^ (3 * c.y) * (Kk / (3 * c.y))) Bd (W.ι i + c.y) c.R s.card ≤ 4 ^ c.A * G := by
    refine (Finset.sum_le_sum fun s _ => hTB s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hG0
    have : (2 : ℝ) ^ r ≤ 2 ^ (2 * c.A) := pow_le_pow_right₀ (by norm_num) hr
    calc ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; ring
      _ ≤ 2 ^ (2 * c.A) := this
      _ = 4 ^ c.A := by rw [pow_mul]; norm_num
  set e3 := Real.exp (W.N * (3 * ((c.A - 1 : ℕ) : ℝ))) with he3
  set Xy := X ^ (((c.A - 1 : ℕ) : ℝ) * c.y) with hXy
  set XA := X ^ (-(c.A : ℝ)) with hXA
  set Bc := Km * ((P₀ : ℝ) + 1) ^ n * Kmax ^ n with hBc
  have hXa : (X ^ (c.A - 1)) ^ (c.y + 3 * W.ι i) = Xy * e3 := by
    rw [← Real.rpow_natCast_mul hX0.le]
    have : ((c.A - 1 : ℕ) : ℝ) * (c.y + 3 * W.ι i) = ((c.A - 1 : ℕ) : ℝ) * c.y + (3 * ((c.A - 1 : ℕ) : ℝ)) * W.ι i := by
      ring
    rw [this, Real.rpow_add hX0, hX, ArtinGaloisProofs.IdlePieceBound.X_iota hAx _ he]
  have hKk' : Kk / (c.y + 3 * W.ι i) ≤ Kk / c.y := div_le_div_of_nonneg_left hKk hy (by linarith)
  have hBdle : Bd ≤ Bc * τ := by
    rw [hBd, hBc]
    show Km * (((P₀ : ℝ) + 1) * (Kmax * τ ^ ε)) ^ n ≤ _
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hT0.le]
    have h1 : τ ^ (ε * (n : ℝ)) ≤ τ := by
      calc τ ^ (ε * (n : ℝ)) ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by simpa [hn] using hεn)
        _ = τ := Real.rpow_one τ
    have h2 : 0 ≤ Km * ((P₀ : ℝ) + 1) ^ n * Kmax ^ n := by positivity
    calc Km * (((P₀ : ℝ) + 1) ^ n * (Kmax ^ n * τ ^ (ε * (n : ℝ)))) =
        (Km * ((P₀ : ℝ) + 1) ^ n * Kmax ^ n) * τ ^ (ε * (n : ℝ)) := by ring
      _ ≤ (Km * ((P₀ : ℝ) + 1) ^ n * Kmax ^ n) * τ := mul_le_mul_of_nonneg_left h1 h2
  have hQpow : ∀ j : ℕ, Q ^ j = Qc ^ j * τ ^ (q * (j : ℝ)) := by
    intro j; rw [hQ, mul_pow, ← Real.rpow_mul_natCast hT0.le]
  obtain ⟨hP1, hP2⟩ := powers_le hAx he hq0 hN1 hN2
  have ep : ∀ j : ℕ, τ ^ (2 + q * (j : ℝ)) = τ ^ 2 * τ ^ (q * (j : ℝ)) := by
    intro j; rw [Real.rpow_add hT0, Real.rpow_two]
  have eP1 := ep (2 * c.A + 1)
  have eP2 := ep (2 * c.A + 2)
  push_cast at eP1 eP2
  rw [eP1] at hP1
  rw [eP2] at hP2
  have hQ1' : Q ^ (2 * c.A + 1) = Qc ^ (2 * c.A + 1) * τ ^ (q * (2 * (c.A : ℝ) + 1)) := by
    have := hQpow (2 * c.A + 1); push_cast at this; exact this
  have hQ2' : Q ^ (2 * c.A + 2) = Qc ^ (2 * c.A + 2) * τ ^ (q * (2 * (c.A : ℝ) + 2)) := by
    have := hQpow (2 * c.A + 2); push_cast at this; exact this
  have hG' : G ≤ (2 * c.A + 1) * εM * (Bc * τ) * (Qc ^ (2 * c.A + 1) * τ ^ (q * (2 * (c.A : ℝ) + 1))) +
      (Bc * τ) * (Qc ^ (2 * c.A + 2) * τ ^ (q * (2 * (c.A : ℝ) + 2))) * XR := by
    rw [hG, hQ1', hQ2']
    have hεM0 : 0 ≤ εM := by positivity
    have hXR0 : 0 ≤ XR := by positivity
    gcongr
  have hXy0 : 0 ≤ Xy := by positivity
  have he30 : 0 ≤ e3 := by positivity
  have hS := hsum.trans (mul_le_mul_of_nonneg_left hG' (by positivity))
  rw [hXa]
  calc Xy * e3 * τ * (Kk / (c.y + 3 * W.ι i)) * Real.pi * _ ≤
      Xy * e3 * τ * (Kk / c.y) * Real.pi * (4 ^ c.A * ((2 * c.A + 1) * εM * (Bc * τ) *
        (Qc ^ (2 * c.A + 1) * τ ^ (q * (2 * (c.A : ℝ) + 1))) +
          (Bc * τ) * (Qc ^ (2 * c.A + 2) * τ ^ (q * (2 * (c.A : ℝ) + 2))) * XR)) := by
        have hXe : 0 ≤ Xy * e3 * τ := by positivity
        have hd : 0 ≤ 4 ^ c.A * ((2 * c.A + 1) * εM * (Bc * τ) *
            (Qc ^ (2 * c.A + 1) * τ ^ (q * (2 * (c.A : ℝ) + 1))) +
              (Bc * τ) * (Qc ^ (2 * c.A + 2) * τ ^ (q * (2 * (c.A : ℝ) + 2))) * XR) := by
          have : 0 ≤ Bc := by positivity
          have : 0 ≤ εM := by positivity
          have : 0 ≤ XR := by positivity
          positivity
        have ha : 0 ≤ Xy * e3 * τ * (Kk / (c.y + 3 * W.ι i)) * Real.pi := by
          have : 0 < c.y + 3 * W.ι i := by linarith
          positivity
        exact (mul_le_mul_of_nonneg_left hS ha).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKk' hXe) Real.pi_pos.le) hd)
    _ = e3 * (Kk / c.y) * Real.pi * 4 ^ c.A * Bc * ((2 * c.A + 1) * KV * Qc ^ (2 * c.A + 1) *
          (Xy * XA * (τ ^ 2 * τ ^ (q * (2 * (c.A : ℝ) + 1)))) +
        Qc ^ (2 * c.A + 2) * (Xy * XR * (τ ^ 2 * τ ^ (q * (2 * (c.A : ℝ) + 2))))) := by
        rw [hεM]; ring
    _ ≤ e3 * (Kk / c.y) * Real.pi * 4 ^ c.A * Bc * ((2 * c.A + 1) * KV * Qc ^ (2 * c.A + 1) * 1 +
        Qc ^ (2 * c.A + 2) * 1) := by
        have hBc0 : 0 ≤ Bc := by positivity
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hP1 (by positivity))
          (mul_le_mul_of_nonneg_left hP2 (by positivity))
    _ = _ := by
        unfold Kf; rw [hQc, hBc, he3]; ring

end ArtinGaloisProofs.A6High
