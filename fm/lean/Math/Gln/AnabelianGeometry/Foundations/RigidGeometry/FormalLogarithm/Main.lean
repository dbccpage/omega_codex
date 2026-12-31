import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section G
variable {l : ℕ} [Fact l.Prime] {K : Type} [NormedCommRing K]

theorem summable_triangular_geometric_bound {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    Summable fun p : ℕ × ℕ => if p.2 < p.1 then (p.1 : ℝ) * ‖z‖ ^ p.1 else 0 := by
  rw [summable_prod_of_nonneg (fun p => by dsimp only; split_ifs <;> positivity)]
  refine ⟨fun N => summable_of_ne_finset_zero (s := Finset.range N) fun m hm => ?_, ?_⟩
  · dsimp only; rw [if_neg (by simpa using hm)]
  · have heq : (fun N : ℕ => ∑' m : ℕ, (if m < N then (N : ℝ) * ‖z‖ ^ N else 0)) = fun N : ℕ => (N : ℝ) ^ 2 * ‖z‖ ^ N := by
      funext N
      rw [tsum_eq_sum (s := Finset.range N) (fun m hm => by rw [if_neg (by simpa using hm)])]
      rw [Finset.sum_congr rfl (fun m hm => by rw [if_pos (Finset.mem_range.mp hm)])]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    simp only at heq ⊢
    rw [heq]
    exact summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hz)

def LogarithmDoubleTerm (c : ℂ_[l] →+* K) (Q : PowerSeries ℂ_[l]) (t : K) (z : ℂ_[l]) (p : ℕ × ℕ) : K :=
  c (z ^ p.1) * (-c ((p.2 + 1 : ℕ) : ℂ_[l])⁻¹ * (c (PowerSeries.coeff p.1 (Q ^ (p.2 + 1))) * t ^ (p.2 + 1)))

theorem logarithmDoubleTerm_eq_zero (c : ℂ_[l] →+* K) {Q : PowerSeries ℂ_[l]} (hQ0 : PowerSeries.constantCoeff Q = 0) (t : K)
    (z : ℂ_[l]) {N m : ℕ} (h : N ≤ m) : LogarithmDoubleTerm c Q t z (N, m) = 0 := by
  have hX : PowerSeries.X ∣ Q := PowerSeries.X_dvd_iff.mpr hQ0
  rw [LogarithmDoubleTerm]; dsimp only
  rw [(PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX (m + 1))) N (by omega), map_zero, zero_mul, mul_zero, mul_zero]

theorem norm_logarithmDoubleTerm_le (c : ℂ_[l] →+* K) (hc : ∀ s, ‖c s‖ ≤ ‖s‖) (h1 : ‖(1 : K)‖ ≤ 1)
    {Q : PowerSeries ℂ_[l]} (hQb : IsUnitBounded Q) (hQ0 : PowerSeries.constantCoeff Q = 0) {t : K} (ht : ‖t‖ ≤ 1)
    (z : ℂ_[l]) (p : ℕ × ℕ) : ‖LogarithmDoubleTerm c Q t z p‖ ≤ if p.2 < p.1 then (p.1 : ℝ) * ‖z‖ ^ p.1 else 0 := by
  obtain ⟨N, m⟩ := p
  have htp : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact h1
    | succ m ih => rw [pow_succ]; exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) ht)
  dsimp only
  split_ifs with h
  · have e1 : ‖c (z ^ N)‖ ≤ ‖z‖ ^ N := (hc _).trans (norm_pow z N).le
    have e2 : ‖c ((m + 1 : ℕ) : ℂ_[l])⁻¹‖ ≤ N :=
      (hc _).trans ((norm_inv_natCast_succ_le m).trans (by exact_mod_cast Nat.succ_le_of_lt h))
    have e3 : ‖c (PowerSeries.coeff N (Q ^ (m + 1)))‖ ≤ 1 := (hc _).trans (isUnitBounded_pow hQb _ N)
    rw [LogarithmDoubleTerm]; dsimp only
    calc _ ≤ ‖c (z ^ N)‖ * (‖c ((m + 1 : ℕ) : ℂ_[l])⁻¹‖ * (‖c (PowerSeries.coeff N (Q ^ (m + 1)))‖ * ‖t ^ (m + 1)‖)) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans ?_
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖z‖ ^ N * ((N : ℝ) * (1 * 1)) :=
          mul_le_mul e1 (mul_le_mul e2 (mul_le_mul e3 (htp _) (norm_nonneg _) zero_le_one) (by positivity)
            (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = N * ‖z‖ ^ N := by ring
  · rw [logarithmDoubleTerm_eq_zero c hQ0 t z (by omega), norm_zero]

theorem hasSum_formal_logarithm_terms [CompleteSpace K] (c : ℂ_[l] →+* K) (hc : ∀ s, ‖c s‖ ≤ ‖s‖) (h1 : ‖(1 : K)‖ ≤ 1)
    {Q : PowerSeries ℂ_[l]} (hQb : IsUnitBounded Q) (hQ0 : PowerSeries.constantCoeff Q = 0) {t : K} (ht : ‖t‖ ≤ 1)
    {z : ℂ_[l]} (hz : ‖z‖ < 1) {s : K}
    (hs : HasSum (fun m : ℕ => -c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * (c (PowerSeriesValue₂ Q z ^ (m + 1)) * t ^ (m + 1))) s) :
    HasSum (fun N : ℕ => c (z ^ N) * ∑ m ∈ Finset.range N, -c ((m + 1 : ℕ) : ℂ_[l])⁻¹ *
      (c (PowerSeries.coeff N (Q ^ (m + 1))) * t ^ (m + 1))) s := by
  have hcc : Continuous c := AddMonoidHomClass.continuous_of_bound c 1 fun s => by rw [one_mul]; exact hc s
  have hAh := (Summable.of_norm_bounded (summable_triangular_geometric_bound hz) (norm_logarithmDoubleTerm_le c hc h1 hQb hQ0 ht z)).hasSum
  have hfN : ∀ N : ℕ, HasSum (fun m => LogarithmDoubleTerm c Q t z (N, m)) (c (z ^ N) * ∑ m ∈ Finset.range N,
      -c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * (c (PowerSeries.coeff N (Q ^ (m + 1))) * t ^ (m + 1))) := fun N => by
    rw [Finset.mul_sum]
    exact hasSum_sum_of_ne_finset_zero fun m hm => logarithmDoubleTerm_eq_zero c hQ0 t z (by simpa using hm)
  have hfm : ∀ m : ℕ, HasSum (fun N => LogarithmDoubleTerm c Q t z (N, m))
      (-c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * (c (PowerSeriesValue₂ Q z ^ (m + 1)) * t ^ (m + 1))) := by
    intro m
    have h0 := (hasSum_powerSeriesValue (isUnitBounded_pow hQb (m + 1)) hz).map c hcc
    rw [powerSeriesValue_pow hQb hz] at h0
    have h2 := h0.mul_left (-c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * t ^ (m + 1))
    have e : (fun N => LogarithmDoubleTerm c Q t z (N, m)) = fun N => (-c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * t ^ (m + 1)) *
        (c ∘ fun N => PowerSeries.coeff N (Q ^ (m + 1)) * z ^ N) N := funext fun N => by
      simp only [LogarithmDoubleTerm, Function.comp_apply, map_mul]; ring
    rw [e, show -c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * (c (PowerSeriesValue₂ Q z ^ (m + 1)) * t ^ (m + 1)) =
      (-c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * t ^ (m + 1)) * c (PowerSeriesValue₂ Q z ^ (m + 1)) by ring]
    exact h2
  have hS1 := hAh.prod_fiberwise hfN
  have hS2 := (((Equiv.prodComm ℕ ℕ).hasSum_iff).mpr hAh).prod_fiberwise hfm
  rwa [hS2.unique hs] at hS1
end G

section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem norm_cover_h_le (S' : Sv P r') (x : S'.K) : ‖S'.C.h x‖ ≤ ‖x‖ := by
  have : IsUltrametricDist S'.K := S'.C.um.1
  rw [h_eq_sub_a_sub_b, sub_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
  rw [norm_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (S'.C.sp x).2.1 (S'.C.sp x).2.2.1)

theorem ringInverse_natCast_succ_eq_const (S' : Sv P r') (n : ℕ) : Ring.inverse ((n + 1 : ℕ) : S'.K) = S'.C.c ((n + 1 : ℕ) : ℂ_[l])⁻¹ :=
  ringInverse_eq_right_inv (by rw [← map_natCast S'.C.c, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one])
end

theorem formalLogarithmConverges_holds : FormalLogarithmConverges := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T j z hz
  have : CompleteSpace S'.K := S'.C.um.2.1
  have hL3 := h3 r' (IntegerSubring₃ k) ℂ_[l] S'.K S'.D S'.C
  have hcn := norm_cover_const_le S'
  have hhc : Continuous S'.C.h := AddMonoidHomClass.continuous_of_bound S'.C.h 1 fun s => by
    rw [one_mul]; exact norm_cover_h_le S' s
  obtain ⟨hQb, hQ0⟩ := isUnitBounded_chordQuotientSeries T j
  have ht : ‖CentreSlopeFunction T j‖ ≤ 1 := norm_centre_slope_le_one h3 T j
  have hq : ‖PowerSeriesValue₂ (ChordQuotientSeries T j) z‖ ≤ ‖z‖ := norm_powerSeriesValue_le hQb hQ0 hz
  have hu1 : 1 - PadicSections.G.LocalCurveModels.ep S' T.x T.y (S.C.ev (T.p 1).1 j 0) (S.C.ev (T.p 1).2 j 0) (S.C.ev (T.p 1).1 j z)
      (S.C.ev (T.p 1).2 j z) = S'.C.c (PowerSeriesValue₂ (ChordQuotientSeries T j) z) * CentreSlopeFunction T j := by
    rw [PadicSections.G.LocalCurveModels.ep, eval_chordQuotientSeries T j hz, CentreSlopeFunction]; ring
  have hU : U1 (PadicSections.G.LocalCurveModels.ep S' T.x T.y (S.C.ev (T.p 1).1 j 0) (S.C.ev (T.p 1).2 j 0) (S.C.ev (T.p 1).1 j z)
      (S.C.ev (T.p 1).2 j z)) := by
    unfold U1
    rw [← norm_neg, neg_sub, hu1]
    calc _ ≤ ‖S'.C.c (PowerSeriesValue₂ (ChordQuotientSeries T j) z)‖ * ‖CentreSlopeFunction T j‖ := norm_mul_le _ _
      _ ≤ ‖z‖ * 1 := mul_le_mul ((hcn _).trans hq) ht (norm_nonneg _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hz
  have hlo := ((n3 l S'.K S'.C.toCe (bundledCover_splitting_padic_condition h3 S')).1 _ hU).2.1
  rw [show (fun n : ℕ => -(Ring.inverse ((n + 1 : ℕ) : S'.K) * (1 - PadicSections.G.LocalCurveModels.ep S' T.x T.y (S.C.ev (T.p 1).1 j 0)
      (S.C.ev (T.p 1).2 j 0) (S.C.ev (T.p 1).1 j z) (S.C.ev (T.p 1).2 j z)) ^ (n + 1))) =
      fun m => -S'.C.c ((m + 1 : ℕ) : ℂ_[l])⁻¹ * (S'.C.c (PowerSeriesValue₂ (ChordQuotientSeries T j) z ^ (m + 1)) * CentreSlopeFunction T j ^ (m + 1))
    from funext fun n => by rw [ringInverse_natCast_succ_eq_const S' n, hu1, mul_pow, map_pow, neg_mul]] at hlo
  have hS := hasSum_formal_logarithm_terms S'.C.c hcn S'.C.um.2.2.1 hQb hQ0 ht hz hlo
  have hS3 := hS.map S'.C.h hhc
  rw [show T.ep j z = S'.C.toCe.cl (PadicSections.G.LocalCurveModels.ep S' T.x T.y (S.C.ev (T.p 1).1 j 0) (S.C.ev (T.p 1).2 j 0)
    (S.C.ev (T.p 1).1 j z) (S.C.ev (T.p 1).2 j z)) from rfl, S'.V.md.2.2.1 _ hU]
  convert hS3 using 1
  funext n
  rw [Function.comp_apply, (hL3.2.1 _ _).2.2, chordFormalLogarithmCoeff_eq_sum]
end PadicSections.G.LocalCurveModels
