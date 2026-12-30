import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.Reduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem exists_pow_pow_lt_of_lt_one {w c : ℝ} (hw1 : w < 1) (hc : 0 < c) (l : ℕ) (hl : 2 ≤ l) (hw0 : 0 ≤ w) :
    ∃ s : ℕ, w ^ (l ^ s) < c := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc hw1
  refine ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one hw0 hw1.le ?_) hn⟩
  exact (Nat.lt_pow_self (by omega : 1 < l)).le

theorem le_of_forall_pow_le_pow_pow {l : ℕ} (hl : 2 ≤ l) {r v w : ℝ} (hr : 0 ≤ r) (hv1 : v ≤ 1) (hw0 : 0 < w) (hw1 : w < 1)
    (h : ∀ s j : ℕ, 1 ≤ j → r ^ j ≤ w ^ (l ^ s) → v ^ j ≤ w ^ (l ^ s)) : v ≤ r := by
  by_contra hvr
  push Not at hvr
  have hv : 0 < v := lt_of_le_of_lt hr hvr
  rcases hr.eq_or_lt with h0 | hr0
  · obtain ⟨s, hs⟩ := exists_pow_pow_lt_of_lt_one hw1 hv l hl hw0.le
    have := h s 1 le_rfl (by rw [← h0]; simp; positivity)
    rw [pow_one] at this
    linarith
  · have hrv : r / v < 1 := (div_lt_one hv).2 hvr
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hv hrv
    obtain ⟨s, hs⟩ := exists_pow_pow_lt_of_lt_one hw1 (pow_pos hr0 J) l hl hw0.le
    have hr1 : r < 1 := lt_of_lt_of_le hvr hv1
    have hex : ∃ j : ℕ, r ^ j ≤ w ^ (l ^ s) := by
      obtain ⟨j0, hj0⟩ := exists_pow_lt_of_lt_one (pow_pos hw0 (l ^ s)) hr1
      exact ⟨j0, hj0.le⟩
    set j := Nat.find hex with hjdef
    have hjspec : r ^ j ≤ w ^ (l ^ s) := Nat.find_spec hex
    have hjJ : J < j := by
      by_contra hc
      push Not at hc
      have : r ^ J ≤ r ^ j := pow_le_pow_of_le_one hr hr1.le hc
      linarith
    have hmin : ¬ r ^ (j - 1) ≤ w ^ (l ^ s) := Nat.find_min hex (by omega)
    push Not at hmin
    have hvj := h s j (by omega) hjspec
    have e1 : r ^ (j - 1) = (r / v) ^ (j - 1) * v ^ (j - 1) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hv.ne')]
    have e2 : (r / v) ^ (j - 1) ≤ (r / v) ^ J :=
      pow_le_pow_of_le_one (div_nonneg hr hv.le) hrv.le (by omega)
    have e3 : r ^ (j - 1) < v ^ j := by
      rw [e1]
      calc (r / v) ^ (j - 1) * v ^ (j - 1) ≤ (r / v) ^ J * v ^ (j - 1) := by gcongr
        _ < v * v ^ (j - 1) := by gcongr
        _ = v ^ j := by rw [← pow_succ']; congr 1; omega
    linarith

section P1T
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem norm_sharp_le_one_of_integral (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (c : O) : ‖sh c‖ ≤ 1 := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  exact (hT.mem c).1 c.2

theorem exists_prime_pow_root_tiltIntegers (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (c : O) (s : ℕ) : ∃ d : O, d ^ (l ^ s) = c := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  induction s with
  | zero => exact ⟨c, by simp⟩
  | succ s ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := hT.perf.2 (d : B)
    simp only at he
    have heO : e ∈ O := by
      rw [hT.mem]
      have h1 : ‖sh e‖ ^ l ≤ 1 := by
        rw [← norm_pow, ← map_pow, he]; exact norm_sharp_le_one_of_integral D d
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1 h1
    refine ⟨⟨e, heO⟩, ?_⟩
    rw [← hd, pow_succ', pow_mul]
    congr 1
    exact Subtype.ext (by simpa using he)

theorem norm_teichmuller_le_of_norm_sharp_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (c : O)
    (hc : ‖sh c‖ ≤ ‖(ϖ : ℂ_[l])‖) : ‖((te c : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  have h := (D.idl (te c) 1).2 (by
    rw [pow_one]
    apply Ideal.subset_span
    show ‖sh (D.pr (te c))‖ ≤ _
    rw [(hB.1 c).1]
    exact hc)
  simpa using h
end P1T

theorem teichmullerPowerNorm_holds : TeichmullerPowerNorm := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB b ε hε
  have := periodRing_nontrivial D
  have h1 : ‖(1 : R)‖ = 1 := le_antisymm (by simpa using periodRing_norm_integral_le_one D 1) (one_le_norm_one R)
  have hμ1 : normRingSeminorm R 1 ≤ 1 := by
    show ‖(1 : R)‖ ≤ 1
    rw [h1]
  have hpm := isPowMul_smoothingFun (normRingSeminorm R) hμ1
  have hνle : ∀ x : R, smoothingFun (normRingSeminorm R) x ≤ ‖x‖ := smoothingFun_le_self _
  have hν0 : ∀ x : R, 0 ≤ smoothingFun (normRingSeminorm R) x := smoothingFun_nonneg _ hμ1
  have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
  have hw1 := D.uf.1.2.1
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have st1 : ∀ (c : O) (j : ℕ), 1 ≤ j → ‖sh c‖ ^ j ≤ ‖(ϖ : ℂ_[l])‖ →
      smoothingFun (normRingSeminorm R) ((te c : D.A) : R) ^ j ≤ ‖(ϖ : ℂ_[l])‖ := by
    intro c j hj hc
    rw [← hpm _ hj]
    have e : ((te c : D.A) : R) ^ j = ((te (c ^ j) : D.A) : R) := by simp [map_pow]
    rw [e]
    refine (hνle _).trans (norm_teichmuller_le_of_norm_sharp_le D te θ hB _ ?_)
    have e2 : ‖sh ((c ^ j : O) : B)‖ = ‖sh c‖ ^ j := by simp [map_pow, norm_pow]
    rw [e2]
    exact hc
  have st2 : ∀ s j : ℕ, 1 ≤ j → ‖sh b‖ ^ j ≤ ‖(ϖ : ℂ_[l])‖ ^ (l ^ s) →
      smoothingFun (normRingSeminorm R) ((te b : D.A) : R) ^ j ≤ ‖(ϖ : ℂ_[l])‖ ^ (l ^ s) := by
    intro s j hj h
    obtain ⟨d, hd⟩ := exists_prime_pow_root_tiltIntegers D b s
    have hL : 1 ≤ l ^ s := Nat.one_le_pow _ _ (by omega)
    have e1 : ((te b : D.A) : R) = ((te d : D.A) : R) ^ (l ^ s) := by rw [← hd, map_pow]; simp
    have e2 : ‖sh b‖ = ‖sh d‖ ^ (l ^ s) := by rw [← hd]; simp [map_pow, norm_pow]
    rw [e1, hpm _ hL, ← pow_mul, show l ^ s * j = j * l ^ s from Nat.mul_comm _ _, pow_mul]
    apply pow_le_pow_left₀ (pow_nonneg (hν0 _) _)
    apply st1 d j hj
    rw [e2, ← pow_mul, show l ^ s * j = j * l ^ s from Nat.mul_comm _ _, pow_mul] at h
    exact (pow_le_pow_iff_left₀ (pow_nonneg (norm_nonneg _) _) hw0.le (by omega)).1 h
  have hνb : smoothingFun (normRingSeminorm R) ((te b : D.A) : R) ≤ ‖sh b‖ :=
    le_of_forall_pow_le_pow_pow hl2 (norm_nonneg _) ((hνle _).trans (periodRing_norm_integral_le_one D _)) hw0 hw1 st2
  have hlt : (iInf fun n : PNat => normRingSeminorm R (((te b : D.A) : R) ^ (n : ℕ)) ^ (1 / (n : ℝ))) <
      ‖sh b‖ + ε := by
    have : smoothingFun (normRingSeminorm R) ((te b : D.A) : R) < ‖sh b‖ + ε := by linarith
    exact this
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨n, n.pos, ?_⟩
  have hx0 : 0 ≤ ‖((te b : D.A) : R) ^ (n : ℕ)‖ := norm_nonneg _
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hx0 _) hn.le (n : ℕ)
  change (‖((te b : D.A) : R) ^ (n : ℕ)‖ ^ (1 / (n : ℝ))) ^ (n : ℕ) ≤ _ at h2
  rwa [one_div, Real.rpow_inv_natCast_pow hx0 n.ne_zero] at h2
end PadicSections.G.LocalCurveModels
