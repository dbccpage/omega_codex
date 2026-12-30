import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1A
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem periodRing_norm_integral_le_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a : D.A) : ‖(a : R)‖ ≤ 1 := by
  have h := (D.idl a 0).2 (by simp)
  simpa using h

theorem periodRing_nontrivial (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h1 : (1 : D.A) = 0 := Subtype.ext (Subsingleton.elim _ _)
  have h2 : (1 : O) = 0 := by rw [← map_one D.pr, h1, map_zero]
  exact one_ne_zero h2

theorem periodRing_injOn_phi (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : Set.InjOn D.Φ D.A := by
  intro a ha a' ha' h
  have hq : q ≠ 0 := by
    obtain ⟨f, -, rfl⟩ := D.uf.1.2.2.1
    exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hϖ0 : ‖(ϖ : ℂ_[l])‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact_mod_cast D.uf.1.1
  have key : ∀ n : ℕ, ∃ b : D.A, a - a' = D.al ϖ ^ n * b ∧ D.Φ b = 0 := by
    intro n
    induction n with
    | zero => exact ⟨⟨a - a', D.A.sub_mem ha ha'⟩, by simp, by simp [map_sub, h]⟩
    | succ n ih =>
      obtain ⟨b, hb, hΦ⟩ := ih
      obtain ⟨h1, h2⟩ := D.frb.2.2 b
      have hp : D.pr b = 0 := by
        have h3 : D.pr ⟨D.Φ b, h1⟩ = 0 := by
          have h4 : (⟨D.Φ b, h1⟩ : D.A) = 0 := Subtype.ext hΦ
          rw [h4, map_zero]
        rw [h2] at h3
        exact (pow_eq_zero_iff hq).1 h3
      obtain ⟨c, hc, hbc⟩ := (D.str.2.1 b).1 hp
      refine ⟨⟨c, hc⟩, ?_, ?_⟩
      · rw [hb, hbc, pow_succ, mul_assoc]
      · have e1 : D.Φ (b : R) = D.al ϖ * D.Φ c := by rw [hbc, map_mul, D.frb.2.1]
        rw [hΦ] at e1
        have e2 := (D.nr (D.Φ c)).1 ϖ
        rw [← e1, norm_zero] at e2
        have h5 : ‖D.Φ c‖ = 0 := by
          rcases mul_eq_zero.1 e2.symm with h6 | h6
          · exact absurd h6 hϖ0
          · exact h6
        simpa using h5
  have hle : ∀ n : ℕ, ‖a - a'‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
    intro n
    obtain ⟨b, hb, -⟩ := key n
    rw [hb, ← map_pow, (D.nr _).1]
    have hb1 := periodRing_norm_integral_le_one D b
    calc ‖((ϖ ^ n : k.1) : ℂ_[l])‖ * ‖(b : R)‖ ≤ ‖((ϖ ^ n : k.1) : ℂ_[l])‖ * 1 := by gcongr
      _ = _ := by simp [norm_pow]
  have hlim : Tendsto (fun n : ℕ => ‖(ϖ : ℂ_[l])‖ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) D.uf.1.2.1
  have h7 : ‖a - a'‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hle)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h7)

theorem le_rpow_one_div_of_pow_le {a b : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ b) : a ≤ b ^ (1 / (n : ℝ)) := by
  have h1 := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast ha hn] at h1
  rwa [one_div]

theorem rpow_one_div_le_of_le_pow {a b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ≤ b ^ n) :
    a ^ (1 / (n : ℝ)) ≤ b := by
  have h1 := Real.rpow_le_rpow ha h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast hb hn] at h1
  rwa [one_div]
end P1A

theorem p1_of (hC : IntegralSubringIsClosed) (hL : PowerNormLossBound) (hT : TeichmullerPowerNorm) : P1 := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB
  have := periodRing_nontrivial D
  have h1 : ‖(1 : R)‖ = 1 := le_antisymm (by simpa using periodRing_norm_integral_le_one D 1) (one_le_norm_one R)
  have hna : IsNonarchimedean (normRingSeminorm R) := by
    have := D.uf.2.2.2
    exact IsUltrametricDist.isNonarchimedean_norm
  have hμ1 : normRingSeminorm R 1 ≤ 1 := by
    show ‖(1 : R)‖ ≤ 1
    rw [h1]
  have hal : ∀ (c : k.1) (z : R), normRingSeminorm R (D.al c * z) = normRingSeminorm R (D.al c) * normRingSeminorm R z := by
    intro c z
    show ‖D.al c * z‖ = ‖D.al c‖ * ‖z‖
    have e := (D.nr 1).1 c
    rw [mul_one, h1, mul_one] at e
    rw [(D.nr z).1 c, e]
  refine ⟨hC l B O sh k ϖ q R D te θ hB, periodRing_injOn_phi D, smoothingSeminorm (normRingSeminorm R) hμ1 hna,
    isNonarchimedean_smoothingFun _ hμ1 hna, ?_, ?_⟩
  · intro b
    show smoothingFun (normRingSeminorm R) ((te b : D.A) : R) = ‖sh b‖
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨n, hn, hb⟩ := hT l B O sh k ϖ q R D te θ hB b ε hε
      calc smoothingFun (normRingSeminorm R) ((te b : D.A) : R)
          ≤ normRingSeminorm R (((te b : D.A) : R) ^ ((⟨n, hn⟩ : PNat) : ℕ)) ^ (1 / (((⟨n, hn⟩ : PNat) : ℕ) : ℝ)) :=
            smoothingFun_le _ _ _
        _ ≤ ‖sh b‖ + ε := rpow_one_div_le_of_le_pow (by positivity) (norm_nonneg _) hn.ne' hb
    · apply le_ciInf
      intro n
      apply le_rpow_one_div_of_pow_le (norm_nonneg _) n.ne_zero
      show ‖sh b‖ ^ (n : ℕ) ≤ ‖((te b : D.A) : R) ^ (n : ℕ)‖
      have e : θ (((te b : D.A) : R) ^ (n : ℕ)) = sh b ^ (n : ℕ) := by rw [map_pow, (hB.1 b).2]
      calc ‖sh b‖ ^ (n : ℕ) = ‖θ (((te b : D.A) : R) ^ (n : ℕ))‖ := by rw [e, norm_pow]
        _ ≤ _ := hB.2.2 _
  · intro y
    refine ⟨?_, smoothingFun_le_self _ y, ?_, ?_⟩
    · apply le_ciInf
      intro n
      apply le_rpow_one_div_of_pow_le (by positivity) n.ne_zero
      rw [mul_pow]
      exact hL l B O sh k ϖ q R D te θ hB y n
    · intro c
      show smoothingFun (normRingSeminorm R) (D.al c * y) = ‖(c : ℂ_[l])‖ * smoothingFun (normRingSeminorm R) y
      rw [smoothingFun_of_map_mul_eq_mul _ hμ1 (hal c) y, smoothingFun_apply_of_map_mul_eq_mul _ hμ1 (hal c)]
      show ‖D.al c‖ * _ = _
      have e := (D.nr 1).1 c
      rw [mul_one, h1, mul_one] at e
      rw [e]
    · intro n hn
      exact isPowMul_smoothingFun _ hμ1 y hn
end PadicSections.G.LocalCurveModels
