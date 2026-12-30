import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.ConfigurationSumBound
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem T_ge_one {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.T e := by
  show 1 ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e
  refine one_le_prod_of_forall_mem_one_le _ _ fun w _ => one_le_pow₀ ?_
  unfold RamanujanSelberg.q
  have : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact IsDedekindDomain.HeightOneSpectrum.ne_bot w
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem weightSizeBound_mono (Tw : Tower2 k) (n R r' : ℕ) (C₂ C'₀ C' : ℝ) (h : ConductorMomentBound T gc Tw n R r' C₂ C'₀) (hC : C'₀ ≤ C') :
    ConductorMomentBound T gc Tw n R r' C₂ C' := by
  intro σ hσ
  obtain ⟨K₁, hK⟩ := h σ hσ
  refine ⟨max K₁ 0, fun i => le_trans (hK i) (ENNReal.ofReal_le_ofReal ?_)⟩
  have hT : (1 : ℝ) ≤ (W0 T Tw n gc).T i := T_ge_one Tw i.1
  have hX : 0 ≤ (W0 T Tw n gc).X i ^ (-((r' : ℝ) * σ)) := by
    unfold TowerWithFamilies.X; exact Real.rpow_nonneg (pow_nonneg (by linarith) _) _
  have h1 : (W0 T Tw n gc).T i ^ C'₀ ≤ (W0 T Tw n gc).T i ^ C' := Real.rpow_le_rpow_of_exponent_le hT hC
  have h2 : K₁ * (W0 T Tw n gc).T i ^ C'₀ ≤ max K₁ 0 * (W0 T Tw n gc).T i ^ C' := by
    rcases le_total 0 K₁ with hk | hk
    · rw [max_eq_left hk]; exact mul_le_mul_of_nonneg_left h1 hk
    · rw [max_eq_right hk, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hk (Real.rpow_nonneg (by linarith) _)
  exact mul_le_mul_of_nonneg_right h2 hX

theorem prod_T_pow (Tv : ℝ) (hT : 0 < Tv) {m : ℕ} (nn : Fin m → ℕ) (x : ℝ) :
    ∏ a, (Tv ^ nn a) ^ x = (Tv ^ (∑ a, nn a)) ^ x := by
  have e : ∀ q : ℕ, (Tv ^ q) ^ x = Tv ^ ((q : ℝ) * x) := fun q => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  simp_rw [e]
  rw [← Real.rpow_sum_of_pos hT, ← Finset.sum_mul]
  push_cast; rfl

set_option maxHeartbeats 800000 in
theorem weightSizeBound_top_rank (A : Ana) (hk : BaseField k) (R r : ℕ) (hr : r < R) (C₂ : ℝ) (Tw : Tower2 k) (n : ℕ)
    (hN : Tw.N = 2 * n + 1) (κ : ℝ) (hκ : 0 < κ) (KW : ℝ)
    (hKW : ∀ (i : Fam Tw) (π : Form k) (s : ℂ), (base T).rank π ≤ R → 0 ≤ s.re → s.re ≤ th R / 10 →
      ‖eps Tw i π s * gam Tw π s‖ ≤ KW * max (Tw.T i.1 ^ (base T).rank π) (((base T).cond π * (1 + ‖s‖)) ^ κ) ^ (-(Tw.N * s.re)))
    (CA : ℝ) (hA : AsaiGrowthBound (W0 T Tw n gc) (r + 1) CA)
    (CL KL : ℝ) (hL : ∀ π π' : (base T).Form, (base T).rank π ≤ R → (base T).rank π' ≤ R →
      ∃ g, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖g z‖ ≤ KL * ((base T).cond π * (base T).cond π' * (2 + ‖z‖)) ^ (CL * 1))
    (c4 : Consts) (h4 : (W0 T Tw n gc).A4 c4) (hR4 : R ≤ c4.R) (hC4 : 1 ≤ c4.C)
    (L : ℝ) (hL0 : 0 ≤ L) (hLN : L ≤ Tw.N)
    (hLbig : |C₂| + (|CA| + 4 + 2 * c4.C) + (2 * |CL| + 2 * c4.C) * (R : ℝ) ^ 2 + c4.C + 2 ≤ κ * (th R / 20) * L)
    (C' : ℝ) (hC' : ((r + 1 : ℕ) : ℝ) * (th R / 10) * L ≤ C') :
    ConductorMomentBound T gc Tw n R (r + 1) C₂ C' := by
  intro σ hσmem
  have hσ : σ = th R / 20 ∨ σ = th R / 10 := by simpa using hσmem
  have hθ := th_pos R
  have hσ0 : 0 < σ := by rcases hσ with h | h <;> rw [h] <;> positivity
  have hσ1 : σ ≤ th R / 10 := by rcases hσ with h | h <;> rw [h] <;> linarith
  have hσ2 : th R / 20 ≤ σ := by rcases hσ with h | h <;> rw [h] <;> linarith
  have hrR : r + 1 ≤ R := hr
  obtain ⟨-, hb41⟩ := A.b41 k k' _ K hS T gc hk
  have hcS : ∀ ρ : Form k, (base T).cond (conjugateDualForm ρ) = (base T).cond ρ := fun ρ => (hb41 ρ).2.2.1
  have hrS : ∀ ρ : Form k, (base T).rank (conjugateDualForm ρ) = (base T).rank ρ := fun ρ => (hb41 ρ).2.1
  have hc1 : ∀ ρ : Form k, 1 ≤ (base T).cond ρ := fun ρ => (h4.rank ρ).2
  have hr1 : ∀ ρ : Form k, 1 ≤ (base T).rank ρ := fun ρ => (h4.rank ρ).1
  obtain ⟨Kb, hKb, hbr⟩ := h4.brumleyBound₂
  have hbrR : ∀ ρ ρ' : Form k, (base T).rank ρ ≤ R → (base T).rank ρ' ≤ R → ∀ t : ℝ,
      Kb * ((base T).cond ρ * (base T).cond ρ' * (1 + |t|)) ^ (-c4.C) ≤ ‖(W0 T Tw n gc).DD ρ ρ' (t * I)‖ :=
    fun ρ ρ' h1 h2 t => hbr ρ ρ' (le_trans h1 hR4) (le_trans h2 hR4) t
  have hbr0 : ∀ ρ : Form k, (base T).rank ρ ≤ R →
      Kb * ((base T).cond ρ * (base T).cond ρ) ^ (-c4.C) ≤ ‖(W0 T Tw n gc).DD ρ ρ 0‖ := by
    intro ρ h
    have := hbrR ρ ρ h h 0
    simpa using this
  have hTi : ∀ i : Fam Tw, 1 ≤ Tw.T i.1 := fun i => T_ge_one Tw i.1
  obtain ⟨Bo, hBo, hom⟩ := exists_weight_bound_on_line T Tw n gc R r hrR σ hσ0 hσ1 L κ KW hL0 hLN hκ hKW CA hA c4.C Kb (by linarith) hKb
    hbr0 hc1 hcS hrS hTi
  have hL1 : ∀ ρ ρ' : Form k, (base T).rank ρ ≤ R → (base T).rank ρ' ≤ R →
      IsEntireRankinSelbergExtension (W0 T Tw n gc) ρ ρ' (DEz (W0 T Tw n gc) ρ ρ') ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
        ‖DEz (W0 T Tw n gc) ρ ρ' z‖ ≤ KL * ((base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖)) ^ (CL * 1) := by
    intro ρ ρ' h1 h2
    obtain ⟨G, hG1, hG2⟩ := hL ρ ρ' h1 h2
    rw [entireRankinSelberg_eq_of_extension _ hG1]; exact ⟨hG1, hG2⟩
  obtain ⟨Bp, hBp, hpf⟩ := exists_pairFactor_bound_on_line T Tw n gc R r hrR σ hσ0 hσ1 KL CL hL1 c4.C Kb (by linarith) hKb hbrR hc1 hcS hrS hr1
  obtain ⟨Kc, hKc⟩ := h4.count
  have hcount : ∀ Q ≥ (1 : ℝ), {ρ : Form k | (base T).rank ρ ≤ R ∧ (base T).cond ρ ≤ Q}.Finite ∧
      ({ρ : Form k | (base T).rank ρ ≤ R ∧ (base T).cond ρ ≤ Q}.ncard : ℝ) ≤ Kc * Q ^ c4.C := by
    intro Q hQ
    obtain ⟨hf, hn⟩ := hKc Q hQ
    have hsub : {ρ : Form k | (base T).rank ρ ≤ R ∧ (base T).cond ρ ≤ Q} ⊆
        {π | (base T).rank π ≤ c4.R ∧ (base T).cond π ≤ Q} := fun ρ h => ⟨le_trans h.1 hR4, h.2⟩
    exact ⟨hf.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hf) hn⟩
  set E₁ := |CA| + 4 + 2 * c4.C
  set E₂ := 2 * |CL| + 2 * c4.C
  set E₃ := |C₂| + E₁ + E₂ * (R : ℝ) ^ 2
  set D := κ * σ * L - E₃
  have hκσL : κ * (th R / 20) * L ≤ κ * σ * L := by
    have := mul_le_mul_of_nonneg_left hσ2 hκ.le
    nlinarith
  have hD1 : 1 < D := by simp only [D, E₃, E₁, E₂] at *; linarith
  have hDC : c4.C < D := by simp only [D, E₃, E₁, E₂] at *; linarith
  obtain ⟨K₁, hK₁0, hsum⟩ := tsum_configuration_lintegral_le (B := base T) (r + 1) R hrR hr1 hc1 c4.C Kc (by linarith) hcount D hD1 hDC
  set Bmax := (max 1 Bo) ^ R * (max 1 Bp) ^ (R * R)
  have hBmax : 0 ≤ Bmax := by positivity
  refine ⟨K₁ * Bmax, fun i => ?_⟩
  set Tv : ℝ := Tw.T i.1
  have hTv : 1 ≤ Tv := hTi i
  set Zi := (Tv ^ (r + 1)) ^ (-(Tw.N * σ - σ * L))
  have hZi : 0 ≤ Zi := Real.rpow_nonneg (pow_nonneg (by linarith) _) _
  have key := hsum (Bmax * Zi) (fun c t => Cc c.2.1 t ^ C₂ *
      ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
        ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖)
    (mul_nonneg hBmax hZi) (fun c t => ?_)
  · refine le_trans key (ENNReal.ofReal_le_ofReal ?_)
    have hX : (W0 T Tw n gc).X i = Tv ^ Tw.N := by
      show (W0 T Tw n gc).T i ^ (W0 T Tw n gc).N = Tv ^ Tw.N
      rw [hN]; rfl
    rw [hX]
    have e1 : Zi = Tv ^ (((r + 1 : ℕ) : ℝ) * σ * L) * (Tv ^ Tw.N) ^ (-(((r + 1 : ℕ) : ℝ) * σ)) := by
      simp only [Zi]
      rw [← Real.rpow_natCast Tv (r + 1), ← Real.rpow_natCast Tv Tw.N, ← Real.rpow_mul (by linarith),
        ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
      congr 1; push_cast; ring
    have e2 : Tv ^ (((r + 1 : ℕ) : ℝ) * σ * L) ≤ Tv ^ C' := by
      refine Real.rpow_le_rpow_of_exponent_le hTv (le_trans ?_ hC')
      have : ((r + 1 : ℕ) : ℝ) * σ ≤ ((r + 1 : ℕ) : ℝ) * (th R / 10) := mul_le_mul_of_nonneg_left hσ1 (by positivity)
      nlinarith
    have hXp : 0 ≤ (Tv ^ Tw.N) ^ (-(((r + 1 : ℕ) : ℝ) * σ)) := Real.rpow_nonneg (pow_nonneg (by linarith) _) _
    show K₁ * (Bmax * Zi) ≤ K₁ * Bmax * (W0 T Tw n gc).T i ^ C' * (Tv ^ Tw.N) ^ (-(((r + 1 : ℕ) : ℝ) * σ))
    have hT' : (W0 T Tw n gc).T i = Tv := rfl
    rw [hT', e1]
    have := mul_le_mul_of_nonneg_right e2 hXp
    calc K₁ * (Bmax * (Tv ^ (((r + 1 : ℕ) : ℝ) * σ * L) * (Tv ^ Tw.N) ^ (-(((r + 1 : ℕ) : ℝ) * σ))))
        = (K₁ * Bmax) * (Tv ^ (((r + 1 : ℕ) : ℝ) * σ * L) * (Tv ^ Tw.N) ^ (-(((r + 1 : ℕ) : ℝ) * σ))) := by ring
      _ ≤ (K₁ * Bmax) * (Tv ^ C' * (Tv ^ Tw.N) ^ (-(((r + 1 : ℕ) : ℝ) * σ))) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hK₁0 hBmax)
      _ = _ := by ring
  ·
    have hm : c.1.val ≤ R := by have := c.1.isLt; omega
    have hrk : ∀ a, (base T).rank (c.2.1 a) ≤ r + 1 := fun a =>
      calc (base T).rank (c.2.1 a) ≤ ∑ b, (base T).rank (c.2.1 b) :=
            Finset.single_le_sum (f := fun b => (base T).rank (c.2.1 b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        _ = r + 1 := c.2.2
    have hy : ∀ a, 1 ≤ (base T).cond (c.2.1 a) * (1 + |t a|) := fun a => by
      nlinarith [hc1 (c.2.1 a), abs_nonneg (t a)]
    have hcb := config_bound R hm (fun a => (base T).cond (c.2.1 a) * (1 + |t a|)) hy
      (fun a => ((Tv : ℝ) ^ (base T).rank (c.2.1 a)) ^ (-(Tw.N * σ - σ * L)))
      (fun a => Real.rpow_nonneg (pow_nonneg (by linarith) _) _)
      (fun a => om T Tw n gc i (c.2.1 a) (line σ t a))
      (fun a b => (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b))
      Bo Bp E₁ E₂ C₂ (κ * σ * L) hBo hBp (by positivity)
      (fun a => hom i (c.2.1 a) (t a) (hrk a))
      (fun a b _ => hpf (c.2.1 a) (c.2.1 b) (t a) (t b) (hrk a) (hrk b))
    have hprodT : ∏ a, ((Tv : ℝ) ^ (base T).rank (c.2.1 a)) ^ (-(Tw.N * σ - σ * L)) = Zi := by
      rw [prod_T_pow Tv (by linarith) (fun a => (base T).rank (c.2.1 a)) _]
      simp only [Zi]; rw [c.2.2]
    rw [hprodT] at hcb
    show Cc c.2.1 t ^ C₂ * _ ≤ _
    unfold Cc
    refine le_trans hcb (le_of_eq ?_)
    simp only [D]; ring

end ArtinGaloisProofs.a12_s4

namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem weightSizeSuccRank_holds (R r : ℕ) : ArtinGaloisProofs.a12_s4.WeightSizeSuccRank R r := by
  intro A hr p a42
  unfold ArtinGaloisProofs.a12_s4.WeightBoundSuccRank
  intro k _ _ k' L K _ _ hS T gc hk C₂ C'₀
  obtain ⟨A₀, hA₀⟩ := A.a4 k k' L K hS T hk
  obtain ⟨C4, hC4, h4all⟩ := hA₀ (max A₀ R) (le_max_left _ _)
  set c4 : Consts := ⟨max A₀ R, 0, C4⟩
  have hR4 : R ≤ c4.R := by
    show R ≤ 2 * max A₀ R + 1
    have := le_max_right A₀ R; omega
  obtain ⟨κ, hκ, hWt⟩ := A.wt k k' L K hS T gc hk R
  obtain ⟨CA, hCA⟩ := a42 k k' L K hS T gc hk
  obtain ⟨CL, hCL⟩ := A.l1 k k' L K hS T gc hk R
  have hθ := th_pos R
  set X0 : ℝ := |C₂| + (|CA| + 4 + 2 * C4) + (2 * |CL| + 2 * C4) * (R : ℝ) ^ 2 + C4 + 2
  have hX0 : 0 ≤ X0 := by simp only [X0]; have := abs_nonneg C₂; have := abs_nonneg CA; have := abs_nonneg CL; positivity
  set Lx : ℝ := X0 / (κ * (th R / 20))
  have hk0 : 0 < κ * (th R / 20) := by positivity
  have hLx0 : 0 ≤ Lx := div_nonneg hX0 hk0.le
  have hLbig : X0 ≤ κ * (th R / 20) * Lx := by simp only [Lx]; rw [mul_div_cancel₀ _ hk0.ne']
  refine ⟨max C'₀ (((r + 1 : ℕ) : ℝ) * (th R / 10) * Lx), max R ⌈Lx⌉₊, fun n hn => ⟨0, fun Tw hN _ _ hlow r' hr' => ?_⟩⟩
  have hnR : R ≤ n := le_trans (le_max_left _ _) hn
  have hnL : ⌈Lx⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hNR : R < Tw.N := by omega
  have hLN : Lx ≤ Tw.N := by
    have h1 := Nat.le_ceil Lx
    have h2 : (⌈Lx⌉₊ : ℝ) ≤ Tw.N := by exact_mod_cast (by omega : ⌈Lx⌉₊ ≤ Tw.N)
    linarith
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hr'
  rcases Nat.lt_or_ge r' (r + 1) with h3 | h3
  · exact weightSizeBound_mono T gc Tw n R r' C₂ C'₀ _ (hlow r' (Finset.mem_Icc.2 ⟨h1, by omega⟩)) (le_max_left _ _)
  · have he : r' = r + 1 := by omega
    subst he
    obtain ⟨⟨KW, hKW⟩, -⟩ := hWt Tw n hN hNR
    obtain ⟨KL, hKL⟩ := hCL Tw n 1 le_rfl
    exact weightSizeBound_top_rank T gc A hk R r hr C₂ Tw n hN κ hκ KW hKW CA (hCA Tw n) CL KL hKL c4
      (h4all 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩) hR4 hC4 Lx hLx0 hLN hLbig _ (le_max_right _ _)

end ArtinGaloisProofs.a12_s4
