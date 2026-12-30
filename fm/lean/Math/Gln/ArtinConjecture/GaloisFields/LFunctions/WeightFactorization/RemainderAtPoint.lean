import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.CoefficientSize
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem cs_le {h : ℕ} (vdm : Bool) (σ : Equiv.Perm (Fin h)) : ‖ArtinGaloisProofs.WeightFamilyTotal.cs vdm σ‖ ≤ 1 := by
  unfold ArtinGaloisProofs.WeightFamilyTotal.cs
  split_ifs
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  · simp
  · simp

section pt
variable {B : Base} {c : Consts} {W : TowerWithFamilies B} {Y : Set (Option B.Form)} (hM : MeanValueSeriesProperties.Mono) (hW : W.Ax c)
  (hY : IsFormClass₂ B c.R Y) {n₀ r : ℕ} {e₂ e₄ : ℝ} (he₄ : 0 ≤ e₄) (hN : 4 * e₄ + 1 ≤ (W.N : ℝ))
  {Kd : ℝ} (hKd : 0 ≤ Kd) (hφ : ∀ p, ‖W.φ p‖ ≤ Kd) (hdt : ∀ o ∈ Y, ∀ p, ‖off W.S (dt B o) p‖ ≤ Kd)
  (hx : ∀ i p g, ‖W.x i p g‖ ≤ W.N + 1)

def RemainderCoefficientConstant (B : Base) (n₀ : ℕ) (Kd Nw : ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin (hh B n₀))) : ℝ) * Real.exp (4 * (hh B n₀ : ℝ) ^ 2 + 2) *
    Real.exp (2 * (Kd + (Nw + 1)) ^ 2 * (Fintype.card (ElementaryTermShape (hh B n₀) × Fin 3) * ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ))))

theorem zero_lt_Kfin (B : Base) (n₀ : ℕ) (Kd Nw : ℝ) : 0 < RemainderCoefficientConstant B n₀ Kd Nw := by
  unfold RemainderCoefficientConstant
  have : 0 < (Fintype.card (Equiv.Perm (Fin (hh B n₀))) : ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

end pt


section pt2
variable {B : Base} {c : Consts} {W : TowerWithFamilies B} {Y : Set (Option B.Form)}

theorem total_frequencies_of_remainderMemberFrequency (i : W.Fam) {h : ℕ} (vdm : Bool) (j : ℤ) (e₄ : ℝ) (n : RemainderFamilyIndex B h) :
    TotalZFrequency n.2 = ∑ k, ((RemainderMemberFrequency W i vdm j e₄ n).2.1 k + j + ArtinGaloisProofs.WeightFamilyTotal.es vdm n.1 k) ∧
      TotalAlphaFrequency n.2 = (RemainderMemberFrequency W i vdm j e₄ n).2.2 + e₄ * Real.log (W.T i) := by
  constructor
  · simp only [TotalZFrequency]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fq_snd_fst_eq_neg_add_sum]; ring
  · rw [Fq_snd_snd_eq_neg_log_add_sum]; simp only [TotalAlphaFrequency]; ring

set_option maxHeartbeats 800000 in
theorem point (hM : MeanValueSeriesProperties.Mono) (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y) {n₀ r : ℕ} {e₂ e₄ : ℝ} (he₄ : 0 ≤ e₄)
    (hN : 4 * e₄ + 1 ≤ (W.N : ℝ)) {Kd : ℝ} (hKd : 0 ≤ Kd) (hφ : ∀ p, ‖W.φ p‖ ≤ Kd)
    (hdt : ∀ o ∈ Y, ∀ p, ‖off W.S (dt B o) p‖ ≤ Kd) (hx : ∀ i p g, ‖W.x i p g‖ ≤ W.N + 1)
    (i : W.Fam) (hT : Real.exp (4 * (hh B n₀ : ℝ) ^ 2 + 4) ≤ W.T i)
    (vdm : Bool) (ψ : Fin (hh B n₀) → Option B.Form) (η : Fin (hh B n₀) → ℝ → ℂ) (j : ℤ)
    (hAdm : Adm W i Y n₀ r vdm ψ η j) (z : W.Pt i) :
    ∃ (S : Finset ℝ) (R : ℝ → ℂ),
      (∀ ρ ∈ S, -(2 * aa B + 5 / 2) * lX W i ≤ ρ ∧ ρ ≤ -(aa B + 1 / 2) * lX W i) ∧
      ∑ ρ ∈ S, ‖R ρ‖ ≤ RemainderCoefficientConstant B n₀ Kd W.N * W.X i ^ (4 * ((aa B : ℝ) + 1) + 2 * e₄) ∧
      ∃ s₀ : ℝ, ∀ s ≥ s₀, ∃ (N : Type) (_ : Countable N) (cr : N → ℂ) (ρ a : N → ℝ) (m : N → Fin (hh B n₀) → ℝ),
        Summable (fun n => ‖cr n‖ * Real.exp (-(ρ n * W.ι i) - ∑ k, m n k * (2 * W.ι i) - a n * W.ι i)) ∧
        (∀ (u : ℂ) (t : LineParameters (hh B n₀)), WeightExpansionGrouping.RemainingWeight₂ W c i vdm ψ j e₂ e₄ s z u t =
          ∑' n, cr n * exp (-((ρ n : ℂ) * (u + lυ W i u t)) - ∑ k, (m n k : ℂ) * lz W i t k - (a n : ℂ) * lα W i t)) ∧
        ∃ Sv : Finset N, (∀ n, (∏ k, η k (m n k)) * (η₀ (a n) : ℂ) ≠ 0 → n ∈ Sv) ∧ (∀ n ∈ Sv, ρ n ∈ S) ∧
          ∀ ρ₀ ∈ S, R ρ₀ = ∑ n ∈ Sv with ρ n = ρ₀, cr n * (∏ k, η k (m n k)) * (η₀ (a n) : ℂ) := by
  have hP := hW.pl
  haveI : Countable B.P := ArtinGaloisProofs.WeightFamilyTotal.countable_P hP
  have hn2 : ∀ p : B.P, 2 ≤ nm p := fun p => ((hM _ hP).1 p).2.2.2
  have hL2 : ∀ p : B.P, Real.log 2 ≤ Real.log (nm p) := fun p =>
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2 p)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : ∀ p : B.P, 0 ≤ Real.log (nm p) := fun p => hlog2.le.trans (hL2 p)
  have hT0 : 0 < W.T i := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlT : 4 * ((hh B n₀) : ℝ) ^ 2 + 4 ≤ Real.log (W.T i) := by
    have := Real.log_le_log (Real.exp_pos _) hT; rwa [Real.log_exp] at this
  have hH0 : (0 : ℝ) ≤ (hh B n₀) := Nat.cast_nonneg _
  have hT2 : Real.exp 2 ≤ W.T i := le_trans (Real.exp_le_exp.2 (by nlinarith)) hT
  have hN1 : (1 : ℝ) ≤ W.N := by linarith
  have hX0 : 0 < W.X i := by simp only [TowerWithFamilies.X]; positivity
  have hlX : lX W i = W.N * Real.log (W.T i) := by simp [lX, TowerWithFamilies.X, Real.log_pow]
  have hlT0 : 0 ≤ Real.log (W.T i) := by nlinarith [sq_nonneg ((hh B n₀ : ℕ) : ℝ)]
  have hlXT : Real.log (W.T i) ≤ lX W i := by rw [hlX]; nlinarith
  obtain ⟨-, hj1, hj2, hψY⟩ := hAdm
  have hj1' : lX W i / 40 ≤ (n₀ + 1) * j := hj1
  have hj2' : (n₀ + 1) * j ≤ lX W i / 20 := hj2
  have hn₀ : (1 : ℝ) ≤ n₀ + 1 := by have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _; linarith
  have hj0 : (0 : ℝ) ≤ j := by
    by_contra hneg
    have : (n₀ + 1 : ℝ) * j < 0 := mul_neg_of_pos_of_neg (by linarith) (lt_of_not_ge hneg)
    linarith
  have hjX : (j : ℝ) ≤ lX W i / 20 := by nlinarith
  have hHh : ((hh B n₀) : ℝ) = 40 * (aa B + 1) * (n₀ + 1) := by simp only [hh]; push_cast; ring
  have hψk : ∀ k p, ‖off W.S (dt B (ψ k)) p‖ ≤ Kd := fun k p => hdt _ (hψY k).1 p
  set Lm : ℝ := max (((hh B n₀) : ℝ) + j + (hh B n₀)) (1 + e₄ * Real.log (W.T i)) with hLmdef
  set Ym : ℝ := Real.exp Lm with hYm
  set s₀ : ℝ := Real.exp (((hh B n₀) : ℝ) + j + (hh B n₀) + 1) + Ym with hs₀
  have hLm : Lm ≤ lX W i / 2 := by
    refine max_le ?_ ?_
    · nlinarith [sq_nonneg (((hh B n₀) : ℝ) - 1)]
    · rw [hlX]; nlinarith [mul_le_mul_of_nonneg_right hN hlT0]
  have hYs₀ : Ym ≤ s₀ := by rw [hs₀]; linarith [Real.exp_pos (((hh B n₀) : ℝ) + j + (hh B n₀) + 1)]
  have hs₀0 : 0 < s₀ := by positivity
  have hlogs₀ : ((hh B n₀) : ℝ) + j + (hh B n₀) + 1 ≤ Real.log s₀ := by
    rw [← Real.log_exp (((hh B n₀) : ℝ) + j + (hh B n₀) + 1)]
    exact Real.log_le_log (Real.exp_pos _) (by rw [hs₀]; linarith [Real.exp_pos Lm])
  have hnY : ∀ p : B.P, (nm p : ℝ) ≤ Ym → Real.log (nm p) ≤ Lm := fun p hp => by
    rw [hYm] at hp
    have := Real.log_le_log (by have := hn2 p; positivity) hp
    rwa [Real.log_exp] at this
  have hYn : ∀ p : B.P, Real.log (nm p) ≤ Lm → (nm p : ℝ) ≤ Ym := fun p hp => by
    rw [hYm, ← Real.exp_log (by have := hn2 p; positivity : (0 : ℝ) < nm p)]
    exact Real.exp_le_exp.2 hp
  have hell : ∀ p : B.P, (nm p : ℝ) ≤ Ym → ‖WeightExpansionGrouping.ell W c i e₂ z p‖ ≤ W.N + 1 := fun p hp => by
    have hXh : Ym ≤ W.X i ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hX0, hYm]
      exact Real.exp_le_exp.2 (by simp only [lX] at hLm; linarith)
    simp only [WeightExpansionGrouping.ell, β, if_neg (not_lt.2 (hp.trans hXh)), sub_zero]
    exact hx i p z.2
  set F0 : Finset (B.P × ElementaryTermShape (hh B n₀) × Fin 3) :=
    (cut hM hP Ym ×ˢ Finset.univ).filter fun e => cc W c i ψ e₂ s₀ z e ≠ 0 with hF0
  have kF0 : ∀ e ∈ F0, (nm e.1 : ℝ) ≤ Ym ∧ cc W c i ψ e₂ s₀ z e ≠ 0 ∧ okE e := fun e he => by
    rw [hF0, Finset.mem_filter, Finset.mem_product, mem_cut] at he
    exact ⟨he.1.1, he.2, (cc_ne W c i ψ e₂ z s₀ e he.2).1 (he.1.1.trans hYs₀)⟩
  set Wm : ℝ := (hh B n₀) * (((hh B n₀) : ℝ) + j + (hh B n₀)) + 1 + e₄ * Real.log (W.T i) with hWm
  set M : ℕ := ⌈Wm / Real.log 2⌉₊ with hM'
  set Ms : Finset ((B.P × ElementaryTermShape (hh B n₀) × Fin 3) →₀ ℕ) := (Finset.range (M + 1)).biUnion fun m => Finset.finsuppAntidiag F0 m
  set ηp : RemainderFamilyIndex B (hh B n₀) → ℂ := fun n => (∏ k, η k ((RemainderMemberFrequency W i vdm j e₄ n).2.1 k)) * (η₀ ((RemainderMemberFrequency W i vdm j e₄ n).2.2) : ℂ) with hηp
  set Sv0 : Finset (RemainderFamilyIndex B (hh B n₀)) := ((Finset.univ : Finset (Equiv.Perm (Fin (hh B n₀)))) ×ˢ Ms).filter fun n => ηp n ≠ 0 with hSv0
  set ρf : RemainderFamilyIndex B (hh B n₀) → ℝ := fun n => (RemainderMemberFrequency W i vdm j e₄ n).1 with hρf
  have kη : ∀ n : RemainderFamilyIndex B (hh B n₀), ηp n ≠ 0 → (∀ k, -((hh B n₀) : ℝ) ≤ (RemainderMemberFrequency W i vdm j e₄ n).2.1 k ∧ (RemainderMemberFrequency W i vdm j e₄ n).2.1 k ≤ (hh B n₀)) ∧
      (RemainderMemberFrequency W i vdm j e₄ n).2.2 < 1 := fun n hn => by
    simp only [hηp, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hn
    exact ⟨fun k => test_ne (hψY k).2.2 (hn.1 k (Finset.mem_univ _)), lt_one_of_eta0_ne_zero hn.2⟩
  have kW : ∀ n : RemainderFamilyIndex B (hh B n₀), ηp n ≠ 0 → TotalZFrequency n.2 + TotalAlphaFrequency n.2 ≤ Wm := fun n hn => by
    obtain ⟨hm, ha⟩ := kη n hn
    obtain ⟨hZ, hA⟩ := total_frequencies_of_remainderMemberFrequency i vdm j e₄ n
    have : TotalZFrequency n.2 ≤ (hh B n₀) * (((hh B n₀) : ℝ) + j + (hh B n₀)) := by
      rw [hZ]
      have h1 : ∑ k, ((RemainderMemberFrequency W i vdm j e₄ n).2.1 k + j + ArtinGaloisProofs.WeightFamilyTotal.es vdm n.1 k) ≤ ∑ _k : Fin (hh B n₀), (((hh B n₀) : ℝ) + j + (hh B n₀)) :=
        Finset.sum_le_sum fun k _ => by
          have := (hm k).2
          have : (ArtinGaloisProofs.WeightFamilyTotal.es vdm n.1 k : ℝ) ≤ (hh B n₀) := by exact_mod_cast ArtinGaloisProofs.WeightFamilyTotal.es_le_card vdm n.1 k
          linarith
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    rw [hWm]; linarith
  have kSv : ∀ n ∈ Sv0, n.2.support ⊆ F0 ∧ ηp n ≠ 0 := fun n hn => by
    rw [hSv0, Finset.mem_filter, Finset.mem_product] at hn
    obtain ⟨⟨-, hms⟩, hne⟩ := hn
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 hms
    exact ⟨(Finset.mem_finsuppAntidiag.1 hm).2, hne⟩
  refine ⟨Sv0.image ρf, fun ρ₀ => ∑ n ∈ Sv0 with ρf n = ρ₀, truncatedMemberCoefficient W c i ψ vdm e₂ z s₀ n * ηp n, ?_, ?_, s₀,
    fun s hs => ?_⟩
  · intro ρ hρ
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hρ
    obtain ⟨hsub, hne⟩ := kSv n hn
    obtain ⟨hm, ha⟩ := kη n hne
    obtain ⟨hZ, hA⟩ := total_frequencies_of_remainderMemberFrequency i vdm j e₄ n
    obtain ⟨w1, w2⟩ := totalRhoFrequency_add_totalZFrequency_bounds n.2 hL0 fun e he => (kF0 e (hsub he)).2.2
    have hR : TotalRhoFrequency n.2 = ρf n := by simp only [hρf, TotalRhoFrequency, Fq_fst_eq_sum]
    rw [hR] at w1 w2
    exact window (aa' := aa B) (n₀ := n₀) hHh hj1' hj2' hlX hN he₄ hlT hm
      (es := fun k => (ArtinGaloisProofs.WeightFamilyTotal.es vdm n.1 k : ℝ))
      (fun k => ⟨Nat.cast_nonneg _, by exact_mod_cast ArtinGaloisProofs.WeightFamilyTotal.es_le_card vdm n.1 k⟩) hZ hA ha w1 w2
  · have hKc0 : 0 ≤ 2 * (Kd + ((W.N : ℝ) + 1)) ^ 2 := by positivity
    have hKc : ∀ e ∈ F0, ‖cc W c i ψ e₂ s₀ z e‖ ≤ 2 * (Kd + ((W.N : ℝ) + 1)) ^ 2 := fun e he =>
      cc_le W c i ψ e₂ s₀ z hKd hφ hψk e (hell e.1 (kF0 e he).1) (by positivity)
    have hw : ∀ e ∈ F0, Real.log (nm e.1) ≤ wE e := fun e he => (elementaryTerm_frequency_bounds e (hL0 _) (kF0 e he).2.2).2.2.1
    have hsv : ∀ n ∈ Sv0, n.2.support ⊆ F0 ∧ TotalZFrequency n.2 + TotalAlphaFrequency n.2 ≤ Wm := fun n hn =>
      ⟨(kSv n hn).1, kW n (kSv n hn).2⟩
    have hrk := rankin hM hP (ArtinGaloisProofs.WeightFamilyTotal.cs vdm) (cs_le vdm) (cc W c i ψ e₂ s₀ z) F0 hKc0 hKc hw Sv0 hsv
    have h1 : ∑ ρ ∈ Sv0.image ρf, ‖∑ n ∈ Sv0 with ρf n = ρ, truncatedMemberCoefficient W c i ψ vdm e₂ z s₀ n * ηp n‖ ≤
        ∑ n ∈ Sv0, ‖ArtinGaloisProofs.WeightFamilyTotal.cs vdm n.1 * exponentialMultiplicityTerm (cc W c i ψ e₂ s₀ z) n.2‖ := by
      calc _ ≤ ∑ ρ ∈ Sv0.image ρf, ∑ n ∈ Sv0 with ρf n = ρ, ‖truncatedMemberCoefficient W c i ψ vdm e₂ z s₀ n * ηp n‖ :=
            Finset.sum_le_sum fun ρ _ => norm_sum_le _ _
        _ = ∑ n ∈ Sv0, ‖truncatedMemberCoefficient W c i ψ vdm e₂ z s₀ n * ηp n‖ :=
            Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem _ hn) _
        _ ≤ _ := Finset.sum_le_sum fun n _ => by
            rw [norm_mul, truncatedMemberCoefficient]
            have : ‖ηp n‖ ≤ 1 := by
              simp only [hηp, norm_mul, norm_prod]
              exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => test_le (hψY k).2.2 _)
                (norm_nonneg _) (norm_eta0_le_one _)
            exact mul_le_of_le_one_right (norm_nonneg _) this
    refine h1.trans (hrk.trans ?_)
    have hexp : Real.exp (2 * Wm) ≤ Real.exp (4 * ((hh B n₀ : ℕ) : ℝ) ^ 2 + 2) *
        W.X i ^ (4 * ((aa B : ℝ) + 1) + 2 * e₄) := by
      rw [Real.rpow_def_of_pos hX0, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hHj : ((hh B n₀ : ℕ) : ℝ) * j ≤ 2 * (aa B + 1) * lX W i := by
        rw [hHh]
        have := mul_le_mul_of_nonneg_left hj2' (by positivity : (0 : ℝ) ≤ 40 * (aa B + 1))
        nlinarith
      have hlXd : Real.log (W.X i) = lX W i := rfl
      rw [hlXd, hWm]
      nlinarith [mul_le_mul_of_nonneg_left hlXT he₄]
    unfold RemainderCoefficientConstant
    calc _ ≤ (Fintype.card (Equiv.Perm (Fin (hh B n₀))) : ℝ) * (Real.exp (4 * ((hh B n₀ : ℕ) : ℝ) ^ 2 + 2) *
          W.X i ^ (4 * ((aa B : ℝ) + 1) + 2 * e₄)) * Real.exp (2 * (Kd + ((W.N : ℝ) + 1)) ^ 2 *
            (Fintype.card (ElementaryTermShape (hh B n₀) × Fin 3) * ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ)))) := by gcongr
      _ = _ := by ring
  · have hsb : ((hh B n₀ : ℕ) : ℝ) + j + (hh B n₀ : ℕ) < Real.log s := by
      have := Real.log_le_log hs₀0 hs; linarith
    have hs0 : 0 < s := lt_of_lt_of_le hs₀0 hs
    set a' : RemainderFamilyIndex B (hh B n₀) → ℝ := fun n =>
      if truncatedMemberCoefficient W c i ψ vdm e₂ z s n = 0 then 2 else (RemainderMemberFrequency W i vdm j e₄ n).2.2 with ha'
    have hfam := fun u t => fam_hasSum W c i ψ vdm j e₂ e₄ z hM hW hY (fun k => (hψY k).1) hT2 s u t
    have hterm : ∀ (n : RemainderFamilyIndex B (hh B n₀)) (u : ℂ) (t : LineParameters (hh B n₀)),
        truncatedMemberCoefficient W c i ψ vdm e₂ z s n * exp (-((ρf n : ℂ) * (u + lυ W i u t)) -
          ∑ k, ((RemainderMemberFrequency W i vdm j e₄ n).2.1 k : ℂ) * lz W i t k - (a' n : ℂ) * lα W i t) =
        truncatedMemberCoefficient W c i ψ vdm e₂ z s n * ev W i (RemainderMemberFrequency W i vdm j e₄ n) u t := fun n u t => by
      by_cases hc : truncatedMemberCoefficient W c i ψ vdm e₂ z s n = 0
      · simp [hc]
      · simp only [ha', if_neg hc, ev, hρf]
    refine ⟨RemainderFamilyIndex B (hh B n₀), inferInstance, truncatedMemberCoefficient W c i ψ vdm e₂ z s, ρf, a', fun n => (RemainderMemberFrequency W i vdm j e₄ n).2.1, ?_, ?_,
      Sv0, ?_, fun n hn => Finset.mem_image_of_mem _ hn, ?_⟩
    · refine (hfam 0 0).2.of_nonneg_of_le (fun n => by positivity) fun n => ?_
      rw [norm_mul, ev_norm]
      by_cases hc : truncatedMemberCoefficient W c i ψ vdm e₂ z s n = 0
      · simp [hc]
      · simp only [ha', if_neg hc, hρf, le_refl]
    · intro u t
      rw [← (hfam u t).1.tsum_eq]
      exact (tsum_congr fun n => hterm n u t).symm
    · intro n hn
      have hc : truncatedMemberCoefficient W c i ψ vdm e₂ z s n ≠ 0 := by
        intro hc
        simp only [ha', if_pos hc] at hn
        have := lt_one_of_eta0_ne_zero (right_ne_zero_of_mul hn)
        norm_num at this
      have hne : ηp n ≠ 0 := by simpa only [hηp, ha', if_neg hc] using hn
      obtain ⟨hm, ha⟩ := kη n hne
      have hsv := survivor_permitted_and_log_norm_le W c i ψ vdm j e₂ e₄ z hL0 n hc (fun k => (hm k).2) ha hsb hs0
      have hsub : n.2.support ⊆ F0 := fun e he => by
        obtain ⟨h1, -, h3⟩ := hsv e he
        have hY' := hYn e.1 h3
        rw [hF0, Finset.mem_filter, Finset.mem_product, mem_cut]
        refine ⟨⟨hY', Finset.mem_univ _⟩, ?_⟩
        rw [cc_eq W c i ψ e₂ z e (hY'.trans hYs₀) h1]
        exact cc_ne_zero_of_truncatedMemberCoefficient_ne_zero W c i ψ vdm e₂ z s n hc e he
      have hcount := count_mu n.2 hL2 fun e he => (hsv e he).2.1
      have hWn := kW n hne
      have hsum : ((F0.sum n.2 : ℕ) : ℝ) = n.2.support.sum fun e => (n.2 e : ℝ) := by
        push_cast
        exact (Finset.sum_subset hsub fun e _ he => by simp [Finsupp.notMem_support_iff.1 he]).symm
      have hM2 : F0.sum n.2 ≤ M := by
        have h1 : ((F0.sum n.2 : ℕ) : ℝ) ≤ Wm / Real.log 2 := by
          rw [hsum, le_div_iff₀ hlog2]; linarith
        exact_mod_cast h1.trans (Nat.le_ceil _)
      rw [hSv0, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨F0.sum n.2, Finset.mem_range.2 (by omega),
        Finset.mem_finsuppAntidiag.2 ⟨rfl, hsub⟩⟩⟩, hne⟩
    · intro ρ₀ _
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (Finset.mem_filter.1 hn).1
      obtain ⟨hsub, -⟩ := kSv n hn'
      have hcr : truncatedMemberCoefficient W c i ψ vdm e₂ z s n = truncatedMemberCoefficient W c i ψ vdm e₂ z s₀ n := by
        simp only [truncatedMemberCoefficient]
        rw [exponentialMultiplicityTerm_congr _ _ n.2 fun e he => cc_eq W c i ψ e₂ z e ((kF0 e (hsub he)).1.trans (hYs₀.trans hs))
          ((kF0 e (hsub he)).1.trans hYs₀)]
      by_cases hc : truncatedMemberCoefficient W c i ψ vdm e₂ z s₀ n = 0
      · simp [hc, hcr]
      · have hc' : truncatedMemberCoefficient W c i ψ vdm e₂ z s n ≠ 0 := hcr ▸ hc
        simp only [ha', if_neg hc', hcr, hηp]; ring
end pt2

end ArtinGaloisProofs.WeightFactorizationAssembly
