import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.LocalBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.EventualInequalities
set_option autoImplicit false
open MeasureTheory Complex Real Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

lemma adm_mono {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (Y : Set (Option B.Form)) (n₀ r r' : ℕ) (hr : r' ≤ r)
    (vdm : Bool) (ψ : Fin (hh B n₀) → Option B.Form) (η : Fin (hh B n₀) → ℝ → ℂ) (j : ℤ)
    (h : Adm W i Y n₀ r vdm ψ η j) : Adm W i Y n₀ r' vdm ψ η j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun a => ⟨(h4 a).1, (h4 a).2.1, ?_⟩⟩
  obtain ⟨t1, t2, t3⟩ := (h4 a).2.2
  exact ⟨t1.of_le (by exact_mod_cast hr), t2, fun k hk => t3 k (hk.trans hr)⟩

lemma eps_bounds (B : Base) : 0 < ε₁ B ∧ ε₁ B ≤ 1 / 60 := by
  have hA : (1 : ℝ) ≤ A₁ B := by unfold A₁; exact_mod_cast (by omega : 1 ≤ 5 * aa B + 5)
  unfold ε₁ δ₁
  constructor
  · positivity
  · rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

end ArtinGaloisProofs.CutoffOperatorEstimate

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffOperatorEstimate

set_option maxHeartbeats 800000 in
theorem cutoffPropositionReduction_holds : CutoffPropositionReduction := by
  intro hT hG hSh hCr hE91 hE92 hPk B c Y p hAc hY hp
  have hM : ArtinGalois.MeanValueSeriesProperties.Mono := hT.1.1
  have hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties := hT.1.2.1
  obtain ⟨f₂a, Ha⟩ := hE91 B c Y p hAc hY hp
  obtain ⟨f₂b, Hb⟩ := hE92 B c Y p hAc hY hp
  obtain ⟨f₂c, Hc⟩ := hCr B c Y p hAc hY hp
  obtain ⟨f₂d, Hd⟩ := hPk B c Y p hAc hY hp
  set e₂ := max (max f₂a f₂b) (max f₂c (max f₂d 0)) with he₂
  have ea : f₂a ≤ e₂ := le_max_of_le_left (le_max_left _ _)
  have eb : f₂b ≤ e₂ := le_max_of_le_left (le_max_right _ _)
  have ec : f₂c ≤ e₂ := le_max_of_le_right (le_max_left _ _)
  have ed : f₂d ≤ e₂ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have e0 : 0 ≤ e₂ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  obtain ⟨Csh, Hsh⟩ := hSh B c e₂ e0
  obtain ⟨f₃a, Ha⟩ := Ha e₂ ea
  obtain ⟨f₃b, Hb⟩ := Hb e₂ eb
  obtain ⟨f₃c, Hc⟩ := Hc e₂ ec
  set e₃ := max f₃a (max f₃b f₃c) with he₃
  obtain ⟨f₄a, Ha⟩ := Ha e₃ (le_max_left _ _)
  obtain ⟨f₄b, Hb⟩ := Hb e₃ (le_max_of_le_right (le_max_left _ _))
  obtain ⟨f₄c, Hc⟩ := Hc e₃ (le_max_of_le_right (le_max_right _ _))
  obtain ⟨f₄d, Hd⟩ := Hd e₂ ed (Csh + 3)
  set e₄ := max (max f₄a f₄b) (max f₄c f₄d) with he₄
  obtain ⟨ra, Na, Ha⟩ := Ha e₄ (le_max_of_le_left (le_max_left _ _))
  obtain ⟨rb, Nb, Hb⟩ := Hb e₄ (le_max_of_le_left (le_max_right _ _))
  obtain ⟨rc, Nc, Hc⟩ := Hc e₄ (le_max_of_le_right (le_max_left _ _))
  obtain ⟨rd, Nd, Hd⟩ := Hd e₄ (le_max_of_le_right (le_max_right _ _))
  refine ⟨max (max ra rb) (max rc rd), max (max Na Nb) (max Nc (max Nd 10)), ?_⟩
  intro W hN hAx
  have hNa : Na ≤ W.N := le_trans (le_max_of_le_left (le_max_left _ _)) hN
  have hNb : Nb ≤ W.N := le_trans (le_max_of_le_left (le_max_right _ _)) hN
  have hNc : Nc ≤ W.N := le_trans (le_max_of_le_right (le_max_left _ _)) hN
  have hNd : Nd ≤ W.N := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hN
  have hN10 : 10 ≤ W.N := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hN
  obtain ⟨Ka, Ta, hKa, Ha'⟩ := Ha W hNa hAx 10
  obtain ⟨Kb, Tb, hKb, Hb'⟩ := Hb W hNb hAx 10
  obtain ⟨Cc, Kc, Tc, hKc, Hc'⟩ := Hc W hNc hAx
  obtain ⟨Ksh, Tsh, hKsh, Hsh'⟩ := Hsh W hAx
  obtain ⟨Kd, Td, hKd, Hd'⟩ := Hd W hNd hAx
  obtain ⟨hε0, hε⟩ := eps_bounds B
  set K9 := max Ka Kb with hK9
  set L : ℕ := ⌈(3 * ((A₁ B : ℝ) * W.N * |σ W| + W.N * |Cc|) + 5) / ε₁ B⌉₊ with hLdef
  have hL : 3 * ((A₁ B : ℝ) * W.N * |σ W| + W.N * |Cc|) + 5 ≤ ε₁ B * L := by
    have := Nat.le_ceil ((3 * ((A₁ B : ℝ) * W.N * |σ W| + W.N * |Cc|) + 5) / ε₁ B)
    rw [div_le_iff₀ hε0] at this
    rw [hLdef]; linarith
  obtain ⟨Cκ, hCκ0, hCκ⟩ := kap_sum L
  have hev : ∀ᶠ T : ℝ in atTop, 1 ≤ ⌊Real.log T ^ 2⌋₊ ∧ 1 ≤ Real.log (T ^ W.N) ∧
      3 * ((A₁ B : ℝ) * Real.log (T ^ W.N)) + 10 * (aa B : ℝ) * Real.log (T ^ W.N) + 10 < π * ⌊Real.log T ^ 2⌋₊ ∧
      1 ≤ T ∧ 2 ≤ T ^ (ε₁ B / 10) ∧
      max 1 (Cκ * (2 + (3 * aa B + 4) * Real.log (T ^ W.N)) * ⌊Real.log T ^ 2⌋₊) ≤ T ^ (ε₁ B / 10) ∧
      (T ^ (1 - (Csh + 3)) * (Ksh * T ^ Csh) * (T ^ (ε₁ B / 10)) ^ 200 ≤ 1 ∧
        T * (T ^ (1 - (Csh + 3)) * (Ksh * T ^ Csh)) * (T ^ (ε₁ B / 10)) ^ 200 ≤ 1) ∧
      (T ^ 2 / T ^ W.N * (T ^ (ε₁ B / 10)) ^ 200 ≤ 1 ∧ T * (T ^ 2 / T ^ W.N) * (T ^ (ε₁ B / 10)) ^ 200 ≤ 1) ∧
      (Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (2 * (1 + Real.exp (A₁ B * Real.log (T ^ W.N) * |σ W|) *
          (Kc * (T ^ W.N) ^ Cc)) ^ 3) * (T ^ (3 * ε₁ B) + 1) /
          (1 + (⌊Real.log T ^ 2⌋₊ * T ^ ε₁ B) / ⌊Real.log T ^ 2⌋₊) ^ L * (T ^ (ε₁ B / 10)) ^ 200 ≤ 1 ∧
        T * (Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (2 * (1 + Real.exp (A₁ B * Real.log (T ^ W.N) * |σ W|) *
          (Kc * (T ^ W.N) ^ Cc)) ^ 3) * (T ^ (3 * ε₁ B) + 1) /
          (1 + (⌊Real.log T ^ 2⌋₊ * T ^ ε₁ B) / ⌊Real.log T ^ 2⌋₊) ^ L) * (T ^ (ε₁ B / 10)) ^ 200 ≤ 1) ∧
      Real.sqrt (Finset.Icc ⌈T⌉ ⌊2 * T⌋).card * (K9 * (T ^ W.N) ^ (-((10 : ℕ) : ℝ))) * (T ^ (ε₁ B / 10)) ^ 200 ≤ 1 := by
    filter_upwards [eventually_one_le_floor_log_sq, eventually_one_le_log_pow W.N (by omega), eventually_log_pow_lt_pi_mul_floor_log_sq W.N (aa B) (A₁ B), eventually_ge_atTop (1 : ℝ),
      ev_w2 (ε₁ B) hε0, ev_S W.N (aa B) Cκ (ε₁ B) hε0, ev_h1 Ksh Csh (ε₁ B) hε, ev_h3 W.N hN10 (ε₁ B) hε,
      ev_tau W.N (ε₁ B) hε0 hε (A₁ B) (σ W) Kc Cc hKc.le L hL, ev_h7 W.N hN10 (ε₁ B) K9 hε]
      with T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨180, max (max Ta Tb) (max (max Tc Tsh) (max Td T₁)), by norm_num, ?_⟩
  intro i hi hEg vdm ψ η j hAdm
  have hiA : Ta ≤ W.T i := le_trans (le_max_of_le_left (le_max_left _ _)) hi
  have hiB : Tb ≤ W.T i := le_trans (le_max_of_le_left (le_max_right _ _)) hi
  have hiC : Tc ≤ W.T i := le_trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) hi
  have hiS : Tsh ≤ W.T i := le_trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) hi
  have hiD : Td ≤ W.T i := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hi
  have hi1 : T₁ ≤ W.T i := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hi
  have admA := adm_mono W i Y p.natDegree _ ra (le_max_of_le_left (le_max_left _ _)) vdm ψ η j hAdm
  have admC := adm_mono W i Y p.natDegree _ rc (le_max_of_le_right (le_max_left _ _)) vdm ψ η j hAdm
  have admD := adm_mono W i Y p.natDegree _ rd (le_max_of_le_right (le_max_right _ _)) vdm ψ η j hAdm
  obtain ⟨τ, hτ, l, P, hNice⟩ := Hd' i hiD hEg vdm ψ η j admD
  obtain ⟨n1, n2, n3, n4, n5, n6, ⟨n7, n8⟩, ⟨n9, n10⟩, ⟨n11, n12⟩, n13⟩ := hT₁ (W.T i) hi1
  have hT0 : 0 < W.T i := by linarith
  have hXn : 0 ≤ W.X i ^ (-((10 : ℕ) : ℝ)) := Real.rpow_nonneg (by unfold TowerWithFamilies.X; positivity) _
  have key := local_bound W i c e₂ e₄ (Csh + 3) vdm ψ η j hM hX hAx.pl hG τ l P hNice K9 ((10 : ℕ) : ℝ)
    (le_trans hKa.le (le_max_left _ _))
    (fun u hu hu' => (Ha' i hiA vdm ψ η j admA τ hτ u hu hu').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hXn))
    (fun x hx u hu hu' => (Hb' i hiB x hx τ hτ u hu hu').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hXn))
    Kc Cc hKc.le ((Hc' i hiC (W.ev i τ)).1) ((Hc' i hiC (W.ev i τ)).2 vdm ψ η j admC)
    Ksh Csh hKsh.le (fun x hx u hu z z' => ((Hsh' i hiS) x hx u hu).2 z z')
    L Cκ hCκ0 hCκ n1 n2 n3 n4 hε0 hε n5 n6 n7 n8 n9 n10 n11 n12 n13
  have hw : (W.T i ^ (ε₁ B / 10)) ^ 10 = W.T i ^ ε₁ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
  rw [hw] at key
  rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact key

end ArtinGalois.MeanValueTheory
