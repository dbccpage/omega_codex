import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.SliceVanishing
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.Statement
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem tsum_z {N : Type} (a : ℂ) (cf V : N → ℂ) (hV : ∀ n, V n = 0) : ∑' n, a * cf n * V n = 0 := by
  simp [hV]

theorem log_supp {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (hX : 0 < W.X i) (ν : B.P →₀ ℕ)
    (hsupp : ∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) : ∀ p ∈ ν.support, lX W i / 2 < Real.log (nm p) := by
  intro p hp
  have := Real.log_lt_log (Real.rpow_pos_of_pos hX _) (hsupp p hp)
  rw [Real.log_rpow hX] at this
  simp only [lX]; linarith

theorem long_of_not_kept {B : Base} (c : Consts) (W : TowerWithFamilies B) (i : W.Fam) (hn : ∀ p : B.P, 2 ≤ nm p)
    (hX : 0 < W.X i) (hlX : 0 < lX W i) (ν : B.P →₀ ℕ) (hsupp : ∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p)
    (hK : ¬ ArtinGalois.MonomialIntegralShift.Kept W c i ν) : (c.A : ℝ) * lX W i < Real.log (len ν) := by
  have hs' := log_supp W i hX ν hsupp
  have hnn : ∀ p ∈ ν.support, 0 ≤ ν p • Real.log (nm p) := fun p _ => by
    rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by have := hn p; omega : 1 ≤ nm p)))
  rw [log_len hn]
  simp only [ArtinGalois.MonomialIntegralShift.Kept, not_and_or, not_forall, not_le] at hK
  rcases hK with ⟨p, hp, hq⟩ | hq
  · rcases hq with h1 | h1
    · exact absurd (hsupp p hp) h1
    · have hlt : (c.A : ℝ) * lX W i < Real.log (nm p) := by
        have := Real.log_lt_log (pow_pos hX _) h1
        rwa [Real.log_pow] at this
      refine lt_of_lt_of_le hlt (le_trans ?_ (Finset.single_le_sum hnn hp))
      rw [nsmul_eq_mul]
      have h1' : (1 : ℝ) ≤ ν p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
      have := Real.log_nonneg (show (1 : ℝ) ≤ nm p by exact_mod_cast (by have := hn p; omega : 1 ≤ nm p))
      nlinarith
  · have hsum : (2 * c.A + 1 : ℝ) ≤ ∑ p ∈ ν.support, (ν p : ℝ) := by
      have : 2 * c.A + 1 ≤ ∑ p ∈ ν.support, ν p := hq
      exact_mod_cast this
    have h2 : ∑ p ∈ ν.support, (ν p : ℝ) * (lX W i / 2) ≤ ∑ p ∈ ν.support, ν p • Real.log (nm p) :=
      Finset.sum_le_sum fun p hp => by
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_left (hs' p hp).le (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at h2
    nlinarith

theorem mixedCondition_holds : ArtinGalois.MonomialIntegralShift.MonomialIntegralLineShift := by
  intro B c Y p hA hY hC
  refine ⟨0, fun e₂ _ => ⟨0, fun e₃ _ => ⟨0, fun e₄ _ => ⟨2, ⌈2 * e₄⌉₊ + 2, fun W hN hW => ?_⟩⟩⟩⟩
  obtain ⟨T₀, hT₀⟩ := setup c Y p.natDegree e₄ W hW hA hY hN
  refine ⟨1, T₀, one_pos, fun i hi vdm ψ η j hadm y' u ν κ μ₁ μ₂ hu hy0 hy1 hsupp => ?_⟩
  have G := hT₀ i hi vdm ψ η j hadm
  obtain ⟨N, _, cf, fr, hq, hs⟩ := isSummableExponentialFamily_Bs_mul_Mx W i G vdm u κ μ₁ μ₂
  have L := integral_full_tuple_eq_slice_tsum W i G vdm u cf fr (Mx W ψ u κ μ₁ μ₂) (fun c hc => hs c hc) _ hq ν
    (log_supp W i G.hX ν hsupp) (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) ν *
      mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂) (fun t => by
      show _ = _ * (mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) ν * (mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂))
      ring)
  split_ifs with hK
  · rw [L, integral_partial_tuple_eq_slice_tsum W i G vdm u cf fr (Mx W ψ u κ μ₁ μ₂) (fun c hc => hs c hc) ν y' hy0 hy1 (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν *
      mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂) (fun t => by
      show _ = _ * (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν * (mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂))
      ring)]
  · rw [L]
    exact tsum_z _ _ _ fun n => slice_zero W i G fr _ hq ν
      (long_of_not_kept c W i G.hn G.hX (by linarith [G.n3]) ν hsupp hK) n

theorem kzero_holds : ArtinGalois.MonomialIntegralShift.DiscardedTupleIntegralZero := by
  intro B c Y p hA hY hC
  refine ⟨0, fun e₂ _ => ⟨0, fun e₃ _ => ⟨0, fun e₄ _ => ⟨2, ⌈2 * e₄⌉₊ + 2, fun W hN hW => ?_⟩⟩⟩⟩
  obtain ⟨T₀, hT₀⟩ := setup c Y p.natDegree e₄ W hW hA hY hN
  refine ⟨1, T₀, one_pos, fun i hi vdm ψ η j hadm y' u ν κ μ₁ μ₂ hu hy0 hy1 hsupp hK => ?_⟩
  have G := hT₀ i hi vdm ψ η j hadm
  obtain ⟨N, _, cf, fr, hq, hs⟩ := isSummableExponentialFamily_Bs_mul_Mx W i G vdm u κ μ₁ μ₂
  rw [integral_partial_tuple_eq_slice_tsum W i G vdm u cf fr (Mx W ψ u κ μ₁ μ₂) (fun c hc => hs c hc) ν y' hy0 hy1 (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν *
      mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂) (fun t => by
      show _ = _ * (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν * (mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂))
      ring)]
  exact tsum_z _ _ _ fun n => slice_zero W i G fr _ hq ν
    (long_of_not_kept c W i G.hn G.hX (by linarith [G.n3]) ν hsupp hK) n

theorem low_holds : ArtinGalois.MonomialIntegralShift.Low := by
  intro B c Y p hA hY hC
  refine ⟨0, fun e₂ _ => ⟨0, fun e₃ _ => ⟨0, fun e₄ _ => ⟨2, ⌈2 * e₄⌉₊ + 2, fun W hN hW => ?_⟩⟩⟩⟩
  obtain ⟨T₀, hT₀⟩ := setup c Y p.natDegree e₄ W hW hA hY hN
  refine ⟨1, T₀, one_pos, fun i hi vdm ψ η j hadm y' u ν hu hy0 hy1 hν hsupp => ?_⟩
  have G := hT₀ i hi vdm ψ η j hadm
  obtain ⟨N, _, cf, fr, hq, hs⟩ := isSummableExponentialFamily_Bs W i ψ G.hM G.hAx vdm j e₄ G.hτ (W.ι i) G.hφ2 G.hg2
  rw [integral_partial_tuple_eq_slice_tsum W i G vdm u cf fr (fun _ => 1) (fun c hc => ⟨(hs c hc).1, fun t => by rw [mul_one]; exact (hs c hc).2 t⟩)
    ν y' hy0 hy1 (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν) (fun t => by
      show _ = _ * (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν * 1)
      ring)]
  refine tsum_z _ _ _ fun n => ?_
  obtain ⟨q, hp⟩ := Finsupp.support_nonempty_iff.2 hν
  have hs' := log_supp W i G.hX ν hsupp
  have hle : Real.log (nm q) ≤ Real.log (len ν) := by
    rw [log_len G.hn]
    refine le_trans ?_ (Finset.single_le_sum (f := fun p => ν p • Real.log (nm p)) (fun q _ => by
      rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (by have := G.hn q; omega : 1 ≤ nm q)))) hp)
    rw [nsmul_eq_mul]
    have h1' : (1 : ℝ) ≤ ν q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
    have := Real.log_nonneg (show (1 : ℝ) ≤ nm q by exact_mod_cast (by have := G.hn q; omega : 1 ≤ nm q))
    nlinarith
  refine S_ν (ηlo W i) η (lX W i) (ηlo_zero W i) ?_
  rw [pf₀_eq (h := hh B p.natDegree) G.hn ν, Prod.fst_add, (hq n).1, add_zero]
  linarith [hs' q hp, G.n3]

theorem famMix_holds : ArtinGalois.MonomialIntegralShift.FamMix := by
  intro B c Y p hA hY hC
  refine ⟨0, fun e₂ _ => ⟨0, fun e₃ _ => ⟨0, fun e₄ _ => ⟨2, ⌈2 * e₄⌉₊ + 2, fun W hN hW => ?_⟩⟩⟩⟩
  obtain ⟨T₀, hT₀⟩ := setup c Y p.natDegree e₄ W hW hA hY hN
  refine ⟨1, T₀, one_pos, fun i hi vdm ψ η j hadm => ?_⟩
  have G := hT₀ i hi vdm ψ η j hadm
  set H : ℝ := ((hh B p.natDegree : ℕ) : ℝ) with hH
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  refine ⟨Real.exp (lX W i / 20 + 1 + H * (2 * (H + j + H))), Real.one_le_exp (by
    have := G.n5; have := G.n6; positivity), fun u κ μ₁ μ₂ hu hlen => ?_⟩
  obtain ⟨N, _, cf, fr, hq, hs⟩ := isSummableExponentialFamily_Bs_mul_Mx W i G vdm u κ μ₁ μ₂
  have hz0 : ∀ s : Pt (hh B p.natDegree), mono (Θs W ψ u s) (0 : B.P →₀ ℕ) = 1 := fun s => Finsupp.prod_zero_index
  rw [integral_full_tuple_eq_slice_tsum W i G vdm u cf fr (Mx W ψ u κ μ₁ μ₂) (fun c hc => hs c hc) _ hq 0 (by simp)
    (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ *
      mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂) (fun t => by
      rw [hz0, one_mul]
      show _ = _ * (mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂)
      ring)]
  refine tsum_z _ _ _ fun n => ?_
  have hp0 : pf₀ (h := hh B p.natDegree) (0 : B.P →₀ ℕ) = 0 := by
    rw [pf₀_eq G.hn]
    simp [len]
  rw [hp0, zero_add]
  refine S_len (ηlo W i) η H (lX W i) (hηz W i G) (ηlo_zero W i) _ j _ _ (hq n) ?_
  have hl := Real.log_lt_log (Real.exp_pos _) hlen
  rw [Real.log_exp] at hl
  exact hl
end ArtinGaloisProofs.MonomialIntegralShiftProof

theorem ArtinGalois.MonomialIntegralShift.mixedCondition_holds : ArtinGalois.MonomialIntegralShift.MonomialIntegralLineShift := ArtinGaloisProofs.MonomialIntegralShiftProof.mixedCondition_holds
theorem ArtinGalois.MonomialIntegralShift.low_holds : ArtinGalois.MonomialIntegralShift.Low := ArtinGaloisProofs.MonomialIntegralShiftProof.low_holds
theorem ArtinGalois.MonomialIntegralShift.famMix_holds : ArtinGalois.MonomialIntegralShift.FamMix := ArtinGaloisProofs.MonomialIntegralShiftProof.famMix_holds
theorem ArtinGalois.MonomialIntegralShift.kzero_holds : ArtinGalois.MonomialIntegralShift.DiscardedTupleIntegralZero := ArtinGaloisProofs.MonomialIntegralShiftProof.kzero_holds
