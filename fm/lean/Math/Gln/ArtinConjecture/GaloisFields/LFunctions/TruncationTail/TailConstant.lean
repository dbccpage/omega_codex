import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.Differentiability
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

def Cst (m m' : ℕ) (K K₄ ϑ σ θ B₀ : ℝ) : ℝ :=
  (∫ t : ℝ, (1 + t ^ 2)⁻¹) * KGc (B₀ + 2) * Real.exp (∑' p : B.P, (m * K) * (2 * m' * K) * (nm p : ℝ) ^ (-1 - ϑ / 2)) * K₄ /
    (B₀ - σ - θ - 1 + ϑ / 2)

theorem core {c : Consts} (hW : W.A3 c) (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hcϑ : c.ϑ ≤ ϑ) {m m' : ℕ} (π : Fin m → B.Form) (π' : Fin m' → B.Form) (K : ℝ) (hK : 0 ≤ K)
    (hd : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) (hd' : ∀ a p, ‖W.dat (π' a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (hd'' : ∀ a p, ‖W.dat (B.star (π' a)) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (σ θ B₀ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ ϑ / 100) (hθσ : θ ≤ σ) (hB₀ : σ + θ + 1 ≤ B₀)
    {Y : ℝ} (hY : 1 ≤ Y)
    (G1 : (Fin m' → ℂ) × (Fin (m' + m) → ℂ) → ℂ) (hG1 : IsMean W ϑ i 1 π' (Fin.append (fun a => B.star (π' a)) π) G1)
    (K₄ : ℝ) (hG1b : ∀ (σ' : ℝ) z, 0 ≤ σ' → σ' ≤ σ + 1 → Reg ϑ σ' z → ‖G1 z‖ ≤ K₄)
    (s : Fin m' → ℂ) (hs : ∀ j, |(s j).re - σ| ≤ θ) (u : Fin m → ℂ) (hu : ∀ a, (u a).re = B₀)
    (Gc : (Fin m' → ℂ) × (Fin m' → ℂ) → ℂ)
    (hGc : IsMean W ϑ i (cut (QuadraticExpSeries fun p g => W.x i p g) (bdW W π u) Y) π' (fun a => B.star (π' a)) Gc) :
    (Gc (s, -s) - D (bdW W π u) (JdW W π' s) * G1 (s, Fin.append (-s) u) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, VerticalLineIntegrand Y (bdW W π u) (JdW W π' s) (fun w => G1 (s, Fin.append (-s) (fun a => u a + w)))
        (-((B₀ - σ - θ - 1 + ϑ / 2 : ℝ) : ℂ) + t * I) / (-((B₀ - σ - θ - 1 + ϑ / 2 : ℝ) : ℂ) + t * I)) ∧
    ‖Gc (s, -s) - D (bdW W π u) (JdW W π' s) * G1 (s, Fin.append (-s) u)‖ ≤
      Cst (B := B) m m' K K₄ ϑ σ θ B₀ * Y ^ (-(B₀ - σ - θ - 1 + ϑ / 2)) := by
  have hT := ArtinGalois.MeanValueTheory.basicEstimates_holds
  have hMo := hT.1.1 B.toPlaces hB
  have hnm2 : ∀ p : B.P, (2 : ℝ) ≤ nm p := fun p => by
    have := (hMo.1 p).2.2.2; exact_mod_cast this
  have hnm : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by linarith [hnm2 p]
  have hbar : ∀ p : B.P, nm (bar p) = nm p := fun p => (hMo.1 p).2.1
  have hN : Summable fun p : B.P => (nm p : ℝ) ^ (-1 - ϑ / 2) := by
    have := hMo.2.2.1 (1 + ϑ / 2) (by linarith)
    refine this.congr fun p => ?_
    congr 1; ring
  have hσ0 : 0 ≤ σ := le_trans hθ0 hθσ
  have hY0 : (0 : ℝ) < Y := by linarith
  set x := B₀ - σ - θ - 1 + ϑ with hx
  set δ := B₀ - σ - θ - 1 + ϑ / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδx : δ < x := by rw [hδ, hx]; linarith
  have hxB : x ≤ B₀ := by rw [hx]; linarith
  set κ := ϑ / (4 * (σ + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκσ : κ * σ ≤ ϑ / 4 := by
    rw [hκ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ζ₁ := ϑ / (16 * (σ + 1)) with hζ₁
  have hζ₁0 : 0 < ζ₁ := by positivity
  have hζ₁σ : ζ₁ * σ ≤ ϑ / 16 := by
    rw [hζ₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hζ₁1 : ζ₁ < 1 := by
    rw [hζ₁, div_lt_one (by positivity)]; nlinarith
  set Ω : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re < 1 + κ} with hΩ
  have hΩo : IsOpen Ω := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  set b := bdW W π u with hb
  set uP : B.P → ℝ := fun p => (m * K) * (2 * m' * K) * (nm p : ℝ) ^ (-1 - ϑ / 2) with huP
  have huPs : Summable uP := hN.mul_left _
  have hsPre : ∀ ζ ∈ Ω, ∀ j, |(sP σ s ζ j).re| ≤ σ + θ + ϑ / 4 := by
    intro ζ hζ j
    rw [re_sP, abs_le]
    have := abs_le.1 (hs j)
    have h1 : ζ.re * σ ≤ σ + ϑ / 4 := by nlinarith [hζ.2]
    have h2 : 0 ≤ ζ.re * σ := mul_nonneg hζ.1.le hσ0
    constructor <;> nlinarith
  have hsPre0 : ∀ ζ : ℂ, 0 < ζ.re → ζ.re < ζ₁ → ∀ j, |(sP σ s ζ j).re| < ϑ / 8 := by
    intro ζ h0 h1 j
    rw [re_sP, abs_lt]
    have := abs_le.1 (hs j)
    have h3 : ζ.re * σ ≤ ϑ / 16 := le_trans (mul_le_mul_of_nonneg_right h1.le hσ0) hζ₁σ
    have h2 : 0 ≤ ζ.re * σ := mul_nonneg h0.le hσ0
    constructor <;> nlinarith
  have hpair : ∀ ζ ∈ Ω, ∀ w : ℂ, -x ≤ w.re → ∀ p,
      ‖bdW W π (fun a => u a + w) p‖ * ‖JdW W π' (sP σ s ζ) (bar p)‖ ≤ uP p := by
    intro ζ hζ w hw p
    refine pair_le W π π' K ϑ (B₀ - x) (σ + θ + ϑ / 4) hK hd hd' hd'' (by rw [hx]; linarith) _ (fun a => ?_)
      _ (hsPre ζ hζ) p (hnm p) (hbar p)
    simp only [add_re, hu a]; linarith
  have hshb : ∀ w : ℂ, sh b w = bdW W π (fun a => u a + w) := fun w => bdW_sh W π u w hnm
  have hpair0 : ∀ ζ ∈ Ω, ∀ p, ‖b p‖ * ‖JdW W π' (sP σ s ζ) (bar p)‖ ≤ uP p := by
    intro ζ hζ p
    have := hpair ζ hζ 0 (by simp; linarith) p
    simpa using this
  have hθ8 : θ < ϑ / 8 := by linarith
  have hBx : 0 ≤ B₀ - x := by rw [hx]; linarith
  have action_mem_openSubgroup : ∀ ζ ∈ Ω, ∀ w : ℂ, -x < w.re →
      (∃ σ' ≥ (0 : ℝ), Reg ϑ σ' (pathIntegrandPoint σ s (fun a => u a + w) ζ)) ∧ ‖G1 (pathIntegrandPoint σ s (fun a => u a + w) ζ)‖ ≤ K₄ := by
    intro ζ hζ w hw
    have hv : ∀ a, 0 < ((fun a => u a + w) a).re := fun a => by simp only [add_re, hu a]; linarith
    have hρ : 0 ≤ ζ.re * σ := mul_nonneg hζ.1.le hσ0
    have hreg := reg_zP ϑ σ θ hϑ hθ8 s hs _ hv ζ hρ
    refine ⟨⟨_, hρ, hreg⟩, hG1b _ _ hρ ?_ hreg⟩
    have : ζ.re * σ ≤ (1 + κ) * σ := mul_le_mul_of_nonneg_right hζ.2.le hσ0
    nlinarith
  have hG1u : ∀ ζ ∈ Ω, ∃ σ' ≥ (0 : ℝ), Reg ϑ σ' (pathIntegrandPoint σ s u ζ) := by
    intro ζ hζ
    have := (action_mem_openSubgroup ζ hζ 0 (by simp; linarith)).1
    simpa using this
  set HH : ℂ → ℂ → ℂ := fun ζ w => G1 (pathIntegrandPoint σ s (fun a => u a + w) ζ) with hHH
  set J : ℂ → B.P → ℂ := fun ζ => JdW W π' (sP σ s ζ) with hJ
  set ΦL : ℂ → ℂ := fun ζ => Gc (sP σ s ζ, -sP σ s ζ) - D b (J ζ) * G1 (pathIntegrandPoint σ s u ζ) with hΦL
  set ΦR : ℂ → ℂ := fun ζ => (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, VerticalLineIntegrand Y b (J ζ) (HH ζ) (-δ + t * I) / (-δ + t * I)
    with hΦR
  set Uw : Set ℂ := {w | -x < w.re ∧ w.re < 2} with hUw
  have hUwo : IsOpen Uw := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hHHw : ∀ ζ ∈ Ω, DifferentiableOn ℂ (HH ζ) Uw := by
    intro ζ hζ
    exact hG1.1.comp (differentiable_zP_add σ s ζ u).differentiableOn fun w hw => (action_mem_openSubgroup ζ hζ w hw.1).1
  have hHHz : ∀ w : ℂ, -x < w.re → DifferentiableOn ℂ (fun ζ => HH ζ w) Ω := by
    intro w hw
    exact hG1.1.comp (differentiable_zP σ s (fun a => u a + w)).differentiableOn fun ζ hζ => (action_mem_openSubgroup ζ hζ w hw).1
  have hDw : ∀ ζ ∈ Ω, DifferentiableOn ℂ (fun w => D (sh b w) (J ζ)) Uw ∧
      ∀ w ∈ Uw, ‖D (sh b w) (J ζ)‖ ≤ Real.exp (∑' p, uP p) := by
    intro ζ hζ
    refine D_gen hUwo (fun w => sh b w) (fun _ => J ζ) (fun p => ((sh_diff b p (hnm p)).mul
      (differentiable_const _)).differentiableOn) uP huPs (fun p w hw => ?_)
    rw [hshb w]; exact hpair ζ hζ w hw.1.le p
  have hDz : ∀ w : ℂ, -x ≤ w.re → DifferentiableOn ℂ (fun ζ => D (sh b w) (J ζ)) Ω := by
    intro w hw
    refine (D_gen hΩo (fun _ => sh b w) J (fun p => ((differentiable_const _).mul
      (differentiable_shiftDifference_scaledPoint W π' σ s (bar p) (hnm (bar p)))).differentiableOn) uP huPs (fun p ζ hζ => ?_)).1
    rw [hshb w]; exact hpair ζ hζ w hw p
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
  have hFwd : ∀ ζ ∈ Ω, DifferentiableOn ℂ (VerticalLineIntegrand Y b (J ζ) (HH ζ)) Uw := by
    intro ζ hζ
    have hcp : DifferentiableOn ℂ (fun w : ℂ => (Y : ℂ) ^ w) Uw := fun w _ =>
      (DifferentiableAt.const_cpow (f := fun w : ℂ => w) differentiableAt_id (Or.inl hYc)).differentiableWithinAt
    show DifferentiableOn ℂ (fun w => (Y : ℂ) ^ w * KernelEntireNumerator w * D (sh b w) (J ζ) * HH ζ w) Uw
    exact ((hcp.mul differentiable_Gk.differentiableOn).mul (hDw ζ hζ).1).mul (hHHw ζ hζ)
  have hEQ : ∀ ζ : ℂ, 0 < ζ.re → ζ.re < ζ₁ → ΦL ζ = ΦR ζ := by
    intro ζ h0 h1
    have hζΩ : ζ ∈ Ω := ⟨h0, by linarith⟩
    have hsm := hsPre0 ζ h0 h1
    have hbS : ∀ p, pl p ∈ W.S → b p = 0 := by
      intro p hp
      simp [hb, bdW, sh, TowerWithFamilies.dat, off, hp]
    set M := (m : ℝ) * K + 2 * m' * K with hM
    have hM1 : (m : ℝ) * K ≤ M := le_add_of_nonneg_right (by positivity)
    have hM2 : 2 * (m' : ℝ) * K ≤ M := le_add_of_nonneg_left (by positivity)
    have hb1 : ∀ p, ‖sh b 1 p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2) := by
      intro p
      rw [hshb 1]
      have := bdW_le W π (fun a => u a + 1) K ϑ (B₀ + 1) hK hd (fun a => by simp [hu a]) p (hnm p)
      refine this.trans ?_
      have : (nm p : ℝ) ^ (-ϑ - (B₀ + 1)) ≤ (nm p : ℝ) ^ (-c.ϑ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (hnm p) (by linarith)
      exact mul_le_mul hM1 this (by positivity) (by positivity)
    have hΘ : ∀ p, ‖J ζ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2) := by
      intro p
      have := norm_shiftDifference_le W π' (sP σ s ζ) K ϑ (ϑ / 8) hK hd' hd'' (fun j => (hsm j).le) p (hnm p)
      refine this.trans ?_
      have : (nm p : ℝ) ^ (-ϑ + ϑ / 8) ≤ (nm p : ℝ) ^ (-c.ϑ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (hnm p) (by linarith)
      exact mul_le_mul hM2 this (by positivity) (by positivity)
    have hsum : Summable fun p => ‖b p‖ * (nm p : ℝ) ^ x * ‖J ζ (bar p)‖ := by
      refine huPs.of_nonneg_of_le (fun p => by positivity) fun p => ?_
      have e : ‖b p‖ * (nm p : ℝ) ^ x = ‖sh b ((-x : ℝ) : ℂ) p‖ := by
        rw [sh_norm _ _ _ (hnm p)]; simp
      rw [e, hshb]
      exact hpair ζ hζΩ _ (by simp) p
    have hHd : DifferentiableOn ℂ (HH ζ) {w | -x < w.re ∧ w.re < 2} := hHHw ζ hζΩ
    have hHb : ∀ w : ℂ, -x < w.re → w.re < 2 → ‖HH ζ w‖ ≤ K₄ := fun w hw _ => (action_mem_openSubgroup ζ hζΩ w hw).2
    have hHm : ∀ t : ℝ, HH ζ (1 + t * I) = W.placewiseMean i 1 (J ζ + sh b (1 + t * I)) := by
      intro t
      have hv : ∀ a, 0 < ((fun a => u a + (1 + t * I)) a).re := fun a => by
        simp only [add_re, hu a, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_self]; linarith
      rw [hHH]; dsimp only
      rw [hG1.2 _ (reg_zero_zP ϑ σ hϑ s _ hv ζ hsm)]
      congr 1
      rw [show pathIntegrandPoint σ s (fun a => u a + (1 + t * I)) ζ = (sP σ s ζ, Fin.append (-sP σ s ζ) (fun a => u a + (1 + t * I)))
        from rfl, sum_shift_append_sub_eq, hshb]
    have hr := ri W hW hB i hY b (J ζ) hbS M hb1 hΘ hδ0 hδx hsum (HH ζ) K₄ hHd hHb hHm
    have hc : Gc (sP σ s ζ, -sP σ s ζ) = W.placewiseMean i (cut (QuadraticExpSeries fun p g => W.x i p g) b Y) (J ζ) := by
      rw [hGc.2 _ (scaledPoint_mem_region_zero ϑ σ s ζ hsm), sum_shift_star_sub_sum_shift]
    have h00 : HH ζ 0 = G1 (pathIntegrandPoint σ s u ζ) := by
      simp only [hHH, add_zero]
    show Gc (sP σ s ζ, -sP σ s ζ) - D b (J ζ) * G1 (pathIntegrandPoint σ s u ζ) = ΦR ζ
    rw [hc, ← h00, hr]
  have hΦLd : DifferentiableOn ℂ ΦL Ω := by
    have h1 : DifferentiableOn ℂ (fun ζ => Gc (sP σ s ζ, -sP σ s ζ)) Ω := by
      refine hGc.1.comp ((differentiable_sP σ s).prodMk (differentiable_sP σ s).neg).differentiableOn fun ζ hζ => ?_
      exact ⟨ζ.re * σ, mul_nonneg hζ.1.le hσ0, scaledPoint_mem_region ϑ σ θ hθ8 s hs ζ⟩
    have h2 : DifferentiableOn ℂ (fun ζ => D b (J ζ)) Ω := by
      have := hDz 0 (by simp; linarith)
      simpa [sh_zero] using this
    have h3 : DifferentiableOn ℂ (fun ζ => G1 (pathIntegrandPoint σ s u ζ)) Ω :=
      hG1.1.comp (differentiable_zP σ s u).differentiableOn fun ζ hζ => hG1u ζ hζ
    exact h1.sub (h2.mul h3)
  set KG := KGc (B₀ + 2) with hKG
  obtain ⟨hKG0, hKGb⟩ := norm_kernelEntireNumerator_le (B₀ + 2)
  have hK₄ : 0 ≤ K₄ := by
    obtain ⟨-, h⟩ := action_mem_openSubgroup 1 ⟨by simp, by simp; linarith⟩ 0 (by simp; linarith)
    exact (norm_nonneg _).trans h
  set g : ℝ → ℝ := fun t => Y ^ (-δ) * KG * Real.exp (∑' p, uP p) * K₄ / δ * (1 + t ^ 2)⁻¹ with hg
  have hwt : ∀ t : ℝ, (-δ + t * I : ℂ) ∈ Uw := fun t => by
    simp only [hUw, Set.mem_setOf_eq, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_self,
      add_zero]
    constructor <;> linarith
  have hwt0 : ∀ t : ℝ, (-δ + t * I : ℂ) ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hbd : ∀ ζ ∈ Ω, ∀ t : ℝ, ‖VerticalLineIntegrand Y b (J ζ) (HH ζ) (-δ + t * I) / (-δ + t * I)‖ ≤ g t := by
    intro ζ hζ t
    have hw := hwt t
    rw [norm_div]
    unfold VerticalLineIntegrand
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY0]
    have ere : (-(δ : ℂ) + t * I).re = -δ := by simp
    have eim : (-(δ : ℂ) + t * I).im = t := by simp
    rw [ere]
    have h1 := hKGb (-δ + t * I) (by rw [ere, abs_neg, abs_of_pos hδ0]; rw [hδ]; linarith)
    rw [eim] at h1
    have h2 := (hDw ζ hζ).2 _ hw
    have h3 := (action_mem_openSubgroup ζ hζ _ hw.1).2
    have h4 : δ ≤ ‖(-(δ : ℂ) + t * I)‖ := by
      have := Complex.abs_re_le_norm (-(δ : ℂ) + t * I); rw [ere, abs_neg, abs_of_pos hδ0] at this; exact this
    have hY' : 0 ≤ Y ^ (-δ) := Real.rpow_nonneg hY0.le _
    rw [div_le_iff₀ (by linarith)]
    calc Y ^ (-δ) * ‖KernelEntireNumerator (-δ + t * I)‖ * ‖D (sh b (-δ + t * I)) (J ζ)‖ * ‖HH ζ (-δ + t * I)‖
        ≤ Y ^ (-δ) * (KG * (1 + t ^ 2)⁻¹) * Real.exp (∑' p, uP p) * K₄ := by gcongr
      _ = g t * δ := by
          simp only [hg]; field_simp
      _ ≤ g t * ‖(-(δ : ℂ) + t * I)‖ := by
          gcongr
  have hgi : Integrable g := integrable_inv_one_add_sq.const_mul _
  have hΦRd : DifferentiableOn ℂ ΦR Ω := by
    refine DifferentiableOn.const_mul ?_ _
    refine ArtinGaloisProofs.GroupExpansionBounds.hol_int volume hΩo (fun ζ (t : ℝ) => VerticalLineIntegrand Y b (J ζ) (HH ζ) (-δ + t * I) / (-δ + t * I)) g
      (fun ζ hζ => ?_) (fun t => ?_) hbd hgi
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.div ?_ (by fun_prop) hwt0
      exact (hFwd ζ hζ).continuousOn.comp_continuous (by fun_prop) hwt
    · have hw := hwt t
      show DifferentiableOn ℂ (fun ζ => (Y : ℂ) ^ (-δ + t * I : ℂ) * KernelEntireNumerator (-δ + t * I) * D (sh b (-δ + t * I)) (J ζ) *
        HH ζ (-δ + t * I) / (-δ + t * I)) Ω
      exact (((differentiableOn_const _).mul (hDz _ hw.1.le)).mul (hHHz _ hw.1)).div_const _
  have hΩc : Convex ℝ Ω := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
  set ζ₀ : ℂ := ((ζ₁ / 2 : ℝ) : ℂ) with hζ₀
  have hζ₀Ω : ζ₀ ∈ Ω := by
    simp only [hζ₀, hΩ, Set.mem_setOf_eq, ofReal_re]; constructor <;> linarith
  have hev : ΦL =ᶠ[𝓝 ζ₀] ΦR := by
    have ho : IsOpen {ζ : ℂ | 0 < ζ.re ∧ ζ.re < ζ₁} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    filter_upwards [ho.mem_nhds (by simp only [hζ₀, Set.mem_setOf_eq, ofReal_re]; constructor <;> linarith)] with ζ hζ
    exact hEQ ζ hζ.1 hζ.2
  have heq := (hΦLd.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq (hΦRd.analyticOnNhd hΩo)
    hΩc.isPreconnected hζ₀Ω hev
  have h1Ω : (1 : ℂ) ∈ Ω := ⟨by simp, by simp; linarith⟩
  have e1 := heq h1Ω
  have eL : ΦL 1 = Gc (s, -s) - D (bdW W π u) (JdW W π' s) * G1 (s, Fin.append (-s) u) := by
    simp only [hΦL, hJ, sP_one_eq_self, pathIntegrandPoint, hb]
  have hid : Gc (s, -s) - D (bdW W π u) (JdW W π' s) * G1 (s, Fin.append (-s) u) = ΦR 1 := by rw [← eL, e1]
  refine ⟨?_, ?_⟩
  · rw [hid]
    simp only [hΦR, hJ, hHH, sP_one_eq_self, pathIntegrandPoint, hb]
  rw [hid]
  simp only [hΦR]
  rw [norm_mul]
  have hpi : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    apply inv_le_one_of_one_le₀
    rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hint := norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall (hbd 1 h1Ω))
  have hgint : ∫ t, g t = Y ^ (-δ) * KG * Real.exp (∑' p, uP p) * K₄ / δ * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
    simp only [hg]; rw [integral_const_mul]
  rw [hgint] at hint
  have hI0 : 0 ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_nonneg fun t => by positivity
  calc ‖(2 * Real.pi : ℂ)⁻¹‖ * ‖∫ t : ℝ, VerticalLineIntegrand Y b (J 1) (HH 1) (-δ + t * I) / (-δ + t * I)‖
      ≤ 1 * (Y ^ (-δ) * KG * Real.exp (∑' p, uP p) * K₄ / δ * ∫ t : ℝ, (1 + t ^ 2)⁻¹) := by
        gcongr
    _ = Cst (B := B) m m' K K₄ ϑ σ θ B₀ * Y ^ (-(B₀ - σ - θ - 1 + ϑ / 2)) := by
        simp only [Cst, huP, hKG, hδ]; ring

end ArtinGaloisProofs.MeanTailBound
