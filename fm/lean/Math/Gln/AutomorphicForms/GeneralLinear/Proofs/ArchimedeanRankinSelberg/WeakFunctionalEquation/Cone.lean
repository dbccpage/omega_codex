import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.ConeIntegrands

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakEquationCone
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.RightTriangularIntegral

theorem modulus_sign_mul_val (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (t : 𝕜ˣ) : md (eps 𝕜 n * t).val = md t.val := by
  rw [Units.val_mul, modulus_mul_rclike]
  have : md (eps 𝕜 n).val = 1 := by simp [md, eps]
  rw [this, one_mul]

theorem tl_ne_nil (β X : List CharacterEntry) (hβ : β ≠ []) (hX : X ≠ []) : tl β X ≠ [] := by
  cases X with
  | nil => exact absurd rfl hX
  | cons x X' =>
    cases β with
    | nil => exact absurd rfl hβ
    | cons b β' => simp [tl]

theorem main : ArchimedeanWhittakerIntegrals.St_P4 → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.ListKernelWeight → TensorListIdentities → TwistedKernelConvolution → KernelProductIntegralMerge → LeftTriangularIntegrandBound → RightTriangularIntegrandBound → ZetaIntegralsUnfoldedAtZero → WeakRankinSelbergForDecreasing := by
  intro hP4 hch hkl hkw htls hkcf hmrg htbL htbR hunb 𝕜 _ _ _ μ hSD n r hr ν hν β X W hβ hX hW hGG hr0 hXp f hf k hk
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hμ := hSD.1
  have := hν.1
  have := sfM μ (r + 1) (n - (r + 1) - 1)
  have := UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  obtain ⟨_, _, hkl'⟩ := hkl 𝕜 μ hμ
  have A8 := (hch 𝕜).2.2.2.2.2.2.2
  set x : Fin (r + 1) → CharacterEntry := xr (r + 1) X with hx
  set kL : Fin (r + 1) → 𝕜ˣ → ℂ := fun i => leftListKernel μ (x i).1 (fun u => k i u * ch (x i) u) β with hkL
  set kR : Fin (r + 1) → 𝕜ˣ → ℂ := fun i => rightListKernel μ (x i).1 (fun u => k i u * ch (x i) u) β with hkR
  have hseed : ∀ i, IsRapidDecayAtZeroAndInfinity (fun u => k i u * ch (x i) u) := fun i => (A8 _ (hk i)).1 (x i)
  have hkLd : ∀ i, IsRapidDecayAtZeroAndInfinity (kL i) := fun i => (hkl' _ _ (hseed i) β).1
  have hkRd : ∀ i, IsRapidDecayAtZeroAndInfinity (kR i) := fun i => (hkl' _ _ (hseed i) β).2.1
  have P4 := hP4 𝕜 μ hSD n (r + 1) hr W kL kR hW (fun i => ⟨hkLd i, hkRd i, hGG.2 _ _ (hseed i)⟩)
  set κ : Fin (r + 1) → 𝕜ˣ → ℂ := fun i t => kL i t / ch (x i) t with hκd
  set κ' : Fin (r + 1) → 𝕜ˣ → ℂ := fun i t => kR i t / ch (x i) t with hκd'
  have hκ : ∀ i, IsRapidDecayAtZeroAndInfinity (κ i) := fun i => (A8 _ (hkLd i)).2.1 (x i)
  have hκ' : ∀ i, IsRapidDecayAtZeroAndInfinity (κ' i) := fun i => (A8 _ (hkRd i)).2.1 (x i)
  obtain ⟨sL, eL, heL, hTL⟩ := htbL 𝕜 μ hSD n (r + 1) hr ν hν X W hX hXp hW f hf
  obtain ⟨sR, eR, heR, hTR⟩ := htbR 𝕜 μ hSD n (r + 1) hr ν hν X W hX hXp hW f hf
  set ε : ℝ := min eL eR / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; have := lt_min heL heR; linarith
  have hε1 : 2 * ε ≤ eL := by rw [hε]; have := min_le_left eL eR; linarith
  have hε2 : 2 * ε ≤ eR := by rw [hε]; have := min_le_right eL eR; linarith
  have hIL := hTL (fun _ => sL + 1) (fun _ => by linarith) (fun _ _ => by simpa using heL)
  have hIR := hTR (fun _ => -sR - 1) (fun _ => by linarith) (fun _ _ => by simpa using heR)
  set U := UnfoldedZetaIntegrand hr.le W X f with hU
  set V0 := UnfoldedIntegrandRight hr.le W X f with hV0
  have hU0 : ∀ (ω : GL (Fin (r + 1)) 𝕜 × (Tri (r + 1) → 𝕜)) a, ω.2 (dgT a) = 0 → U ω = 0 := fun ω a h => left_cone_integrand_eq_zero_of_diag_eq_zero hr.le W X f ω a h
  have hV00 : ∀ (ω : (GL (Fin (r + 1)) 𝕜 × (Tri (r + 1) → 𝕜)) × (Fin (r + 1) → Fin (n - (r + 1) - 1) → 𝕜)) a, ω.1.2 (dgT a) = 0 → V0 ω = 0 :=
    fun ω a h => right_cone_integrand_eq_zero_of_diag_eq_zero hr.le W X f ω a h
  have hD2 : Measurable fun ω : (GL (Fin (r + 1)) 𝕜 × (Tri (r + 1) → 𝕜)) × (Fin (r + 1) → Fin (n - (r + 1) - 1) → 𝕜) => ω.1.2 := measurable_snd.comp measurable_fst
  have hS : (∏ a, ch (x a) (eps 𝕜 n)) = characterSignPow 𝕜 n X := (htls 𝕜 n (r + 1) β X 0 0 hX).2.2.2.2.2
  have hS0 : characterSignPow 𝕜 n X ≠ 0 := by rw [← hS]; exact prod_ne_zero_iff.2 fun i _ => cone_character_ne_zero hch _ _
  have hM := hmrg 𝕜 μ hμ r _ _ (ν.prod (Measure.pi fun _ => μ)) ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ (r + 1) (n - (r + 1) - 1))) U (fun p => characterSignPow 𝕜 n X * V0 p)
    (fun i p => du p.2 i) (fun i p => eps 𝕜 n * du p.1.2 i) κ κ' (sL + ε) (-sR - ε) ε hε0
    (fun i => ⟨(measurable_du i).comp measurable_snd, ((measurable_du i).comp hD2).const_mul _, hκ i, hκ' i⟩)
    (fun σ hσ => by
      have h1 := hTL σ (fun a => by have := (abs_lt.1 (hσ a)).1; linarith)
        (fun a b => by have h1 := abs_lt.1 (hσ a); have h2 := abs_lt.1 (hσ b); rw [abs_lt]; constructor <;> linarith)
      have e : (fun p => U p * ((∏ i, md (du p.2 i).val ^ σ i : ℝ) : ℂ)) = fun p => U p * ((∏ i, md (p.2 (dgT i)) ^ σ i : ℝ) : ℂ) :=
        funext fun p => swapσ U Prod.snd hU0 σ p
      rw [e]; exact h1)
    (fun σ hσ => by
      have h1 := hTR σ (fun a => by have := (abs_lt.1 (hσ a)).2; linarith)
        (fun a b => by have h1 := abs_lt.1 (hσ a); have h2 := abs_lt.1 (hσ b); rw [abs_lt]; constructor <;> linarith)
      have e : (fun p => characterSignPow 𝕜 n X * V0 p * ((∏ i, md (eps 𝕜 n * du p.1.2 i).val ^ σ i : ℝ) : ℂ)) =
          fun p => characterSignPow 𝕜 n X * (V0 p * ((∏ i, md (p.1.2 (dgT i)) ^ σ i : ℝ) : ℂ)) :=
        funext fun p => by
          simp only [modulus_sign_mul_val]
          rw [mul_assoc, swapσ V0 (fun ω => ω.1.2) hV00 σ p]
      rw [e]; exact h1.const_mul _)
    (fun a => by
      refine glue ν _ _ _ _ ?_ ?_ fun o => ?_
      · exact integrable_mul_prod_decayKernel _ U Prod.snd measurable_snd hU0 _ hIL (fun i t => κ i (a i * t)) fun i => (A8 _ (hκ i)).2.2.1 (a i)
      · have := (integrable_mul_prod_decayKernel _ V0 (fun ω => ω.1.2) hD2 hV00 _ hIR (fun i t => κ' i (a i * (eps 𝕜 n * t))) fun i => (A8 _ ((A8 _ (hκ' i)).2.2.1 (a i))).2.2.1 (eps 𝕜 n)).const_mul (characterSignPow 𝕜 n X)
        simpa only [mul_assoc] using this
      · have e1 : ∀ b, U (o, b) * ∏ i, κ i (a i * du b i) = (∏ i, ch (x i) (a i))⁻¹ * (f (wl (r + 1) * o) * L4 hr.le W kL a (up hr.le o) b) :=
          fun b => ptL hch hr.le W X f kL a o b
        have e2 : ∀ p : (Tri (r + 1) → 𝕜) × (Fin (r + 1) → Fin (n - (r + 1) - 1) → 𝕜), characterSignPow 𝕜 n X * V0 ((o, p.1), p.2) * ∏ i, κ' i (a i * (eps 𝕜 n * du p.1 i)) =
            (∏ i, ch (x i) (a i))⁻¹ * (f (wl (r + 1) * o) * R4 W kR a (up hr.le o) p) := fun p => by
          rw [mul_assoc]
          have := ptR hch hr.le W X f kR a o p.1 p.2
          rw [hV0, hκd']
          simp only
          rw [this, hS, ← mul_assoc, mul_inv_cancel₀ hS0, one_mul]
        simp only [e1, e2]
        rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, (P4 a (up hr.le o)).2.2])
  obtain ⟨hK0, hcL, hcR⟩ := hkcf 𝕜 μ hμ r β x k hk
  set K0 := cvF μ (List.ofFn k) with hK0d
  have hperm := (hkl' 0 K0 hK0 (tl β (List.ofFn x))).2.2.2.1 _ (htls 𝕜 n (r + 1) β X 0 0 hX).2.2.2.1
  have hne : tl β X ≠ [] := tl_ne_nil β X (by intro h; rw [h] at hβ; simp at hβ; omega) (by intro h; rw [h] at hX; simp at hX)
  have hKL : IsRapidDecayAtZeroAndInfinity (leftListKernel μ 0 K0 (tl β X)) := (hkl' 0 K0 hK0 _).1
  have hKR : IsRapidDecayAtZeroAndInfinity (rightListKernel μ 0 K0 (tl β X)) := (hkl' 0 K0 hK0 _).2.1
  have c0 : ∀ w : 𝕜ˣ, ch (0, 0) w = 1 := fun w => by simp [ArchimedeanWhittaker.ch]
  obtain ⟨c, hc, hUn⟩ := hunb 𝕜 μ hSD n (r + 1) hr ν hν
  intro a
  have kdL := (A8 _ hKL).2.2.1 a
  have kdR := (A8 _ hKR).2.2.1 (eps 𝕜 n ^ (r + 1) * a)
  have L1 := (hUn X W (fun t => leftListKernel μ 0 K0 (tl β X) (a * t)) hX hXp hW kdL.1 (fun w t hw => by
    show leftListKernel μ 0 K0 (tl β X) (a * (w * t)) = _
    rw [mul_left_comm, (hkw 𝕜 μ hμ 0 K0 _ hne w (a * t) hw).1, c0, one_mul]) f hf).1 (integrable_mul_decayKernel_prod _ U Prod.snd measurable_snd hU0 _ hIL _ kdL)
  have R1 := (hUn X W (fun t => rightListKernel μ 0 K0 (tl β X) (eps 𝕜 n ^ (r + 1) * a * t)) hX hXp hW kdR.1 (fun w t hw => by
    show rightListKernel μ 0 K0 (tl β X) (eps 𝕜 n ^ (r + 1) * a * (w * t)) = _
    rw [mul_left_comm, (hkw 𝕜 μ hμ 0 K0 _ hne w _ hw).2, c0, one_mul]) f hf).2 (integrable_mul_decayKernel_prod _ V0 (fun ω => ω.1.2) hD2 hV00 _ hIR _ kdR)
  rw [L1, R1]
  have hMa := hM a
  rw [hκd, hκd', hkL, hkR, hcL, hcR, hperm.1, hperm.2] at hMa
  rw [hMa]
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc, integral_const_mul]
  simp only [mul_left_comm a]
  ring

end GeneralLinearForms.Proofs₂.WeakEquationCone
