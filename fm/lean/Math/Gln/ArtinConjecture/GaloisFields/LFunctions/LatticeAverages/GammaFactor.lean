import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_gam
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  unfold LocalCorrespondence.LF.q
  exact_mod_cast fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)

theorem iteratedAverage_mem_whittakerModel (h : WhittakerAverageMemModel) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r : ℕ) (lv : ℕ → ℕ) (σ : LocalCorrespondence.Irr x n)
    (W : x.G n → ℂ) (hW : W ∈ σ.Wh D.ψ) : iteratedColumnAverage D n r lv W ∈ σ.Wh D.ψ := by
  unfold iteratedColumnAverage
  generalize List.range (n - r - 1) = l
  induction l generalizing W with
  | nil => exact hW
  | cons i l ih => exact ih _ ((h x D n σ W hW).1 _ _ _)

theorem quot_eq {x : LocalCorrespondence.LF} {P e : ℂ → ℂ} (p p' : Polynomial ℂ) (N : ℕ)
    (he : ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s))
    (hP : ∀ s, P s = p'.eval ((x.q : ℂ) ^ (-s))) (c : ℝ)
    (h : ∀ s : ℂ, c < s.re → e s = P (1 / 2 + s)) : ∀ s, e s = P (1 / 2 + s) := by
  have hq := q_ne x
  have he' : e = fun s => p.eval ((x.q : ℂ) ^ s) / ((x.q : ℂ) ^ s) ^ N := by
    funext s
    rw [eq_div_iff (pow_ne_zero _ (by simp [Complex.cpow_eq_zero_iff, hq]))]
    exact he s
  have hd1 : Differentiable ℂ e := by
    rw [he']
    intro s
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x.q : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl hq)
    exact ((p.differentiableAt).comp s h1).div (h1.pow N)
      (pow_ne_zero _ (by simp [Complex.cpow_eq_zero_iff, hq]))
  have hd2 : Differentiable ℂ (fun s => P (1 / 2 + s)) := by
    intro s
    simp only [hP]
    exact (p'.differentiableAt).comp s
      (((differentiableAt_id.const_add (1 / 2 : ℂ)).neg).const_cpow (Or.inl hq))
  have hev : e =ᶠ[𝓝 ((c + 1 : ℝ) : ℂ)] fun s => P (1 / 2 + s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show c < (((c + 1 : ℝ) : ℂ)).re by simp)] with s hs
    exact h s hs
  intro s
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => hd1.analyticAt z) (fun z _ => hd2.analyticAt z) hev) s

end ArtinGaloisProofs.a5x_gam

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5x_gam

theorem x4gam_holds : ArtinGalois.EllipticWhittakerLocal.MeanGammaFactorOfFunctionalEquation := by
  intro h512 hwh hiter hone x D n r' hodd hn hK V hV hVc hVm σ' hσ' W' hW' hsp V₀ hV₀
  obtain ⟨L₁, hL₁⟩ := hiter x D n r' hn V₀ hV₀
  obtain ⟨L₂, hL₂⟩ := hone x D n r' hn hK V hV hVc hVm σ' W' hW' hsp V₀ hV₀
  refine ⟨max L₁ L₂, ?_⟩
  intro σ hσ hex W hW hW1 hlev hmir L lv hL hlv0 hlv
  have hVW : iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L W) ∈ σ.Wh D.ψ :=
    iteratedAverage_mem_whittakerModel hwh D n _ lv σ _ ((hwh x D n σ W hW).2 _ _)
  obtain ⟨P, Pd, ε, hLE, hNF, descentField2⟩ : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ σ' P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε ∧
      ∀ z, rankinSelbergGamma D σ σ' z = ε z * P z / Pd (1 - z) :=
    ⟨_, _, _, hex.choose_spec.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.choose_spec.2,
      fun z => by rw [rankinSelbergGamma, dif_pos hex]⟩
  obtain ⟨eB, ⟨⟨p, N, hp⟩, c, hc⟩, C, hC⟩ := h512 x D n (r' + 1) (Nat.succ_pos _) (by omega) hodd σ σ' hσ hσ'
    _ _ _ hLE hNF _ hVW W' hW'
  obtain ⟨p', hp'0, hp'⟩ := hNF.1
  have hB : ∀ s : ℂ, c < s.re → eB s = P (1 / 2 + s) := by
    intro s hs
    rw [hc s hs]
    conv_rhs => rw [← one_mul (P (1 / 2 + s))]
    congr 1
    refine Eq.trans ?_ (hL₂ σ W hW hW1 hlev hmir L (le_of_max_le_right hL) s)
    dsimp only
    congr 1
    funext a
    rw [hL₁ σ W hW hlev L lv (le_of_max_le_left hL)
      (le_trans (Nat.add_le_add_left (le_max_left _ _) _) hlv0)
      (fun i => le_trans (Nat.add_le_add_left (le_max_left _ _) _) (hlv i)) a]
    have ha : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by
      simpa using (Matrix.GeneralLinearGroup.det a).ne_zero
    have e : s - ((n : ℂ) - (r' + 1) - 1) / 2 =
        -((n : ℂ) - (r' + 1) - 1) + (s + ((n : ℂ) - ((r' + 1 : ℕ) : ℂ) - 1) / 2) := by
      push_cast; ring
    simp only [absDetCpow]
    rw [e]
    generalize -((n : ℂ) - (r' + 1) - 1) = u
    generalize s + ((n : ℂ) - ((r' + 1 : ℕ) : ℂ) - 1) / 2 = w
    rw [Complex.cpow_add _ _ ha]
    ring
  have hall := quot_eq p p' N hp hp' c hB
  refine ⟨C, fun s hs => ?_⟩
  rw [show DualZetaIntegral D n (r' + 1) (iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L W)) W' s = _ from hC s hs, hall s]
  by_cases h0 : P (1 / 2 + s) = 0
  · rw [descentField2, h0]; simp
  · rw [mul_div_cancel_right₀ _ h0]

end ArtinGalois.EllipticWhittakerLocal
