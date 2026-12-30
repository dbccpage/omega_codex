import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeLevels
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.GammaFactor
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5x_gam

theorem x4gam2_holds : ArtinGalois.EllipticWhittakerLocal.X4gam2 := by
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
