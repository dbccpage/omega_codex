import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.VanishingOrder

open Complex Filter Topology

namespace GeneralLinearForms.Proofs₂.MellinVanishingOrderLemmas
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker

theorem nt {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∃ s, F s ≠ 0) (u : ℂ) : analyticOrderAt F u ≠ ⊤ := by
  intro ht
  obtain ⟨s, hs⟩ := h
  have he := analyticOrderAt_eq_top.1 ht
  have := (show AnalyticOnNhd ℂ F Set.univ from fun s _ => hF.analyticAt s).eq_of_eventuallyEq (g := fun _ => 0) (fun s _ => analyticAt_const) (z₀ := u) he
  exact hs (by rw [this])

theorem gi (c : ℂ) : Differentiable ℂ (fun s : ℂ => (Gamma (s + c))⁻¹) ∧ ∃ s : ℂ, (Gamma (s + c))⁻¹ ≠ 0 := by
  refine ⟨differentiable_one_div_Gamma.comp (differentiable_id.add_const c), 1 - c, ?_⟩
  simp

theorem mp' (p : Multiset ℂ) (c u : ℂ) : AnalyticAt ℂ (fun s : ℂ => (p.map fun z => (Gamma (s + c + z))⁻¹).prod) u ∧
    analyticOrderAt (fun s : ℂ => (p.map fun z => (Gamma (s + c + z))⁻¹).prod) u ≠ ⊤ := by
  induction p using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact ⟨analyticAt_const, nt (differentiable_const _) ⟨0, one_ne_zero⟩ u⟩
  | cons a p ih =>
    have e : (fun s : ℂ => ((a ::ₘ p).map fun z => (Gamma (s + c + z))⁻¹).prod) =
        (fun s : ℂ => (Gamma (s + (c + a)))⁻¹) * fun s : ℂ => (p.map fun z => (Gamma (s + c + z))⁻¹).prod := by
      funext s; simp [add_assoc]
    have h1 := gi (c + a)
    rw [e]
    refine ⟨(h1.1.analyticAt u).mul ih.1, ?_⟩
    rw [analyticOrderAt_mul (h1.1.analyticAt u) ih.1]
    exact WithTop.add_ne_top.2 ⟨nt h1.1 h1.2 u, ih.2⟩

theorem gf (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p p' : Multiset ℂ) (u : ℂ) : AnalyticAt ℂ (fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (0, s)) u ∧
    analyticOrderAt (fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (0, s)) u ≠ ⊤ := by
  have e : (fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (0, s)) = (fun s : ℂ => (p.map fun z => (Gamma (s + (l : ℂ) / 2 + z))⁻¹).prod) *
      fun s : ℂ => if dd 𝕜 = 1 then 1 else (p'.map fun z => (Gamma (s + (l : ℂ) / 2 + z))⁻¹).prod := by
    funext s; simp [ReciprocalGammaProduct, rA, rB]
  rw [e]
  have h1 := mp' p ((l : ℂ) / 2) u
  have h2 : AnalyticAt ℂ (fun s : ℂ => if dd 𝕜 = 1 then (1 : ℂ) else (p'.map fun z => (Gamma (s + (l : ℂ) / 2 + z))⁻¹).prod) u ∧
      analyticOrderAt (fun s : ℂ => if dd 𝕜 = 1 then (1 : ℂ) else (p'.map fun z => (Gamma (s + (l : ℂ) / 2 + z))⁻¹).prod) u ≠ ⊤ := by
    by_cases h : dd 𝕜 = 1
    · simp only [h, if_true]
      exact ⟨analyticAt_const, nt (differentiable_const _) ⟨0, one_ne_zero⟩ u⟩
    · simp only [h, if_false]
      exact mp' p' _ u
  exact ⟨h1.1.mul h2.1, by rw [analyticOrderAt_mul h1.1 h2.1]; exact WithTop.add_ne_top.2 ⟨h1.2, h2.2⟩⟩

theorem sh (F : ℂ → ℂ) (δ s₀ : ℂ) (n : ℕ) : iteratedDeriv n (fun s => F (s + δ)) s₀ = iteratedDeriv n F (s₀ + δ) := by
  rw [iteratedDeriv_comp_add_const]

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.MellinEntireBoundedInStrips → St_cut → MellinVanishingOrderOfNoPole := by
  intro Mb cut 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hμ hl hS hH hN s₀ m hV
  set c : ℂ := (l : ℂ) / 2 with hc
  set u₀ : ℂ := s₀ - c with hu₀
  have hus : u₀ + c = s₀ := by rw [hu₀]; ring
  obtain ⟨Hκ, Bh, hHκ, hBh, hB0, h4, h5⟩ := cut 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hμ hl hS hH s₀ (‖u₀‖ + 1)
  have hu : u₀ ∈ Metric.ball (0 : ℂ) (‖u₀‖ + 1) := by rw [mem_ball_zero_iff]; linarith
  have hnb : Metric.ball (0 : ℂ) (‖u₀‖ + 1) ∈ 𝓝 u₀ := Metric.isOpen_ball.mem_nhds hu
  have aH : AnalyticAt ℂ Hκ u₀ := hHκ.analyticAt hnb
  have dL : Differentiable ℂ fun u : ℂ => UnitsMellinTransform μ kL (0, u + c) := (Mb 𝕜 μ hμ.1 kL hS.kl 0).1.comp (differentiable_id.add_const c)
  have dR : Differentiable ℂ fun u : ℂ => UnitsMellinTransform μ kR (0, u + c) := (Mb 𝕜 μ hμ.1 kR hS.kr 0).1.comp (differentiable_id.add_const c)
  have dB : Differentiable ℂ fun u : ℂ => Bh (u + c) := hBh.comp (differentiable_id.add_const c)
  obtain ⟨aG, hG⟩ := gf 𝕜 l p p' u₀
  have heq : (Hκ * fun u : ℂ => UnitsMellinTransform μ kL (0, u + c)) =ᶠ[𝓝 u₀] ((fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (0, s)) * (fun u : ℂ => Bh (u + c))) * fun u : ℂ => UnitsMellinTransform μ kR (0, u + c) := by
    filter_upwards [hnb] with u hu'
    have := h5 (u + c) (by rwa [add_sub_cancel_right])
    rw [add_sub_cancel_right] at this
    exact this
  have ho := analyticOrderAt_congr heq
  rw [analyticOrderAt_mul aH (dL.analyticAt u₀), analyticOrderAt_mul (aG.mul (dB.analyticAt u₀)) (dR.analyticAt u₀), analyticOrderAt_mul aG (dB.analyticAt u₀),
    ((dB.analyticAt u₀).analyticOrderAt_eq_zero).2 (by show Bh (u₀ + c) ≠ 0; rw [hus]; exact hB0), add_zero] at ho
  have hGH : analyticOrderAt (fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (0, s)) u₀ ≤ analyticOrderAt Hκ u₀ := by
    rw [← ENat.coe_toNat hG]
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero aH).2 fun i hi => h4 u₀ hu i fun v => ?_
    by_contra hne
    refine hN u₀ ⟨v, i, fun a ha => ?_, hne⟩
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero aG).1 (ENat.coe_toNat hG).le a (by omega)
  have hL : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun u : ℂ => UnitsMellinTransform μ kL (0, u + c)) u₀ := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (dL.analyticAt u₀)).2 fun i hi => ?_
    rw [sh (fun s => UnitsMellinTransform μ kL (0, s)) c u₀ i, hus]
    exact hV i hi
  have hLR : analyticOrderAt (fun u : ℂ => UnitsMellinTransform μ kL (0, u + c)) u₀ ≤ analyticOrderAt (fun u : ℂ => UnitsMellinTransform μ kR (0, u + c)) u₀ := by
    refine (ENat.add_le_add_iff_left hG).1 ?_
    rw [← ho]
    exact add_le_add hGH le_rfl
  have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (dR.analyticAt u₀)).1 (hL.trans hLR) m (by omega)
  rw [sh (fun s => UnitsMellinTransform μ kR (0, s)) c u₀ m, hus] at this
  exact this

end GeneralLinearForms.Proofs₂.MellinVanishingOrderLemmas
