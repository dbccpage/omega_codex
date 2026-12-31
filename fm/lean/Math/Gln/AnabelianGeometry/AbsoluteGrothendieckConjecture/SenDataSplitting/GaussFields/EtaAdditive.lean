import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.HomomorphismsOpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.ExtensionDerivations

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem gaussField_ev_and {Q1 Q2 : G.De → Prop} (h1 : G.HoldsOnOpenGaussSubgroup Q1) (h2 : G.HoldsOnOpenGaussSubgroup Q2) : G.HoldsOnOpenGaussSubgroup fun σ => Q1 σ ∧ Q2 σ := by
  classical
  obtain ⟨T1, hT1, e1⟩ := h1
  obtain ⟨T2, hT2, e2⟩ := h2
  exact ⟨T1 ∪ T2, FinAlg_union G hT1 hT2, fun σ hσ =>
    ⟨e1 σ fun s hs => hσ s (Finset.mem_union_left _ hs), e2 σ fun s hs => hσ s (Finset.mem_union_right _ hs)⟩⟩

theorem gaussField_ev_mono₂ {Q1 Q2 : G.De → Prop} (h1 : G.HoldsOnOpenGaussSubgroup Q1) (h : ∀ σ, Q1 σ → Q2 σ) : G.HoldsOnOpenGaussSubgroup Q2 := by
  obtain ⟨T1, hT1, e1⟩ := h1
  exact ⟨T1, hT1, fun σ hσ => h σ (e1 σ hσ)⟩

variable (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : GaussFieldAbelConverse.IntegralGeneratorDifferentBound) (hEta : GaussFieldAbelConverse.EtaFormProperties)
include hE hD hEta

theorem isEtaFormOf_hy_of_gHom {h : ℕ} (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P) : G.IsEtaFormOf P (G.hy P) := by
  obtain ⟨L, x, F, hL, T, hT, hTL, hPL⟩ := exists_finiteExtension_hom_of_gHom G hE hD P hP
  obtain ⟨D, hDD⟩ := AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL)
  exact Classical.epsilon_spec ⟨_, isEtaFormOf_eta_div_theta G hEta hL T hT hTL P _ (fun σ => rfl) hPL D hDD⟩

theorem hy_eq_of_isEtaFormOf {h : ℕ} (P : G.De → Fin h → ℤ_[p]) (ζ : Fin h → Fin g → G.CC) (hζ : G.IsEtaFormOf P ζ) :
    G.hy P = ζ :=
  isEtaFormOf_unique G hE hD P _ _ (Classical.epsilon_spec ⟨ζ, hζ⟩) hζ

theorem gHom_and_hy_eq_of_ev_eq {h : ℕ} (P P' : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P)
    (he : G.HoldsOnOpenGaussSubgroup fun σ => P' σ = P σ) : G.IsContinuousHomOnOpenSubgroup P' ∧ G.hy P' = G.hy P := by
  classical
  obtain ⟨Te, hTe, ee⟩ := he
  have hG : G.IsContinuousHomOnOpenSubgroup P' := by
    obtain ⟨T, hT, hadd, hcont⟩ := hP
    refine ⟨T ∪ Te, FinAlg_union G hT hTe, fun σ τ hσ hτ => ?_, fun k => ?_⟩
    · have hσ1 := fun s hs => hσ s (Finset.mem_union_left _ hs)
      have hτ1 := fun s hs => hτ s (Finset.mem_union_left _ hs)
      have hσ2 := fun s hs => hσ s (Finset.mem_union_right _ hs)
      have hτ2 := fun s hs => hτ s (Finset.mem_union_right _ hs)
      have hστ : ∀ s ∈ Te, (σ * τ).1 s = s := fun s hs => by
        show σ.1 (τ.1 s) = s; rw [hτ2 s hs, hσ2 s hs]
      rw [ee _ hστ, ee _ hσ2, ee _ hτ2, hadd σ τ hσ1 hτ1]
    · exact gaussField_ev_mono₂ G (gaussField_ev_and G (hcont k) ⟨Te, hTe, ee⟩) fun σ ⟨h1, h2⟩ i => by rw [h2]; exact h1 i
  refine ⟨hG, hy_eq_of_isEtaFormOf G hE hD hEta P' _ ?_⟩
  obtain ⟨u, hu⟩ := isEtaFormOf_hy_of_gHom G hE hD hEta P hP
  exact ⟨u, gaussField_ev_mono₂ G (gaussField_ev_and G hu ⟨Te, hTe, ee⟩) fun σ ⟨h1, h2⟩ => by rw [h2]; exact h1⟩

theorem gHom_add_and_hy_add {h : ℕ} (P P' : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P) (hP' : G.IsContinuousHomOnOpenSubgroup P') :
    G.IsContinuousHomOnOpenSubgroup (P + P') ∧ G.hy (P + P') = G.hy P + G.hy P' := by
  classical
  have hG : G.IsContinuousHomOnOpenSubgroup (P + P') := by
    obtain ⟨T, hT, hadd, hcont⟩ := hP
    obtain ⟨T', hT', hadd', hcont'⟩ := hP'
    refine ⟨T ∪ T', FinAlg_union G hT hT', fun σ τ hσ hτ => ?_, fun k => ?_⟩
    · simp only [Pi.add_apply]
      rw [hadd σ τ (fun s hs => hσ s (Finset.mem_union_left _ hs)) (fun s hs => hτ s (Finset.mem_union_left _ hs)),
        hadd' σ τ (fun s hs => hσ s (Finset.mem_union_right _ hs)) (fun s hs => hτ s (Finset.mem_union_right _ hs))]
      abel
    · exact gaussField_ev_mono₂ G (gaussField_ev_and G (hcont k) (hcont' k)) fun σ ⟨h1, h2⟩ i => dvd_add (h1 i) (h2 i)
  refine ⟨hG, hy_eq_of_isEtaFormOf G hE hD hEta _ _ ?_⟩
  obtain ⟨u, hu⟩ := isEtaFormOf_hy_of_gHom G hE hD hEta P hP
  obtain ⟨u', hu'⟩ := isEtaFormOf_hy_of_gHom G hE hD hEta P' hP'
  refine ⟨u + u', gaussField_ev_mono₂ G (gaussField_ev_and G hu hu') fun σ ⟨h1, h2⟩ => ⟨fun i k => ?_, fun i => ?_⟩⟩
  · simp only [Pi.add_apply, map_add, h1.1 i k, h2.1 i k]
  · have e1 := h1.2 i
    have e2 := h2.2 i
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    linear_combination e1 + e2

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
