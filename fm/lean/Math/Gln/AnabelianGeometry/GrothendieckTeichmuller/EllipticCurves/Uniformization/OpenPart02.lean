import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Convex
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem ep_not_pole₂ (i : Fin 3) : ¬ Pole (ep i) := by
  intro h
  fin_cases i
  · obtain ⟨m, hm⟩ := h 1
    simp [ep] at hm
    have : ((-1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (-1 : ℤ) = 2 * m := by exact_mod_cast this
    omega
  · obtain ⟨m, hm⟩ := h 0
    simp [ep] at hm
    have : ((1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast this
    omega
  · obtain ⟨m, hm⟩ := h 0
    simp [ep] at hm
    have : ((1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast this
    omega

theorem wp_ep_one_sub_zero_ne_zero (hA : PillowcaseCoordinate wp) (τ : ℍ) : wp τ (ep 1) - wp τ (ep 0) ≠ 0 := by
  intro h
  have h' : wp τ (ep 1) = wp τ (ep 0) := sub_eq_zero.mp h
  rcases (hA.eq_iff τ (ep 1) (ep 0) (ep_not_pole₂ 1) (ep_not_pole₂ 0)).mp h' with h2 | h2
  · obtain ⟨m, hm⟩ := h2 0
    simp [ep] at hm
    have : ((1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast this
    omega
  · obtain ⟨m, hm⟩ := h2 0
    simp [ep] at hm
    have : ((1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast this
    omega

theorem not_countable_univ_upperHalfPlane : ¬ (Set.univ : Set ℍ).Countable := by
  intro h
  apply Cardinal.not_countable_real
  have : Set.univ = (fun τ : ℍ => τ.re) '' Set.univ := by
    ext t
    simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
    refine ⟨⟨(t : ℂ) + Complex.I, by simp⟩, ?_⟩
    simp [UpperHalfPlane.re]
  rw [this]
  exact h.image _

theorem isOpenMap_lam_wp_of_differentiableOn (hA : PillowcaseCoordinate wp)
    (hinj : ∀ τ τ', lam wp τ = lam wp τ' → ∃ g, G2 g ∧ τ' = g • τ)
    (hhol : ∀ v : V, ¬ Pole v →
      DifferentiableOn ℂ (fun z : ℂ => wp (UpperHalfPlane.ofComplex z) v) {z | 0 < z.im}) :
    IsOpenMap (lam wp) := by
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  set F : ℂ → ℂ := fun z => lam wp (UpperHalfPlane.ofComplex z) with hF
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have h0 := hhol (ep 0) (ep_not_pole₂ 0) z hz
    have h1 := hhol (ep 1) (ep_not_pole₂ 1) z hz
    have h2 := hhol (ep 2) (ep_not_pole₂ 2) z hz
    exact (h2.sub h0).div (h1.sub h0) (wp_ep_one_sub_zero_ne_zero hA _)
  have hFa : AnalyticOnNhd ℂ F U := hFd.analyticOnNhd hUo
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hFc : ∀ τ : ℍ, F (τ : ℂ) = lam wp τ := fun τ => by simp [hF, ofComplex_apply]
  have : Countable SL(2, ℤ) :=
    Function.Injective.countable (β := Fin 2 → Fin 2 → ℤ) (f := fun g : SL(2, ℤ) => g.1)
      (fun a b h => Subtype.ext h)
  rcases hFa.is_constant_or_isOpen hUc with ⟨w, hw⟩ | hopen
  · exfalso
    apply not_countable_univ_upperHalfPlane
    have hsub : (Set.univ : Set ℍ) ⊆ Set.range (fun g : SL(2, ℤ) => g • UpperHalfPlane.I) := by
      intro τ _
      have e : lam wp UpperHalfPlane.I = lam wp τ := by
        rw [← hFc, ← hFc, hw _ UpperHalfPlane.I.2, hw _ τ.2]
      obtain ⟨g, -, hg⟩ := hinj _ _ e
      exact ⟨g, hg.symm⟩
    exact (Set.countable_range _).mono hsub
  · intro S hS
    have hS' : IsOpen ((↑) '' S : Set ℂ) := isOpenEmbedding_coe.isOpenMap S hS
    have hsub : ((↑) '' S : Set ℂ) ⊆ U := by
      rintro _ ⟨τ, -, rfl⟩
      exact τ.2
    have := hopen _ hsub hS'
    have e : F '' ((↑) '' S) = lam wp '' S := by
      rw [Set.image_image]
      exact Set.image_congr (fun τ _ => hFc τ)
    rwa [e] at this

end PadicSections.GrothendieckTeichmullerTheory.R
