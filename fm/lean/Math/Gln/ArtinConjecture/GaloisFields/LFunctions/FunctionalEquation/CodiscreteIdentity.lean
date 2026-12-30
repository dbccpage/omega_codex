import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.DiscreteSubset
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.feC

lemma codiscrete_preimage_neg_conj {S : Set ℂ} (hS : S ∈ codiscrete ℂ) :
    (fun u : ℂ => -(starRingEnd ℂ) u) ⁻¹' S ∈ codiscrete ℂ := by
  rw [mem_codiscrete'] at hS ⊢
  have hc : Continuous (fun u : ℂ => -(starRingEnd ℂ) u) := by fun_prop
  have hi : Function.Injective (fun u : ℂ => -(starRingEnd ℂ) u) := fun a b h => by
    have := congrArg (fun z => -(starRingEnd ℂ) z) h; simpa using this
  refine ⟨hS.1.preimage hc, ?_⟩
  rw [← Set.preimage_compl]
  exact hS.2.preimage hc.continuousOn hi

lemma codiscrete_inter_open_nonempty {S U : Set ℂ} (hS : S ∈ codiscrete ℂ) (hU : IsOpen U) (hne : U.Nonempty) :
    (S ∩ U).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  rw [mem_codiscrete] at hS
  have h := hS x
  rw [Filter.disjoint_principal_right, compl_compl] at h
  exact Filter.nonempty_of_mem (Filter.inter_mem h (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)))

theorem core (L : ℝ) (H : ℂ → ℂ) (W : ℂ)
    (hfe : ∀ᶠ u in codiscrete ℂ, H u = W * exp (-(2 * u) * L) * (starRingEnd ℂ) (H (-(starRingEnd ℂ) u)))
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (hH : ∀ u ∈ U, H u ≠ 0) :
    ‖W‖ = 1 ∧ ∀ᶠ u in codiscrete ℂ,
      exp (u * L) * H u = W * (starRingEnd ℂ) (exp (-(starRingEnd ℂ) u * L) * H (-(starRingEnd ℂ) u)) := by
  constructor
  · have hS : {u | H u = W * exp (-(2 * u) * L) * (starRingEnd ℂ) (H (-(starRingEnd ℂ) u))} ∈ codiscrete ℂ := hfe
    obtain ⟨u, ⟨h1, h2⟩, hu⟩ := codiscrete_inter_open_nonempty (Filter.inter_mem hS (codiscrete_preimage_neg_conj hS)) hU hne
    simp only [Set.mem_setOf_eq, Set.mem_preimage, map_neg, Complex.conj_conj, neg_neg] at h1 h2
    have h3 := congrArg (starRingEnd ℂ) h2
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, map_ofNat] at h3
    have he : exp (-(2 * u) * L) * exp (-(2 * -u) * L) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have hW : (W * (starRingEnd ℂ) W - 1) * H u = 0 := by
      rw [h3] at h1
      linear_combination (-1 : ℂ) * h1 - (W * (starRingEnd ℂ) W * H u) * he
    have hW' : W * (starRingEnd ℂ) W = 1 := by
      have := (mul_eq_zero.1 hW).resolve_right (hH u hu)
      linear_combination this
    rw [Complex.mul_conj] at hW'
    have hn : Complex.normSq W = 1 := by exact_mod_cast hW'
    rw [Complex.norm_def, hn, Real.sqrt_one]
  · filter_upwards [hfe] with u hu
    rw [hu, map_mul, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal]
    have he : exp (u * L) * exp (-(2 * u) * L) = exp (-u * L) := by
      rw [← Complex.exp_add]; ring_nf
    linear_combination (W * (starRingEnd ℂ) (H (-(starRingEnd ℂ) u))) * he

end ArtinGaloisProofs.feC
