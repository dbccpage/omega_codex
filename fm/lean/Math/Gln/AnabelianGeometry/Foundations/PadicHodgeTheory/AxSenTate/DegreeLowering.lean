import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.Conjugates
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.TaylorCoefficients
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.NearbyRoot
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem exists_lower_degree_approximation (hG0 : G0) {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] ℂ_[l])
    (hK : Algebra.IsAlgebraic ℚ_[l] K) (x : ℂ_[l]) (hx : IsIntegral K x) (q : ℕ) (hq0 : 0 < q)
    (hqd : q < (minpoly K x).natDegree) (Δ B : ℝ) (hΔ : 0 ≤ Δ) (hB : 0 ≤ B)
    (hH : ∀ σ : Au l, Iso σ → (∀ a ∈ K, σ a = a) → ‖σ x - x‖ ≤ Δ)
    (hΔB : Δ ^ ((minpoly K x).natDegree - q) ≤
      ‖(((minpoly K x).natDegree.choose q : ℕ) : ℂ_[l])‖ * B ^ ((minpoly K x).natDegree - q)) :
    ∃ y, IsIntegral K y ∧ (minpoly K y).natDegree ≤ (minpoly K x).natDegree - q ∧ ‖x - y‖ ≤ B ∧
      ∀ σ : Au l, Iso σ → (∀ a ∈ K, σ a = a) → ‖σ y - y‖ ≤ max Δ B := by
  have hmon : ((minpoly K x).map (algebraMap K ℂ_[l])).Monic := (minpoly.monic hx).map _
  have hdC : ((minpoly K x).map (algebraMap K ℂ_[l])).natDegree = (minpoly K x).natDegree := natDegree_map _
  have hspl := IsAlgClosed.splits ((minpoly K x).map (algebraMap K ℂ_[l]))
  have hroots : ∀ z ∈ ((minpoly K x).map (algebraMap K ℂ_[l])).roots, ‖x - z‖ ≤ Δ := by
    intro z hz
    have hz' : z ∈ (minpoly K x).aroots ℂ_[l] := by rw [aroots_def]; exact hz
    obtain ⟨σ, hσ, hσK, hσx⟩ := exists_aut_apply_eq_of_mem_aroots_minpoly hG0 K hK x hx z hz'
    have := hH σ hσ hσK
    rw [hσx] at this
    rwa [norm_sub_rev]
  have hcard : Multiset.card ((minpoly K x).map (algebraMap K ℂ_[l])).roots = (minpoly K x).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdC]
  have hfprod := hspl.eq_prod_roots_of_monic hmon
  have hev : ‖(hasseDeriv q ((minpoly K x).map (algebraMap K ℂ_[l]))).eval x‖ ≤
      Δ ^ ((minpoly K x).natDegree - q) := by
    rw [← taylor_coeff, hfprod]
    have := norm_taylor_prod_coeff_le x Δ hΔ _ hroots q
    rwa [hcard] at this
  have hgdeg : (hasseDeriv q ((minpoly K x).map (algebraMap K ℂ_[l]))).natDegree = (minpoly K x).natDegree - q := by
    rw [natDegree_hasseDeriv, hdC]
  have hc1 : ((minpoly K x).map (algebraMap K ℂ_[l])).coeff (minpoly K x).natDegree = 1 := by
    rw [← hdC]; exact hmon.coeff_natDegree
  have hglc : (hasseDeriv q ((minpoly K x).map (algebraMap K ℂ_[l]))).leadingCoeff =
      (((minpoly K x).natDegree.choose q : ℕ) : ℂ_[l]) := by
    rw [leadingCoeff, hgdeg, hasseDeriv_coeff, Nat.sub_add_cancel hqd.le, hc1, mul_one]
  obtain ⟨y, hy, hxy⟩ := exists_root_norm_sub_le _ _ (by omega) hgdeg x Δ B hB hev (by rw [hglc]; exact hΔB)
  have hmap : (hasseDeriv q (minpoly K x)).map (algebraMap K ℂ_[l]) =
      hasseDeriv q ((minpoly K x).map (algebraMap K ℂ_[l])) := by
    ext n
    rw [coeff_map, hasseDeriv_coeff, hasseDeriv_coeff, coeff_map, map_mul, map_natCast]
  have hgK0 : hasseDeriv q (minpoly K x) ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hmap
    rw [← hmap] at hgdeg
    simp at hgdeg
    omega
  have hyroot : aeval y (hasseDeriv q (minpoly K x)) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hmap]
    exact (mem_roots'.mp hy).2
  have hyint : IsIntegral K y := (show IsAlgebraic K y from ⟨_, hgK0, hyroot⟩).isIntegral
  refine ⟨y, hyint, ?_, hxy, ?_⟩
  · calc (minpoly K y).natDegree ≤ (hasseDeriv q (minpoly K x)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd K y hyroot) hgK0
      _ = (minpoly K x).natDegree - q := by rw [← hgdeg, ← hmap, natDegree_map]
  · intro σ hσ hσK
    have e : σ y - y = (σ y - σ x) + ((σ x - x) + (x - y)) := by ring
    rw [e]
    have h1 : ‖σ y - σ x‖ ≤ B := by rw [← map_sub, hσ, norm_sub_rev]; exact hxy
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans (le_max_right _ _)) ?_)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hH σ hσ hσK).trans (le_max_left _ _)) ?_)
    exact hxy.trans (le_max_right _ _)

end PadicSections.G.SectionDatumSenTheory
