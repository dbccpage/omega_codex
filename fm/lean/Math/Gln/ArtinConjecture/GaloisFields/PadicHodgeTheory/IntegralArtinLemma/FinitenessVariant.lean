import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.IntegralArtinLemma.SpanningFamilyVariant
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.StableBasis
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.fin178b
open ArtinGaloisProofs.fin178
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 800000 in
theorem main : @ArtinGalois.CyclotomicTiltDescent.Fin178b p _ := by
  classical
  intro z hz G' hN hG'
  obtain ⟨n, b, k, hbA, hind, hcoord⟩ := artin hz G' hG'
  have hv0 : varpi z ≠ 0 := ArtinGaloisProofs.CyclotomicDescentTrace.varpi_ne hz
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.CyclotomicDescentTrace.conv hz (k + 2)
  choose V hV hVd using fun i => exists_isOpen_pFlat_pow_dvd_galois_sub (b i) K
  have hO : IsOpen ((G' : Set (Γ p)) ∩ ⋂ i, (V i : Set (Γ p))) := hG'.inter (isOpen_iInter_of_finite hV)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
    ⟨G'.one_mem, Set.mem_iInter.2 fun i => (V i).one_mem⟩
  refine ⟨n, b, varpi z ^ k, U.toSubgroup, pow_ne_zero _ hv0, pow_mem (varpi_mem hz) k, hbA, hind, hcoord,
    fun g hg => (hU hg).1, inferInstance, U.isOpen', fun γ hγU => ?_⟩
  have hγ : ∀ i, varpi z ^ (k + 2) ∣ σF γ (b i) - b i := fun i =>
    hK _ (hVd i γ (Set.mem_iInter.1 (hU hγU).2 i))
  have hHn : (G' ⊓ kerEps (p := p)).Normal := by
    have := kerEps_normal (p := p)
    infer_instance
  have hy : ∀ i, ∃ y, y ∈ OE' G' ∧ σF γ (b i) - b i = varpi z ^ (k + 2) * y := by
    intro i
    obtain ⟨y, hy⟩ := hγ i
    refine ⟨y, fun h hh => ?_, hy⟩
    have hc : γ⁻¹ * h * γ ∈ G' ⊓ kerEps := by
      simpa only [inv_inv] using hHn.conj_mem h hh γ⁻¹
    have e1 : σF h (σF γ (b i)) = σF γ (b i) := by
      rw [← σF_mul, show h * γ = γ * (γ⁻¹ * h * γ) by group, σF_mul, hbA i _ hc]
    have e2 : σF h (varpi z ^ (k + 2)) = varpi z ^ (k + 2) := by
      rw [map_pow, ArtinGaloisProofs.CyclotomicDescentTrace.varpi_fix hz h (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem (Subgroup.mem_inf.1 hh).2)]
    have h3 := congrArg (σF h) hy
    rw [map_sub, e1, hbA i h hh, map_mul, e2, hy] at h3
    exact (mul_left_cancel₀ (pow_ne_zero _ hv0) h3).symm
  choose y hyA hyeq using hy
  choose a haE haeq using fun i => hcoord (y i) (hyA i)
  refine ⟨fun i j => (if i = j then 1 else 0) + varpi z ^ 2 * a i j, fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · refine add_mem ?_ (mul_mem (pow_mem (varpi_mem hz) 2) (haE i j))
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · have h1 := hyeq i
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, mul_assoc, ← Finset.mul_sum, ← haeq i]
    linear_combination h1
  · simp only [add_sub_cancel_left]
    exact (piT_dvd_varpi_sq z).mul_right _

end
end ArtinGaloisProofs.fin178b

theorem ArtinGalois.PadicHodgeTateDualityStatements.fin178bC_holds : ArtinGalois.PadicHodgeTateDualityStatements.Fin178bC := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.Fin178bC
  intro q _
  exact ArtinGaloisProofs.fin178b.main
