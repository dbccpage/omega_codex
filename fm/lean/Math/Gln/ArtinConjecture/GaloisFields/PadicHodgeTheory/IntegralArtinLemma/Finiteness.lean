import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.IntegralArtinLemma.SpanningFamily
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.fin178
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem piT_dvd_varpi_sq (z : Fl p) : piT z ∣ varpi z ^ 2 := by
  have hz1 : z = zr z 1 ^ p := by
    unfold zr
    conv_lhs => rw [← (iterateFrobeniusEquiv (Fl p) p 1).apply_symm_apply z]
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_one]
  have h1 : piT z = (zr z 1 - 1) ^ p := by
    unfold piT
    rw [sub_pow_char, one_pow, ← hz1]
  rw [h1, ArtinGaloisProofs.CyclotomicDescentTrace.varpi_eq, ← pow_mul]
  exact pow_dvd_pow _ (by have := hp.out.two_le; omega)

theorem varpi_mem {z : Fl p} (hz : IsZeta z) : varpi z ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) :=
  fun g hg => ArtinGaloisProofs.CyclotomicDescentTrace.varpi_fix hz g (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hg)

theorem kerEps_normal : (kerEps (p := p)).Normal := by unfold kerEps; infer_instance

set_option maxHeartbeats 800000 in
theorem main : @ArtinGalois.CyclotomicTiltDescent.Fin178 p _ := by
  classical
  intro z hz G' hN hG'
  obtain ⟨n, b, k, hbA, hcoord⟩ := artin hz G' hG'
  have hv0 : varpi z ≠ 0 := ArtinGaloisProofs.CyclotomicDescentTrace.varpi_ne hz
  refine ⟨n, b, varpi z ^ k, pow_ne_zero _ hv0, pow_mem (varpi_mem hz) k, hbA, hcoord, ?_⟩
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.CyclotomicDescentTrace.conv hz (k + 2)
  have hev : ∀ i, ∀ᶠ g in 𝓝 (1 : Γ p), varpi z ^ (k + 2) ∣ σF g (b i) - b i := fun i => by
    obtain ⟨U, hU, hUd⟩ := exists_isOpen_pFlat_pow_dvd_galois_sub (b i) K
    filter_upwards [hU.mem_nhds U.one_mem] with g hg using hK _ (hUd g hg)
  have hHn : (G' ⊓ kerEps (p := p)).Normal := by
    have := kerEps_normal (p := p)
    infer_instance
  filter_upwards [Filter.eventually_all.2 hev] with γ hγ hγG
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
end ArtinGaloisProofs.fin178
