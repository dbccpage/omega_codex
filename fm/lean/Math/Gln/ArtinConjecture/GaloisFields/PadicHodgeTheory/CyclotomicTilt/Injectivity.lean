import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.FiniteSumLowerBound
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt Polynomial
open ArtinGaloisProofs.CyclotomicTiltDivisibility (ZetaFlatScaledPower zetaFlatScaledPower_add sigmaF_Zc_eq_Zc_chi_mul tiltNorm_zetaFlatScaledPower_sub_one z0)
namespace ArtinGaloisProofs.CyclotomicTiltInjectivity
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {z : Fl p}

theorem main (hz : IsZeta z) (hp7 : 7 ≤ p) (γ : Γ p) (m : ℕ) (hm : 2 ≤ m) (hε : EpsNear m γ)
    (hε' : ¬ EpsNear (m + 1) γ) (y : Fl p) (hy : MemFractionalPowerSpan z y) (hfix : σF γ y = y) : y = 0 := by
  classical
  obtain ⟨u, hu, hzu⟩ := ArtinGaloisProofs.CyclotomicTiltDivisibility.exists_Z hz
  by_contra hy0
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos hy0) (rho_lt (p := p))
  set N := T + p ^ (m - 1) with hN
  obtain ⟨S, v, hSv, hdiv⟩ := hy N
  set J := S.sup Prod.fst + 1 with hJdef
  have hJ : 1 ≤ J := by omega
  have hjJ : ∀ je ∈ S, je.1 ≤ J := fun je hje => by
    have := Finset.le_sup (f := Prod.fst) hje; omega
  set P := p ^ J with hP
  set f : ℕ × ℕ → ℕ := fun je => je.2 * p ^ (J - je.1) with hf
  have hfP : ∀ je ∈ S, f je < P := by
    intro je hje
    have h1 := (hSv je hje).1.2.2.1
    have h2 : p ^ je.1 * p ^ (J - je.1) = P := by rw [← pow_add]; congr 1; have := hjJ je hje; omega
    rw [← h2]; exact Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp.out.pos _)
  have hf0 : ∀ je ∈ S, f je ≠ 0 := by
    intro je hje
    have h1 := (hSv je hje).1.2.1
    exact Nat.mul_ne_zero h1.ne' (pow_pos hp.out.pos _).ne'
  set V : ℕ → Fl p := fun e => ∑ je ∈ S.filter (fun je => f je = e), v je with hV
  have hs : ∑ je ∈ S, zr z je.1 ^ je.2 * v je = ∑ e ∈ Finset.range P, zr z J ^ e * V e := by
    rw [Finset.sum_congr rfl fun je hje => by rw [zr_pow_eq_zr_pow_mul_of_le hzu (hjJ je hje)]]
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.range P) fun je hje => Finset.mem_range.2 (hfP je hje)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun je hje => ?_
    rw [← (Finset.mem_filter.1 hje).2]
  have hVi : ∀ e, InV z (V e) := fun e => InV.sum _ _ fun je hje => (hSv je (Finset.mem_filter.1 hje).1).2
  have hV0 : V 0 = 0 := Finset.sum_eq_zero fun je hje => absurd (Finset.mem_filter.1 hje).2 (hf0 je (Finset.mem_filter.1 hje).1)
  set s := ∑ e ∈ Finset.range P, zr z J ^ e * V e with hsdef
  rw [hs] at hdiv
  have hγ : piT z ^ N ∣ σF γ s - s := by
    have e : σF γ s - s = σF γ (s - y) - (s - y) := by rw [map_sub, hfix]; ring
    have h1 : piT z ^ N ∣ s - y := by rw [← neg_sub]; exact (dvd_neg).2 hdiv
    rw [e]; exact dvd_sub (ArtinGaloisProofs.CyclotomicTiltDivisibility.dvd_σF h1) h1
  have hK := finite_sum_lower_bound_all_levels hz hp7 hm hε hε' hu hzu J N hJ V hVi hV0 hγ
  have hNT : N - p ^ (m - 1) = T := by omega
  have hsT : piT z ^ T ∣ s := Finset.dvd_sum fun e he => dvd_mul_of_dvd_right (hNT ▸ hK e (Finset.mem_range.1 he)) _
  have hyT : piT z ^ T ∣ y := by
    have h2 : piT z ^ T ∣ y - s := (pow_dvd_pow _ (by omega)).trans hdiv
    simpa using dvd_add h2 hsT
  exact absurd ((dvd_iff hz T y).1 hyT) (not_le.2 hT)

end
end ArtinGaloisProofs.CyclotomicTiltInjectivity

theorem ArtinGalois.PadicHodgeTateDualityStatements.gammaSubOneInjectiveAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.GammaSubOneInjectiveAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.GammaSubOneInjectiveAllPrimes
  intro q _
  unfold ArtinGalois.CyclotomicTiltDescent.GammaSubOneInjective
  intro z hz hp7 γ m hm hε hε' y hy hfix
  exact ArtinGaloisProofs.CyclotomicTiltInjectivity.main hz hp7 γ m hm hε hε' y hy hfix
