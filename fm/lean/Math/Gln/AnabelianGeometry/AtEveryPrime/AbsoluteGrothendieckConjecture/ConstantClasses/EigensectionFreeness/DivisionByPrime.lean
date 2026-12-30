import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.DivisionByPrime
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelEigensections


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem fr_div_A_atEveryPrime {n : ℕ} {π : TT D.K (D.ρ n)} (hπ : Prime π) {q f g : IteratedPowerSeries D.K} (hq : T2 (D.r n) (D.ρ n) q)
    (hu : ∃ t ∈ TT D.K (D.ρ n), PowerSeries.coeff 1 q * t = 1) (hf : f ∈ frAAtEveryPrime D n) (hg : g ∈ frAAtEveryPrime D n)
    (e : q * f = PowerSeries.C (π : PowerSeries D.K) * g) :
    ∃ f' ∈ frAAtEveryPrime D n, f = PowerSeries.C (π : PowerSeries D.K) * f' := by
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) hr hρ
  obtain ⟨u, hu1, hu2⟩ := D.A_rep le_top hΞ ((fr_mem_atEveryPrime _ _ _).1 hf)
  obtain ⟨v, hv1, hv2⟩ := D.A_rep le_top hΞ ((fr_mem_atEveryPrime _ _ _).1 hg)
  have h0 := D.rep_zero (D.Xi_sep hΞ) (g := fun a => q * u a - PowerSeries.C (π : PowerSeries D.K) * v a)
    ⟨by
      rw [eq_comm, ← sub_eq_zero.2 e, hu1, hv1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring,
    fun a ha => ⟨(hS _).1 (sub_mem (mul_mem ((hS _).2 hq) ((hS _).2 (hu2 a ha).1))
      (mul_mem ((hS _).2 (fr_C_T2_atEveryPrime D π.2)) ((hS _).2 (hv2 a ha).1))), fun _ _ => Subfield.mem_top _⟩⟩
  choose! w hw1 hw2 using fun a ha => fr_div_T2 hr hρ hπ hq (hu2 a ha).1 (hv2 a ha).1 hu (sub_eq_zero.1 (h0 a ha))
  refine ⟨∑ a ∈ Ξ, D.br a * w a, sum_mem fun a ha => mul_mem ((fr_mem_atEveryPrime _ _ _).2 (D.bracket_mem_levelRing n ⊤ a))
    (fr_T2_A_atEveryPrime D (hw1 a ha)), ?_⟩
  rw [hu1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [hw2 a ha, PBAtEveryPrime.br]; ring

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
