import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Basic
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open scoped Matrix

theorem ext_dvd_nhds (k : ℕ) (x0 : ℤ_[p]) : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x - x0} ∈ 𝓝 x0 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds x0 hpos] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).mp hx.le)

theorem representingMatricesExist_holds : InertiaRepresentingMatricesExist p := by
  intro X I _ _ a H ν hHo hact hspan hcont hd
  classical
  have hc : ∀ i' : I, ∃ c : X →₀ ℤ_[p], (c.sum fun y t => t • ν y) = Pi.single i' 1 := by
    intro i'
    have h : Pi.single i' (1 : ℤ_[p]) ∈ Submodule.span ℤ_[p] (Set.range ν) := by
      rw [hspan]; trivial
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp h
  choose c hc using hc
  have hcoord : ∀ i' j, (c i').sum (fun y t => t * ν y j) = (Pi.single i' (1 : ℤ_[p]) : I → ℤ_[p]) j := by
    intro i' j
    rw [← hc i']
    simp [Finsupp.sum, Finset.sum_apply]
  obtain ⟨B, hBdef⟩ : ∃ B : padicInertiaSubgroup p → Matrix I I ℤ_[p],
      ∀ σ i i', B σ i i' = (c i').sum (fun z t => t * ν (a σ z) i) := ⟨_, fun _ _ _ => rfl⟩
  have hB : ∀ σ ∈ H, ∀ y i, ν (a σ y) i = ∑ i', B σ i i' * ν y i' := by
    intro σ hσ y i
    obtain ⟨d, hd'⟩ := hd σ hσ i
    have hio : ∀ i', padicIntToComplexPadic p (B σ i i') = d i' := by
      intro i'
      have h1 : padicIntToComplexPadic p (B σ i i') =
          ∑ j, d j * padicIntToComplexPadic p ((c i').sum (fun z t => t * ν z j)) := by
        rw [hBdef]
        simp only [Finsupp.sum, map_sum, map_mul, hd', co, Finset.mul_sum]
        exact Finset.sum_comm.trans
          (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring)
      rw [h1]
      simp [hcoord, Pi.single_apply]
    apply padicIntToComplexPadic_injective₂ p
    rw [hd' y]
    simp only [co, map_sum, map_mul, hio]
  refine ⟨B, hHo, ⟨?_, ?_⟩, hB⟩
  · intro σ hσ τ hτ
    ext i i'
    rw [Matrix.mul_apply, hBdef (σ * τ)]
    simp only [hBdef τ, Finsupp.sum, hact σ hσ τ hτ, hB σ hσ, Finset.mul_sum]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring)
  · intro k
    have h0 : ∀ᶠ σ in 𝓝[(H : Set (padicInertiaSubgroup p))] 1, ∀ i j, ∀ z ∈ (c j).support,
        (p : ℤ_[p]) ^ k ∣ ν (a σ z) i - ν z i := by
      rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all]; intro j
      rw [Filter.eventually_all_finset]; intro z _
      exact hcont z i (ext_dvd_nhds p k (ν z i))
    rw [eventually_nhdsWithin_iff] at h0
    filter_upwards [h0] with σ h hσ i j
    have e : (1 : Matrix I I ℤ_[p]) i j = (c j).sum (fun z t => t * ν z i) := by
      rw [hcoord, Pi.single_apply, Matrix.one_apply]
    rw [hBdef, e, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun z hz => by
      rw [← mul_sub]; exact dvd_mul_of_dvd_right (h hσ i j z hz) _

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
