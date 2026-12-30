import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.QuadraticMoments
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ChangeOfLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.CycleValueAtOrigin

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem quadratic_moment_relation_eq_zero_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) {ι Λ : Type} (I : Finset ι)
    (J : Finset Λ) (κ : ι → Λ → D.K) (α : ι → Λ → Fin h → ℤ_[p]) {w : ι → IteratedPowerSeries D.K}
    {f : ι → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hf : ∀ i, D.IsLevelDecomposition₂ n D.F (w i) Ξ (f i))
    (hd : ∑ i ∈ I, w i * ∑ l ∈ J, kC (κ i l) * D.br (α i l) = 0)
    {π : (Fin h → ℤ_[p]) → (Fin h → ℤ_[p])} (hπ : ∀ a, π a ∈ Ξ ∧ D.InLevelSublattice n (a - π a))
    {L : Type} [Field L] (φ : D.K →+* L) (Φ : (Fin h → ℤ_[p]) → L) :
    ∑ i ∈ I, ∑ l ∈ J, ∑ ξ ∈ Ξ, φ (κ i l) * φ (co (f i ξ) 0 0) * Φ (π (ξ + α i l)) = 0 := by
  classical
  let e : ι × Λ × (Fin h → ℤ_[p]) → Fin h → ℤ_[p] := fun z => z.2.2 + α z.1 z.2.1
  let u : ι × Λ × (Fin h → ℤ_[p]) → IteratedPowerSeries D.K := fun z => kC (κ z.1 z.2.1) * f z.1 z.2.2
  have h1 := D.lp_regroup (I ×ˢ J ×ˢ Ξ) e u Ξ (fun z => π (e z)) fun z _ => (hπ _).1
  have h2 : ∑ z ∈ I ×ˢ J ×ˢ Ξ, D.br (e z) * u z = 0 := by
    rw [← hd, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hf i).1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [e, u, D.bracket_add₃]
    unfold PBAtEveryPrime.br
    ring
  rw [h2] at h1
  have h0 := D.rep_zero (D.Xi_sep hΞ) (D.lp_rn_iff.2 ⟨h1, fun c _ => D.lp_P_sum _ _ fun z hz => by
    obtain ⟨hz', rfl⟩ := Finset.mem_filter.1 hz
    exact D.lp_P_mul (D.levelComponent_bracket le_top (hπ _).2) (D.lp_P_mul (D.levelComponent_planeConst (Subfield.mem_top _))
      (D.lp_P_top ((hf z.1).2 _ (Finset.mem_product.1 (Finset.mem_product.1 hz').2).2).1))⟩)
  have h3 : ∑ z ∈ I ×ˢ J ×ˢ Ξ, φ (valueAtOrigin (u z)) * Φ (π (e z)) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Ξ) (g := fun z => π (e z)) fun z _ => (hπ _).1]
    refine Finset.sum_eq_zero fun c hc => ?_
    have h4 := congrArg (fun x => φ (valueAtOrigin x) * Φ c) (h0 c hc)
    simp only [map_sum, map_mul, valueAtOrigin_bracket_atEveryPrime, one_mul, map_zero, zero_mul, Finset.sum_mul] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.1 hz).2]
  rw [← h3, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ξ _ => ?_
  simp [u, e, coeff_zero_zero_eq_valueAtOrigin, valueAtOrigin, kC]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
