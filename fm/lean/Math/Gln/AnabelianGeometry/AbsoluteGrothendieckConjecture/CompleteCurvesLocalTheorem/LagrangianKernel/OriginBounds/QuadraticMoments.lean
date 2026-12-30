import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Wedge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.DivisibleCombination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.LinearAlgebraAtOrigin

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem quadratic_moment_relation_eq_zero (D : PB p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} (hΞ : D.IsLevelTransversal n Ξ) {ι Λ : Type} (I : Finset ι)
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
    unfold PB.br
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
    simp only [map_sum, map_mul, valueAtOrigin_bracket, one_mul, map_zero, zero_mul, Finset.sum_mul] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.1 hz).2]
  rw [← h3, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ξ _ => ?_
  simp [u, e, coeff_zero_zero_eq_valueAtOrigin, valueAtOrigin, kC]

theorem norm_quadratic_moment_le {L B ι Λ : Type} [NormedField L] [IsUltrametricDist L] [AddCommGroup B] (Ξ : Finset B)
    (I : Finset ι) (J : Finset Λ) (κ : ι → Λ → L) (α : ι → Λ → B) (c : ι → B → L) (π : B → B) (ψ χ : B →+ L)
    {ω b : ℝ} (hω : 0 ≤ ω) (hb : 0 ≤ b) (hκ : ∀ i l, ‖κ i l‖ ≤ 1) (hc : ∀ i, ∀ ξ ∈ Ξ, ‖c i ξ‖ ≤ b)
    (hψ : ∀ a, ‖ψ a‖ ≤ 1 ∧ ‖ψ (a - π a)‖ ≤ ω) (hχ : ∀ a, ‖χ a‖ ≤ 1 ∧ ‖χ (a - π a)‖ ≤ ω)
    (hκ0 : ∀ i, ∑ l ∈ J, κ i l = 0) (hc0 : ∀ i, ∑ ξ ∈ Ξ, c i ξ = 0)
    (h0 : ∑ i ∈ I, ∑ l ∈ J, ∑ ξ ∈ Ξ, κ i l * c i ξ * (ψ (π (ξ + α i l)) * χ (π (ξ + α i l))) = 0) :
    ‖∑ i ∈ I, ((∑ ξ ∈ Ξ, c i ξ * ψ ξ) * ∑ l ∈ J, κ i l * χ (α i l) +
      (∑ ξ ∈ Ξ, c i ξ * χ ξ) * ∑ l ∈ J, κ i l * ψ (α i l))‖ ≤ ω * b := by
  have h1 : ∀ i, (∑ ξ ∈ Ξ, c i ξ * ψ ξ) * ∑ l ∈ J, κ i l * χ (α i l) +
      (∑ ξ ∈ Ξ, c i ξ * χ ξ) * ∑ l ∈ J, κ i l * ψ (α i l) =
      ∑ l ∈ J, ∑ ξ ∈ Ξ, κ i l * c i ξ * (ψ (ξ + α i l) * χ (ξ + α i l)) := fun i => by
    have e1 : (∑ l ∈ J, κ i l) * ∑ ξ ∈ Ξ, c i ξ * (ψ ξ * χ ξ) = 0 := by rw [hκ0, zero_mul]
    have e2 : (∑ l ∈ J, κ i l * (ψ (α i l) * χ (α i l))) * ∑ ξ ∈ Ξ, c i ξ = 0 := by rw [hc0, mul_zero]
    rw [← add_zero (_ + _), ← add_zero (0 : L)]
    nth_rewrite 1 [← e1]
    rw [← e2, mul_comm (∑ ξ ∈ Ξ, c i ξ * ψ ξ), mul_comm (∑ ξ ∈ Ξ, c i ξ * χ ξ)]
    simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib, map_add]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ξ _ => by ring
  have hn : 0 ≤ ω * b := mul_nonneg hω hb
  simp only [h1]
  rw [← sub_zero (∑ i ∈ I, _), ← h0, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn fun ξ hξ => ?_
  set a := ξ + α i l
  have e3 : κ i l * c i ξ * (ψ a * χ a) - κ i l * c i ξ * (ψ (π a) * χ (π a)) =
      κ i l * c i ξ * (ψ (a - π a) * χ a + ψ (π a) * χ (a - π a)) := by simp only [map_sub]; ring
  have e4 : ‖ψ (a - π a) * χ a + ψ (π a) * χ (a - π a)‖ ≤ ω := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hχ a).1).trans (hψ a).2
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hψ _).1).trans (hχ a).2
  rw [e3, norm_mul, norm_mul, mul_comm ω]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (hκ i l)).trans (hc i ξ hξ)) e4 (norm_nonneg _) hb

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
