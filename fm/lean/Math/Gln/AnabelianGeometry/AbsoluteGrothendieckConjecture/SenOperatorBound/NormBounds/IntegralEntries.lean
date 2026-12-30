import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.RelatorFixed
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Ba
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

theorem iteratedDifference_map_mulAut {F A : Type} [Group F] [TopologicalSpace F] [AddCommGroup A] (t : MulAut F)
    (l : List F) (h : F → A) : dif (l.map t) h = dif l (fun y => h (t y)) := by
  induction l generalizing h with
  | nil => simp [dif]
  | cons v l ih =>
    simp only [List.map_cons, dif]
    rw [ih]
    congr 1
    funext y
    simp [map_mul]

theorem iteratedDifference_sum_mul {F A J : Type} [Group F] [TopologicalSpace F] [CommRing A] (s : Finset J)
    (a : J → A) (l : List F) (h : J → F → A) :
    dif l (fun y => ∑ j ∈ s, a j * h j y) = ∑ j ∈ s, a j * dif l (h j) := by
  induction l generalizing h with
  | nil => simp [dif]
  | cons v l ih =>
    simp only [dif]
    have e : (fun y => ∑ j ∈ s, a j * h j (v * y) - ∑ j ∈ s, a j * h j y) =
        fun y => ∑ j ∈ s, a j * (fun z => h j (v * z) - h j z) y := by
      funext y
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [e, ih]

theorem ultrametric_norm_tsum_le_of_forall_le₂ {I E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] (f : I → E) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i, ‖f i‖ ≤ B) : ‖∑' i, f i‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB h

theorem pow_len {R : ℕ} (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun w : List (Fin R) => x ^ w.length) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h1
  rw [Filter.eventually_cofinite]
  refine (List.finite_length_le (α := Fin R) N).subset fun w hw => ?_
  simp only [Set.mem_setOf_eq] at hw ⊢
  by_contra hc
  push_neg at hc
  apply hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h0 _)]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one h0 h1.le hc.le) hN

variable (p : ℕ) [Fact p.Prime]

theorem padicInt_norm_le_inv_pow_of_pow_dvd (z : ℤ_[p]) (a : ℕ) (h : (p : ℤ_[p]) ^ a ∣ z) : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ a := by
  obtain ⟨e, rfl⟩ := h
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  have h1 : ‖e‖ ≤ 1 := PadicInt.norm_le_one e
  have h2 : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ a := by positivity
  nlinarith

theorem norm_padicIntToComplexPadic_le (z : ℤ_[p]) : ‖padicIntToComplexPadic p z‖ ≤ ‖z‖ := by
  rw [padicIntToComplexPadic_eq_algebraMap, padicComplex_norm_algebraMap]
  exact le_of_eq rfl

theorem norm_padicIntToComplexPadic_le_one (z : ℤ_[p]) : ‖padicIntToComplexPadic p z‖ ≤ 1 :=
  (norm_padicIntToComplexPadic_le p z).trans (PadicInt.norm_le_one z)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Ba
