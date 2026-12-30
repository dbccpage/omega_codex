import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Statement

noncomputable section

open Classical

namespace PadicSections.G.LinearDescent

open PadicSections.G.ConstantFieldDescentStatement

variable {K k Fk : Type} [Field K] [Field k] [Algebra K k] [Field Fk] [Algebra k Fk]

theorem desc_lin (L : IntermediateField K k) {n M : ℕ} (Y : Fin n → Fin M → k)
    (hY : ∀ i l, Y i l ∈ L) (c : Fin n → k) (hc : c ≠ 0) (h : ∀ l, ∑ i, c i * Y i l = 0) :
    ∃ c' : Fin n → k, (∀ i, c' i ∈ L) ∧ c' ≠ 0 ∧ ∀ l, ∑ i, c' i * Y i l = 0 := by
  let B := Module.Basis.ofVectorSpace L k
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hc (funext hh)
  have hr : B.repr (c i₀) ≠ 0 := by
    intro h0
    exact hi₀ ((LinearEquiv.map_eq_zero_iff B.repr).1 h0)
  obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 hr
  refine ⟨fun i => ((B.repr (c i) β : L) : k), fun i => (B.repr (c i) β).2, ?_, ?_⟩
  · intro h0
    apply hβ
    have := congrFun h0 i₀
    simp only [Pi.zero_apply] at this
    rw [Finsupp.zero_apply]
    exact Subtype.ext (by simpa using this)
  · intro l
    let y : Fin n → L := fun i => ⟨Y i l, hY i l⟩
    have e : ∑ i, y i • c i = 0 := by
      rw [← h l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    have e2 := congrArg (fun x => B.repr x β) e
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.zero_apply] at e2
    have e3 := congrArg (fun x : L => (x : k)) e2
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at e3
    rw [← e3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]

theorem fin_coeffs (F₀ : Subfield Fk) {x : Fk}
    (hx : x ∈ Subfield.closure (Set.range (algebraMap k Fk) ∪ (F₀ : Set Fk))) :
    ∃ T : Finset k, ∀ L : IntermediateField K k, (↑T : Set k) ⊆ L → x ∈ fK L F₀ := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | hx
    · exact ⟨{c}, fun L hL => Subfield.subset_closure (Or.inl ⟨c, hL (by simp), rfl⟩)⟩
    · exact ⟨∅, fun L _ => Subfield.subset_closure (Or.inr hx)⟩
  | one => exact ⟨∅, fun L _ => one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    exact ⟨T ∪ T', fun L hL => add_mem
      (hT L ((Finset.coe_subset.2 Finset.subset_union_left).trans hL))
      (hT' L ((Finset.coe_subset.2 Finset.subset_union_right).trans hL))⟩
  | neg x _ hx =>
    obtain ⟨T, hT⟩ := hx
    exact ⟨T, fun L hL => neg_mem (hT L hL)⟩
  | inv x _ hx =>
    obtain ⟨T, hT⟩ := hx
    exact ⟨T, fun L hL => inv_mem (hT L hL)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    exact ⟨T ∪ T', fun L hL => mul_mem
      (hT L ((Finset.coe_subset.2 Finset.subset_union_left).trans hL))
      (hT' L ((Finset.coe_subset.2 Finset.subset_union_right).trans hL))⟩

end PadicSections.G.LinearDescent
