import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteGeneration.FiniteGeneratingSet

noncomputable section

namespace PadicSections
namespace G
namespace WResN

open KummerReductionSourceData TeichmullerFiniteGenerators

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem wf_span (om : TeichmullerMapData k p) (q : ℕ) (hq : 2 ≤ q) (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring k om q) :
    x ∈ Submodule.span ℚ_[p] (teichmullerFixedPointSet om q) := by
  obtain ⟨f, hf⟩ := exists_sum_teichmullerFixedPointSet_eq om q hq x hx
  rw [← hf]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have ha' : a ∈ teichmullerFixedPointSet om q := (teichmullerFixedPointSet_finite om q hq).mem_toFinset.1 ha
  have e : padicIntToAlgCl₂ (f a) * a = ((f a : ℚ_[p])) • a := by
    rw [Algebra.smul_def, padicIntToAlgCl_apply]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ha')

theorem small_div (om : TeichmullerMapData k p) (q : ℕ) (hq : 2 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : TeichmullerWittSubring k om q, ‖(w : PadicAlgCl p)‖ < ε →
      ∃ v : TeichmullerWittSubring k om q, w = (p : TeichmullerWittSubring k om q) * v := by
  obtain ⟨b, hbU, hbs, hli⟩ := exists_linearIndependent ℚ_[p] (teichmullerFixedPointSet om q)
  have hbf : b.Finite := (teichmullerFixedPointSet_finite om q hq).subset hbU
  let _ : Fintype b := hbf.fintype
  set V := Submodule.span ℚ_[p] (Set.range ((↑) : b → PadicAlgCl p)) with hV
  have hVb : V = Submodule.span ℚ_[p] (teichmullerFixedPointSet om q) := by
    rw [hV, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hbs]
  let bas : Module.Basis b ℚ_[p] V := Module.Basis.span hli
  have : FiniteDimensional ℚ_[p] V := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let φ : b → (V →L[ℚ_[p]] ℚ_[p]) := fun i =>
    LinearMap.toContinuousLinearMap ((Finsupp.lapply i).comp bas.repr.toLinearMap)
  set C : ℝ := ∑ i, ‖φ i‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨‖(p : ℚ_[p])‖ / (C + 1), div_pos hp0 (by linarith), ?_⟩
  intro w hw
  have hxV : (w : PadicAlgCl p) ∈ V := hVb ▸ wf_span om q hq w w.2
  set c := bas.repr ⟨w, hxV⟩ with hc
  have hsum : (w : PadicAlgCl p) = ∑ i, c i • (i : PadicAlgCl p) := by
    have h := bas.sum_repr ⟨w, hxV⟩
    have h2 := congrArg (fun v : V => (v : PadicAlgCl p)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc, Module.Basis.span_apply]
  have hci : ∀ i, ‖c i‖ ≤ ‖(p : ℚ_[p])‖ := by
    intro i
    have h1 : c i = φ i ⟨w, hxV⟩ := rfl
    have h2 : ‖φ i ⟨w, hxV⟩‖ ≤ ‖φ i‖ * ‖(w : PadicAlgCl p)‖ := (φ i).le_opNorm _
    have h3 : ‖φ i‖ ≤ C := Finset.single_le_sum (f := fun i => ‖φ i‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    rw [h1]
    calc ‖φ i ⟨w, hxV⟩‖ ≤ ‖φ i‖ * ‖(w : PadicAlgCl p)‖ := h2
      _ ≤ C * (‖(p : ℚ_[p])‖ / (C + 1)) :=
          mul_le_mul h3 hw.le (norm_nonneg _) hC0
      _ ≤ ‖(p : ℚ_[p])‖ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  have hd : ∀ i, ‖c i / (p : ℚ_[p])‖ ≤ 1 := by
    intro i
    rw [norm_div, div_le_one hp0]
    exact hci i
  let d : b → ℤ_[p] := fun i => ⟨c i / p, hd i⟩
  refine ⟨⟨∑ i, ((d i : ℚ_[p]) : PadicAlgCl p) * (i : PadicAlgCl p), ?_⟩, ?_⟩
  · refine Subring.sum_mem _ (fun i _ => Subring.mul_mem _ ?_ ?_)
    · exact Subring.subset_closure (Or.inl ⟨d i, trivial, rfl⟩)
    · exact mem_ring_of_mem_teichmullerFixedPointSet om q _ (hbU i.2)
  · apply Subtype.ext
    rw [hsum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hdi : ((d i : ℚ_[p])) = c i / p := rfl
    rw [hdi, Algebra.smul_def, ← mul_assoc]
    congr 1
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_mul]
    rw [mul_div_cancel₀]
    exact_mod_cast (Fact.out : p.Prime).ne_zero

end WResN
end G
end PadicSections
