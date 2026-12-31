import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.RationalCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.LeadingCoefficient

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def IsBaseCombination (L : IntermediateField K Ω) (x : C.F) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Ω) (b : Fin n → C.F), (∀ i, a i ∈ L) ∧ (∀ i, b i ∈ C.F₀) ∧
    x = ∑ i, algebraMap Ω C.F (a i) * b i

theorem isBaseCombination_of_mem_closure (L : IntermediateField K Ω) {x : C.F}
    (hx : x ∈ Subring.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (L : Set Ω))) :
    C.IsBaseCombination L x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, rfl⟩
    · exact ⟨1, fun _ => 1, fun _ => x, fun _ => L.one_mem, fun _ => hx, by simp⟩
    · exact ⟨1, fun _ => c, fun _ => 1, fun _ => hc, fun _ => C.F₀.one_mem, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | one => exact ⟨1, fun _ => 1, fun _ => 1, fun _ => L.one_mem, fun _ => C.F₀.one_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, b, ha, hb, rfl⟩ := hx
    obtain ⟨m, a', b', ha', hb', rfl⟩ := hy
    refine ⟨n + m, Fin.append a a', Fin.append b b', fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [ha, ha']
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hb, hb']
    · rw [Fin.sum_univ_add]; simp
  | neg x _ hx =>
    obtain ⟨n, a, b, ha, hb, rfl⟩ := hx
    refine ⟨n, fun i => -a i, b, fun i => L.neg_mem (ha i), hb, ?_⟩
    simp [Finset.sum_neg_distrib]
  | mul x y _ _ hx hy =>
    obtain ⟨n, a, b, ha, hb, rfl⟩ := hx
    obtain ⟨m, a', b', ha', hb', rfl⟩ := hy
    set e := (finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m))
    refine ⟨n * m, fun k => a (e.symm k).1 * a' (e.symm k).2, fun k => b (e.symm k).1 * b' (e.symm k).2,
      fun k => L.mul_mem (ha _) (ha' _), fun k => C.F₀.mul_mem (hb _) (hb' _), ?_⟩
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_symm, map_mul]
    ring

end Cv

end PadicSections.G.ThetaVarieties
