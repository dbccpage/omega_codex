import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.BasisExpansion

noncomputable section

namespace PadicSections
namespace G

section
variable {k A T M : Type} [Field k] [Field A] [Field T] [Field M] [Algebra k A]

def IsTensorResidueRep (α : A →+* M) (io : T →+* M) (κ : k →+* T) (V : ValuationSubring T) (x : M)
    (a : A) : Prop :=
  ∃ (n : ℕ) (b : Fin n → A) (y : Fin n → T) (c : Fin n → k), (∀ i, y i ∈ V) ∧
    (∀ i, V.valuation (y i - κ (c i)) < 1) ∧ x = ∑ i, α (b i) * io (y i) ∧ a = ∑ i, c i • b i

variable {α : A →+* M} {io : T →+* M} {κ : k →+* T} {V : ValuationSubring T}

theorem isTensorResidueRep_add {x x' : M} {a a' : A} (h : IsTensorResidueRep α io κ V x a)
    (h' : IsTensorResidueRep α io κ V x' a') : IsTensorResidueRep α io κ V (x + x') (a + a') := by
  obtain ⟨n, b, y, c, hy, hc, rfl, rfl⟩ := h
  obtain ⟨m, b', y', c', hy', hc', rfl, rfl⟩ := h'
  refine ⟨n + m, Fin.append b b', Fin.append y y', Fin.append c c', fun i => ?_, fun i => ?_,
    by rw [Fin.sum_univ_add]; simp, by rw [Fin.sum_univ_add]; simp⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hy, hy']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']

theorem isTensorResidueRep_neg {x : M} {a : A} (h : IsTensorResidueRep α io κ V x a) :
    IsTensorResidueRep α io κ V (-x) (-a) := by
  obtain ⟨n, b, y, c, hy, hc, rfl, rfl⟩ := h
  exact ⟨n, fun i => - b i, y, c, hy, hc, by simp [Finset.sum_neg_distrib],
    by simp [Finset.sum_neg_distrib]⟩

theorem isTensorResidueRep_mul (hκV : ∀ c, κ c ∈ V) {x x' : M} {a a' : A} (h : IsTensorResidueRep α io κ V x a)
    (h' : IsTensorResidueRep α io κ V x' a') : IsTensorResidueRep α io κ V (x * x') (a * a') := by
  obtain ⟨n, b, y, c, hy, hc, rfl, rfl⟩ := h
  obtain ⟨m, b', y', c', hy', hc', rfl, rfl⟩ := h'
  refine ⟨n * m, fun i => b (finProdFinEquiv.symm i).1 * b' (finProdFinEquiv.symm i).2,
    fun i => y (finProdFinEquiv.symm i).1 * y' (finProdFinEquiv.symm i).2,
    fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
    fun i => V.mul_mem _ _ (hy _) (hy' _), fun i => ?_, ?_, ?_⟩
  · set p := finProdFinEquiv.symm i
    have e : y p.1 * y' p.2 - κ (c p.1 * c' p.2) =
        y p.1 * (y' p.2 - κ (c' p.2)) + κ (c' p.2) * (y p.1 - κ (c p.1)) := by
      rw [map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_mul]
      calc V.valuation (y p.1) * V.valuation (y' p.2 - κ (c' p.2))
          ≤ 1 * V.valuation (y' p.2 - κ (c' p.2)) := by
            gcongr; exact (V.valuation_le_one_iff _).2 (hy _)
        _ < 1 := by rw [one_mul]; exact hc' _
    · rw [Valuation.map_mul]
      calc V.valuation (κ (c' p.2)) * V.valuation (y p.1 - κ (c p.1))
          ≤ 1 * V.valuation (y p.1 - κ (c p.1)) := by
            gcongr; exact (V.valuation_le_one_iff _).2 (hκV _)
        _ < 1 := by rw [one_mul]; exact hc _
  · rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv finProdFinEquiv _ _ (fun p => ?_)
    simp only [Equiv.symm_apply_apply, map_mul]
    ring
  · rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv finProdFinEquiv _ _ (fun p => ?_)
    simp only [Equiv.symm_apply_apply, smul_mul_smul_comm]

theorem isTensorResidueRep_a (a : A) : IsTensorResidueRep α io κ V (α a) a :=
  ⟨1, fun _ => a, fun _ => 1, fun _ => 1, fun _ => V.one_mem, fun _ => by simp, by simp, by simp⟩

theorem isTensorResidueRep_io_of_valuation_lt_one {v : T} (hv : v ∈ V) {c : k} (hc : V.valuation (v - κ c) < 1) :
    IsTensorResidueRep α io κ V (io v) (algebraMap k A c) :=
  ⟨1, fun _ => 1, fun _ => v, fun _ => c, fun _ => hv, fun _ => hc, by simp,
    by simp [Algebra.algebraMap_eq_smul_one]⟩

end

end G
end PadicSections
