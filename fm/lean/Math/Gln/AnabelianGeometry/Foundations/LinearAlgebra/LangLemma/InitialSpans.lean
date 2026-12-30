import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.Statement
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.CyclicStep

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def initialSpan (e : ℕ → V) (n : ℕ) : Submodule k V :=
  Submodule.span k (Set.range (fun i : Fin n => e i))

theorem initialSpan_monotone (e : ℕ → V) : Monotone (initialSpan (k := k) e) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le i.2 h⟩, rfl⟩

theorem mem_initialSpan_of_lt (e : ℕ → V) {i n : ℕ} (h : i < n) : e i ∈ initialSpan (k := k) e n :=
  Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

theorem exists_mem_initialSpan [FiniteDimensional k V] (e : ℕ → V) : ∃ n, e n ∈ initialSpan (k := k) e n := by
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian (R := k) (M := V)).mpr inferInstance
    ⟨initialSpan e, initialSpan_monotone e⟩
  refine ⟨n, ?_⟩
  have h1 := hn (n + 1) (Nat.le_succ n)
  simp only [OrderHom.coe_mk] at h1
  rw [h1]; exact mem_initialSpan_of_lt e (Nat.lt_succ_self n)

theorem exists_sum_eq_of_mem_initialSpan (e : ℕ → V) {r : ℕ} {x : V} (hx : x ∈ initialSpan (k := k) e r) :
    ∃ c : ℕ → k, (∀ j, r ≤ j → c j = 0) ∧ x = ∑ i ∈ Finset.range r, c i • e i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
  refine ⟨fun j => if h : j < r then c ⟨j, h⟩ else 0, fun j hj => by simp [not_lt.mpr hj], ?_⟩
  rw [← hc, ← Fin.sum_univ_eq_sum_range (fun j => (if h : j < r then c ⟨j, h⟩ else 0) • e j) r]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

theorem sum_smul_mem_initialSpan (e : ℕ → V) (a : ℕ → k) (m : ℕ) :
    ∑ i ∈ Finset.range m, a i • e i ∈ initialSpan (k := k) e m :=
  Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (mem_initialSpan_of_lt e (Finset.mem_range.mp hi))

end

end FunctionFieldLFunctionRoots
end G
end PadicSections
