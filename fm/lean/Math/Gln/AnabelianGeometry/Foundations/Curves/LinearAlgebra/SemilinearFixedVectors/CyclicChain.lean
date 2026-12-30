import Mathlib

noncomputable section

namespace PadicSections
namespace K

open Module

private theorem linearIndependent_of_not_mem_span_prev {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    (e : ℕ → W) : ∀ n : ℕ, (∀ j < n, e j ∉ Submodule.span k (Set.range fun i : Fin j => e i)) →
      LinearIndependent k (fun i : Fin n => e i) := by
  intro n
  induction n with
  | zero => intro _; exact linearIndependent_empty_type
  | succ n ih =>
    intro h
    have hfun : (fun i : Fin (n+1) => e i) = Fin.snoc (fun i : Fin n => e i) (e n) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [hfun, linearIndependent_finSnoc]
    exact ⟨ih (fun j hj => h j (by omega)), h n (by omega)⟩

theorem exists_first_relation_iterate {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (f : W → W) (v : W) (hv : v ≠ 0) :
    ∃ (m : ℕ) (a : ℕ → k),
      (∑ i ∈ Finset.range (m+1), a i • f^[i] v = f^[m+1] v) ∧
      (∀ g : ℕ → k, ∑ i ∈ Finset.range (m+1), g i • f^[i] v = 0 → ∀ i < m+1, g i = 0) := by
  classical
  set e : ℕ → W := fun i => f^[i] v with he
  have hex : ∃ n, e n ∈ Submodule.span k (Set.range fun i : Fin n => e i) := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hli := linearIndependent_of_not_mem_span_prev e (finrank k W + 1) (fun j _ => hcon j)
    have := hli.fintype_card_le_finrank
    simp at this
  set n0 := Nat.find hex with hn0
  have hQ : e n0 ∈ Submodule.span k (Set.range fun i : Fin n0 => e i) := Nat.find_spec hex
  have hmin : ∀ j < n0, e j ∉ Submodule.span k (Set.range fun i : Fin j => e i) :=
    fun j hj => Nat.find_min hex hj
  have hne : n0 ≠ 0 := by
    intro h0
    rw [h0] at hQ
    have : Set.range (fun i : Fin 0 => e i) = ∅ := Set.range_eq_empty _
    rw [this, Submodule.span_empty, Submodule.mem_bot] at hQ
    exact hv hQ
  obtain ⟨m, hm⟩ : ∃ m, n0 = m + 1 := ⟨n0 - 1, by omega⟩
  have hli := linearIndependent_of_not_mem_span_prev e n0 hmin
  rw [hm] at hQ hli
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hQ
  refine ⟨m, fun i => if h : i < m+1 then c ⟨i, h⟩ else 0, ?_, ?_⟩
  · show ∑ i ∈ Finset.range (m+1), (if h : i < m+1 then c ⟨i, h⟩ else 0) • e i = e (m+1)
    rw [← hc, ← Fin.sum_univ_eq_sum_range (fun i => (if h : i < m+1 then c ⟨i, h⟩ else 0) • e i)]
    simp [Fin.is_le]
  · intro g hg i hi
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun j => g j) (by rw [Fin.sum_univ_eq_sum_range (fun j => g j • e j)]; exact hg)
      ⟨i, hi⟩
    exact this

end K
end PadicSections
