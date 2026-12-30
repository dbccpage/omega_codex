import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.QuotientOperator

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def fixedAddSubgroup {W : Type} [AddCommGroup W] (T : W →+ W) : AddSubgroup W := (T - AddMonoidHom.id W).ker

theorem mem_fixedAddSubgroup_iff {W : Type} [AddCommGroup W] (T : W →+ W) (x : W) : x ∈ fixedAddSubgroup T ↔ T x = x := by
  simp [fixedAddSubgroup, sub_eq_zero]

theorem card_fixed_eq_card_fixedAddSubgroup {W : Type} [AddCommGroup W] (T : W →+ W) :
    Nat.card {v : W // T v = v} = Nat.card (fixedAddSubgroup T) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => (mem_fixedAddSubgroup_iff T x).symm)

variable [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (σ : k →+* k)
  (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = c ^ p • T v)
  (hTσ : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (w : V) (hw : w ≠ 0) (hfk : T w = w ∨ T w = 0)
  (hL : ∀ v ∈ Submodule.span k {w}, T v ∈ Submodule.span k {w})

include hT hfk in
theorem exists_mem_line_map_sub_self_eq_smul (c : k) : ∃ l ∈ Submodule.span k {w}, T l - l = c • w := by
  rcases hfk with h | h
  · obtain ⟨b, hb⟩ := artinSchreier_surjective_of_isAlgClosed p c
    exact ⟨b • w, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, by rw [hT, h, ← sub_smul, hb]⟩
  · exact ⟨(-c) • w, Submodule.mem_span_singleton.mpr ⟨-c, rfl⟩, by rw [hT, h]; simp⟩

include hT hfk in
theorem surjective_map_sub_self_of_quotient (hs : Function.Surjective (fun x : V ⧸ Submodule.span k {w} =>
      semilinearQuotientMap σ T hTσ (Submodule.span k {w}) hL x - x)) :
    Function.Surjective (fun v : V => T v - v) := by
  intro y
  set L := Submodule.span k {w}
  obtain ⟨x', hx'⟩ := hs (L.mkQ y)
  obtain ⟨x, rfl⟩ := L.mkQ_surjective x'
  have hx2 : L.mkQ (T x) - L.mkQ x = L.mkQ y := hx'
  have hmem : T x - x - y ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sub, hx2, sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨l, -, hl⟩ := exists_mem_line_map_sub_self_eq_smul p T hT w hfk c
  refine ⟨x - l, ?_⟩
  simp only [map_sub]
  have : T x - T l - (x - l) = (T x - x) - (T l - l) := by abel
  rw [this, hl, hc]; abel

end FunctionFieldLFunctionRoots
end G
end PadicSections
