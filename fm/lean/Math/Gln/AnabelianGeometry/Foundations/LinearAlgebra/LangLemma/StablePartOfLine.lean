import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.StableRankQuotient

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem semilinear_iterate_smul_of_fixed (p : ℕ) (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = c ^ p • T v)
    (w : V) (hw : T w = w) (i : ℕ) (c : k) : T^[i] (c • w) = c ^ (p ^ i) • w := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, hT, hw, ← pow_mul, ← pow_succ]

theorem finrank_line_comap_stablePart [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (σ : k ≃+* k)
    (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = c ^ p • T v)
    (hTσ : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (w : V) (hw : w ≠ 0) (U : Submodule k V) (hU : (U : Set V) = stablePartSet T)
    (hL : ∀ v ∈ Submodule.span k {w}, T v ∈ Submodule.span k {w}) :
    (T w = w → Module.finrank k ((Submodule.span k {w}).comap U.subtype) = 1) ∧
    (T w = 0 → Module.finrank k ((Submodule.span k {w}).comap U.subtype) = 0) := by
  obtain ⟨-, -, h3, -, -⟩ := stableRank_all k σ V T hTσ
  have hI := (h3 (Submodule.span k {w}) hL).1
  constructor
  · intro hfix
    have hle : Submodule.span k {w} ≤ U := by
      intro x hx
      have hx' : x ∈ (⋂ i : ℕ, T^[i] '' (Submodule.span k {w} : Set V)) := by
        rw [Set.mem_iInter]; intro i
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos i)
        exact ⟨b • w, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, by rw [semilinear_iterate_smul_of_fixed p T hT w hfix, hb]⟩
      rw [hI] at hx'
      have : x ∈ (U : Set V) := by rw [hU]; exact hx'.1
      exact this
    rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle), finrank_span_singleton hw]
  · intro hkill
    have hbot : (Submodule.span k {w}).comap U.subtype = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      have hx1 : (x : V) ∈ stablePartSet T ∩ (Submodule.span k {w} : Set V) := by
        refine ⟨?_, hx⟩; rw [← hU]; exact x.2
      rw [← hI, Set.mem_iInter] at hx1
      obtain ⟨y, hy, hyx⟩ := hx1 1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      apply Subtype.ext
      rw [← hyx]
      simp [hT, hkill]
    rw [hbot, finrank_bot]

end FunctionFieldLFunctionRoots
end G
end PadicSections
