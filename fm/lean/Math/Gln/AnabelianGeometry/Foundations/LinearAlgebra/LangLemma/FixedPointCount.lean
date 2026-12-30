import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.FixedPointLifting

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open scoped Classical

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (σ : k →+* k)
  (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = c ^ p • T v)
  (hTσ : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (w : V) (hw : w ≠ 0) (hfk : T w = w ∨ T w = 0)
  (hL : ∀ v ∈ Submodule.span k {w}, T v ∈ Submodule.span k {w})

def fixedPointsToQuotient : fixedAddSubgroup T →+ fixedAddSubgroup (semilinearQuotientMap σ T hTσ (Submodule.span k {w}) hL) where
  toFun x := ⟨(Submodule.span k {w}).mkQ x, (mem_fixedAddSubgroup_iff _ _).mpr (by
    rw [semilinearQuotientMap_mk, (mem_fixedAddSubgroup_iff T x).mp x.2])⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

include hT hfk in
theorem fixedPointsToQuotient_surj : Function.Surjective (fixedPointsToQuotient σ T hTσ w hL) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := (Submodule.span k {w}).mkQ_surjective y
  rw [mem_fixedAddSubgroup_iff, semilinearQuotientMap_mk] at hy
  have hmem : T x - x ∈ Submodule.span k {w} := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hy, sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨l, hlL, hl⟩ := exists_mem_line_map_sub_self_eq_smul p T hT w hfk c
  have hfix : T (x - l) = x - l := by
    have : T (x - l) - (x - l) = (T x - x) - (T l - l) := by rw [map_sub]; abel
    rw [hl, hc, sub_self, sub_eq_zero] at this; exact this
  refine ⟨⟨x - l, (mem_fixedAddSubgroup_iff T _).mpr hfix⟩, ?_⟩
  apply Subtype.ext
  change (Submodule.span k {w}).mkQ (x - l) = (Submodule.span k {w}).mkQ x
  rw [map_sub, Submodule.mkQ_apply _ l, (Submodule.Quotient.mk_eq_zero _).mpr hlL, sub_zero]

theorem mem_ker_fixedPointsToQuotient_iff (x : fixedAddSubgroup T) :
    x ∈ (fixedPointsToQuotient σ T hTσ w hL).ker ↔ (x : V) ∈ Submodule.span k {w} := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have h2 := congrArg Subtype.val h
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  · intro h
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero _).mpr h

include hT hw hfk in
theorem card_fixedAddSubgroup_eq_quotient_mul :
    Nat.card (fixedAddSubgroup T) =
      Nat.card (fixedAddSubgroup (semilinearQuotientMap σ T hTσ (Submodule.span k {w}) hL)) *
        (if T w = w then p else 1) := by
  set φ := fixedPointsToQuotient σ T hTσ w hL
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ
      (fixedPointsToQuotient_surj p σ T hT hTσ w hfk hL)).toEquiv]
  congr 1
  split_ifs with hfix
  · rw [← card_pow_char_eq_self₂ (k := k) p]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun c : {c : k // c ^ p = c} =>
      (⟨⟨c.1 • w, (mem_fixedAddSubgroup_iff T _).mpr (by rw [hT, hfix, c.2])⟩,
        (mem_ker_fixedPointsToQuotient_iff σ T hTσ w hL _).mpr (Submodule.mem_span_singleton.mpr ⟨c.1, rfl⟩)⟩ : φ.ker)) ⟨?_, ?_⟩)
    · intro c c' h
      have h2 := congrArg (fun z : φ.ker => ((z : fixedAddSubgroup T) : V)) h
      exact Subtype.ext (smul_left_injective k hw h2)
    · rintro ⟨⟨x, hx⟩, hk⟩
      have hxL := (mem_ker_fixedPointsToQuotient_iff σ T hTσ w hL _).mp hk
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      have hcf := (mem_fixedAddSubgroup_iff T _).mp hx
      rw [hT, hfix] at hcf
      exact ⟨⟨c, smul_left_injective k hw hcf⟩, rfl⟩
  · have hkill : T w = 0 := hfk.resolve_left hfix
    have hbot : φ.ker = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [AddSubgroup.mem_bot]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_ker_fixedPointsToQuotient_iff σ T hTσ w hL x).mp hx)
      have hxf := (mem_fixedAddSubgroup_iff T _).mp x.2
      rw [← hc, hT, hkill, smul_zero] at hxf
      apply Subtype.ext
      rw [← hc, ← hxf]; rfl
    rw [hbot, AddSubgroup.card_bot]

end FunctionFieldLFunctionRoots
end G
end PadicSections
