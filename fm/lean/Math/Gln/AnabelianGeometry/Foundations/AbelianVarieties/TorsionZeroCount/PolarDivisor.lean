import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.DivisionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace DivisorPositivity

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ}

theorem exists_basePointFree_family_zero_eq (hS0a : S0a) (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : 2 ≤ n) {A : T.M} (hA : T.IsFixedOverSubfield (k0 K k Ω) A) {f : T.M → Ω}
    (hf : f ∈ T.Sec (k0 K k Ω) n A) :
    ∃ (N : ℕ) (ψ : Fin (N + 1) → T.M → Ω), ZarhinThetaJacobians.IsBasePointFreeFamily k T n A ψ ∧ ψ 0 = f := by
  set L := k0 K k Ω
  have hL : IsAlgClosedFiniteTrdeg L := (c0_of p K k Ω hp hU).1
  obtain ⟨Nc, hNc⟩ := hT.o13
  haveI hmf := (hNc L n A hL hA hn).1
  obtain ⟨N, s, hs⟩ := Module.Finite.exists_fin (R := L) (M := Submodule.span L (T.Sec L n A))
  obtain ⟨d0, d1, d2⟩ := hS0d p K k Ω hp hU h T hT L hL n A hn hA
  have hsub : ∀ g ∈ Submodule.span L (T.Sec L n A), g ∈ T.Sec L n A := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact hg
    | zero => exact d0
    | add g g' _ _ ih ih' => exact d1 g g' ih ih'
    | smul a g _ ih =>
      have := d2 a a.2 g ih
      convert this using 1
      skip
  refine ⟨N, Fin.cons f (fun i => ((s i : Submodule.span L (T.Sec L n A)) : T.M → Ω)), ⟨hn, hA, ?_, ?_⟩, rfl⟩
  · intro i
    refine Fin.cases hf (fun i => hsub _ (s i).2) i
  · intro X
    by_contra hne
    push_neg at hne
    obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT L hL
    obtain ⟨B, hBf, hBs, hBnz⟩ := c4 n A {X} hn hA
    have hDn := (hS0a p K k Ω hp hU h T hT L hL).1 n B hn hBf
    rw [hBs] at hDn
    let ev : Submodule.span L (T.Sec L n A) →ₗ[L] Ω :=
      { toFun := fun g => (g : T.M → Ω) X
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : Set.range s ⊆ (LinearMap.ker ev : Set _) := by
      rintro _ ⟨i, rfl⟩
      have := hne i.succ
      simpa [ev] using this
    have hall : Submodule.span L (Set.range s) ≤ LinearMap.ker ev := Submodule.span_le.2 hker
    rw [hs] at hall
    have hy := hall (Submodule.mem_top (x := (⟨T.ThetaTranslateProduct B, Submodule.subset_span hDn⟩ :
      Submodule.span L (T.Sec L n A))))
    exact hBnz X (Finset.mem_singleton_self X) hy

theorem nonneg_of {F : Type} [Field F] (V : ValuationSubring F) {u : F} (hu : V.valuation u < 1)
    (hu0 : V.valuation u ≠ 0) {d : ℤ} (h : (1 : _) ≤ V.valuation u ^ (-d)) : 0 ≤ d := by
  by_contra hd
  push_neg at hd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -d = (m + 1 : ℕ) := ⟨(-d - 1).toNat, by omega⟩
  rw [hm, zpow_natCast] at h
  exact absurd h (not_le.2 (pow_lt_one₀ zero_le' hu (by omega)))

theorem pos_of {F : Type} [Field F] (V : ValuationSubring F) {u a : F} (hu : V.valuation u < 1)
    {d : ℤ} (h : V.valuation a ≤ V.valuation u ^ (-d)) (ha : 1 < V.valuation a) : 1 ≤ d := by
  by_contra hd
  push_neg at hd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -d = (m : ℕ) := ⟨(-d).toNat, by omega⟩
  rw [hm, zpow_natCast] at h
  exact absurd (h.trans (pow_le_one₀ zero_le' hu.le)) (not_le.2 ha)

end DivisorPositivity

end PadicSections.G.Mv
