import Mathlib

noncomputable section

open Classical Matrix

namespace PadicSections.G.NonvanishingDeterminant

theorem exists_det_ne_zero {F V : Type} [Field F] {d : ℕ} (φ : Fin d → V → F)
    (hli : LinearIndependent F φ) : ∃ α : Fin d → V, (Matrix.of fun i j => φ i (α j)).det ≠ 0 := by
  let w : V → Fin d → F := fun v i => φ i v
  have htop : Submodule.span F (Set.range w) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hf0
    let c : Fin d → F := fun i => f (Pi.single i 1)
    have hf : ∀ x : Fin d → F, f x = ∑ i, c i * x i := by
      intro x
      conv_lhs => rw [show x = ∑ i, x i • (Pi.single i (1 : F) : Fin d → F) by
        funext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, c, mul_comm]
    have hc : ∑ i, c i • φ i = 0 := by
      funext v
      have := hle (Submodule.subset_span ⟨v, rfl⟩)
      rw [LinearMap.mem_ker, hf] at this
      simpa [Finset.sum_apply, w] using this
    have hc0 : c = 0 := by
      have := (Fintype.linearIndependent_iff.1 hli) c hc
      funext i; exact this i
    ext x
    simpa [c] using congrFun hc0 x
  obtain ⟨b, hbs, hbsp, hbli⟩ := exists_linearIndependent F (Set.range w)
  rw [htop] at hbsp
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbsp])
  haveI : Finite b := Module.Finite.finite_basis B
  haveI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = d := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ j, ((e j : b) : Fin d → F) ∈ Set.range w := fun j => hbs (e j).2
  choose α hα using hmem
  refine ⟨α, ?_⟩
  have hli2 : LinearIndependent F (fun j => (Matrix.of fun i j => φ i (α j))ᵀ j) := by
    have h1 : (fun j => (Matrix.of fun i j => φ i (α j))ᵀ j) = fun j => ((e j : b) : Fin d → F) := by
      funext j
      rw [← hα j]
      rfl
    rw [h1]
    exact hbli.comp e e.injective
  have hu := (Matrix.linearIndependent_cols_iff_isUnit).1 hli2
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end PadicSections.G.NonvanishingDeterminant
