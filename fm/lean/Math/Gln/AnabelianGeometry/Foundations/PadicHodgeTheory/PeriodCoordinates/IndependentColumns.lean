import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

theorem exists_linearIndependent_columns {𝕜 ι : Type} [Field 𝕜] (n : ℕ) (v : Fin n → ι → 𝕜) (hv : LinearIndependent 𝕜 v) :
    ∃ q : Fin n → ι, LinearIndependent 𝕜 (fun i j => v j (q i)) := by
  let col : ι → (Fin n → 𝕜) := fun q j => v j q
  have hspan : Submodule.span 𝕜 (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    apply hf0
    have hfcol : ∀ q, f (col q) = 0 := fun q => by
      have h1 : f (col q) ∈ (Submodule.span 𝕜 (Set.range col)).map f :=
        ⟨col q, Submodule.subset_span ⟨q, rfl⟩, rfl⟩
      rw [hf] at h1
      exact (Submodule.mem_bot 𝕜).1 h1
    have hfs : ∀ (x : Fin n → 𝕜), f x = ∑ j, x j * f (Pi.single j 1) := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (Pi.single j (x j) : Fin n → 𝕜) = x j • Pi.single j 1 by ext i; simp [Pi.single_apply], map_smul, smul_eq_mul]
    have ha : ∀ j, f (Pi.single j 1) = 0 := by
      refine Fintype.linearIndependent_iff.1 hv (fun j => f (Pi.single j 1)) ?_
      funext q
      have := hfcol q
      rw [hfs] at this
      simpa [col, mul_comm] using this
    exact LinearMap.ext fun x => by rw [hfs x, LinearMap.zero_apply]; simp [ha]
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent 𝕜 (Set.range col)
  have hbtop : Submodule.span 𝕜 (Set.range ((↑) : b → Fin n → 𝕜)) = ⊤ := by
    rw [Subtype.range_coe, hbspan, hspan]
  let B : Module.Basis b 𝕜 (Fin n → 𝕜) := Module.Basis.mk hbli (by rw [hbtop])
  have hfin : Finite b := Module.Finite.finite_basis B
  have := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hq : ∀ i, ∃ q, col q = (e i).1 := fun i => hbsub (e i).2
  refine ⟨fun i => (hq i).choose, ?_⟩
  have h2 : (fun i j => v j (hq i).choose) = fun i => ((e i).1 : Fin n → 𝕜) := by
    funext i
    exact (hq i).choose_spec
  rw [h2]
  exact hbli.comp e e.injective
end PadicSections.G.LocalCurveModels
