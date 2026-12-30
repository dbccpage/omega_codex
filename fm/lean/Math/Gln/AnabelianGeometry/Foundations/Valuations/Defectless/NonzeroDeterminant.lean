import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

theorem exists_points_det_ne_zero {Ω X : Type} [Field Ω] {N : ℕ} (P : X → Prop) (vec : X → Fin N → Ω)
    (hz : ∀ d : Fin N → Ω, (∀ p, P p → ∑ k, d k * vec p k = 0) → d = 0) :
    ∃ p : Fin N → X, (∀ j, P (p j)) ∧ (Matrix.of fun k j => vec (p j) k).det ≠ 0 := by
  let S : Set (Fin N → Ω) := vec '' {p | P p}
  have hspan : Submodule.span Ω S = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    apply hφ
    let d : Fin N → Ω := fun k => φ (fun j => if k = j then 1 else 0)
    have hφv : ∀ v : Fin N → Ω, φ v = ∑ k, d k * v k := by
      intro v
      rw [φ.pi_apply_eq_sum_univ v]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]
    have hd : d = 0 := by
      apply hz
      intro p hp
      have hm : φ (vec p) ∈ (Submodule.span Ω S).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨p, hp, rfl⟩)
      rw [← hφv]; exact (Submodule.mem_bot Ω).1 (hφS ▸ hm)
    refine LinearMap.ext fun v => ?_
    rw [hφv, hd]; simp
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent Ω S
  have hB : ⊤ ≤ Submodule.span Ω (Set.range ((↑) : B → Fin N → Ω)) := by
    rw [Subtype.range_coe, hBspan, hspan]
  let E := Module.Basis.mk hBli hB
  letI : Fintype B := FiniteDimensional.fintypeBasisIndex E
  have hcard : Fintype.card B = N := by
    rw [← Module.finrank_eq_card_basis E, Module.finrank_fin_fun]
  let σ : Fin N ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ j, ∃ p, P p ∧ vec p = (σ j : Fin N → Ω) := fun j => hBS (σ j).2
  let p : Fin N → X := fun j => Classical.choose (hmem j)
  have hp : ∀ j, P (p j) ∧ vec (p j) = (σ j : Fin N → Ω) := fun j => Classical.choose_spec (hmem j)
  refine ⟨p, fun j => (hp j).1, ?_⟩
  have hli : LinearIndependent Ω (fun j => Matrix.transpose (Matrix.of fun k j => vec (p j) k) j) := by
    have e : (fun j => Matrix.transpose (Matrix.of fun k j => vec (p j) k) j) = fun j => ((σ j : B) : Fin N → Ω) := by
      funext j; exact (hp j).2
    rw [e]; exact hBli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hli)).ne_zero

end PadicSections.G.LocalCurveModels
