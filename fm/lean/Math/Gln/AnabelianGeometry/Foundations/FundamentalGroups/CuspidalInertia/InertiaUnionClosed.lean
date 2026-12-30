import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.KrullHausdorff

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem orbit_closed (hb : twBase k L A l) (N₀ : Subgroup (towerGaloisGroup₂ k L A l S))
    (hN₀n : N₀.Normal) (V : HPlace k L) :
    IsClosed {τ : towerGaloisGroup₂ k L A l S | ∃ W : towerPlace k L A l S,
      W.1.comap (algebraMap L (twT k L A l S)) = V.1 ∧ twOverSet k L S _ W.1 ∧
        ¬ twStab W ≤ N₀ ∧ τ ∈ twStab W} := by
  by_cases hne : ∃ W₀ : towerPlace k L A l S, W₀.1.comap (algebraMap L (twT k L A l S)) = V.1 ∧
      twOverSet k L S _ W₀.1 ∧ ¬ twStab W₀ ≤ N₀
  · obtain ⟨W₀, h1, h2, h3⟩ := hne
    have : IsAlgClosed k := hb.1
    obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hb.2.2.2.2.1 hb.2.2.2.2.2
    obtain ⟨⟨si, hsi, -⟩, hgen⟩ := canonical_inertia_generators k L A l S hb z hz W₀
    have hcl0 : IsClosed (twStab W₀ : Set (towerGaloisGroup₂ k L A l S)) := by
      rw [hgen si hsi]; exact Subgroup.isClosed_topologicalClosure _
    obtain ⟨_, hcpt, _, _⟩ := galois_towerGroup_isProL k L A l S hb
    have : T2Space (towerGaloisGroup₂ k L A l S) := t2Space_tower_galois_group k L A l S hb.2.2.2.1
    have heq : {τ : towerGaloisGroup₂ k L A l S | ∃ W : towerPlace k L A l S,
        W.1.comap (algebraMap L (twT k L A l S)) = V.1 ∧ twOverSet k L S _ W.1 ∧
          ¬ twStab W ≤ N₀ ∧ τ ∈ twStab W} =
        (fun p : towerGaloisGroup₂ k L A l S × towerGaloisGroup₂ k L A l S => p.1 * p.2 * p.1⁻¹) ''
          (Set.univ ×ˢ (twStab W₀ : Set (towerGaloisGroup₂ k L A l S))) := by
      ext τ
      constructor
      · rintro ⟨W, hW1, _, _, hτ⟩
        obtain ⟨σ, hσ⟩ := towerTransitiveOnPlaces_holds k L A l S hb W₀ W (by rw [h1, hW1])
        have hWe : W = ptCuspA_act σ W₀ := Subtype.ext (by ext a; exact hσ a)
        rw [hWe] at hτ
        refine ⟨(σ, σ⁻¹ * τ * σ), ⟨trivial, ptCuspA_stab_act_inv σ τ W₀ hτ⟩, ?_⟩
        show σ * (σ⁻¹ * τ * σ) * σ⁻¹ = τ
        group
      · rintro ⟨⟨σ, ρ⟩, ⟨-, hρ⟩, rfl⟩
        refine ⟨ptCuspA_act σ W₀, ?_, (ptCuspA_overS_act σ W₀).2 h2, ?_,
          ptCuspA_stab_act σ ρ W₀ hρ⟩
        · ext x
          show σ.symm (algebraMap L _ x) ∈ W₀.1 ↔ x ∈ V.1
          rw [AlgEquiv.commutes, ← h1]
          exact Iff.rfl
        · intro hle
          apply h3
          intro ρ' hρ'
          have h4 := hN₀n.conj_mem _ (hle (ptCuspA_stab_act σ ρ' W₀ hρ')) σ⁻¹
          have e : σ⁻¹ * (σ * ρ' * σ⁻¹) * σ⁻¹⁻¹ = ρ' := by group
          rwa [e] at h4
    rw [heq]
    exact ((isCompact_univ.prod hcl0.isCompact).image
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)).isClosed
  · convert isClosed_empty
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨W, h1, h2, h3, -⟩
    exact hne ⟨W, h1, h2, h3⟩

theorem inertia_union_outside_closed : InertiaUnionOutsideClosed := by
  intro k L A _ _ _ _ _ l S hb N₀ hN₀n hN₀o
  obtain ⟨F, hF, hle⟩ := exists_finite_twStab_le_of_not_twOverSet hb N₀ hN₀n hN₀o
  have e : {τ : towerGaloisGroup₂ k L A l S | ∃ W : towerPlace k L A l S, twOverSet k L S _ W.1 ∧
      ¬ twStab W ≤ N₀ ∧ τ ∈ twStab W} =
      ⋃ V ∈ F, {τ : towerGaloisGroup₂ k L A l S | ∃ W : towerPlace k L A l S,
        W.1.comap (algebraMap L (twT k L A l S)) = V.1 ∧ twOverSet k L S _ W.1 ∧
          ¬ twStab W ≤ N₀ ∧ τ ∈ twStab W} := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨W, h1, h2, h3⟩
      by_cases hW : twOverSet k L F _ W.1
      · obtain ⟨V, hV, hVe⟩ := hW
        exact ⟨V, hV, W, hVe, h1, h2, h3⟩
      · exact absurd (hle W hW) h2
    · rintro ⟨V, -, W, -, h1, h2, h3⟩
      exact ⟨W, h1, h2, h3⟩
  rw [e]
  exact hF.isClosed_biUnion fun V _ => orbit_closed hb N₀ hN₀n V

theorem cusp_second_half : CuspidalOfKilledByUnramified := cusp_second_half_of_inertia_union_closed inertia_union_outside_closed

end G
end PadicSections

end
