import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumUnramified

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B IntermediateField

theorem inertia_fixes_unramified_normal {K0 F AA : Type} [Field K0] [Field F] [Algebra K0 F] [Field AA]
    [Algebra F AA] (S' : Set (HPlace K0 F)) (E0 M : IntermediateField F AA) (h : E0 ≤ M)
    [Normal F E0] (hu : twUnramOff K0 F AA S' E0) (W : ValuationSubring M)
    (hWk : ∀ c : K0, algebraMap F M (algebraMap K0 F c) ∈ W) (hnot : ¬ twOverSet K0 F S' M W)
    (σ : M ≃ₐ[F] M) (hσ : σ ∈ galoisInertiaSet F M W) :
    ∀ x : E0, σ (inclusion h x) = inclusion h x := by
  let _ : Algebra E0 M := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F E0 M := IsScalarTower.of_algebraMap_eq (fun x => ((inclusion h).commutes x).symm)
  let τ : E0 ≃ₐ[F] E0 := σ.restrictNormal E0
  have hτc : ∀ a : E0, inclusion h (τ a) = σ (inclusion h a) :=
    fun a => AlgEquiv.restrictNormal_commutes σ E0 a
  let W0 : ValuationSubring E0 := W.comap (inclusion h).toRingHom
  have hτ1 : τ = 1 := by
    by_cases hW0 : W0 = ⊤
    · refine AlgEquiv.ext fun e => ?_
      show τ e = e
      by_contra hne
      have hd : τ e - e ≠ 0 := sub_ne_zero.2 hne
      have hmem : (τ e - e)⁻¹ ∈ W0 := by rw [hW0]; trivial
      have he : e ∈ W0 := by rw [hW0]; trivial
      have hv : W.valuation (σ (inclusion h e) - inclusion h e) < 1 := hσ.2 _ he
      rw [← hτc] at hv
      have hv' : W.valuation ((inclusion h).toRingHom (τ e - e)) < 1 := by
        rw [map_sub]; exact hv
      rw [← valuation_comap_lt_one_iff₉] at hv'
      rcases (valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem W0 _).1 hv' with h' | h'
      · exact hd h'
      · exact h'.2 hmem
    · have hk : ∀ c : K0, algebraMap F E0 (algebraMap K0 F c) ∈ W0 := by
        intro c
        show inclusion h _ ∈ W
        rw [AlgHom.commutes]; exact hWk c
      have hnS : ¬ twOverSet K0 F S' E0 W0 := by
        rintro ⟨V, hV, hVeq⟩
        apply hnot
        refine ⟨V, hV, ?_⟩
        rw [← hVeq]
        ext a
        simp only [ValuationSubring.mem_comap]
        show algebraMap F M a ∈ W ↔ inclusion h (algebraMap F E0 a) ∈ W
        rw [AlgHom.commutes]
      have hin : τ ∈ galoisInertiaSet F E0 W0 := by
        refine ⟨fun a => ?_, fun a ha => ?_⟩
        · show inclusion h (τ a) ∈ W ↔ inclusion h a ∈ W
          rw [hτc]; exact hσ.1 _
        · rw [valuation_comap_lt_one_iff₉, map_sub]
          show W.valuation (inclusion h (τ a) - inclusion h a) < 1
          rw [hτc]
          exact hσ.2 _ ha
      have := hu W0 hW0 hk hnS
      rw [this] at hin
      exact hin
  intro x
  rw [← hτc, hτ1]
  rfl

end G
end PadicSections
