import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.AutomorphismRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.ConstantCurveClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.AdjoinAutomorphismExtensionality

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial IntermediateField

theorem valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem {X : Type} [Field X] (V : ValuationSubring X) (x : X) :
    V.valuation x < 1 ↔ x = 0 ∨ (x ∈ V ∧ x⁻¹ ∉ V) := by
  by_cases hx : x = 0
  · simp [hx]
  · have h0 : 0 < V.valuation x := by
      rw [zero_lt_iff]; exact (_root_.map_ne_zero _).2 hx
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0]
    simp only [hx, false_or, not_le]
    constructor
    · intro h; exact ⟨h.le, h⟩
    · intro h; exact h.2

theorem valuation_comap_lt_one_iff₉ {X Y : Type} [Field X] [Field Y] (f : X →+* Y) (W : ValuationSubring Y)
    (x : X) : (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem, valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero]

theorem unramifiedOff_adjoin_range_embedding {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA]
    [Algebra F AA] [Algebra L AA] [IsScalarTower L F AA]
    (hagree : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (S : Set (HPlace k L)) (E : IntermediateField L A) [FiniteDimensional L E] [IsGalois L E]
    (hE : twUnramOff k L A S E) (ιa : E →ₐ[L] AA) :
    twUnramOff A F AA (ConstantPlacesOver k L A F S) (adjoin F (Set.range ιa)) := by
  let K : IntermediateField F AA := adjoin F (Set.range ιa)
  intro W hWtop hWA hnot
  ext σ
  constructor
  swap
  · rintro rfl
    exact ⟨fun a => Iff.rfl, fun a _ => by simp⟩
  intro hσ
  rw [Set.mem_singleton_iff]
  obtain ⟨τ, hτ⟩ := exists_restrict_adjoin_range_of_normal ιa σ
  let inrMatrix : E →+* K := (ιa : E →+* AA).codRestrict K (fun e => subset_adjoin F _ ⟨e, rfl⟩)
  have hσι : ∀ e, σ (inrMatrix e) = inrMatrix (τ e) := fun e => Subtype.ext (hτ e)
  let W0 : ValuationSubring E := W.comap inrMatrix
  have hτ1 : τ = 1 := by
    by_cases hW0 : W0 = ⊤
    · refine AlgEquiv.ext fun e => ?_
      show τ e = e
      by_contra hne
      have hd : τ e - e ≠ 0 := sub_ne_zero.2 hne
      have hmem : (τ e - e)⁻¹ ∈ W0 := by rw [hW0]; trivial
      have he : e ∈ W0 := by rw [hW0]; trivial
      have hv : W.valuation (σ (inrMatrix e) - inrMatrix e) < 1 := hσ.2 _ he
      rw [hσι, ← map_sub, ← valuation_comap_lt_one_iff₉] at hv
      rcases (valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem W0 _).1 hv with h | h
      · exact hd h
      · exact h.2 hmem
    · have hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W0 := by
        intro c
        show inrMatrix _ ∈ W
        have : inrMatrix (algebraMap L E (algebraMap k L c)) =
            algebraMap F K (algebraMap A F (algebraMap k A c)) := by
          apply Subtype.ext
          show ιa _ = algebraMap F AA _
          rw [AlgHom.commutes, hagree, IsScalarTower.algebraMap_apply L F AA]
        rw [this]; exact hWA _
      have hcomp : ∀ a : L, algebraMap F K (algebraMap L F a) = inrMatrix (algebraMap L E a) := by
        intro a
        apply Subtype.ext
        show algebraMap F AA (algebraMap L F a) = ιa (algebraMap L E a)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L F AA]
      have hnS : ¬ twOverSet k L S E W0 := by
        rintro ⟨V, hV, hVeq⟩
        apply hnot
        have hPL : (W.comap (algebraMap F K)).comap (algebraMap L F) = V.1 := by
          rw [← hVeq]
          ext a
          simp only [ValuationSubring.mem_comap]
          rw [hcomp]
          exact Iff.rfl
        have hPtop : W.comap (algebraMap F K) ≠ ⊤ := by
          intro h
          apply V.2.2
          rw [← hPL, h]
          ext; simp
        exact ⟨⟨W.comap (algebraMap F K), fun c => hWA c, hPtop⟩, ⟨V, hV, hPL⟩, rfl⟩
      have hin : τ ∈ galoisInertiaSet L E W0 := by
        refine ⟨fun a => ?_, fun a ha => ?_⟩
        · show inrMatrix (τ a) ∈ W ↔ inrMatrix a ∈ W
          rw [← hσι]; exact hσ.1 _
        · rw [valuation_comap_lt_one_iff₉, map_sub, ← hσι]
          exact hσ.2 _ ha
      have := hE W0 hW0 hk hnS
      rw [this] at hin
      exact hin
  refine adjoin_algEquiv_eq_one_of_fixes _ σ ?_
  rintro _ ⟨e, rfl⟩
  have := hσι e
  rw [hτ1] at this
  exact this

end G
end PadicSections
