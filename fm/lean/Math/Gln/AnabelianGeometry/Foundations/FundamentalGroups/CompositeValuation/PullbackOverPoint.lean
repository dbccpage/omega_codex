import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.Conjugation

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem valuation_lt_one_iff_mem_and_inv_notMem₇ {L : Type} [Field L] (A : ValuationSubring L) {z : L} (hz : z ≠ 0) :
    A.valuation z < 1 ↔ z ∈ A ∧ z⁻¹ ∉ A := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < A.valuation z := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
  rw [inv_le_one₀ h0]
  constructor
  · intro h; exact ⟨h.le, fun h' => absurd h (not_lt.2 h')⟩
  · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (fun he => h2 he.ge)

theorem one_lt_valuation_iff_notMem₂ {L : Type} [Field L] (A : ValuationSubring L) (z : L) :
    1 < A.valuation z ↔ z ∉ A := by
  rw [← ValuationSubring.valuation_le_one_iff, not_le]

theorem twOverSet_comap_of_fixed_point (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (gt : k' ≃+* k') (hT : FixesLineCoordinate l a ph)
    (hc : ∀ c, ph (cM l a c) = cM l a (gt c)) (hfix : ∀ i, Option.map gt (a i) = a i)
    (W : ValuationSubring (MarkedLineTower l a)) (hW : twOverSet k' (RatFunc k') (ptS a) _ W) :
    twOverSet k' (RatFunc k') (ptS a) _ (W.comap ph.toRingHom) := by
  obtain ⟨V, ⟨i, hi⟩, hV⟩ := hW
  have hmem : ∀ h : RatFunc k', h ∈ V.1 ↔ algebraMap _ (MarkedLineTower l a) h ∈ W := by
    intro h; rw [← hV]; rfl
  set V' := (W.comap ph.toRingHom).comap (algebraMap (RatFunc k') (MarkedLineTower l a))
  have hmem' : ∀ h : RatFunc k', h ∈ V' ↔ ph (algebraMap _ (MarkedLineTower l a) h) ∈ W := fun h => Iff.rfl
  have hconst : ∀ c : k', algebraMap k' (RatFunc k') c ∈ V' := by
    intro c; rw [hmem']; exact (hmem _).1 (V.2.1 (gt c)) |> fun h => by
      rw [show ph (algebraMap _ (MarkedLineTower l a) (algebraMap k' (RatFunc k') c)) = cM l a (gt c) from hc c]; exact h
  have htop : V' ≠ ⊤ := by
    intro htop
    apply V.2.2
    rw [eq_top_iff]
    intro h _
    have hT' : FixesLineCoordinate l a ph.symm := by
      unfold FixesLineCoordinate at hT ⊢; conv_lhs => rw [← hT]
      simp
    have hc' : ∀ c, ph.symm (cM l a c) = cM l a (gt.symm c) := by
      intro c; apply ph.injective; rw [hc]; simp
    obtain ⟨h', hh'⟩ := exists_aut_algebraMap_ratFunc_eq ph.symm gt.symm hT' hc' h
    have : h' ∈ V' := htop ▸ ValuationSubring.mem_top h'
    rw [hmem', ← hh', RingEquiv.apply_symm_apply] at this
    exact (hmem h).2 this
  refine ⟨⟨V', hconst, htop⟩, ⟨i, ?_⟩, rfl⟩
  have hX : ph (algebraMap _ (MarkedLineTower l a) RatFunc.X) = algebraMap _ (MarkedLineTower l a) RatFunc.X := hT
  unfold OverPt at hi ⊢
  cases hai : a i with
  | none =>
    rw [hai] at hi
    show 1 < V'.valuation RatFunc.X
    rw [one_lt_valuation_iff_notMem₂, hmem', hX, ← hmem, ← one_lt_valuation_iff_notMem₂]; exact hi
  | some c =>
    rw [hai] at hi
    have hgc : gt c = c := by have := hfix i; rw [hai] at this; simpa using this
    have hne : RatFunc.X - algebraMap k' (RatFunc k') c ≠ 0 := by
      intro h0
      have : algebraMap (Polynomial k') (RatFunc k') (Polynomial.X - Polynomial.C c) = 0 := by
        simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0
      exact Polynomial.X_sub_C_ne_zero c ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 this)
    have hph : ph (algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c)) =
        algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c) := by
      rw [map_sub, map_sub, hX, show ph (algebraMap _ (MarkedLineTower l a) (algebraMap k' (RatFunc k') c)) = cM l a (gt c)
        from hc c, hgc]; rfl
    have hph' : ph (algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c)⁻¹) =
        algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c)⁻¹ := by
      rw [map_inv₀, map_inv₀, hph]
    show V'.valuation _ < 1
    rw [valuation_lt_one_iff_mem_and_inv_notMem₇ _ hne, hmem', hmem', hph, hph', ← hmem, ← hmem, ← valuation_lt_one_iff_mem_and_inv_notMem₇ _ hne]
    exact hi

end HR
end G
end PadicSections
