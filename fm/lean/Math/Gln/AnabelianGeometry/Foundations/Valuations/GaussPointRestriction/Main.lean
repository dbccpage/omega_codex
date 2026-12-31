import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointRestriction.FiniteFibresOfPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointRestriction.RestrictionIsGaussPoint
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointRestriction.ResidueMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

theorem restrictionAlmostAllDiscs_holds (h1 : M1) (h2 : M2) (h3 : M3) : RestrictionAlmostAllDiscs := by
  intro l _ Ω κ F _ _ _ _ b M F' _ _ M' q i i' hV q' hq'
  have : IsAlgClosed κ := b.ok.1.2.1
  have hk' : IsFunField κ (M'.Fb i') := (M'.rd i').1
  have hk : IsFunField κ (M.Fb i) := (M.rd i).1
  have hnt : ∀ W : HPlace κ (M.Fb i), W.1.comap q'.toRingHom ≠ ⊤ := place_comap_ne_top₂ hk' hk q'
  let cm : HPlace κ (M.Fb i) → HPlace κ (M'.Fb i') := fun W => ModelPlaceValues.cmp W q' (hnt W)
  set f1 : F := q M'.t with hf1
  let PS : Set (HPlace Ω F) := {P | f1 ∉ P.1} ∪ {P | f1⁻¹ ∉ P.1}
  have hPS : PS.Finite := (APEv.pole_fin M.ff.1 f1).union (APEv.pole_fin M.ff.1 f1⁻¹)
  have hS1 := finite_bad_or_under_finite_places h2 h3 M PS hPS
  have hE1 : {W : HPlace κ (M.Fb i) | (⟨i, W⟩ : M.SpecialFibrePlace) ∈ {w : M.SpecialFibrePlace | ¬ M.Gd w ∨ ∃ Q ∈ PS, M.PlaceReducesTo₂ Q w}}.Finite :=
    hS1.preimage sigma_mk_injective.injOn
  have hB' : {W' : HPlace κ (M'.Fb i') | (⟨i', W'⟩ : M'.SpecialFibrePlace) ∈ {w' : M'.SpecialFibrePlace | ¬ M'.Gd w'}}.Finite :=
    (h3 l Ω κ F' b M').1.preimage sigma_mk_injective.injOn
  have hE2 : {W : HPlace κ (M.Fb i) | ¬ M'.Gd ⟨i', cm W⟩}.Finite := by
    refine (hB'.biUnion fun W' _ => finite_places_comap_eq hk q' W').subset fun W hW => ?_
    exact Set.mem_biUnion (x := cm W) hW rfl
  refine Filter.eventually_cofinite.2 ((hE1.union hE2).subset fun W hW => ?_)
  by_contra hW2
  apply hW
  have hn1 : (⟨i, W⟩ : M.SpecialFibrePlace) ∉ {w : M.SpecialFibrePlace | ¬ M.Gd w ∨ ∃ Q ∈ PS, M.PlaceReducesTo₂ Q w} := fun h => hW2 (Or.inl h)
  have hgd' : M'.Gd ⟨i', cm W⟩ := by
    by_contra h; exact hW2 (Or.inr h)
  have hgd : M.Gd ⟨i, W⟩ := by
    by_contra h; exact hn1 (Or.inl h)
  refine ⟨cm W, rfl, hgd, hgd', fun Q Q' hQ hQQ' => ?_⟩
  intro a ha
  have hu' : M'.ch ⟨i', cm W⟩ = M'.t ∨ M'.ch ⟨i', cm W⟩ = M'.t⁻¹ := by
    unfold GaussModel.ch
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨hNm, hP⟩ := ((h1 l Ω κ F' b M' _ hu').1 a).1 ha
  have hqa_all : ∀ Q'', M.PlaceReducesTo₂ Q'' ⟨i, W⟩ → q a ∈ Q''.1 := by
    intro Q'' hQ''
    have hnp : Q'' ∉ PS := fun h => hn1 (Or.inr ⟨Q'', h, hQ''⟩)
    have hf : f1 ∈ Q''.1 ∧ f1⁻¹ ∈ Q''.1 := by
      refine ⟨?_, ?_⟩
      · by_contra h; exact hnp (Or.inl h)
      · by_contra h; exact hnp (Or.inr h)
    have hqu : q (M'.ch ⟨i', cm W⟩) ∈ Q''.1 := by
      rcases hu' with h | h <;> rw [h]
      · exact hf.1
      · rw [map_inv₀]; exact hf.2
    by_cases ht : Q''.1.comap q.toRingHom = ⊤
    · have : a ∈ Q''.1.comap q.toRingHom := ht ▸ ValuationSubring.mem_top a
      exact this
    · exact hP (ModelPlaceValues.cmp Q'' q ht) hqu
  have hqaV : q a ∈ M.V i := by
    have : a ∈ M'.V i' := hNm i'
    rw [← hV] at this; exact this
  obtain ⟨c, hc1, hc2⟩ := ((h2 l Ω κ F b M).2.2 ⟨i, W⟩).2.2 (q a) hqa_all
    (fun w' hs => by rw [hgd.1 w' hs]; exact hqaV)
  obtain ⟨c', hvQ, hrc⟩ := hc2 Q hQ
  refine ⟨c', (ModelPlaceValues.val_comap q hQQ'.symm).1 hvQ, ?_⟩
  show Val (cm W) (M'.red i' a) (b.r c')
  refine (ModelPlaceValues.val_comap q' (R := W) (Q := cm W) rfl).1 ?_
  rw [← hq' a, hrc]
  exact hc1 ⟨i, W⟩ ((h2 l Ω κ F b M).1.refl _)

theorem gaussPointRestriction_holds (h1 : M1) (h2 : M2) (h3 : M3) : M7 :=
  gaussPointRestriction_of_clauses restrictionIsGaussPoint_holds restrictionResidueMap_holds (restrictionAlmostAllDiscs_holds h1 h2 h3)

end PadicSections.G.LocalCurveModels
