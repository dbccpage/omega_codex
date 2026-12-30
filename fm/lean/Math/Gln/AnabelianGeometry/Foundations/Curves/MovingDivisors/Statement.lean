import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.NonconstantReduction
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.FiniteFibres
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

def GoodPairMovingLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (T : Set M.SpecialFibrePlace), T.Finite →
  ∀ (Q Q' : HPlace Ω F) (w w' : M.SpecialFibrePlace), M.Gd w → M.Gd w' → M.PlaceReducesTo₂ Q w → M.PlaceReducesTo₂ Q' w' → w.1 = w'.1 →
    df Q Q' ∈ AddSubgroup.closure {x | ∃ (R R' : HPlace Ω F) (v v' : M.SpecialFibrePlace), v ∉ T ∧ v' ∉ T ∧ M.Gd v ∧ M.Gd v' ∧
      M.PlaceReducesTo₂ R v ∧ M.PlaceReducesTo₂ R' v' ∧ v.1 = v'.1 ∧ (w = w' → v = v') ∧ x = df R R'}

theorem movingDivisors_of_goodPairMovingLemma (h7 : M7) (hMv : GoodPairMovingLemma) : M8 := by
  intro l _ Ω κ F _ _ _ _ b M M' hR
  have hg : ∀ i, ∃ i', M'.V i' = M.V i := fun i => hR ⟨i, rfl⟩
  choose g hg using hg
  have hcm : ∀ i, (M.V i).comap (AlgHom.id Ω F).toRingHom = M'.V (g i) := fun i => by
    rw [valuationSubring_comap_algHom_id, hg i]
  have hev : ∀ i, ∃ q' : M'.Fb (g i) →ₐ[κ] M.Fb i, ∀ᶠ W in cofinite, ∃ W', W.1.comap q'.toRingHom = W'.1 ∧
      M.Gd ⟨i, W⟩ ∧ M'.Gd ⟨g i, W'⟩ ∧ ∀ Q Q', M.PlaceReducesTo₂ Q ⟨i, W⟩ → Q.1.comap (AlgHom.id Ω F).toRingHom = Q'.1 →
        M'.PlaceReducesTo₂ Q' ⟨g i, W'⟩ := fun i => by
    obtain ⟨q', -, h⟩ := (h7 l Ω κ F b M F M' (AlgHom.id Ω F) i).2 (g i) (hcm i)
    exact ⟨q', h⟩
  choose q' hq' using hev
  set T : Set M.SpecialFibrePlace := {w | ¬ ∃ W', w.2.1.comap (q' w.1).toRingHom = W'.1 ∧ M.Gd w ∧ M'.Gd ⟨g w.1, W'⟩ ∧
      ∀ Q Q', M.PlaceReducesTo₂ Q w → Q.1.comap (AlgHom.id Ω F).toRingHom = Q'.1 → M'.PlaceReducesTo₂ Q' ⟨g w.1, W'⟩} with hT
  have hTf : T.Finite := LtL_A_sig M (fun i W => ¬ ∃ W', W.1.comap (q' i).toRingHom = W'.1 ∧ M.Gd ⟨i, W⟩ ∧
      M'.Gd ⟨g i, W'⟩ ∧ ∀ Q Q', M.PlaceReducesTo₂ Q ⟨i, W⟩ → Q.1.comap (AlgHom.id Ω F).toRingHom = Q'.1 →
        M'.PlaceReducesTo₂ Q' ⟨g i, W'⟩) fun i => Filter.eventually_cofinite.1 (hq' i)
  have hgood : ∀ v : M.SpecialFibrePlace, v ∉ T → ∃ W' : HPlace κ (M'.Fb (g v.1)), M'.Gd ⟨g v.1, W'⟩ ∧
      ∀ R, M.PlaceReducesTo₂ R v → M'.PlaceReducesTo₂ R ⟨g v.1, W'⟩ := by
    intro v hv
    have hv' : ∃ W', v.2.1.comap (q' v.1).toRingHom = W'.1 ∧ M.Gd v ∧ M'.Gd ⟨g v.1, W'⟩ ∧
      ∀ Q Q', M.PlaceReducesTo₂ Q v → Q.1.comap (AlgHom.id Ω F).toRingHom = Q'.1 → M'.PlaceReducesTo₂ Q' ⟨g v.1, W'⟩ := by
      by_contra h; exact hv h
    obtain ⟨W', -, -, hgd, hov⟩ := hv'
    exact ⟨W', hgd, fun R hR => hov R R hR (valuationSubring_comap_algHom_id R.1)⟩
  refine ⟨?_, ?_⟩
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨Q, Q', w, hw, hQ, hQ', rfl⟩
    refine (AddSubgroup.closure_le _).2 ?_ (hMv l Ω κ F b M T hTf Q Q' w w hw hw hQ hQ' rfl)
    rintro y ⟨R, R', v, v', hv, -, -, -, hR, hR', -, hvv, rfl⟩
    obtain rfl := hvv rfl
    obtain ⟨W', hgd, hov⟩ := hgood v hv
    exact AddSubgroup.subset_closure ⟨R, R', ⟨g v.1, W'⟩, hgd, hov R hR, hov R' hR', rfl⟩
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨Q, Q', w, w', hw, hw', hQ, hQ', he, rfl⟩
    refine (AddSubgroup.closure_le _).2 ?_ (hMv l Ω κ F b M T hTf Q Q' w w' hw hw' hQ hQ' he)
    rintro y ⟨R, R', v, v', hv, hv', -, -, hR, hR', hvv, -, rfl⟩
    obtain ⟨W', hgd, hov⟩ := hgood v hv
    obtain ⟨W2, hgd2, hov2⟩ := hgood v' hv'
    obtain ⟨i, V1⟩ := v
    obtain ⟨i2, V2⟩ := v'
    obtain rfl : i = i2 := hvv
    exact AddSubgroup.subset_closure ⟨R, R', ⟨g i, W'⟩, ⟨g i, W2⟩, hgd, hgd2, hov R hR, hov2 R' hR', rfl, rfl⟩

end PadicSections.G.LocalCurveModels
