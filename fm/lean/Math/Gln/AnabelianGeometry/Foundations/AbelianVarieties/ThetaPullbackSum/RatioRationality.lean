import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.ThetaRatioIdentity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FirstSliceRegular

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCubeValues

open ThetaCubeIdentity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem vals (T : ThetaVarietyData K Ω) (y y' x x' a b β : T.M) :
    let X := sevenPointVector T y y' x x' a b β
    T.intLinearCombination (ev 0 + ev 1 + ev 4 + ev 5) X = y + y' + a + b ∧ T.intLinearCombination (ev 0 + ev 6) X = y + β ∧
    T.intLinearCombination (ev 1 + ev 6) X = y' + β ∧ T.intLinearCombination (ev 2 + ev 3 + ev 5) X = x + x' + b ∧
    T.intLinearCombination (ev 2 + ev 4 + ev 6) X = x + a + β ∧ T.intLinearCombination (ev 3 + ev 4 + ev 6) X = x' + a + β ∧
    T.intLinearCombination (ev 2 + ev 3 + ev 4 + ev 5) X = x + x' + a + b ∧ T.intLinearCombination (ev 2 + ev 6) X = x + β ∧
    T.intLinearCombination (ev 3 + ev 6) X = x' + β ∧ T.intLinearCombination (ev 0 + ev 1 + ev 5) X = y + y' + b ∧
    T.intLinearCombination (ev 0 + ev 4 + ev 6) X = y + a + β ∧ T.intLinearCombination (ev 1 + ev 4 + ev 6) X = y' + a + β := by
  intro X
  simp only [ThetaZeroSpecialisation.intLinearCombination_add, ThetaZeroSpecialisation.intLinearCombination_single]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem thetaCube_denominator_ne_zero (T : ThetaVarietyData K Ω) (Q : (Fin 7 → ℤ) → Ωˣ) (y y' x x' a b β : T.M)
    (hx : nm T a b β x x' ≠ 0) (hy : dn T a b β y y' ≠ 0) : ThetaCubeIdentity.Gd T Q (sevenPointVector T y y' x x' a b β) ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, v7, v8, v9, v10, v11, v12⟩ := vals T y y' x x' a b β
  unfold nm at hx; unfold dn at hy
  unfold ThetaCubeIdentity.Gd gv
  rw [v7, v8, v9, v10, v11, v12]
  have q : ∀ v, (Q v : Ω) ≠ 0 := fun v => Units.ne_zero _
  simp only [ne_eq, mul_eq_zero, div_eq_zero_iff, not_or] at hx hy ⊢
  exact ⟨⟨⟨⟨⟨⟨hx.1.1, q _⟩, hx.1.2, q _⟩, hx.2, q _⟩, hy.1.1, q _⟩, hy.1.2, q _⟩, hy.2, q _⟩

theorem mem {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {x x' a b β : T.M} (hx : T.IsFixedOverSubfield L x) (hx' : T.IsFixedOverSubfield L x')
    (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b) (hβ : T.IsFixedOverSubfield L β) (hn : nm T a b β x x' ≠ 0)
    (hd : dn T a b β x x' ≠ 0) (y y' : T.M) (hy : dn T a b β y y' ≠ 0) :
    nm T a b β y y' / dn T a b β y y' ∈ L ⊔ T.fl y ⊔ T.fl y' := by
  obtain ⟨Q, hQ, hg⟩ := (hT.o7 7 (sevenPointVector T y y' x x' a b β)).1
  have hS : (⨆ j, T.fl (sevenPointVector T y y' x x' a b β j)) ≤ L ⊔ T.fl y ⊔ T.fl y' := by
    refine iSup_le fun j => ?_
    have fx : ∀ z, T.IsFixedOverSubfield L z → T.fl z ≤ L ⊔ T.fl y ⊔ T.fl y' := fun z hz =>
      (ThetaProductFreezeSecond.fl_le_of_fx_of_Cl hp hU T hT L hL z hz).trans (le_sup_left.trans le_sup_left)
    fin_cases j
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
    · exact fx x hx
    · exact fx x' hx'
    · exact fx a ha
    · exact fx b hb
    · exact fx β hβ
  have hgS : ∀ v, gv T Q (sevenPointVector T y y' x x' a b β) v ∈ L ⊔ T.fl y ⊔ T.fl y' := fun v =>
    hS (by simpa [gv] using hg v)
  have fxadd : ∀ z w, T.IsFixedOverSubfield L z → T.IsFixedOverSubfield L w → T.IsFixedOverSubfield L (z + w) := fun z w hz hw σ hσ => by
    rw [smul_add, hz σ hσ, hw σ hσ]
  have inL : ∀ z, T.IsFixedOverSubfield L z → T.ϑ z ∈ L ⊔ T.fl y ⊔ T.fl y' := fun z hz =>
    le_sup_left (a := L ⊔ T.fl y) (b := T.fl y') (le_sup_left (a := L) (b := T.fl y) ((hT.o6a L hL z hz).1))
  have hnx : nm T a b β x x' ∈ L ⊔ T.fl y ⊔ T.fl y' := by
    unfold nm
    exact mul_mem (mul_mem (inL _ (fxadd _ _ (fxadd _ _ (fxadd _ _ hx hx') ha) hb))
      (inL _ (fxadd _ _ hx hβ))) (inL _ (fxadd _ _ hx' hβ))
  have hdx : dn T a b β x x' ∈ L ⊔ T.fl y ⊔ T.fl y' := by
    unfold dn
    exact mul_mem (mul_mem (inL _ (fxadd _ _ (fxadd _ _ hx hx') hb))
      (inL _ (fxadd _ _ (fxadd _ _ hx ha) hβ))) (inL _ (fxadd _ _ (fxadd _ _ hx' ha) hβ))
  have hGn : ThetaCubeIdentity.ThetaRatioNumerator T Q (sevenPointVector T y y' x x' a b β) ∈ L ⊔ T.fl y ⊔ T.fl y' := by
    unfold ThetaCubeIdentity.ThetaRatioNumerator
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hgS _) (hgS _)) (hgS _)) (hgS _)) (hgS _)) (hgS _)
  have hGd : ThetaCubeIdentity.Gd T Q (sevenPointVector T y y' x x' a b β) ∈ L ⊔ T.fl y ⊔ T.fl y' := by
    unfold ThetaCubeIdentity.Gd
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hgS _) (hgS _)) (hgS _)) (hgS _)) (hgS _)) (hgS _)
  have hGd0 := thetaCube_denominator_ne_zero T Q y y' x x' a b β hn hy
  have hI := ident T Q hQ y y' x x' a b β
  have e : nm T a b β y y' / dn T a b β y y' =
      nm T a b β x x' * ThetaCubeIdentity.ThetaRatioNumerator T Q (sevenPointVector T y y' x x' a b β) / (dn T a b β x x' * ThetaCubeIdentity.Gd T Q (sevenPointVector T y y' x x' a b β)) := by
    field_simp
    linear_combination hI
  rw [e]
  exact div_mem (mul_mem hnx hGn) (mul_mem hdx hGd)

end ThetaCubeValues

end PadicSections.G.Mv
