import Gln.AutomorphicForms.GeneralLinear.PrimePowerSums.Statement

open NumberField IsDedekindDomain RamanujanSelberg Set
open scoped Classical NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerSumDivergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.LargePlaceSets GeneralLinearForms.PrimePowerMeans GeneralLinearForms.PrimePowerSums

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.St_pair → PrimePowerMeans.PrimePowerMeanLinearCombination → PrimePowerMeans.PrimePowerMeanOfSummable → PrimePowerMeans.HigherPrimePowersMeanZero → LogNormSeriesDiverges := by
  intro _ hpair ha hd hj Θ hOk F _ _ hs
  have hP := hpair Θ hOk F ∅ one one ((hOk.api F).one ∅) ((hOk.api F).one ∅)
  rw [if_pos (show EqOff ∅ (one : Sys F) one from fun _ _ => rfl)] at hP
  have hfun : (fun p : PlaceExponentPair F => ps 1 one p * conj (ps 1 one p)) = fun p => ((((fun _ => 1 : PlaceExponentPair F → ℝ≥0) p : ℝ≥0) : ℝ) : ℂ) := by
    funext p
    simp [ps, one]
  rw [hfun] at hP
  obtain ⟨r', hr', hM⟩ := (ha F ∅).2.2 (fun _ => 1) 1 hP
  have hr1 : r' = 1 := by
    have : (r' : ℝ) = 1 := by exact_mod_cast hr'
    exact_mod_cast this
  set g1 : PlaceExponentPair F → ℝ≥0 := fun p => if p.2 = 1 then 1 else 0 with hg1
  set g2 : PlaceExponentPair F → ℝ≥0 := fun p => if p.2 = 1 then 0 else 1 with hg2
  have e : (fun _ => 1 : PlaceExponentPair F → ℝ≥0) = fun p => 1 * g1 p + g2 p := by
    funext p
    by_cases hp : p.2 = 1 <;> simp [hg1, hg2, hp]
  have h2 : M1 ∅ g2 = 0 := by
    refine hj F ∅ g2 1 (fun p _ => ?_) (fun v _ => by simp [hg2])
    by_cases hp : p.2 = 1 <;> simp [hg2, hp]
  have h1 : M1 ∅ g1 = 0 := by
    apply hd
    have hi : Function.Injective (fun v : Pl F => ((v, 1) : PlaceExponentPair F)) := fun a b hab => (Prod.mk.inj hab).1
    refine (hi.summable_iff ?_).1 ?_
    · intro p hp
      have : p.2 ≠ 1 := fun h => hp ⟨p.1, by simp [← h]⟩
      simp [hg1, this]
    · refine hs.congr fun v => ?_
      simp [hg1, Qp, div_eq_mul_inv]
  have := (ha F ∅).1 1 g1 g2
  rw [← e, hM, h1, h2, hr1] at this
  simp at this

end GeneralLinearForms.Proofs₂.PrimePowerSumDivergence
