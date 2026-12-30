import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (BidegreeSpan)

theorem directionExistsInnerModSquare_of_senOperatorWeightFacts_atEveryPrime (p : ℕ) [Fact p.Prime] (hS : SemisimplePartExists) (hT : SenOperatorWeightFactsAtEveryPrime p) : DirectionExistsInnerModSquareAtEveryPrime p := by
  intro B c T hSt ⟨lV, h1, h2⟩
  have hI := fun (V : Subgroup c.F) (o : IsOpenNormalOverN V) => (h1 V o.1 o.2.1 o.2.2).1
  obtain ⟨l, hl, hv⟩ := exists_direction_for_all_subgroups (ρ := c.ρ) lV (fun V V2 h o o2 => h2 V V2 h o.1 o2.1 o2.2.1 o2.2.2)
    (fun V o => exists_direction_supportedInBidegrees_one_zero (hT B c T hSt V o).toTlA (lV V) (hI V o).1) (fun V o φ hφ => by
      obtain ⟨H, R, x, w, hF, -⟩ := (hT B c T hSt V o).coef
      obtain ⟨a, ha⟩ := exists_hom_eq_sum_frame hF hφ
      exact (hF.2.2.2.2.2.2 _ _).2 ⟨∑ i, MvPolynomial.C (a i) * MvPolynomial.X i, fun _ _ => trivial,
        fun v => by simp [ha v]⟩) ⊤ ⟨inferInstance, isOpen_univ, le_top⟩
  refine ⟨l, hl, fun V o => ⟨-l, fun m hm => by rw [LinearMap.neg_apply, (hl V o).1 m hm, neg_zero], fun f hf z hz => ?_⟩⟩
  rw [← dg_self_eq_dj] at hf
  have hw := (hT B c T hSt V o).memSpanWeights 2 2 f hf
  have hR : ∀ g : c.F → ℂ_[p], RightDefectOperator (-l) g z = - RightDefectOperator l g z := fun g => rfl
  clear hf
  induction hw using Submodule.span_induction with
  | mem e he =>
    obtain ⟨he, k, -, -, hk⟩ := he
    have := sub_mul_eq_leftAction_sub_rightDefectOperator (hT B c T hSt V o).toTlA o (lV V) (hI V o) l (hl V o) (hv V o) k e he hk z hz
    rw [hR, CorrectedNilpotentPart, LinearMap.sub_apply, LinearMap.sub_apply, hS _ _ T k e hk]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | smul a x _ hx => simp only [map_smul, Pi.smul_apply, hx]

end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
