import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.CharacterLocalValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCharacterConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → Group01Def1 := by
  intro _ hp hbas _ hcmp hs k _ _ S M e he hM H
  have hb := hbas k
  have hc := hcmp k 1
  refine ⟨⟨1, one_pos, ph S M e, hcusp hb hc hs he hM H⟩, fun v hv =>
    ⟨Multiset.card_singleton _, hKO hb hc hs he hM H v hv, fun ϖ' h' i hi g => ?_⟩⟩
  have h6 := (hp k 1 v).2.2.2.2.2 (ph S M e) ϖ' (hKO hb hc hs he hM H v hv) g
  have hi' : i = 0 ∨ i = 1 := by
    have : i ≤ 1 := hi
    omega
  rcases hi' with rfl | rfl
  · rw [h6.2]; simp [Multiset.esymm]
  · rw [h6.1, glOneCharacter_mul hb hs he hM H, hval hb hc he hM H v hv ϖ' h']
    simp [ch, Multiset.esymm, Multiset.powersetCard_one, mul_comm]

end GeneralLinearForms.Proofs₂.IdeleCharacterConstruction
