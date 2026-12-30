import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Shintani.Support

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.PieriFunctionUniqueness → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.PieriRecursionHasSolution → MirabolicCoefficientProperties → PieriSolutionUniversalPolynomial → WhittakerFactorisationAtPlace → EisensteinSums.St_sh := by
  intro hq _ hi hb hc _ hdif hm h1 hpie hC hU hf k _ _ _ n c S a b hUn hab
  obtain ⟨X, hX⟩ := exists_localChoiceData hU hi k n
  obtain ⟨D, hD⟩ := hdif k
  have q1 : ∀ v : Pl k, 1 ≤ q v := fun v => by have := (hq k).1 v; linarith
  have ne : ∀ (z : ℂ), ∀ u ∉ S, (aZ a b z u).prod ≠ 0 := fun z u hu => prod_az_ne_zero (q1 u) (hab u hu).2.1 (hab u hu).2.2 z
  have cd : ∀ (z : ℂ), ∀ u ∉ S, (aZ a b z u).card = n := fun z u hu => by
    rw [aZ, Multiset.card_add, Multiset.card_map, ← Multiset.card_add]; exact (hab u hu).1
  set TT : G k n → Finset (Pl k) := fun x => (Filter.eventually_cofinite.1 ((hc k n).ae x)).toFinset with hTT
  have mT : ∀ x v, v ∈ TT x ↔ gv v x ∉ KO v n := fun x v => by simp [hTT]
  refine ⟨fun z x => ∏ v ∈ TT x, loc X c a b v z (gv v x), fun x => ?_, fun z => ?_, fun z x hx h0 => ?_, fun z Φ cΦ iΦ sat y x hy hx => ?_⟩
  · exact nice_fprod (TT x) (fun v z => loc X c a b v z (gv v x)) fun v _ => nice_loc hq X c a b v _
  · exact Finset.prod_eq_one fun v _ => by rw [map_one, loc, if_pos (one_mem _)]
  · refine dom hq (hb k) (hc k n) hm hX hx.1 fun v hv => ?_
    have hS : v ∉ S := fun h => hv (by rw [hx.2 v h]; exact one_mem _)
    have l0 := Finset.prod_ne_zero_iff.1 h0 v ((mT x v).2 hv)
    rw [loc, if_neg hv] at l0
    have s1 : sphericalPolynomialValue X.P (aZ a b z v) (X.lf v (gv v x)) ≠ 0 := fun e => l0 (by rw [e]; simp)
    obtain ⟨s, ps, s0⟩ := hpie n (aZ a b z v) (cd z v hS) (ne z v hS)
    by_contra hA
    have := hX.P (X.lf v (gv v x)) _ s ps
    rw [ps.zero _ hA, s0, one_mul] at this
    exact s1 this.symm
  · exact glob hb hc hm hC hf hX (h1 k n c) hUn hD cΦ iΦ sat (ne z) hy (TT x) x hx fun v hv => by
      by_contra h; exact hv ((mT x v).2 h)

end GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
