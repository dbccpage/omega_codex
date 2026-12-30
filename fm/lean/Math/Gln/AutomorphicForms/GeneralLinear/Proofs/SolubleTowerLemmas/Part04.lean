import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.ShiftedIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShiftedIsobaricSumProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WeakTransferTowers GeneralLinearForms.SolubleTowerLemmas

theorem main : ShiftedIsobaricSumsCombine := by
  intro k _ _ r D x
  let e := finSigmaFinEquiv (n := fun j => (D j).r)
  refine ⟨⟨∑ j, (D j).r, fun t => (D (e.symm t).1).f (e.symm t).2,
    fun t => (D (e.symm t).1).x (e.symm t).2 + x (e.symm t).1⟩, ?_,
    fun j i => ⟨e ⟨j, i⟩, by
      have h : e.symm (e ⟨j, i⟩) = ⟨j, i⟩ := e.symm_apply_apply _
      show (D (e.symm (e ⟨j, i⟩)).1).f (e.symm (e ⟨j, i⟩)).2 = _ ∧
        (D (e.symm (e ⟨j, i⟩)).1).x (e.symm (e ⟨j, i⟩)).2 + x (e.symm (e ⟨j, i⟩)).1 = _
      generalize e.symm (e ⟨j, i⟩) = p at h
      subst h
      exact ⟨rfl, rfl⟩⟩,
    fun t => ⟨(e.symm t).1, (e.symm t).2, rfl, rfl⟩⟩
  intro v a ha
  choose b hb1 hb2 using ha
  refine ⟨fun t => b (e.symm t).1 (e.symm t).2, fun t => hb1 _ _, ?_⟩
  have h1 := Equiv.sum_comp e.symm (fun p : (Σ j, Fin (D j).r) =>
    (b p.1 p.2).map fun z : ℂ => z * (q v ^ (-((D p.1).x p.2 + x p.1)) : ℝ))
  refine Eq.trans ?_ h1.symm
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb2 j]
  have h2 := map_sum (Multiset.mapAddMonoidHom fun z : ℂ => z * (q v ^ (-x j) : ℝ))
    (fun i => (b j i).map fun z : ℂ => z * (q v ^ (-(D j).x i) : ℝ)) Finset.univ
  simp only [Multiset.coe_mapAddMonoidHom] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]
  rw [neg_add, Real.rpow_add (ShiftedIsobaricSums.q_pos v), Complex.ofReal_mul, mul_assoc]

end GeneralLinearForms.Proofs₂.ShiftedIsobaricSumProof
