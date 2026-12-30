import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise

theorem inf_map_conj_mul {Q : Type} [Group Q] (O D : Subgroup Q) {q : Q} (hq : q ∈ O) (h : Q) :
    O ⊓ D.map (MulAut.conj (q * h)).toMonoidHom = (O ⊓ D.map (MulAut.conj h).toMonoidHom).map (MulAut.conj q).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨hx, d, hd, rfl⟩
    refine ⟨h * d * h⁻¹, ⟨?_, d, hd, rfl⟩, ?_⟩
    · have h1 : h * d * h⁻¹ = q⁻¹ * (q * h * d * (q * h)⁻¹) * q := by group
      rw [SetLike.mem_coe, h1]
      exact O.mul_mem (O.mul_mem (O.inv_mem hq) hx) hq
    · change q * (h * d * h⁻¹) * q⁻¹ = q * h * d * (q * h)⁻¹
      group
  · rintro ⟨y, ⟨hy, d, hd, rfl⟩, rfl⟩
    refine ⟨O.mul_mem (O.mul_mem hq hy) (O.inv_mem hq), d, hd, ?_⟩
    change q * h * d * (q * h)⁻¹ = q * (h * d * h⁻¹) * q⁻¹
    group

theorem finitelyManyGraphClasses_holds : FinitelyManyGraphClasses := by
  intro p _ Y k G _ _ _ O
  have : Finite (Y.Q ⧸ O.toSubgroup) := O.toSubgroup.quotient_finite_of_isOpen O.isOpen'
  refine ⟨Set.range fun x : Fin (G.r + 1) × (Y.Q ⧸ O.toSubgroup) => O.toSubgroup ⊓ (G.D x.1).map (MulAut.conj x.2.out⁻¹).toMonoidHom, ?_,
    Set.finite_range _, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.1, _, rfl⟩
  · rintro _ ⟨v, g, rfl⟩
    have hq : g * ((g⁻¹ : Y.Q) : Y.Q ⧸ O.toSubgroup).out ∈ O.toSubgroup := by
      have h1 := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((g⁻¹ : Y.Q) : Y.Q ⧸ O.toSubgroup)).symm
      rwa [inv_inv] at h1
    refine ⟨_, ⟨(v, ((g⁻¹ : Y.Q) : Y.Q ⧸ O.toSubgroup)), rfl⟩, _, hq, ?_⟩
    rw [← inf_map_conj_mul _ _ hq, mul_inv_cancel_right]

end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
