import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LocalEquivalenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.RestrictionField.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerChain.Chain

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem curveQuotientField_QA_holds (p : ℕ) [Fact p.Prime] : CurveQuotientField p := by
  intro Γ E _ _ _ _ _ _ π g n x full hπ ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW, _⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, -, q13, q14⟩ := hW
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have ha : Acts ρ (Φ.comp π.ker.subtype) := q10
  obtain ⟨O, -, o2, -⟩ := ProLQuotientsDensityOne.RestrictionField.restrictionField_places_trivial_stabilizer q4 q5 ha q3 q6 q13 q14
  have hq : ∀ c : Qb p, algebraMap (Qb p) (KernelFixedField₃ ρ) c = algebraMap M (KernelFixedField₃ ρ) (algebraMap (Qb p) M c) :=
    fun c => Subtype.ext (IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c)
  have semi : ∀ (e : E) (s : Qb p), Φ e (algebraMap (Qb p) (KernelFixedField₃ ρ) s) =
      algebraMap (Qb p) (KernelFixedField₃ ρ) ((π e : padicAbsGaloisGroup p) s) := fun e s => by rw [hq, q11, (q7 _).1, hq]
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  refine ⟨KernelFixedField₃ ρ, _, _, Φ, semi, q9, ⟨fun f s => ?_, fun z => (q9 z).preimage
    continuous_subtype_val⟩, fun f => ?_, ⟨M, _, _, inferInstance, _, inferInstance,
      IsScalarTower.toAlgHom (Qb p) M (KernelFixedField₃ ρ), fixed_iff_mem_range_algebraMap_kernelField q5 ha, q1⟩, O, o2⟩
  · have h := semi f s
    rw [show π (f : E) = 1 from f.2] at h
    exact h
  · rw [Subgroup.mem_bot]
    exact (map_eq_one_iff Φ q8 (x := (f : E))).trans OneMemClass.coe_eq_one

end
end AbsoluteGrothendieck.PuncturedLineGroup.Cv
