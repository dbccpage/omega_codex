import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02

noncomputable section
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix IntegersInComplex AutomorphismCondition₂)
theorem metabelianQuotients_of₃ (va : HilbertEigenformVarieties.ParallelWeightTwoVarietyOddDegree) (al : ∀ F g (A : HilbertEigenformVarieties.AV F g), A.to.IsAlgebraicAction) (tr : TR) (ka : KA) (xa : XA) (pe : PE) (pk : PK) (pl : PL) : MB := by
  classical
  intro F _ p _ e ρ od ⟨N, a, f, κ, n0, ei, cp, nk, h⟩
  obtain ⟨E, g, A, ι, rm, be⟩ := va F N a f od n0 ei
  let j : IntegersInComplex E →+* ℂ_[p] := (algebraMap _ _).comp (κ.symm.toRingHom.comp (IntegersInComplex E).subtype)
  obtain ⟨r, hr⟩ := (pe F g A.to E ι p rm).1 j
  obtain ⟨X, u, x⟩ := pl F g A E ι p a κ ρ j r rm be cp nk (fun _ => rfl) hr
  obtain ⟨fi, k⟩ := ka E (IntegersInComplex E) rm.fin (fun _ => Iff.rfl) 2
  choose κ₂ k using k
  choose ρ₂ c s n using fun j => h (κ₂ j)
  choose S s using s
  have y := fun j r => pl F g A E ι 2 a _ _ j r rm be (c j) (fun v o => (n j v o).imp fun _ w => ⟨trivial, w.2⟩) (k j)
  have := Fintype.ofFinite (IntegersInComplex E →+* ℂ_[2])
  refine ⟨E, g, A.to, ι, j, al F g A, rm, (pk F g A.to E ι p rm j r hr).2.2.2.1 X _ u x, ⟨Finset.univ.biUnion S, fun σ i m => (pe F g A.to E ι 2 rm).2.2 σ fun j r o => ?_⟩, fun j r o => ?_⟩
  · obtain ⟨X, u, x⟩ := y j r o
    have := x σ
    rw [up, s j σ i fun z w => m z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, w⟩), Matrix.map_one _ (map_zero _) (map_one _), one_mul] at this
    exact u.mul_left_cancel (this.symm.trans (mul_one X).symm)
  · obtain ⟨_, ⟨X, rfl⟩, x⟩ := y j r o
    obtain ⟨r1, rm, -⟩ := pk F g A.to E ι 2 rm j r o
    refine tr _ _ _ (algebraMap _ _) (ρ₂ j) ⟨⟨r, r1⟩, rm⟩ _ ((xa F).2 p e).1 ((xa F).2 p e).2 (n j) fun σ _ => ?_
    change (r σ).trace = _
    rw [← X.inv_mul_cancel_left (r σ), ← x, Matrix.trace_mul_comm, X.mul_inv_cancel_right, up, AddMonoidHom.map_trace]
end ProPGrothendieck.GrothendieckReductions.S
