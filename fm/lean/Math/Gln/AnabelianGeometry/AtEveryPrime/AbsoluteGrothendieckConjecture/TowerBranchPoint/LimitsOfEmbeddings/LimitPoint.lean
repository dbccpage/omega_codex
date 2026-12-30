import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LimitPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LimitHomomorphism


namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_isPt_of_zero_on_hyperplane_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : z.Alg A) {f : Fin (M.d + 1) → T.KK}
    (hf : OmZAtEveryPrime T.toPre0AtEveryPrime z f) (hf0 : f ≠ 0) (io0 : T.KK →+* z.G.CC) (hov : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z.G io0)
    (hzero : ∑ j, z.G.θ j * io0 (f j) = 0) : ∃ q0, IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 := by
  have hx := embedding_coordinate_not_mem_constants_atEveryPrime h T.toPre0AtEveryPrime z.G io0 hov f hf0 hzero
  have hV := M.ex.1
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have hc := (h.ff (T.M M.V)).2.1
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  let fK : Fin (M.d + 1) → T.M M.V := fun j => ⟨f j, characterDifferential_mem_atEveryPrime h.h.gal h.h.om T hV ((h.span X A M z hz).1 j) (hf j)⟩
  obtain ⟨m, b, hbi, hsp⟩ : ∃ (m : ℕ) (b : Fin m → T.M M.V), LinearIndependent (Qb p) b ∧
      Submodule.span (Qb p) (Set.range b) = Submodule.span (Qb p) (Set.range fK) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range fK)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range fK)
    let bb := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range fK))
    refine ⟨_, (Submodule.subtype _) ∘ bb, bb.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, bb.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · refine (hf0 (funext fun l => ?_)).elim
      have h1 : fK l ∈ Submodule.span (Qb p) (Set.range b) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      have h2 : fK l = 0 := by simpa using h1
      exact congrArg Subtype.val h2
    · exact h'
  let pt : T.M M.V →ₐ[Qb p] z.G.CC :=
    { io0.comp (algebraMap (T.M M.V) T.KK) with
      commutes' := fun s => by
        change io0 (algebraMap (Qb p) T.KK s) = _
        exact hov s }
  have hZ : pt ∈ HyperplanePointSet (Qb p) fK z.G.θ := hzero
  obtain ⟨-, -, h3⟩ := hc z.G.CC (M.d + 1) m fK z.G.θ b (algebraicIndependent_theta_over_algClosure z.G) hbi hm hsp
  have hxM : T.x ∈ T.M M.V := (T.M M.V).algebraMap_mem RatFunc.X
  have hA := h3 pt hZ z.G.FF (fun s => mem_FF_of_mem_constantField z.G ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))
    (fun j => gaussField_theta_mem_FF z.G j) ⟨T.x, hxM⟩
  obtain ⟨q0, hq0⟩ := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).2.2.2.2.2.2.2 (M.d + 1) z.G io0 hov hA
  exact ⟨q0, hov, hx, hA, hq0⟩

end

end AbsoluteGrothendieck.W82.Ff
