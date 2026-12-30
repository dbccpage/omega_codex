import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.WeightOneForms.SectionAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.WeightOneFormRegular
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.EigenvectorForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.RegularFormConditions

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower AbsoluteGrothendieck.LocalLinesDensityOne.T1
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Res {F KK : Type} [Group F] [TopologicalSpace F] [Field KK] [Algebra (Qb p) KK] (af : F →* RingAut KK) (t : KK)
    (w : F → ℂ_[p]) (g0 : KK) : Prop := g0 ≠ 0 ∧
  (∀ (O : ValuationSubring KK) (a : Qb p), LocalLinesDensityOne.ContainsConstants p O → t - algebraMap (Qb p) KK a ∈ O.nonunits →
    g0 * (t - algebraMap (Qb p) KK a) ∈ O.nonunits) ∧
  (∀ O : ValuationSubring KK, LocalLinesDensityOne.ContainsConstants p O → t ∉ O → g0 * t ∈ O.nonunits) ∧
  ∀ (ψ : RingAut KK) (φ : MulAut F) (c : Qb p), Continuous φ →
    (∀ s : Qb p, ψ (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK s) → ψ t = t →
    (∀ f : F, ψ * af f * ψ⁻¹ = af (φ f)) → (∀ v : F, w (φ v) = algebraMap (Qb p) ℂ_[p] c * w v) →
    algebraMap (Qb p) KK c * ψ g0 = g0

variable {X : Ctx p} {A : Arith X}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {π : GaM M →* X.F} {ac : X.F →* RingAut (KernelFixedField₃ π)}
  {b : Fin X.n → Place (Qb p) M} {S : Finset (Place (Qb p) M)} {ε : ℕ → Qb p}

theorem exists_form_in_field_of_weightOneHom (hOm : DifferentialOfCharacter p) (hGal : CrossedProductTowers.GaloisTheoryStatement p) (hInj : LocalLinesDensityOne.Inj_Cut p) (hPl : Plc_Cut p) (hTw : TowerProperty p)
    (hZ : Zen_Cut p) (hI : ProPCurveIsomorphisms.In p) {s : A.G1 →* RingAut (AlgebraicClosure M)} (hπ : CurveSurfaceGroup.Grp p S π)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b X.x) (hs : CurveSurfaceGroup.Sec p M s) (hj : CurveSurfaceGroup.IsConjugationAction₂ p s π A.ρ1) (ha : Acts π ac)
    (hg : FunctionFieldAdelesRiemannRoch.gen (Qb p) M = X.g) (t : M) (ht : Transcendental (Qb p) t) (c0 : Fin X.n)
    (hAt : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (hn : 2 ≤ X.n) (hN : ∀ T : Pre A, T.Full → NoStableNoncuspidalClass p X.ρ X.x)
    {w : X.F → ℂ_[p]} (hwK : w ∈ WeightOneHomomorphisms A ⊤) (hw0 : w ≠ 0) (hwc : Continuous w)
    (hwa : ∀ v v' : X.F, w (v * v') = w v + w v') (hwy : ∀ c : Fin X.n, w (X.x c) = 0) :
    ∃ g0 : KernelFixedField₃ π, Res ac (algebraMap M (KernelFixedField₃ π) t) w g0 := by
  have _ : Fact (Transcendental (Qb p) t) := ⟨ht⟩
  obtain ⟨r, hH⟩ := exists_compatibleActions_of_section t hPl hπ hε hC hs hj ha
  have hP := cuspPlaceStabilizers_of_acts t hPl hπ hε hC ha
  obtain ⟨i, hF⟩ := tw_full t hH hP hTw hZ hI hg
  obtain ⟨g1, hg1, hne, hord⟩ := exists_weightOne_form_regular hOm hGal hInj (compatibleActionsRamifiedTower hH hP) hF c0 hAt hn (hN _ hF) hwK hw0 hwc hwa hwy
    (ex_over t hH hP ((hPl M X.F X.n X.x b S π ε hπ hε hC).2 ac ha).2.2.2.1)
  obtain ⟨k1, k2⟩ := regular_form_mem_nonunits hOm (compatibleActionsRamifiedTower hH hP) g1 hord
  have hx := tw_x t hH hP
  rw [hx] at k1 k2
  refine ⟨g1.1, fun e => hne (Subtype.ext e), k1, k2, fun ψ φ c hφ h1 h2 h3 h4 => ?_⟩
  have h5 : ∀ (d : X.F) (z : KernelFixedField₃ π), ψ (ac d z) = ac (φ d) (ψ z) := fun d z => by
    rw [← h3 d, RingAut.mul_apply, RingAut.mul_apply]
    exact congrArg (fun u : KernelFixedField₃ π => ψ (ac d u)) (ψ.symm_apply_apply z).symm
  exact form_eigenvector_of_eigenvector hOm (compatibleActionsRamifiedTower hH hP) (by show (⊤ : Subgroup _).comap _ = ⊤; exact Subgroup.comap_top _) hwK hg1
    φ hφ (ack t ψ) h1 (((congrArg (ack t ψ) hx).trans h2).trans hx.symm)
    (fun d z => (congrArg (ack t ψ) (tw_a t hH hP d z)).trans ((h5 d z).trans (tw_a t hH hP _ _).symm)) c h4

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms
