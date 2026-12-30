import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerWithSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNodeTheorems

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime PreAtEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers (BaseAtEveryPrime ArithAtEveryPrime)
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [-instance] CurveHodgeTateWeights.FixedFieldTower.algebraConstantsKernelFixedField CurveHodgeTateWeights.FixedFieldTower.algebraRatFuncKernelFixedField CurveHodgeTateWeights.FixedFieldTower.isScalarTowerKernelFixedField

theorem z0_tow_atEveryPrime (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (π : ClassGroupPTorsion.GaM M →* X.F) (ε : ℕ → Qb p) (s : A.G1 →* RingAut (AlgebraicClosure M))
    (hπ : CurveSurfaceGroup.Grp p (∅ : Finset (Place (Qb p) M)) π) (hε : CurveSurfaceGroup.Eps p ε) (hs : CurveSurfaceGroup.Sec p M s)
    (hj : CurveSurfaceGroup.IsConjugationAction₂ p s π A.ρ1) (ac : X.F →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ π)) (ha : ProPCurveIsomorphisms.Acts π ac)
    (hg0 : FunctionFieldAdelesRiemannRoch.gen (Qb p) M = X.g) : ∃ (T : PreAtEveryPrime A) (j : T.KK ≃ₐ[Qb p] ProPCurveIsomorphisms.KernelFixedField₃ π), T.E = ⊤ ∧ T.Tower ∧
      ∀ (d : X.F) (z : T.KK), j (T.a d z) = ac d (j z) := by
  obtain ⟨-, hP⟩ := ProPCurveIsomorphisms.place_stabilisers_holds p M X.F 0 Fin.elim0 Fin.elim0 ∅ π ε hπ hε
    ⟨fun c => c.elim0, fun V => by simp, fun c => c.elim0⟩
  obtain ⟨k1, k2, k3, -, -, k6⟩ := hP ac ha
  have hi : ∀ (σ : A.G1) (z : AlgebraicClosure M), s σ (s σ⁻¹ z) = z := fun σ z => by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hcj : ∀ (σ : A.G1) (γ : ClassGroupPTorsion.GaM M), ∃ γ' : ClassGroupPTorsion.GaM M, ∀ z, γ' (s σ z) = s σ (γ z) := fun σ γ =>
    CurveSurfaceGroup.as_conj (M := M) (s σ) (fun z => by
      obtain ⟨z', hz'⟩ := hs.2.1 σ⁻¹ z
      exact ⟨z', by rw [← hz', hi]⟩) γ
  obtain ⟨r, hr⟩ := CurveSurfaceGroup.as_restr (M := ProPCurveIsomorphisms.KernelFixedField₃ π) s fun σ z => ⟨⟨s σ z, by
    rw [IntermediateField.mem_fixedField_iff]
    intro γ' hγ'
    obtain ⟨γ, h1⟩ := hcj σ⁻¹ γ'
    have h2 : π γ = 1 := by rw [hj _ _ _ h1, (MonoidHom.mem_ker.1 hγ' : π γ' = 1), map_one]
    have h3 := (IntermediateField.mem_fixedField_iff _ _).1 z.2 γ h2
    have h4 := hi σ⁻¹ z
    rw [inv_inv] at h4
    have h5 := h1 (s σ z)
    rw [h4, h3] at h5
    rw [← hi σ (γ' _), ← h5]⟩, rfl⟩
  have hr' : ∀ (σ : A.G1) (z : ProPCurveIsomorphisms.KernelFixedField₃ π), ((r σ z : ProPCurveIsomorphisms.KernelFixedField₃ π) : AlgebraicClosure M) = s σ z := fun σ z => (hr σ z).symm
  have hq : ∀ c : Qb p, ((algebraMap (Qb p) (ProPCurveIsomorphisms.KernelFixedField₃ π) c : ProPCurveIsomorphisms.KernelFixedField₃ π) : AlgebraicClosure M) =
      algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M c) :=
    fun c => IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c
  have : IsScalarTower (Qb p) M (ProPCurveIsomorphisms.KernelFixedField₃ π) := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (hq c)
  have : IsScalarTower (RatFunc (Qb p)) M (ProPCurveIsomorphisms.KernelFixedField₃ π) := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M (AlgebraicClosure M) c)
  have : IsScalarTower (Qb p) (RatFunc (Qb p)) (ProPCurveIsomorphisms.KernelFixedField₃ π) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) M (ProPCurveIsomorphisms.KernelFixedField₃ π), IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M (ProPCurveIsomorphisms.KernelFixedField₃ π),
      ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M]
  have hH : CompatibleFieldActionsAtEveryPrime M ac r := by
    refine ⟨fun σ d => RingEquiv.ext fun z => Subtype.ext ?_, k1, k2, k3, fun σ c => Subtype.ext ?_, fun z => ?_⟩
    · obtain ⟨γ, rfl⟩ := hπ.2.1 d
      obtain ⟨γ', h1⟩ := hcj σ γ
      rw [RingAut.mul_apply, RingAut.mul_apply, ← hj σ γ γ' h1, ha, hr', hr', ha, h1]
    · rw [hr', hq, hq, hs.1]
    · obtain ⟨U, h1, h2⟩ := hs.2.2 z
      exact ⟨U, h1, fun σ hσ => Subtype.ext ((hr' σ z).trans (h2 σ hσ))⟩
  obtain ⟨i, hg⟩ := genus_fixedField_eq_atEveryPrime (cusp_eigen_or_tower_atEveryPrime hH) (IsScalarTower.toAlgHom (RatFunc (Qb p)) M (ProPCurveIsomorphisms.KernelFixedField₃ π)) (mem_towerOfActions_M_top_atEveryPrime hH)
  have hO : ∀ (O : Place (Qb p) (ProPCurveIsomorphisms.KernelFixedField₃ π)) (d : X.F), (∀ z : ProPCurveIsomorphisms.KernelFixedField₃ π, z ∈ O.1 ↔ ac d z ∈ O.1) → d = 1 := fun O => by
    obtain ⟨V, -, h2, -⟩ := k6 O
    exact h2 (Finset.notMem_empty V)
  exact ⟨unramifiedTowerOfActionsAtEveryPrime hH hO, AlgEquiv.refl, rfl, @ClosedSurfaceTowers.N.towerProperty_holds₂_atEveryPrime p _ X A (unramifiedTowerOfActionsAtEveryPrime hH hO) i rfl (hg.trans hg0),
    fun d z => towerOfActions_a_atEveryPrime hH d z⟩

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
