import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.OpenSubgroupWeights

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem as_le_atEveryPrime (hB : as_B_atEveryPrime p) (hC : EigensectionCountBoundAtEveryPrime p) : HomologyHodgeTateWeightsLeOneAtEveryPrime p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n x ha hX U hU
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, -, -, hS, hc, hs, hk, hcont, hσ, -, -⟩ := hX
  have hπ : Grp p S π := ⟨hc, hs, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hUo : IsOpen ((U.comap π : Subgroup (ClassGroupPTorsion.GaM M)) : Set (ClassGroupPTorsion.GaM M)) := hU.preimage hc
  let L : IntermediateField M (AlgebraicClosure M) := IntermediateField.fixedField (U.comap π)
  have hL : L.fixingSubgroup = U.comap π :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.comap π, Subgroup.isClosed_of_isOpen _ hUo⟩
  have : FiniteDimensional M L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hL]; exact hUo)
  have : IsScalarTower (Qb p) (RatFunc (Qb p)) L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) M L, IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M L,
      ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M]
  have : FiniteDimensional (RatFunc (Qb p)) L := Module.Finite.trans M L
  have : IsAlgClosure L (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  refine open_subgroup_weights_le_one_atEveryPrime hB hC hp a ha hπ hcont (fun σ => (hσ σ).1) (fun σ V hV => ?_) (fun σ => (hσ σ).2.2) U hU L fun γ => ?_
  · obtain ⟨c, rfl⟩ := (hS V).1 hV
    exact (hσ σ).2.1 c
  · rw [← Subgroup.mem_comap, ← hL, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h z => h z z.2, fun h z hz => h ⟨z, hz⟩⟩

theorem ext_of_act_of_isCurve1_atEveryPrime (hI : In p) (hB : as_B_atEveryPrime p) {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g n : ℕ} {x : Fin n → F} (ha : Act p ρ1 ρ)
    (hX : IsCurve1 p ρ1 x g) : Ext p ρ1 ρ x := by
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, -, -, hS, hc, hs, hk, hcont, hσ, hε, hν⟩ := hX
  have hπ : Grp p S π := ⟨hc, hs, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  have hP := ((hB.grp (Qb p) M (AlgebraicClosure M) S).2.2 F π hπ).1
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, fun c => ?_⟩
  obtain ⟨O, γ, a1, a2, a3, a4⟩ := hν c
  obtain ⟨v, hv⟩ := isConj_iff.1 a3
  obtain ⟨e, he1, he2⟩ := hI.zp F (π γ) hP
  refine ⟨(MulAut.conj v).toMonoidHom.comp e, (continuous_const.mul he1).mul continuous_const, by simp [he2, hv],
    fun σ => ?_⟩
  obtain ⟨h1, h2, T, hT1, hT2⟩ := hσ σ
  obtain ⟨γ', hγ'⟩ := as_conj (M := M) T (fun z => ⟨(a σ).symm z, by rw [hT1]; simp⟩) γ
  obtain ⟨t, ht, -⟩ := hB.mk' M (AlgebraicClosure M) F π ε (b c) O γ γ' σ (a σ) T e hP hc hε ⟨⟨a1, a2⟩, a4⟩ h1 (h2 c)
    hT1 hγ' he1 he2
  refine ⟨ρ1 σ v * t * v⁻¹, ?_⟩
  rw [← hv, map_mul, map_mul, ← hT2 γ γ' hγ', ht]
  simp [mul_assoc]

theorem as_conv_atEveryPrime (hI : In p) (hB : as_B_atEveryPrime p) (hC : EigensectionCountBoundAtEveryPrime p) : CurveGroupLocalTheoremConverseAtEveryPrime p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n x c0 h3 ha hX
  have hle := as_le_atEveryPrime hB hC hp G1 H0 F ρ1 ρ g n x ha hX
  have hX' := hX
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, rfl, hb, hS, hc, hs, hk, -, -, hε, hν⟩ := hX'
  have hπ : Grp p S π := ⟨hc, hs, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  obtain ⟨hP, α, β, x', h1, h2, -⟩ := curveGroupMarkedType_of_coreStatement_atEveryPrime hB hC hp M (AlgebraicClosure M) F π S ε n b x hπ hε ⟨hb, hS, fun c => by
    obtain ⟨O, γ, a1, a2, a3, a4⟩ := hν c
    exact ⟨γ, ⟨O, ⟨a1, a2⟩, a4⟩, a3⟩⟩
  obtain ⟨u, hu⟩ := isConj_iff.1 (h1 c0).symm
  have h4 := as_pre_conj h2 u
  have h5 : ∀ c : Fin n, IsConj (x c) (u * x' c * u⁻¹) := fun c => (h1 c).trans (isConj_iff.2 ⟨u, rfl⟩)
  have hM : MarkSys p _ _ _ := ⟨c0.pos, h3, h4.1, h4.2⟩
  have hX2 := as_curve_conj hX h5
  have hE := ext_of_act_of_isCurve1_atEveryPrime hI hB ha hX2
  obtain ⟨k1, k2, k3⟩ := as_marked hE
  have hH : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ _ _ _ := ⟨⟨hp, k1, hP, freeP_of_markSys hM, k2, as_g1 hle⟩, hM, k3⟩
  exact ⟨_, _, _, h5, hu, hH, hE, hI.lang G1 H0 F ρ1 ρ ha (as_fg F hP (freeP_of_markSys hM)) (as_g1 hle),
    hB.w01 H0 F ρ _ _ _ _ _ hH hle, hX2⟩

end

end AbsoluteGrothendieck.CurveSurfaceGroup
