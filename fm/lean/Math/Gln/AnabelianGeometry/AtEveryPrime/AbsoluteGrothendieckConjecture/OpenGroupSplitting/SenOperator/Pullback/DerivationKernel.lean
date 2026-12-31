import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.DerivationKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.IntegralMatrixIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TrivialRepresentation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Statement


namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G}

theorem tateBoundOpenGroup_holds_atEveryPrime : tateBoundOpenGroupAtEveryPrime := by
  intro p _ hp3 d e act c up F S O H hH r ρ hρ hDe
  have := S.G_compact
  set q : H →* H.map O.res := O.res.subgroupMap H with hqdef
  have hq : Function.Surjective q := O.res.subgroupMap_surjective H
  have hker : q.ker ≤ ρ.ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    refine hDe σ (mem_De_of_res_eq_one₂ O σ ?_)
    have := congrArg Subtype.val hσ
    exact this
  set ρ' := q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
    ⟨ρ, hker⟩ with hρ'def
  have hρq : ∀ σ : H, ρ' (q σ) = ρ σ := fun σ =>
    q.liftOfRightInverse_comp_apply _ _ ⟨ρ, hker⟩ σ
  have hqc : Continuous q :=
    (O.res_cont.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hH).isCompact
  have hQ : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hq hqc
  have hρ' : ∀ v, Continuous fun σ' : H.map O.res => ρ' σ' v := by
    intro v
    refine hQ.continuous_iff.mpr ?_
    have : ((fun σ' : H.map O.res => ρ' σ' v) ∘ q) = fun σ : H => ρ σ v := by
      funext σ
      simp only [Function.comp_apply, hρq]
    rw [this]
    exact hρ v
  obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.MultivariableSenOperator.TA.tateBoundForRep_of_trivialRep_of_identity (AbsoluteGrothendieck.MultivariableSenOperator.TA.tateBoundTrivialRep_of_two_le_atEveryPrime hp3)
    (AbsoluteGrothendieck.MultivariableSenOperator.TA.indicatorSumIdentity_of_integralMatrix (AbsoluteGrothendieck.MultivariableSenOperator.TA.integralMatrixIndicatorIdentity_of_two_le_atEveryPrime hp3)) (H.map O.res)
    (isOpen_map_restriction_of_isOpen O H hH) r ρ' hρ'
  refine ⟨cT, fun ν o ho ε hε => ?_⟩
  obtain ⟨o', rfl⟩ := (O.memIffMemRangeEmbedding o).1 ho
  rw [O.io_norm]
  refine hcT ν o' ε fun σ' hv hχ => ?_
  obtain ⟨σ, rfl⟩ := hq σ'
  rw [hρq] at hv
  have h := hε σ hv (by rw [O.chi_eq]; exact hχ)
  rw [O.chi_eq, O.ι_eq, O.io_equiv, ← map_mul, ← map_sub, O.io_norm] at h
  exact h

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
