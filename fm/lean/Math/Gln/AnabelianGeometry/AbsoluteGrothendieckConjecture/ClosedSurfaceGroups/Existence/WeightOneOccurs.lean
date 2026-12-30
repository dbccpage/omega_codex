import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.AlternatingForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.CommonKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

theorem cupForm_sum_sum {V K I : Type} [Field K] [Fintype I] {g : ℕ} (α β : Fin g → V) (c d : I → K) (f : I → V → K) :
    cup_B α β (fun v => ∑ j, c j * f j v) (fun v => ∑ j, d j * f j v) =
      ∑ j, ∑ k, c j * d k * cup_B α β (f j) (f k) := by
  simp only [cup_B, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem exists_ne_zero_mem_Hw_top_one (B : Base p) : ∃ φ ∈ HomsOfWeight₂ p B.ρ ⊤ 1, φ ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨hp, -, -, -, hAct, hG1⟩, hS, hχ⟩ := B.hyp
  have hto : IsOpen ((⊤ : Subgroup B.F) : Set B.F) := by simp
  obtain ⟨H, hH, hH0, -, hdec⟩ := hG1 ⊤ hto
  obtain ⟨π, hπ, hπe⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_dual_homs_surfaceGenerators p hS
  let f : Fin B.g ⊕ Fin B.g → (⊤ : Subgroup B.F) → ℂ_[p] := fun j v => (rankOneBaseCp p).ι (π j v)
  have hf : ∀ j, isContinuousHomToCp p ⊤ (f j) := fun j =>
    ⟨(rankOneBaseCp p).ι_cont.comp (continuousOn_iff_continuous_restrict.1 (hπ j).1), fun u v => by
      simp only [f, Subgroup.coe_mul, (hπ j).2 u u.2 v v.2, map_add]⟩
  have hfe : ∀ j k, f j (Sum.elim B.α B.β k) = if k = j then 1 else 0 := fun j k => by
    simp only [f, hπe]; split_ifs <;> simp
  have hexp : ∀ ψ, isContinuousHomToCp p ⊤ ψ → ψ = fun v => ∑ j, ψ (Sum.elim B.α B.β j) * f j v := by
    intro ψ hψ
    have h0 : ∀ k, ψ (Sum.elim B.α B.β k) - ∑ j, ψ (Sum.elim B.α B.β j) * f j (Sum.elim B.α B.β k) = 0 := fun k => by
      simp only [hfe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
    have := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf ⊤ hto B.α B.β hS
      (fun v => ψ v - ∑ j, ψ (Sum.elim B.α B.β j) * f j v)
      ⟨hψ.1.sub (continuous_finset_sum _ fun j _ => continuous_const.mul (hf j).1), fun u v => by
        simp only [hψ.2, (hf _).2, mul_add, Finset.sum_add_distrib]; ring⟩
      (fun i => h0 (Sum.inl i)) fun i => h0 (Sum.inr i)
    funext v
    exact sub_eq_zero.1 (congrFun this v)
  have hom : ∀ l l' : B.F → ℤ_[p], cup_B B.α B.β (fun v => (rankOneBaseCp p).ι (l v)) (fun v => (rankOneBaseCp p).ι (l' v)) =
      (rankOneBaseCp p).ι (AbsoluteGrothendieck.SecondMomentModules.om p B.α B.β l l') := fun l l' => by
    simp only [cup_B, AbsoluteGrothendieck.SecondMomentModules.om, map_sum, map_sub, map_mul]
  have hBS := cup_B_span B.α B.β {ψ | isCyclotomicEigenHom p B.ρ ⊤ H 0 ψ} (fun ψ hψ ψ' hψ' => by
    refine WeightOneOccurrence.tateTwistNoInvariants_holds (p := p) hp H (-1) _ hH (by norm_num) fun σ hσ => ?_
    let r : (⊤ : Subgroup B.F) → (⊤ : Subgroup B.F) := fun v => ⟨B.ρ ⟨σ, hH0 hσ⟩ v, Subgroup.mem_top _⟩
    have hr : ∀ ψ, isCyclotomicEigenHom p B.ρ ⊤ H 0 ψ → ∀ v, σ • ψ v = ψ (r v) := fun ψ hψ v => by
      rw [hψ.2 ⟨σ, hH0 hσ⟩ hσ v (Subgroup.mem_top _)]; simp
    have h1 : σ • cup_B B.α B.β ψ ψ' = cup_B B.α B.β (fun v => ψ (r v)) (fun v => ψ' (r v)) := by
      simp only [cup_B, cl_smul_sum, ← hr ψ hψ, ← hr ψ' hψ', ← cl_smul_mul]
      exact Finset.sum_congr rfl fun i _ =>
        map_sub (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)) _ _
    have h2 : cup_B B.α B.β (fun v => ψ (r v)) (fun v => ψ' (r v)) =
        (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * cup_B B.α B.β ψ ψ' := by
      rw [hexp ψ hψ.1, hexp ψ' hψ'.1, cupForm_sum_sum, cupForm_sum_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3 := hom (fun z => π j (B.ρ ⟨σ, hH0 hσ⟩ z)) fun z => π k (B.ρ ⟨σ, hH0 hσ⟩ z)
      rw [hχ ⟨σ, hH0 hσ⟩ _ _ (hπ j) (hπ k), map_mul, ← hom] at h3
      rw [show cup_B B.α B.β (fun v => f j (r v)) (fun v => f k (r v)) = _ from h3]
      ring
    have hne : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := by
      have := chiPow_ne σ 1
      rwa [chiPow_eq, zpow_one] at this
    rw [h1, h2, chiPow_eq, zpow_neg_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul])
  have hsp : ∀ φ, isContinuousHomToCp p ⊤ φ → φ ∈ Submodule.span ℂ_[p] {ψ | isCyclotomicEigenHom p B.ρ ⊤ H 0 ψ} := by
    intro φ hφ
    obtain ⟨k0, c, ψ, k, hψ, rfl⟩ := hdec φ hφ
    have hfun : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
      funext u; simp [Finset.sum_apply]
    rw [hfun]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    by_cases hz : ψ i = 0
    · rw [hz]; exact Submodule.zero_mem _
    rcases B.w01 ⊤ H (k i) (ψ i) hto hH hH0 hz (hψ i) with hk | hk
    · exact Submodule.subset_span (by rw [← hk]; exact hψ i)
    · exact absurd (hne (ψ i) ⟨H, hH, hH0, by rw [← hk]; exact hψ i⟩) hz
  let i0 : Fin B.g := ⟨0, by have := hS.1; omega⟩
  have h0 := hBS _ (hsp _ (hf (Sum.inl i0))) _ (hsp _ (hf (Sum.inr i0)))
  have ha : ∀ j i, f j (B.α i) = if Sum.inl i = j then 1 else 0 := fun j i => hfe j (Sum.inl i)
  have hb : ∀ j i, f j (B.β i) = if Sum.inr i = j then 1 else 0 := fun j i => hfe j (Sum.inr i)
  simp [cup_B, ha, hb] at h0

theorem exists_ne_zero_mem_Hw_one (hS : Sub_Cut p) (B : Base p) (V : Subgroup B.F) (hV : IsOpen (V : Set B.F)) :
    ∃ φ ∈ HomsOfWeight₂ p B.ρ V 1, φ ≠ 0 := by
  obtain ⟨B1, j, hc, hi, rfl, hle, he, -⟩ := hS B V hV
  obtain ⟨φ, ⟨H, hH, hH0, ⟨h1, h2⟩, h3⟩, hne⟩ := exists_ne_zero_mem_Hw_top_one B1
  let q : B1.F ≃* j.range := MonoidHom.ofInjective hi
  have hq : Continuous q := hc.subtype_mk _
  have hq' : Continuous q.symm := hq.continuous_symm_of_equiv_compact_to_t2 (f := q.toEquiv)
  refine ⟨fun v => φ ⟨q.symm v, Subgroup.mem_top _⟩, ⟨H, hH, hH0.trans hle,
    ⟨h1.comp (hq'.subtype_mk _), fun u v => ?_⟩, fun σ hσ u hu => ?_⟩, fun h => hne ?_⟩
  · rw [← h2]; exact congrArg φ (Subtype.ext (map_mul q.symm _ _))
  · refine Eq.trans ?_ (h3 ⟨σ, hH0 hσ⟩ hσ ⟨q.symm u, Subgroup.mem_top _⟩ (Subgroup.mem_top _))
    refine congrArg φ (Subtype.ext ?_)
    refine q.symm_apply_eq.2 (Subtype.ext ?_)
    have : j (q.symm u) = u := congrArg Subtype.val (q.apply_symm_apply u)
    exact ((he ⟨σ, hH0 hσ⟩ σ rfl _).trans (by rw [this])).symm
  · funext v
    have := congrFun h (q v)
    simpa using this

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey
