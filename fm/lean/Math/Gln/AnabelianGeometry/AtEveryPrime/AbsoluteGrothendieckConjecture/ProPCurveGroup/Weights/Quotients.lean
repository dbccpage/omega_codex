import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.Quotients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weights_le_one_pass_to_quotients_atEveryPrime (hp : 2 ≤ p) : Quo_Cut p := by
  intro H0 H0' H F _ _ _ _ _ _ F' _ _ _ _ _ _ ρ ρ' U q hq hr hH hHH0 hHH0' hcomp hL
  obtain ⟨H2, hH2o, hH2, hK2, hsp⟩ := hL
  have hD0 := diffQuotientLimitZero_holds_atEveryPrime hp
  have hm : ∀ y : F', q y ∈ U := fun y => hr ▸ MonoidHom.mem_range.2 ⟨y, rfl⟩
  have hkeep : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : F, u ∈ U → ρ σ u ∈ U := by
    intro σ hσ u hu
    rw [← hr] at hu
    obtain ⟨y, rfl⟩ := hu
    obtain ⟨u0, hu0, h⟩ := hcomp σ ⟨σ, hHH0' hσ⟩ rfl hσ
    have e : ρ σ (q y) = u0⁻¹ * q (ρ' ⟨σ, hHH0' hσ⟩ y) * u0 := by rw [h y]; group
    rw [e]
    exact U.mul_mem (U.mul_mem (U.inv_mem hu0) (hm _)) hu0
  refine ⟨H ⊓ H2, hH.inter hH2o, le_trans inf_le_left hHH0, ?_, fun φ hφ => ?_⟩
  · intro σ hσ u
    have hσ1 := (Subgroup.mem_inf.1 hσ).1
    constructor
    · intro h
      have hi : ((σ⁻¹ : H0) : padicInertiaSubgroup p) ∈ H := by rw [Subgroup.coe_inv]; exact H.inv_mem hσ1
      have h' := hkeep σ⁻¹ hi _ h
      rwa [mulAut_hom_inv_apply_apply] at h'
    · exact hkeep σ hσ1 u
  let φ' : (⊤ : Subgroup F') → ℂ_[p] := fun y => φ ⟨q y, hm y⟩
  have hφ' : isContinuousHomToCp p ⊤ φ' := ⟨hφ.1.comp ((hq.comp continuous_subtype_val).subtype_mk _), fun u v => by
    have e : (⟨q ((u * v : (⊤ : Subgroup F')) : F'), hm _⟩ : U) = ⟨q u, hm u⟩ * ⟨q v, hm v⟩ :=
      Subtype.ext (map_mul q _ _)
    exact (congrArg φ e).trans (hφ.2 _ _)⟩
  obtain ⟨n, c, ψ, k, hψ, hφψ⟩ := hsp φ' hφ'
  have hcore := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight hD0 (H ⊓ H2) (hH.inter hH2o)
    (X := {u : (⊤ : Subgroup F') // q u = 1}) k (fun i x => ψ i x.1)
    (by
      intro σ hσ x
      obtain ⟨hσ1, hσ2⟩ := Subgroup.mem_inf.1 hσ
      have hu : ρ' ⟨σ, hHH0' hσ1⟩ (x.1 : F') ∈ (⊤ : Subgroup F') := Subgroup.mem_top _
      refine ⟨⟨⟨_, hu⟩, ?_⟩, fun i => (hψ i).1.2 ⟨σ, hHH0' hσ1⟩ hσ2 x.1 hu⟩
      show q (ρ' ⟨σ, hHH0' hσ1⟩ (x.1 : F')) = 1
      obtain ⟨u0, hu0, h⟩ := hcomp ⟨σ, hHH0 hσ1⟩ ⟨σ, hHH0' hσ1⟩ rfl hσ1
      rw [h, x.2, map_one, mul_one, mul_inv_cancel]) _ c le_rfl
    (by
      intro x
      have h1 : φ' x.1 = ∑ i, c i * ψ i x.1 := congrFun hφψ x.1
      rw [← h1]
      show φ ⟨q x.1, hm _⟩ = 0
      have h2 : (⟨q x.1, hm _⟩ : U) = 1 := Subtype.ext x.2
      rw [h2]
      have h3 := hφ.2 1 1
      rw [mul_one] at h3
      exact left_eq_add.1 h3)
  obtain ⟨m, f, gg, hsum⟩ := Submodule.mem_span_set'.1 hcore
  have hΨ : ∀ j : Fin m, isContinuousHomToCp p ⊤ (fun u => ∑ i, (gg j).1 i * ψ i u) := by
    intro j
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hψ i).1.1.1, fun u v => ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hψ i).1.1.2, mul_add]
  have hdesc := fun j : Fin m => wt_quo_desc q hq U hr _ (hΨ j) (fun u hu => (gg j).2.1 ⟨u, hu⟩)
  choose ψ' hψ'1 hψ'2 using hdesc
  choose k0 hk01 hk02 using fun j : Fin m => (gg j).2.2
  refine ⟨m, f, ψ', fun j => min (k0 j) 1, fun j => ⟨⟨hψ'1 j, ?_⟩, min_le_right _ _⟩, ?_⟩
  · intro σ hσ u' h
    obtain ⟨hσ1, hσ2⟩ := Subgroup.mem_inf.1 hσ
    obtain ⟨y, hy⟩ : ∃ y, q y = u' := MonoidHom.mem_range.1 (hr ▸ u'.2)
    obtain ⟨u0, hu0, hc⟩ := hcomp σ ⟨σ, hHH0' hσ1⟩ rfl hσ1
    have e1 : (⟨ρ σ (u' : F), h⟩ : U) = (⟨u0, hu0⟩ : U)⁻¹ * ⟨q (ρ' ⟨σ, hHH0' hσ1⟩ y), hm _⟩ * ⟨u0, hu0⟩ :=
      Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [hc, ← hy]; group)
    have e2 : u' = ⟨q y, hm y⟩ := Subtype.ext hy.symm
    rw [e1, wt_quo_conj (hψ'1 j), hψ'2 j _ (hm _)]
    conv_rhs => rw [e2, hψ'2 j y (hm y)]
    rw [padicInertia_smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padicInertia_smul_mul, hk02 j σ hσ i,
      (hψ i).1.2 ⟨σ, hHH0' hσ1⟩ hσ2 ⟨y, Subgroup.mem_top y⟩ (Subgroup.mem_top _)]
    by_cases hi : (gg j).1 i = 0
    · rw [hi, zero_mul, zero_mul, mul_zero]
    · have hk := hk01 j i hi
      have hmin : min (k0 j) 1 = k i := by
        rw [hk]
        exact min_eq_left (by rw [← hk]; exact (hψ i).2)
      simp only [hmin]
      ring
  · funext u'
    obtain ⟨y, hy⟩ : ∃ y, q y = u' := MonoidHom.mem_range.1 (hr ▸ u'.2)
    have e2 : u' = ⟨q y, hm y⟩ := Subtype.ext hy.symm
    have h1 : φ ⟨q y, hm y⟩ = ∑ i, c i * ψ i ⟨y, Subgroup.mem_top y⟩ :=
      congrFun hφψ ⟨y, Subgroup.mem_top y⟩
    rw [e2, h1]
    have h3 : ∀ i, c i = ∑ j, f j * (gg j).1 i := by
      intro i
      rw [← hsum, Finset.sum_apply]
      rfl
    have h4 : ∀ j, ψ' j ⟨q y, hm y⟩ = ∑ i, (gg j).1 i * ψ i ⟨y, Subgroup.mem_top y⟩ :=
      fun j => hψ'2 j y (hm y)
    simp only [h3, h4, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

end

end AbsoluteGrothendieck.CurveSurfaceGroup
