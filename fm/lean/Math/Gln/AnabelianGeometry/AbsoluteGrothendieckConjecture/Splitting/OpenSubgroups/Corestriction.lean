import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Corestriction

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F]

def IsContinuousComplexPadicHomOn (W : Subgroup F) (m : F → ℂ_[p]) : Prop :=
  ContinuousOn m W ∧ ∀ x ∈ W, ∀ y ∈ W, m (x * y) = m x + m y

variable {U W : Subgroup F} {m : F → ℂ_[p]}

open scoped Classical in
def corestrictionHom (U W : Subgroup F) [Fintype (U ⧸ W.subgroupOf U)] (m : F → ℂ_[p]) (x : U) : ℂ_[p] :=
  ∑ q : U ⧸ W.subgroupOf U, m ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F)

theorem isContinuousComplexPadicHomOn_map_one (hm : IsContinuousComplexPadicHomOn p W m) : m 1 = 0 := by
  have := hm.2 1 W.one_mem 1 W.one_mem
  rw [mul_one] at this
  linear_combination -this

theorem corestrictionHom_mul [Fintype (U ⧸ W.subgroupOf U)] (hm : IsContinuousComplexPadicHomOn p W m) (x y : U) :
    corestrictionHom p U W m (x * y) = corestrictionHom p U W m x + corestrictionHom p U W m y := by
  classical
  unfold corestrictionHom
  have hsplit : ∀ q : U ⧸ W.subgroupOf U,
      m ((q.out⁻¹ * (x * y) * ((x * y)⁻¹ • q).out : U) : F) =
        m ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) +
          m (((x⁻¹ • q).out⁻¹ * y * (y⁻¹ • (x⁻¹ • q)).out : U) : F) := by
    intro q
    have e : ((q.out⁻¹ * (x * y) * ((x * y)⁻¹ • q).out : U) : F) =
        ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) *
          (((x⁻¹ • q).out⁻¹ * y * (y⁻¹ • (x⁻¹ • q)).out : U) : F) := by
      rw [← Subgroup.coe_mul]
      congr 1
      rw [mul_inv_rev, mul_smul]
      group
    rw [e, hm.2 _ (out_inv_mul_mul_out_mem x q) _ (out_inv_mul_mul_out_mem y _)]
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm (x⁻¹ : U))
    (fun q : U ⧸ W.subgroupOf U => m ((q.out⁻¹ * y * (y⁻¹ • q).out : U) : F))

theorem corestrictionHom_eq_card_mul [Fintype (U ⧸ W.subgroupOf U)] (hN : ∀ u ∈ U, ∀ w ∈ W, u * w * u⁻¹ ∈ W)
    (hinv : ∀ u ∈ U, ∀ w ∈ W, m (u * w * u⁻¹) = m w) (x : U) (hx : (x : F) ∈ W) :
    corestrictionHom p U W m x = (Fintype.card (U ⧸ W.subgroupOf U) : ℂ_[p]) * m x := by
  classical
  unfold corestrictionHom
  have hq : ∀ q : U ⧸ W.subgroupOf U, x⁻¹ • q = q := by
    intro q
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [smul_mk_subgroupOf]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    have e : ((x⁻¹ * q.out)⁻¹ * q.out : U) = q.out⁻¹ * x * (q.out⁻¹)⁻¹ := by group
    rw [e]
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hN _ (q.out⁻¹).2 _ hx
  have ht : ∀ q : U ⧸ W.subgroupOf U, m ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) = m x := by
    intro q
    rw [hq q]
    have e : ((q.out⁻¹ * x * q.out : U) : F) = ((q.out⁻¹ : U) : F) * x * ((q.out⁻¹ : U) : F)⁻¹ := by
      simp
    rw [e, hinv _ (q.out⁻¹).2 _ hx]
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Grp

section Top
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {U W : Subgroup F} {m : F → ℂ_[p]}

theorem cor_cont [Fintype (U ⧸ W.subgroupOf U)] (hW : IsOpen (W : Set F)) (hm : IsContinuousComplexPadicHomOn p W m) :
    Continuous (fun x : U => corestrictionHom p U W m x) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x0
  have hWU : IsOpen ((W.subgroupOf U : Subgroup U) : Set U) :=
    hW.preimage continuous_subtype_val
  have hO : ∀ q : U ⧸ W.subgroupOf U, ∀ᶠ x in nhds x0, x⁻¹ • q = x0⁻¹ • q := by
    intro q
    have hc : Continuous fun x : U => q.out⁻¹ * x * x0⁻¹ * q.out := by fun_prop
    have hopen := hWU.preimage hc
    have hx0 : x0 ∈ (fun x : U => q.out⁻¹ * x * x0⁻¹ * q.out) ⁻¹' (W.subgroupOf U : Set U) := by
      simp only [Set.mem_preimage, mul_inv_cancel_right, inv_mul_cancel, SetLike.mem_coe]
      exact (W.subgroupOf U).one_mem
    filter_upwards [hopen.mem_nhds hx0] with x hx
    rw [← QuotientGroup.out_eq' q, smul_mk_subgroupOf, smul_mk_subgroupOf]
    apply QuotientGroup.eq.mpr
    have e : (x⁻¹ * q.out)⁻¹ * (x0⁻¹ * q.out) = q.out⁻¹ * x * x0⁻¹ * q.out := by group
    rw [e]
    exact hx
  have hev : (fun x : U => corestrictionHom p U W m x) =ᶠ[nhds x0]
      fun x : U => ∑ q : U ⧸ W.subgroupOf U, m ((q.out⁻¹ * x * (x0⁻¹ • q).out : U) : F) := by
    filter_upwards [Filter.eventually_all.2 hO] with x hx
    unfold corestrictionHom
    exact Finset.sum_congr rfl fun q _ => by rw [hx q]
  refine ContinuousAt.congr ?_ hev.symm
  apply tendsto_finsetSum
  intro q _
  have hφ : Continuous fun x : U => ((q.out⁻¹ * x * (x0⁻¹ • q).out : U) : F) := by fun_prop
  have hmem : ((q.out⁻¹ * x0 * (x0⁻¹ • q).out : U) : F) ∈ W := out_inv_mul_mul_out_mem x0 q
  exact (hm.1.continuousAt (hW.mem_nhds hmem)).comp
    (f := fun x : U => ((q.out⁻¹ * x * (x0⁻¹ • q).out : U) : F)) (x := x0) hφ.continuousAt
end Top
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
