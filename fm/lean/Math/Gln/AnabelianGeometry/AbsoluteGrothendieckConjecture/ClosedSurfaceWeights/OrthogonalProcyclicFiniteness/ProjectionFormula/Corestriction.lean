import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {m : F → ℤ_[p]}

theorem padicHom_map_one (hm : IsHom p W m) : m 1 = 0 := by
  have := hm.2 1 W.one_mem 1 W.one_mem
  rw [mul_one] at this
  linear_combination -this

theorem padicHom_map_mul (hm : IsHom p W m) {x y : F} (hx : x ∈ W) (hy : y ∈ W) :
    m (x * y) = m x + m y := hm.2 x hx y hy

theorem padicHom_map_inv (hm : IsHom p W m) {x : F} (hx : x ∈ W) : m x⁻¹ = - m x := by
  have := hm.2 x hx x⁻¹ (W.inv_mem hx)
  rw [mul_inv_cancel, padicHom_map_one p hm] at this
  linear_combination -this

variable {U : Subgroup F}

theorem inv_mul_mem_of_mk_eq_subgroupOf {u v : U} (h : (u : U ⧸ W.subgroupOf U) = (v : U ⧸ W.subgroupOf U)) :
    ((u⁻¹ * v : U) : F) ∈ W :=
  Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)

theorem smul_mk_subgroupOf (x u : U) :
    (x • (u : U ⧸ W.subgroupOf U)) = ((x * u : U) : U ⧸ W.subgroupOf U) := rfl

theorem out_inv_mul_mul_out_mem (x : U) (q : U ⧸ W.subgroupOf U) :
    ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) ∈ W := by
  rw [mul_assoc]
  apply inv_mul_mem_of_mk_eq_subgroupOf
  rw [← smul_mk_subgroupOf, QuotientGroup.out_eq', QuotientGroup.out_eq', smul_inv_smul]

theorem homCorestriction_apply [Fintype (U ⧸ W.subgroupOf U)] (x : U) :
    homCorestriction p U W m x = ∑ q : U ⧸ W.subgroupOf U, m ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) := by
  classical
  rw [homCorestriction, dif_pos x.2, finsum_eq_sum_of_fintype]

theorem homCorestriction_sec [Fintype (U ⧸ W.subgroupOf U)] (hm : IsHom p W m)
    (s : U ⧸ W.subgroupOf U → U) (hs : ∀ q, (s q : U ⧸ W.subgroupOf U) = q) (x : U) :
    homCorestriction p U W m x = ∑ q : U ⧸ W.subgroupOf U, m (((s q)⁻¹ * x * s (x⁻¹ • q) : U) : F) := by
  classical
  rw [homCorestriction_apply]
  let w : U ⧸ W.subgroupOf U → U := fun q => (s q)⁻¹ * q.out
  have hw : ∀ q, ((w q : U) : F) ∈ W := fun q =>
    inv_mul_mem_of_mk_eq_subgroupOf (by rw [hs, QuotientGroup.out_eq'])
  have hB : ∀ q, (((s q)⁻¹ * x * s (x⁻¹ • q) : U) : F) ∈ W := fun q => by
    rw [mul_assoc]
    apply inv_mul_mem_of_mk_eq_subgroupOf
    rw [← smul_mk_subgroupOf, hs, hs, smul_inv_smul]
  have hA : ∀ q, ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) =
      ((w q : U) : F)⁻¹ * (((s q)⁻¹ * x * s (x⁻¹ • q) : U) : F) * ((w (x⁻¹ • q) : U) : F) := by
    intro q
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
    congr 1
    simp only [w]
    group
  have hterm : ∀ q, m ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) =
      - m (w q : F) + m (((s q)⁻¹ * x * s (x⁻¹ • q) : U) : F) + m (w (x⁻¹ • q) : F) := by
    intro q
    rw [hA, padicHom_map_mul p hm (W.mul_mem (W.inv_mem (hw q)) (hB q)) (hw _),
      padicHom_map_mul p hm (W.inv_mem (hw q)) (hB q), padicHom_map_inv p hm (hw q)]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hperm : ∑ q : U ⧸ W.subgroupOf U, m (w (x⁻¹ • q) : F) = ∑ q : U ⧸ W.subgroupOf U, m (w q : F) :=
    Equiv.sum_comp (MulAction.toPerm (x⁻¹ : U)) (fun q => m (w q : F))
  rw [hperm]
  ring

theorem homCorestriction_mul [Fintype (U ⧸ W.subgroupOf U)] (hm : IsHom p W m) (x y : U) :
    homCorestriction p U W m (x * y : U) = homCorestriction p U W m x + homCorestriction p U W m y := by
  classical
  rw [homCorestriction_apply, homCorestriction_apply, homCorestriction_apply]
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
    rw [e, padicHom_map_mul p hm (out_inv_mul_mul_out_mem x q) (out_inv_mul_mul_out_mem y _)]
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm (x⁻¹ : U))
    (fun q : U ⧸ W.subgroupOf U => m ((q.out⁻¹ * y * (y⁻¹ • q).out : U) : F))

end Grp

section Top
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {U W : Subgroup F} {m : F → ℤ_[p]}

theorem homCorestriction_cont [Fintype (U ⧸ W.subgroupOf U)] (hW : IsOpen (W : Set F)) (hm : IsHom p W m) :
    Continuous (fun x : U => homCorestriction p U W m x) := by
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
  have hev : (fun x : U => homCorestriction p U W m x) =ᶠ[nhds x0]
      fun x : U => ∑ q : U ⧸ W.subgroupOf U, m ((q.out⁻¹ * x * (x0⁻¹ • q).out : U) : F) := by
    filter_upwards [Filter.eventually_all.2 hO] with x hx
    rw [homCorestriction_apply]
    exact Finset.sum_congr rfl fun q _ => by rw [hx q]
  refine ContinuousAt.congr ?_ hev.symm
  apply tendsto_finsetSum
  intro q _
  have hφ : Continuous fun x : U => ((q.out⁻¹ * x * (x0⁻¹ • q).out : U) : F) := by fun_prop
  have hmem : ((q.out⁻¹ * x0 * (x0⁻¹ • q).out : U) : F) ∈ W := out_inv_mul_mul_out_mem x0 q
  exact (hm.1.continuousAt (hW.mem_nhds hmem)).comp
    (f := fun x : U => ((q.out⁻¹ * x * (x0⁻¹ • q).out : U) : F)) (x := x0) hφ.continuousAt

theorem homCorestriction_isHom [Fintype (U ⧸ W.subgroupOf U)] (hW : IsOpen (W : Set F)) (hm : IsHom p W m) :
    IsHom p U (homCorestriction p U W m) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact homCorestriction_cont p hW hm
  · exact homCorestriction_mul p hm ⟨x, hx⟩ ⟨y, hy⟩

theorem nonempty_fintype_quotient_subgroupOf [CompactSpace F] {U W : Subgroup F} (hW : IsOpen (W : Set F)) :
    Nonempty (Fintype (U ⧸ W.subgroupOf U)) := by
  have : Finite (F ⧸ W) := W.quotient_finite_of_isOpen hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨Fintype.ofFinite _⟩

end Top

theorem corestrictionIsContinuousHom_holds : corestrictionIsContinuousHom p := by
  intro F _ _ _ _ _ _ U W _ hW _ m hm
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hW
  exact homCorestriction_isHom p hW hm

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
