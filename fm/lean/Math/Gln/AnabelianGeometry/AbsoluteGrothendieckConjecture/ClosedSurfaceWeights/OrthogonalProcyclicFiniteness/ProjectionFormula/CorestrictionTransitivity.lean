import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Corestriction

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F] {m : F → ℤ_[p]}

theorem homCorestriction_trans_aux {U V W : Subgroup F} (hWV : W ≤ V) (hVU : V ≤ U)
    [Fintype (U ⧸ V.subgroupOf U)] [Fintype (V ⧸ W.subgroupOf V)] [Fintype (U ⧸ W.subgroupOf U)]
    (hm : IsHom p W m) (x : U) :
    homCorestriction p U V (homCorestriction p V W m) x = homCorestriction p U W m x := by
  classical
  set ι : V →* U := Subgroup.inclusion hVU with hι
  let y : U ⧸ V.subgroupOf U → V := fun q =>
    ⟨((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F), out_inv_mul_mul_out_mem x q⟩
  have hy : ∀ q, ι (y q) = q.out⁻¹ * x * (x⁻¹ • q).out := fun q => Subtype.ext rfl
  let e : (U ⧸ V.subgroupOf U) × (V ⧸ W.subgroupOf V) → U ⧸ W.subgroupOf U :=
    fun z => ((z.1.out * ι z.2.out : U) : U ⧸ W.subgroupOf U)
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨q, r⟩ ⟨q', r'⟩ h
      have h1 := QuotientGroup.eq.mp h
      have hq : q = q' := by
        rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
        apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_subgroupOf]
        have e1 : q.out⁻¹ * q'.out =
            ι r.out * ((q.out * ι r.out)⁻¹ * (q'.out * ι r'.out)) * (ι r'.out)⁻¹ := by group
        rw [e1, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
        exact V.mul_mem (V.mul_mem (r.out).2 (hWV (Subgroup.mem_subgroupOf.mp h1)))
          (V.inv_mem (r'.out).2)
      subst hq
      have e2 : (q.out * ι r.out)⁻¹ * (q.out * ι r'.out) = ι (r.out⁻¹ * r'.out) := by
        rw [map_mul, map_inv]; group
      rw [e2] at h1
      have hr : r = r' := by
        rw [← QuotientGroup.out_eq' r, ← QuotientGroup.out_eq' r']
        exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp h1))
      rw [hr]
    · intro Q
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective Q
      let q : U ⧸ V.subgroupOf U := (u : U ⧸ V.subgroupOf U)
      have hv : ((q.out⁻¹ * u : U) : F) ∈ V := inv_mul_mem_of_mk_eq_subgroupOf (QuotientGroup.out_eq' q)
      let v : V := ⟨_, hv⟩
      refine ⟨(q, (v : V ⧸ W.subgroupOf V)), ?_⟩
      apply QuotientGroup.eq.mpr
      have hιv : ι v = q.out⁻¹ * u := Subtype.ext rfl
      have e3 : (q.out * ι (v : V ⧸ W.subgroupOf V).out)⁻¹ * u =
          ι (((v : V ⧸ W.subgroupOf V).out)⁻¹ * v) := by
        rw [map_mul, map_inv, hιv]; group
      rw [Subgroup.mem_subgroupOf, e3]
      exact inv_mul_mem_of_mk_eq_subgroupOf (QuotientGroup.out_eq' _)
  let g := Function.surjInv he.2
  have hge : ∀ z, g (e z) = z := Function.leftInverse_surjInv he
  have heg : ∀ Q, e (g Q) = Q := Function.surjInv_eq he.2
  let S : U ⧸ W.subgroupOf U → U := fun Q => (g Q).1.out * ι (g Q).2.out
  have hS : ∀ Q, (S Q : U ⧸ W.subgroupOf U) = Q := fun Q => heg Q
  have hSe : ∀ z, S (e z) = z.1.out * ι z.2.out := fun z => by simp only [S, hge]
  have hact : ∀ q r, x⁻¹ • e (q, r) = e (x⁻¹ • q, (y q)⁻¹ • r) := by
    intro q r
    show x⁻¹ • ((q.out * ι r.out : U) : U ⧸ W.subgroupOf U) = _
    rw [smul_mk_subgroupOf]
    apply QuotientGroup.eq.mpr
    have e4 : (x⁻¹ * (q.out * ι r.out))⁻¹ * ((x⁻¹ • q).out * ι ((y q)⁻¹ • r).out) =
        ι (r.out⁻¹ * y q * ((y q)⁻¹ • r).out) := by
      rw [map_mul, map_mul, map_inv, hy]; group
    rw [e4, Subgroup.mem_subgroupOf]
    exact out_inv_mul_mul_out_mem (y q) r
  rw [homCorestriction_sec p hm S hS x, homCorestriction_apply p]
  rw [← Fintype.sum_bijective e he (fun z => m (((S (e z))⁻¹ * x * S (x⁻¹ • e z) : U) : F))
    (fun Q => m (((S Q)⁻¹ * x * S (x⁻¹ • Q) : U) : F)) (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) = ((y q : V) : F) from rfl,
    homCorestriction_apply p (y q)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hact, hSe, hSe]
  have e5 : ((q, r).1.out * ι (q, r).2.out)⁻¹ * x *
      ((x⁻¹ • q, (y q)⁻¹ • r).1.out * ι (x⁻¹ • q, (y q)⁻¹ • r).2.out) =
      ι (r.out⁻¹ * y q * ((y q)⁻¹ • r).out) := by
    simp only
    rw [map_mul, map_mul, map_inv, hy]; group
  rw [e5]
  rfl

end Grp

theorem corestrictionTransitive_holds : corestrictionTransitive p := by
  intro F _ _ _ _ _ _ U V W _ hV hW hWV hVU m hm x hx
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hV
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := V) hW
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hW
  exact homCorestriction_trans_aux p hWV hVU hm ⟨x, hx⟩

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
