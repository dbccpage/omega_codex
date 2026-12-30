import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.Congruence

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section

section
variable {G : Type} [Group G] {M : Type} [AddCommGroup M]

theorem cl_mk_eq {A C : Subgroup G} {x y : A} :
    ((x : A ⧸ C.subgroupOf A) = (y : A ⧸ C.subgroupOf A)) ↔ (x : G)⁻¹ * y ∈ C := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp

def cl_o {A C : Subgroup G} (q : A ⧸ C.subgroupOf A) : G := ((q.out : A) : G)

theorem cl_o_mem {A C : Subgroup G} (q : A ⧸ C.subgroupOf A) : cl_o q ∈ A := (q.out).2

theorem cl_out_mem {A C : Subgroup G} (q : A ⧸ C.subgroupOf A) (x : A)
    (hx : (x : A ⧸ C.subgroupOf A) = q) : (cl_o q)⁻¹ * x ∈ C := by
  subst hx
  exact cl_mk_eq.mp (QuotientGroup.out_eq' _)

theorem cl_o_eq {A C : Subgroup G} {q q' : A ⧸ C.subgroupOf A} (h : (cl_o q)⁻¹ * cl_o q' ∈ C) :
    q = q' := by
  have := (cl_mk_eq (x := q.out) (y := q'.out)).mpr h
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this

theorem cl_cor_sum [TopologicalSpace G] [TopologicalSpace M] {A C : Subgroup G}
    [Fintype (A ⧸ C.subgroupOf A)] (β : G → M) (r : G) :
    cor A C β r = ∑ q : A ⧸ C.subgroupOf A, β ((cl_o q)⁻¹ * r * cl_o q) :=
  finsum_eq_sum_of_fintype _

theorem cl_cor_tr [TopologicalSpace G] [TopologicalSpace M] {R A C : Subgroup G} (hR : R.Normal) {β : G → M}
    (hβ : ∀ c ∈ C, ∀ r ∈ R, β (c * r * c⁻¹) = β r) {T : Type} [Fintype T] (σ : T → G)
    (hσ : ∀ t, σ t ∈ A)
    (hb : Function.Bijective fun t : T => ((⟨σ t, hσ t⟩ : A) : A ⧸ C.subgroupOf A))
    {r : G} (hr : r ∈ R) : cor A C β r = ∑ t, β ((σ t)⁻¹ * r * σ t) := by
  classical
  have hQ : Finite (A ⧸ C.subgroupOf A) := Finite.of_surjective _ hb.2
  letI := Fintype.ofFinite (A ⧸ C.subgroupOf A)
  rw [cl_cor_sum]
  refine (Fintype.sum_bijective _ hb _ _ (fun t => ?_)).symm
  have hc := cl_out_mem (C := C) (((⟨σ t, hσ t⟩ : A) : A ⧸ C.subgroupOf A)) ⟨σ t, hσ t⟩ rfl
  set o : G := cl_o (((⟨σ t, hσ t⟩ : A) : A ⧸ C.subgroupOf A))
  have key : o⁻¹ * r * o = (o⁻¹ * σ t) * ((σ t)⁻¹ * r * σ t) * (o⁻¹ * σ t)⁻¹ := by group
  simp only at hc ⊢
  rw [key, hβ _ hc _ (cl_conj_mem hR hr _)]

theorem cl_cor_trans [TopologicalSpace G] [TopologicalSpace M] {R A B C : Subgroup G} (hR : R.Normal)
    (hBA : B ≤ A) (hCB : C ≤ B)
    {β : G → M} (hβ : ∀ c ∈ C, ∀ r ∈ R, β (c * r * c⁻¹) = β r) [Finite (A ⧸ B.subgroupOf A)]
    [Finite (B ⧸ C.subgroupOf B)] {r : G} (hr : r ∈ R) : cor A C β r = cor A B (cor B C β) r := by
  classical
  letI := Fintype.ofFinite (A ⧸ B.subgroupOf A)
  letI := Fintype.ofFinite (B ⧸ C.subgroupOf B)
  have hσ : ∀ x : (A ⧸ B.subgroupOf A) × (B ⧸ C.subgroupOf B), cl_o x.1 * cl_o x.2 ∈ A :=
    fun x => A.mul_mem (cl_o_mem _) (hBA (cl_o_mem _))
  have hb : Function.Bijective fun x : (A ⧸ B.subgroupOf A) × (B ⧸ C.subgroupOf B) =>
      ((⟨cl_o x.1 * cl_o x.2, hσ x⟩ : A) : A ⧸ C.subgroupOf A) := by
    constructor
    · rintro ⟨q1, q2⟩ ⟨q1', q2'⟩ h
      rw [cl_mk_eq] at h
      simp only at h
      have hq1 : q1 = q1' := by
        refine cl_o_eq ?_
        have e : (cl_o q1)⁻¹ * cl_o q1' =
            cl_o q2 * ((cl_o q1 * cl_o q2)⁻¹ * (cl_o q1' * cl_o q2')) * (cl_o q2')⁻¹ := by group
        rw [e]
        exact B.mul_mem (B.mul_mem (cl_o_mem _) (hCB h)) (B.inv_mem (cl_o_mem _))
      subst hq1
      have hq2 : q2 = q2' := by
        refine cl_o_eq ?_
        have e : (cl_o q2)⁻¹ * cl_o q2' = (cl_o q1 * cl_o q2)⁻¹ * (cl_o q1 * cl_o q2') := by group
        rw [e]; exact h
      rw [hq2]
    · intro q
      have hb1 := cl_out_mem ((q.out : A) : A ⧸ B.subgroupOf A) q.out rfl
      have hc2 := cl_out_mem (((⟨_, hb1⟩ : B) : B ⧸ C.subgroupOf B)) ⟨_, hb1⟩ rfl
      refine ⟨(((q.out : A) : A ⧸ B.subgroupOf A), (((⟨_, hb1⟩ : B) : B ⧸ C.subgroupOf B))), ?_⟩
      have : ((⟨cl_o ((q.out : A) : A ⧸ B.subgroupOf A) * cl_o (((⟨_, hb1⟩ : B) : B ⧸ C.subgroupOf B)),
          hσ (_, _)⟩ : A) : A ⧸ C.subgroupOf A) = ((q.out : A) : A ⧸ C.subgroupOf A) := by
        rw [cl_mk_eq]
        simp only at hc2 ⊢
        rw [mul_inv_rev, mul_assoc]
        exact hc2
      exact this.trans (QuotientGroup.out_eq' q)
  rw [cl_cor_tr hR hβ _ hσ hb hr, Fintype.sum_prod_type, cl_cor_sum]
  refine Finset.sum_congr rfl fun q1 _ => ?_
  rw [cl_cor_sum]
  refine Finset.sum_congr rfl fun q2 _ => ?_
  congr 1
  group

theorem cl_cor_inv [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [IsTopologicalAddGroup M]
    {R A C : Subgroup G} (hR : R.Normal) [Finite (A ⧸ C.subgroupOf A)] {β : G → M}
    (hβ : Inv R C β) : Inv R A (cor A C β) := by
  classical
  letI := Fintype.ofFinite (A ⧸ C.subgroupOf A)
  obtain ⟨⟨hc, ha⟩, hi⟩ := hβ
  refine ⟨⟨?_, fun y hy z hz => ?_⟩, fun u hu r hr => ?_⟩
  · have : (cor A C β) = fun r => ∑ q : A ⧸ C.subgroupOf A, β ((cl_o q)⁻¹ * r * cl_o q) :=
      funext fun r => cl_cor_sum β r
    rw [this]
    exact continuousOn_finset_sum _ fun q _ => hc.comp
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      (fun r hr => cl_conj_mem hR hr _)
  · rw [cl_cor_sum, cl_cor_sum, cl_cor_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show (cl_o q)⁻¹ * (y * z) * cl_o q = ((cl_o q)⁻¹ * y * cl_o q) * ((cl_o q)⁻¹ * z * cl_o q) by
      group]
    exact ha _ (cl_conj_mem hR hy _) _ (cl_conj_mem hR hz _)
  · have hσ : ∀ q : A ⧸ C.subgroupOf A, u⁻¹ * cl_o q ∈ A :=
      fun q => A.mul_mem (A.inv_mem hu) (cl_o_mem q)
    have hb : Function.Bijective fun q : A ⧸ C.subgroupOf A =>
        ((⟨u⁻¹ * cl_o q, hσ q⟩ : A) : A ⧸ C.subgroupOf A) := by
      constructor
      · intro q q' h
        rw [cl_mk_eq] at h
        refine cl_o_eq ?_
        have e : (cl_o q)⁻¹ * cl_o q' = (u⁻¹ * cl_o q)⁻¹ * (u⁻¹ * cl_o q') := by group
        rw [e]; exact h
      · intro q'
        have hm := cl_out_mem (((⟨u, hu⟩ * q'.out : A) : A ⧸ C.subgroupOf A)) (⟨u, hu⟩ * q'.out) rfl
        refine ⟨(((⟨u, hu⟩ * q'.out : A) : A ⧸ C.subgroupOf A)), ?_⟩
        have : ((⟨u⁻¹ * cl_o (((⟨u, hu⟩ * q'.out : A) : A ⧸ C.subgroupOf A)), hσ _⟩ : A) :
            A ⧸ C.subgroupOf A) = (q'.out : A ⧸ C.subgroupOf A) := by
          rw [cl_mk_eq]
          simp only [Subgroup.coe_mul] at hm ⊢
          rw [mul_inv_rev, inv_inv, mul_assoc]
          exact hm
        exact this.trans (QuotientGroup.out_eq' q')
    have := cl_cor_tr hR (fun c hc r hr => hi c hc r hr) _ hσ hb hr
    rw [this, cl_cor_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    group

theorem cl_fin [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (A C : Subgroup G)
    (hC : IsOpen (C : Set G)) : Finite (A ⧸ C.subgroupOf A) := by
  haveI : Finite (G ⧸ C) := Subgroup.quotient_finite_of_isOpen C hC
  haveI : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finite_quotient_of_finiteIndex
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
