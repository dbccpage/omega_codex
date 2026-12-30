import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {G M : Type} [Group G] [AddCommGroup M]

theorem on_conj_mem {R : Subgroup G} (hR : R.Normal) (g : G) {r : G} (hr : r ∈ R) :
    g⁻¹ * r * g ∈ R := by
  have h := hR.conj_mem r hr g⁻¹
  rwa [inv_inv] at h

theorem on_mk_eq {A C : Subgroup G} (a b : A) :
    (a : A ⧸ C.subgroupOf A) = (b : A ⧸ C.subgroupOf A) ↔ (a : G)⁻¹ * b ∈ C := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; rfl

theorem on_out_mem {A C : Subgroup G} (a : A) :
    ((Quotient.out (a : A ⧸ C.subgroupOf A) : A) : G)⁻¹ * a ∈ C :=
  (on_mk_eq _ a).1 (QuotientGroup.out_eq' _)

theorem on_q_eq {A C : Subgroup G} {q q' : A ⧸ C.subgroupOf A}
    (h : ((Quotient.out q : A) : G)⁻¹ * (Quotient.out q' : A) ∈ C) : q = q' :=
  (QuotientGroup.out_eq' q).symm.trans (((on_mk_eq _ _).2 h).trans (QuotientGroup.out_eq' q'))

theorem on_cor_tr {R A C : Subgroup G} (hR : R.Normal) {β : G → M}
    (hβ : ∀ c ∈ C, ∀ r ∈ R, β (c * r * c⁻¹) = β r) {T : Type} [Fintype T] (σ : T → G)
    (hσ : ∀ t, σ t ∈ A)
    (hb : Function.Bijective fun t : T => ((⟨σ t, hσ t⟩ : A) : A ⧸ C.subgroupOf A))
    {r : G} (hr : r ∈ R) : cor A C β r = ∑ t, β ((σ t)⁻¹ * r * σ t) := by
  have : Finite (A ⧸ C.subgroupOf A) := Finite.of_surjective _ hb.2
  have := Fintype.ofFinite (A ⧸ C.subgroupOf A)
  rw [cor, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_bijective _ hb _ _ fun t => ?_).symm
  have hc := on_out_mem (C := C) (⟨σ t, hσ t⟩ : A)
  have h := hβ _ (C.inv_mem hc) _
    (on_conj_mem hR (Quotient.out ((⟨σ t, hσ t⟩ : A) : A ⧸ C.subgroupOf A) : A) hr)
  refine Eq.trans ?_ h
  congr 1
  simp only []
  group

theorem on_cor_trans {R A B C : Subgroup G} (hR : R.Normal) (hBA : B ≤ A) (hCB : C ≤ B) {β : G → M}
    (hβ : ∀ c ∈ C, ∀ r ∈ R, β (c * r * c⁻¹) = β r) [Finite (A ⧸ B.subgroupOf A)]
    [Finite (B ⧸ C.subgroupOf B)] {r : G} (hr : r ∈ R) : cor A C β r = cor A B (cor B C β) r := by
  have := Fintype.ofFinite (A ⧸ B.subgroupOf A)
  have := Fintype.ofFinite (B ⧸ C.subgroupOf B)
  have hσ : ∀ t : (A ⧸ B.subgroupOf A) × (B ⧸ C.subgroupOf B),
      ((Quotient.out t.1 : A) : G) * (Quotient.out t.2 : B) ∈ A :=
    fun t => A.mul_mem (Quotient.out t.1 : A).2 (hBA (Quotient.out t.2 : B).2)
  have hb : Function.Bijective fun t : (A ⧸ B.subgroupOf A) × (B ⧸ C.subgroupOf B) =>
      ((⟨_, hσ t⟩ : A) : A ⧸ C.subgroupOf A) := by
    constructor
    · rintro ⟨q1, s1⟩ ⟨q2, s2⟩ h
      have h' : (((Quotient.out q1 : A) : G) * (Quotient.out s1 : B))⁻¹ *
          (((Quotient.out q2 : A) : G) * (Quotient.out s2 : B)) ∈ C := (on_mk_eq _ _).1 h
      have hq : q1 = q2 := by
        apply on_q_eq
        have h2 := B.mul_mem (B.mul_mem (Quotient.out s1 : B).2 (hCB h')) (B.inv_mem (Quotient.out s2 : B).2)
        convert h2 using 1
        group
      subst hq
      have hs : s1 = s2 := by
        apply on_q_eq
        convert h' using 1
        group
      rw [hs]
    · intro Q
      have h1 := on_out_mem (C := B) (Quotient.out Q : A)
      have h2 := on_out_mem (C := C) (⟨_, h1⟩ : B)
      refine ⟨(((Quotient.out Q : A) : A ⧸ B.subgroupOf A), ((⟨_, h1⟩ : B) : B ⧸ C.subgroupOf B)), ?_⟩
      refine Eq.trans ((on_mk_eq _ (Quotient.out Q : A)).2 ?_) (QuotientGroup.out_eq' Q)
      convert h2 using 1
      simp only [mul_inv_rev, mul_assoc]
  rw [on_cor_tr hR hβ _ hσ hb hr, cor, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cor, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [mul_inv_rev, mul_assoc]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
