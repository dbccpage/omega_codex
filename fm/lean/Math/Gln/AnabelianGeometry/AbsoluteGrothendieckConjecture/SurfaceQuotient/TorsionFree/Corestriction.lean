import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {G : Type} [Group G] {M : Type} [AddCommGroup M]

theorem finite_quotient_subgroupOf_of_isOpen [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (V W : Subgroup G)
    (hWo : IsOpen (W : Set G)) : Finite (V ⧸ W.subgroupOf V) := by
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finite_quotient_of_finiteIndex

theorem corestriction_map (V W : Subgroup G) [Finite (V ⧸ W.subgroupOf V)] {M' : Type} [AddCommGroup M']
    (f : M →+ M') (β : G → M) (r : G) : cor V W (fun y => f (β y)) r = f (cor V W β r) := by
  have := Fintype.ofFinite (V ⧸ W.subgroupOf V)
  unfold cor
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]

theorem corestriction_sub (V W : Subgroup G) [Finite (V ⧸ W.subgroupOf V)] (β β' : G → M) (r : G) :
    cor V W (fun y => β y - β' y) r = cor V W β r - cor V W β' r := by
  have := Fintype.ofFinite (V ⧸ W.subgroupOf V)
  unfold cor
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib]

theorem corestriction_congr (V W : Subgroup G) {β β' : G → M} {r : G}
    (h : ∀ v ∈ V, β (v⁻¹ * r * v) = β' (v⁻¹ * r * v)) : cor V W β r = cor V W β' r := by
  unfold cor
  exact finsum_congr fun q => h _ (Quotient.out q).2

theorem inv_mul_mul_mem_of_normal {R : Subgroup G} (hR : R.Normal) {r : G} (hr : r ∈ R) (v : G) : v⁻¹ * r * v ∈ R := by
  simpa using hR.conj_mem r hr v⁻¹

theorem corestriction_eq_finsum_transversal {R A C : Subgroup G} (hR : R.Normal) {β : G → M}
    (hβ : ∀ c ∈ C, ∀ r ∈ R, β (c * r * c⁻¹) = β r) {T : Type} (σ : T → A)
    (hb : Function.Bijective fun t : T => (σ t : A ⧸ C.subgroupOf A))
    {r : G} (hr : r ∈ R) : cor A C β r = ∑ᶠ t, β ((σ t : G)⁻¹ * r * σ t) := by
  unfold cor
  refine (finsum_eq_of_bijective _ hb fun t => ?_).symm
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (C.subgroupOf A) (σ t)
  rw [hc, ← hβ _ (C.inv_mem (Subgroup.mem_subgroupOf.1 c.2)) _ (inv_mul_mul_mem_of_normal hR hr (σ t))]
  congr 1
  simp [mul_assoc]

theorem corestriction_conj (R V W : Subgroup G) [hR : R.Normal] [hV : V.Normal] [hW : W.Normal]
    [Finite (V ⧸ W.subgroupOf V)] {β : G → M} (hβ : ∀ w ∈ W, ∀ r ∈ R, β (w * r * w⁻¹) = β r)
    (y : G) {r : G} (hr : r ∈ R) :
    cor V W (fun s => β (y * s * y⁻¹)) r = cor V W β (y * r * y⁻¹) := by
  rw [corestriction_eq_finsum_transversal hR hβ (fun q : V ⧸ W.subgroupOf V =>
    (⟨y * (q.out : G) * y⁻¹, hV.conj_mem _ q.out.2 y⟩ : V)) ?_ (hR.conj_mem r hr y)]
  · unfold cor
    refine finsum_congr fun q => ?_
    congr 1
    simp [mul_assoc]
  · rw [← Finite.injective_iff_bijective]
    intro q q' h
    have h1 := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
    have h2 := inv_mul_mul_mem_of_normal hW h1 y
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    simpa [mul_assoc] using h2

theorem corestriction_trans {R A B C : Subgroup G} (hR : R.Normal) (hBA : B ≤ A) (hCB : C ≤ B)
    {β : G → M} (hβ : ∀ c ∈ C, ∀ r ∈ R, β (c * r * c⁻¹) = β r) [Finite (A ⧸ B.subgroupOf A)]
    [Finite (B ⧸ C.subgroupOf B)] {r : G} (hr : r ∈ R) :
    cor A C β r = cor A B (cor B C β) r := by
  have := Fintype.ofFinite (A ⧸ B.subgroupOf A)
  have := Fintype.ofFinite (B ⧸ C.subgroupOf B)
  rw [corestriction_eq_finsum_transversal hR hβ (fun z : (A ⧸ B.subgroupOf A) × (B ⧸ C.subgroupOf B) =>
    z.1.out * (⟨z.2.out, hBA z.2.out.2⟩ : A)) ?_ hr]
  · unfold cor
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
    congr 1
    simp [mul_assoc]
  · constructor
    · rintro ⟨s, u⟩ ⟨s', u'⟩ h
      have h1 := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
      have h2 := B.mul_mem (B.mul_mem u.out.2 (hCB h1)) (B.inv_mem u'.out.2)
      have hs : s = s' := by
        rw [← s.out_eq', ← s'.out_eq']
        refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
        simpa [mul_assoc] using h2
      subst hs
      have hu : u = u' := by
        rw [← u.out_eq', ← u'.out_eq']
        refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
        simpa [mul_assoc] using h1
      rw [hu]
    · intro q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      have hb : (((a : A ⧸ B.subgroupOf A).out⁻¹ * a : A) : G) ∈ B :=
        Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (C.subgroupOf B) ⟨_, hb⟩
      refine ⟨((a : A ⧸ B.subgroupOf A), ((⟨_, hb⟩ : B) : B ⧸ C.subgroupOf B)), ?_⟩
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
      have h3 := C.inv_mem (Subgroup.mem_subgroupOf.1 c.2)
      simp only [hc]
      simpa [mul_assoc] using h3

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
