import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
open UnitaryTraceComparison
variable {G : Type} [Group G] (J N M Nm : Subgroup G)
def Fac : Prop := ∀ j ∈ J, ∃ a ∈ N ⊓ J, ∃ b ∈ M ⊓ J, ∃ c ∈ Nm ⊓ J, j = a * b * c
structure Pos (t : G) : Prop where
  n : ∀ a ∈ N ⊓ J, t * a * t⁻¹ ∈ N ⊓ J
  nf : ∀ a ∈ N, t⁻¹ * a * t ∈ N
  m1 : ∀ b ∈ M ⊓ J, t * b * t⁻¹ ∈ M ⊓ J
  m2 : ∀ b ∈ M ⊓ J, t⁻¹ * b * t ∈ M ⊓ J
  c : ∀ c ∈ Nm ⊓ J, t⁻¹ * c * t ∈ Nm ⊓ J
variable {J N M Nm}
theorem Pos.mul {t t' : G} (h : Pos J N M Nm t) (h' : Pos J N M Nm t') : Pos J N M Nm (t * t') where
  n a ha := by simpa [mul_assoc] using h.n _ (h'.n a ha)
  nf a ha := by simpa [mul_assoc] using h'.nf _ (h.nf a ha)
  m1 b hb := by simpa [mul_assoc] using h.m1 _ (h'.m1 b hb)
  m2 b hb := by simpa [mul_assoc] using h'.m2 _ (h.m2 b hb)
  c x hx := by simpa [mul_assoc] using h'.c _ (h.c x hx)
theorem jt (hF : Fac J N M Nm) {t : G} (ht : Pos J N M Nm t) {j : G} (hj : j ∈ J) :
    ∃ a ∈ N ⊓ J, ∃ j' ∈ J, j * t = a * t * j' := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hF j hj
  exact ⟨a, ha, (t⁻¹ * b * t) * (t⁻¹ * c * t), mul_mem (ht.m2 b hb).2 (ht.c c hc).2, by group⟩
theorem contracting_mul_mem_doubleCoset (hF : Fac J N M Nm) {t t' : G} (ht : Pos J N M Nm t) (ht' : Pos J N M Nm t') {j : G} (hj : j ∈ J) :
    ∃ j1 ∈ J, ∃ j2 ∈ J, t * j * t' = j1 * (t * t') * j2 := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hF j hj
  exact ⟨(t * a * t⁻¹) * (t * b * t⁻¹), mul_mem (ht.n a ha).2 (ht.m1 b hb).2, t'⁻¹ * c * t', (ht'.c c hc).2, by group⟩
theorem mk_out (x : G) : ∃ u ∈ J, (x : G ⧸ J).out = x * u := by
  obtain ⟨u, h⟩ := QuotientGroup.mk_out_eq_mul J x
  exact ⟨u, u.2, h⟩
theorem out_dc' {t c} (h : c ∈ dc J t) : ∃ u ∈ J, ∃ u' ∈ J, c.out = u * t * u' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', h', e⟩ := mk_out (J := J) (u * t)
  exact ⟨u, hu, u', h', e⟩
def img (t' : G) (c : G ⧸ J) : Set (G ⧸ J) := (fun c' : G ⧸ J => ((c.out * c'.out : G) : G ⧸ J)) '' dc J t'
theorem inj (c : G ⧸ J) (t' : G) : Set.InjOn (fun c' : G ⧸ J => ((c.out * c'.out : G) : G ⧸ J)) (dc J t') := by
  intro x _ y _ e
  simp only [QuotientGroup.eq, mul_inv_rev] at e
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact QuotientGroup.eq.2 (by simpa [mul_assoc] using e)
variable {t t' : G}
theorem img_sub (hF : Fac J N M Nm) (ht : Pos J N M Nm t) (ht' : Pos J N M Nm t') {c} (hc : c ∈ dc J t) :
    img t' c ⊆ dc J (t * t') := by
  rintro _ ⟨c', hc', rfl⟩
  obtain ⟨u1, h1, u2, h2, e1⟩ := out_dc' hc
  obtain ⟨u3, h3, u4, h4, e2⟩ := out_dc' hc'
  obtain ⟨j1, hj1, j2, hj2, e⟩ := contracting_mul_mem_doubleCoset hF ht ht' (mul_mem h2 h3)
  have k : c.out * c'.out = (u1 * j1 * (t * t')) * (j2 * u4) := by
    rw [e1, e2]
    calc _ = u1 * (t * (u2 * u3) * t') * u4 := by group
      _ = _ := by rw [e]; group
  refine ⟨u1 * j1, mul_mem h1 hj1, ?_⟩
  show ((c.out * c'.out : G) : G ⧸ J) = _
  rw [k]
  refine QuotientGroup.eq.2 ?_
  rw [show (u1 * j1 * (t * t') * (j2 * u4))⁻¹ * (u1 * j1 * (t * t')) = (j2 * u4)⁻¹ by group]
  exact inv_mem (mul_mem hj2 h4)
theorem cover (hF : Fac J N M Nm) (ht : Pos J N M Nm t) (ht' : Pos J N M Nm t') :
    dc J (t * t') ⊆ ⋃ c ∈ dc J t, img t' c := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨a, ha, j', hj', e⟩ := jt hF (ht.mul ht') hu
  obtain ⟨w, hw, ew⟩ := mk_out (J := J) (a * t)
  obtain ⟨w', hw', ew'⟩ := mk_out (J := J) (w⁻¹ * t')
  refine Set.mem_iUnion₂.2 ⟨_, ⟨a, ha.2, rfl⟩, _, ⟨w⁻¹, inv_mem hw, rfl⟩, ?_⟩
  simp only
  rw [ew, ew', e]
  refine QuotientGroup.eq.2 ?_
  rw [show (a * t * w * (w⁻¹ * t' * w'))⁻¹ * (a * (t * t') * j') = w'⁻¹ * j' by group]
  exact mul_mem (inv_mem hw') hj'
theorem norm_form (hF : Fac J N M Nm) (ht : Pos J N M Nm t) (ht' : Pos J N M Nm t') {c c'} (hc : c ∈ dc J t)
    (hc' : c' ∈ dc J t') : ∃ a ∈ N ⊓ J, ∃ b ∈ N ⊓ J, ∃ k ∈ J, c = ((a * t : G) : G ⧸ J) ∧
      c.out * c'.out = a * t * b * t' * k := by
  obtain ⟨u1, h1, u2, h2, e1⟩ := out_dc' hc
  obtain ⟨u3, h3, u4, h4, e2⟩ := out_dc' hc'
  obtain ⟨a, ha, j, hj, e⟩ := jt hF ht h1
  obtain ⟨b, hb, j', hj', e'⟩ := jt hF ht' (mul_mem (mul_mem hj h2) h3)
  have k1 : c.out = a * t * (j * u2) := by rw [e1, mul_assoc u1, ← mul_assoc, e]; group
  refine ⟨a, ha, b, hb, j' * u4, mul_mem hj' h4, ?_, ?_⟩
  · rw [← Quotient.out_eq c, k1]
    show ((a * t * (j * u2) : G) : G ⧸ J) = _
    refine QuotientGroup.eq.2 ?_
    rw [show (a * t * (j * u2))⁻¹ * (a * t) = (j * u2)⁻¹ by group]
    exact inv_mem (mul_mem hj h2)
  · rw [k1, e2]
    calc _ = a * t * ((j * u2 * u3) * t') * u4 := by group
      _ = _ := by rw [e']; group
theorem disj (hF : Fac J N M Nm) (ht : Pos J N M Nm t) (ht' : Pos J N M Nm t') :
    (dc J t).PairwiseDisjoint (img t') := by
  intro c1 h1 c2 h2 hne
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x1, hx1, rfl⟩ ⟨x2, hx2, e⟩
  apply hne
  obtain ⟨a1, ha1, b1, hb1, k1, hk1, ec1, e1⟩ := norm_form hF ht ht' h1 hx1
  obtain ⟨a2, ha2, b2, hb2, k2, hk2, ec2, e2⟩ := norm_form hF ht ht' h2 hx2
  simp only [e1, e2] at e
  have e := QuotientGroup.eq.1 e
  set u := a2⁻¹ * a1
  have hu : u ∈ N ⊓ J := (N ⊓ J).mul_mem ((N ⊓ J).inv_mem ha2) ha1
  set x := t'⁻¹ * (b2⁻¹ * (t⁻¹ * u * t) * b1) * t'
  have hxJ : x ∈ J := by
    have := mul_mem (mul_mem hk2 e) (inv_mem hk1)
    convert this using 1; simp only [x, u]; group
  have hxN : x ∈ N := ht'.nf _ (N.mul_mem (N.mul_mem (N.inv_mem (Subgroup.mem_inf.1 hb2).1) (ht.nf u (Subgroup.mem_inf.1 hu).1)) (Subgroup.mem_inf.1 hb1).1)
  have h3 := (ht'.n x ⟨hxN, hxJ⟩).2
  have h4 : t⁻¹ * u * t ∈ J := by
    have := J.mul_mem (J.mul_mem (Subgroup.mem_inf.1 hb2).2 h3) (J.inv_mem (Subgroup.mem_inf.1 hb1).2)
    convert this using 1; simp only [x]; group
  rw [ec1, ec2]
  refine QuotientGroup.eq.2 ?_
  convert inv_mem h4 using 1; simp only [u]; group
theorem act {Y : Type} [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ G Y) {y : Y}
    (hy : ∀ j ∈ J, π j y = y) (g : G) (d : G ⧸ J) :
    π g (π d.out y) = π (((g * d.out : G) : G ⧸ J)).out y := by
  obtain ⟨u, hu, e⟩ := mk_out (J := J) (g * d.out)
  rw [e, map_mul, Module.End.mul_apply, hy u hu, map_mul, Module.End.mul_apply]
theorem hecke_mul_of_contracting {Y : Type} [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ G Y) (hF : Fac J N M Nm)
    (ht : Pos J N M Nm t) (ht' : Pos J N M Nm t') (hf : ∀ s, (dc J s).Finite) {y : Y} (hy : ∀ j ∈ J, π j y = y) :
    ∑ᶠ c ∈ dc J t, π c.out (∑ᶠ c' ∈ dc J t', π c'.out y) = ∑ᶠ c ∈ dc J (t * t'), π c.out y := by
  have e1 : ∀ c, π c.out (∑ᶠ c' ∈ dc J t', π c'.out y) = ∑ᶠ d ∈ img t' c, π d.out y := fun c => by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hf t'), map_sum, ← finsum_mem_eq_finite_toFinset_sum _ (hf t'),
      img, finsum_mem_image (inj c t')]
    exact finsum_mem_congr rfl fun d _ => act π hy _ _
  simp only [e1]
  rw [← finsum_mem_biUnion (disj hF ht ht') (hf t) (fun c _ => (hf t').image _)]
  have hU : ⋃ c ∈ dc J t, img t' c = dc J (t * t') :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun c hc => img_sub hF ht ht' hc) (cover hF ht ht')
  rw [hU]
end UnitaryBaseChange.ContractingHeckeOperators
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
open UnitaryTraceComparison
variable {G K : Type} [Group G] [Group K] {J N M Nm : Subgroup K}
theorem Pos.comap (φ : G →* K) {t : G} (h : Pos J N M Nm (φ t)) :
    Pos (J.comap φ) (N.comap φ) (M.comap φ) (Nm.comap φ) t where
  n a ha := by
    have := h.n (φ a) ⟨ha.1, ha.2⟩
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  nf a ha := by simpa using h.nf (φ a) ha
  m1 b hb := by
    have := h.m1 (φ b) ⟨hb.1, hb.2⟩
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  m2 b hb := by
    have := h.m2 (φ b) ⟨hb.1, hb.2⟩
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  c x hx := by
    have := h.c (φ x) ⟨hx.1, hx.2⟩
    exact ⟨by simpa using this.1, by simpa using this.2⟩
theorem Fac.comap (φ : G →* K) (hφ : Function.Injective φ)
    (h : ∀ j ∈ J, j ∈ φ.range → ∃ a ∈ N ⊓ J, ∃ b ∈ M ⊓ J, ∃ c ∈ Nm ⊓ J, j = a * b * c ∧
      a ∈ φ.range ∧ b ∈ φ.range ∧ c ∈ φ.range) :
    Fac (J.comap φ) (N.comap φ) (M.comap φ) (Nm.comap φ) := fun j hj => by
  obtain ⟨a, ha, b, hb, c, hc, e, ⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := h _ hj ⟨j, rfl⟩
  exact ⟨a', ⟨ha.1, ha.2⟩, b', ⟨hb.1, hb.2⟩, c', ⟨hc.1, hc.2⟩, hφ (by simpa using e)⟩
theorem finite_dc_comap (φ : G →* K) (t : G) (hf : (dc J (φ t)).Finite) : (dc (J.comap φ) t).Finite := by
  refine Set.Finite.of_finite_image (f := fun c : G ⧸ J.comap φ => ((φ c.out : K) : K ⧸ J)) (hf.subset ?_) ?_
  · rintro _ ⟨c, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨w, hw, e⟩ := mk_out (J := J.comap φ) (u * t)
    refine ⟨φ u, hu, ?_⟩
    simp only [e, map_mul]
    refine QuotientGroup.eq.2 ?_
    rw [show (φ u * φ t * φ w)⁻¹ * (φ u * φ t) = (φ w)⁻¹ by group]
    exact inv_mem hw
  · intro c _ d _ e
    have e := QuotientGroup.eq.1 e
    rw [← Quotient.out_eq c, ← Quotient.out_eq d]
    exact QuotientGroup.eq.2 (show φ (c.out⁻¹ * d.out) ∈ J by simpa using e)
theorem fac_U [StarMul K] (hF : Fac J N M Nm) (hN : ∀ x ∈ N, star x ∈ N) (hM : ∀ x ∈ M, star x ∈ M)
    (hNm : ∀ x ∈ Nm, star x ∈ Nm)
    (hu : ∀ a ∈ N, ∀ a1 ∈ N, ∀ b ∈ M, ∀ b1 ∈ M, ∀ c ∈ Nm, ∀ c1 ∈ Nm, a * b * c = a1 * b1 * c1 → a = a1 ∧ b = b1 ∧ c = c1)
    {j : K} (hj : j ∈ J) (hs : star j * j = 1) : ∃ a ∈ N ⊓ J, ∃ b ∈ M ⊓ J, ∃ c ∈ Nm ⊓ J, j = a * b * c ∧
      star a * a = 1 ∧ star b * b = 1 ∧ star c * c = 1 := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hF j hj
  have e : a * b * c = (star a)⁻¹ * (star b)⁻¹ * (star c)⁻¹ := by
    have h1 : star (a * b * c) = (a * b * c)⁻¹ := eq_inv_of_mul_eq_one_left hs
    rw [star_mul, star_mul] at h1
    calc a * b * c = (star c * star b * star a)⁻¹ := by rw [mul_assoc (star c), h1, inv_inv]
      _ = _ := by group
  obtain ⟨e1, e2, e3⟩ := hu _ ha.1 _ (N.inv_mem (hN _ ha.1)) _ hb.1 _ (M.inv_mem (hM _ hb.1)) _ hc.1 _
    (Nm.inv_mem (hNm _ hc.1)) e
  refine ⟨a, ha, b, hb, c, hc, rfl, ?_, ?_, ?_⟩
  · nth_rewrite 2 [e1]; exact mul_inv_cancel _
  · nth_rewrite 2 [e2]; exact mul_inv_cancel _
  · nth_rewrite 2 [e3]; exact mul_inv_cancel _
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
theorem hecke_one_apply_of_fixed₂ (π : Representation ℂ K Y) {z : Y} (hz : ∀ j ∈ J, π j z = z) :
    ∑ᶠ c ∈ dc J 1, π c.out z = z := by
  have : dc J 1 = {((1 : K) : K ⧸ J)} := by
    ext c
    simp only [dc, mul_one, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact QuotientGroup.eq.2 (by simpa using hu)
    · rintro rfl; exact ⟨1, one_mem _, rfl⟩
  rw [this, finsum_mem_singleton]
  obtain ⟨u, hu, e⟩ := mk_out (J := J) 1
  rw [e, one_mul, hz u hu]
theorem hecke_apply_fixed (π : Representation ℂ K Y) {t : K} (hf : (dc J t).Finite) {y : Y} (hy : ∀ j ∈ J, π j y = y)
    {j : K} (hj : j ∈ J) : π j (∑ᶠ c ∈ dc J t, π c.out y) = ∑ᶠ c ∈ dc J t, π c.out y := by
  have hi : Set.InjOn (fun c : K ⧸ J => ((j * c.out : K) : K ⧸ J)) (dc J t) := fun c _ d _ e => by
    have e := QuotientGroup.eq.1 e
    rw [← Quotient.out_eq c, ← Quotient.out_eq d]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using e)
  have hs : (fun c : K ⧸ J => ((j * c.out : K) : K ⧸ J)) '' dc J t = dc J t := by
    apply Set.Subset.antisymm
    · rintro _ ⟨c, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨w, hw, e⟩ := mk_out (J := J) (u * t)
      refine ⟨j * u, mul_mem hj hu, ?_⟩
      simp only [e]
      refine QuotientGroup.eq.2 ?_
      rw [show (j * (u * t * w))⁻¹ * (j * u * t) = w⁻¹ by group]
      exact inv_mem hw
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, hw, e⟩ := mk_out (J := J) (j⁻¹ * u * t)
      refine ⟨_, ⟨j⁻¹ * u, mul_mem (inv_mem hj) hu, rfl⟩, ?_⟩
      simp only [e]
      refine QuotientGroup.eq.2 ?_
      rw [show (j * (j⁻¹ * u * t * w))⁻¹ * (u * t) = w⁻¹ by group]
      exact inv_mem hw
  calc π j (∑ᶠ c ∈ dc J t, π c.out y) = ∑ᶠ c ∈ dc J t, π j (π c.out y) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, ← finsum_mem_eq_finite_toFinset_sum _ hf]
    _ = ∑ᶠ c ∈ dc J t, π (((j * c.out : K) : K ⧸ J)).out y := finsum_mem_congr rfl fun c _ => act π hy j c
    _ = ∑ᶠ d ∈ (fun c : K ⧸ J => ((j * c.out : K) : K ⧸ J)) '' dc J t, π d.out y := (finsum_mem_image (f := fun d : K ⧸ J => π d.out y) hi).symm
    _ = _ := by rw [hs]
end UnitaryBaseChange.ContractingHeckeOperators
end
end
