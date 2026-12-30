import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {V ι Om ka : Type} [AddCommGroup V] [Field Om] [Field ka]

theorem card_filter_representatives_eq_relIndex {M N₁ N₂ : AddSubgroup V} {R : Finset V} (h2 : N₂ ≤ M) (h1 : M ≤ N₁)
    (hR : ∀ y ∈ N₁, ∃! r, r ∈ R ∧ y - r ∈ N₂) {x : V} (hx : x ∈ N₁) :
    (R.filter fun r => r - x ∈ M).card = N₂.relIndex M := by
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, ← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun r => QuotientAddGroup.mk ⟨r.1 - x, (Finset.mem_filter.1 r.2).2⟩) ⟨fun a b e => ?_, fun c => ?_⟩
  · have e := QuotientAddGroup.eq.1 e
    rw [AddSubgroup.mem_addSubgroupOf] at e
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 a.2
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 b.2
    refine Subtype.ext ((hR b.1 (by simpa using add_mem (h1 hb') hx)).unique ⟨ha, ?_⟩ ⟨hb, by simp⟩)
    convert e using 1
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  · obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hR (m + x) (add_mem (h1 m.2) hx)
    refine ⟨⟨r, Finset.mem_filter.2 ⟨hr, ?_⟩⟩, QuotientAddGroup.eq.2 ?_⟩
    · convert sub_mem m.2 (h2 hr') using 1
      abel
    · rw [AddSubgroup.mem_addSubgroupOf]
      convert hr' using 1
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel

theorem sum_representatives_eq_relIndex_mul_sum {M₁ M₂ N₁ N₂ : AddSubgroup V} {R : Finset V} {S : Finset ι} {s : ι → V} (h2 : N₂ ≤ M₂) (h : M₂ ≤ M₁) (h1 : M₁ ≤ N₁)
    (hR : ∀ y ∈ N₁, ∃! r, r ∈ R ∧ y - r ∈ N₂) (hs : ∀ r ∈ S, s r ∈ M₁) (hS : ∀ y ∈ M₁, ∃! r, r ∈ S ∧ y - s r ∈ M₂)
    {F : V → Om} (F1 : ∀ y, F y ≠ 0 → y ∈ M₁) (F2 : ∀ y, ∀ u ∈ M₂, F (y + u) = F y) :
    ∑ r ∈ R, F r = N₂.relIndex M₂ * ∑ r ∈ S, F (s r) := by
  have F3 : ∀ y z, y - z ∈ M₂ → F z = F y := fun y z e => by simpa using (F2 z _ e).symm
  have : ∀ y, F y = ∑ r ∈ S, if y - s r ∈ M₂ then F (s r) else 0 := fun y => by
    by_cases e : F y = 0
    · rw [e]
      refine (Finset.sum_eq_zero fun r _ => ?_).symm
      split_ifs with q
      exacts [(F3 _ _ q).trans e, rfl]
    · obtain ⟨r, ⟨hr, hr'⟩, u⟩ := hS y (F1 y e)
      rw [Finset.sum_eq_single_of_mem r hr fun b hb ne => if_neg fun q => ne (u b ⟨hb, q⟩), if_pos hr', F3 _ _ hr']
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_representatives_eq_relIndex h2 (h.trans h1) hR (h1 (hs r hr)), nsmul_eq_mul]

theorem exists_representatives_of_relIndex_ne_zero {N₁ N₂ : AddSubgroup V} (h : N₂.relIndex N₁ ≠ 0) :
    ∃ R : Finset V, (∀ r ∈ R, r ∈ N₁) ∧ ∀ y ∈ N₁, ∃! r, r ∈ R ∧ y - r ∈ N₂ := by
  have : Finite (N₁ ⧸ N₂.addSubgroupOf N₁) := Nat.finite_of_card_ne_zero h
  have := Fintype.ofFinite (N₁ ⧸ N₂.addSubgroupOf N₁)
  have k : ∀ (c : N₁ ⧸ N₂.addSubgroupOf N₁) (y : N₁), y.1 - c.out.1 ∈ N₂ ↔ c = QuotientAddGroup.mk y := fun c y => by
    conv_rhs => rw [← c.out_eq]
    refine Iff.trans ?_ QuotientAddGroup.eq.symm
    rw [AddSubgroup.mem_addSubgroupOf, sub_eq_neg_add]
    rfl
  refine ⟨Finset.univ.image fun c : N₁ ⧸ N₂.addSubgroupOf N₁ => c.out.1, fun r hr => ?_, fun y hy => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    exact c.out.2
  · refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (k _ ⟨y, hy⟩).2 rfl⟩, ?_⟩
    rintro r ⟨hr, hr'⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    rw [(k c ⟨y, hy⟩).1 hr']

theorem relIndex_addSubgroup_pi_eq_prod [Fintype ι] (H : ι → AddSubgroup V) (N : AddSubgroup V) :
    (AddSubgroup.pi Set.univ H).relIndex (AddSubgroup.pi Set.univ fun _ => N) = ∏ i, (H i).relIndex N := by
  let f : (ι → N) →+ (ι → V) := N.subtype.compLeft ι
  have h1 : (AddSubgroup.pi Set.univ fun _ => N) = AddSubgroup.map f ⊤ := by
    ext x
    simp only [AddSubgroup.mem_pi, AddSubgroup.mem_map]
    exact ⟨fun h => ⟨fun i => ⟨x i, h i trivial⟩, trivial, rfl⟩, by rintro ⟨y, -, rfl⟩ i -; exact (y i).2⟩
  rw [h1, ← AddSubgroup.relIndex_comap, AddSubgroup.relIndex_top_right]
  exact AddSubgroup.index_pi fun i => (H i).addSubgroupOf N

theorem sum_mul_addChar_eq_ite_relIndex_mul [Module ka V] {M₁ M₂ N₁ N₂ : AddSubgroup V} {R : Finset V} {S : Finset ι} {s : ι → V} (h2 : N₂ ≤ M₂) (h : M₂ ≤ M₁) (h1 : M₁ ≤ N₁)
    (hm : ∀ (c : ka), ∀ u ∈ M₂, c • u ∈ M₂) (hr : ∀ r ∈ R, r ∈ N₁)
    (hR : ∀ y ∈ N₁, ∃! r, r ∈ R ∧ y - r ∈ N₂) (hs : ∀ r ∈ S, s r ∈ M₁) (hS : ∀ y ∈ M₁, ∃! r, r ∈ S ∧ y - s r ∈ M₂)
    {F : V → Om} (F1 : ∀ y, F y ≠ 0 → y ∈ M₁) (F2 : ∀ y, ∀ u ∈ M₂, F (y + u) = F y)
    (l : V →ₗ[ka] ka) {ψ : AddChar ka Om} (hψ : ψ ≠ 1) (hl : ∀ u ∈ N₂, l u = 0) :
    ∑ r ∈ R, F r * ψ (l r) = if ∀ u ∈ M₂, l u = 0 then N₂.relIndex M₂ * ∑ r ∈ S, F (s r) * ψ (l (s r)) else 0 := by
  split_ifs with q
  · exact sum_representatives_eq_relIndex_mul_sum h2 h h1 hR hs hS (F := fun r => F r * ψ (l r)) (fun y e => F1 y (left_ne_zero_of_mul e))
      fun y u hu => by simp only [F2 y u hu, map_add, q u hu, add_zero]
  · push Not at q
    obtain ⟨u, hu, hu'⟩ := q
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
    have hw := hm (c / l u) u hu
    have lw : l ((c / l u) • u) = c := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu']
    generalize (c / l u) • u = w at hw lw
    have := sum_representatives_eq_relIndex_mul_sum (s := fun r => r + w) le_rfl (h2.trans (h.trans h1)) le_rfl hR (fun r e => add_mem (hr r e) (h1 (h hw)))
      (fun y hy => by simpa only [sub_sub, add_comm w] using hR (y - w) (sub_mem hy (h1 (h hw))))
      (F := fun r => F r * ψ (l r)) (fun y e => h1 (F1 y (left_ne_zero_of_mul e)))
      fun y u hu => by simp only [F2 y u (h2 hu), map_add, hl u hu, add_zero]
    simp only [AddSubgroup.relIndex_self, Nat.cast_one, one_mul, F2 _ w hw, map_add, lw, AddChar.map_add_eq_mul, ← mul_assoc, ← Finset.sum_mul] at this
    by_contra ne
    exact hc (mul_left_cancel₀ ne (this.symm.trans (mul_one _).symm))
end PadicSections.G.FunctionFieldLanglands.B2
