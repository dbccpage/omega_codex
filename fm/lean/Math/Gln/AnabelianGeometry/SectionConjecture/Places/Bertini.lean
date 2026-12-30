import Gln.AnabelianGeometry.SectionConjecture.Places.RiemannRochConsequences

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical
open Filter Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_simple_section [Infinite k] (hc : IsCurve k F) (hF : RiemannRochForCurve k F) : ∃ N : ℤ, ∀ D : Place k F →₀ ℤ,
    N ≤ Finsupp.degree D → ∀ T : Set (Place k F), T.Finite → ∃ h : F, (∀ w ∈ T, ord w.1 h = -D w) ∧
      ∀ w, ord w.1 h = -D w ∨ ord w.1 h = -D w + 1 := by
  obtain ⟨N, H⟩ := exists_section hF
  refine ⟨N + 1, fun D hD T hT => ?_⟩
  have := infinite_place hc hF
  obtain ⟨z⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨α, α0, hα, hz⟩ := H (D - Finsupp.single z 1) (by rw [map_sub, Finsupp.degree_single]; omega) {z} (by simp) (by simp)
  have hz : ord z.1 α = -D z + 1 := by have := hz z rfl; simp at this; omega
  have hα (w) : -D w ≤ ord w.1 α := by
    have := hα w
    have h2 : 0 ≤ Finsupp.single z (1 : ℤ) w := by rw [Finsupp.single_apply]; split_ifs <;> simp
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this; omega
  have hS : {w : Place k F | ord w.1 α ≠ -D w}.Finite :=
    ((finite_ord_ne_zero hc hF α).union D.support.finite_toSet).subset fun w hw => by
      have hw : ord w.1 α ≠ -D w := hw
      show ord w.1 α ≠ 0 ∨ w ∈ D.support
      rw [Finsupp.mem_support_iff]; omega
  obtain ⟨β, β0, hβ, hβS⟩ := H D (by omega) _ hS ⟨z, show _ ≠ _ by omega⟩
  have hf : ord z.1 (α / β) = 1 := by rw [ord_div α0 β0, hβS z (show _ ≠ _ by omega)]; omega
  have hC := (hF.critical _ z hf).union hT
  have hbad : (⋃ w ∈ {v : Place k F | ∃ c : k, 2 ≤ ord v.1 (α / β - algebraMap k F c)} ∪ T,
      {c : k | α / β - algebraMap k F c ∈ w.1.nonunits}).Finite :=
    hC.biUnion fun w _ => Set.Subsingleton.finite fun a ha b hb => value_unique w ha hb
  obtain ⟨c, hc'⟩ := hbad.exists_notMem
  simp only [Set.mem_iUnion, not_exists] at hc'
  have h0 : α / β - algebraMap k F c ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e, ord_const] at hf; omega
  have key (w : Place k F) : ord w.1 (β * (α / β - algebraMap k F c)) = -D w + max 0 (ord w.1 (α / β - algebraMap k F c)) := by
    rw [ord_mul β0 h0]
    have h1 := hα w
    rcases (hβ w).eq_or_lt with h | h
    · have : α / β - algebraMap k F c ∈ w.1 :=
        sub_mem ((ord_le_iff (hF.isDiscreteValuationRingPlace w) β0 α0).1 (by omega)) (w.2.mem c)
      rw [mem_iff_ord (hF.isDiscreteValuationRingPlace w)] at this
      omega
    · have h2 : ord w.1 α = -D w := by
        by_contra h2; have := hβS w h2; omega
      have h3 := ord_div (w := w.1) α0 β0
      have := (ord_add_eq_left (hF.isDiscreteValuationRingPlace w) (div_ne_zero α0 β0) (y := -algebraMap k F c)
        (.inr (by rw [ord_neg, ord_const]; omega))).2
      rw [sub_eq_add_neg]; omega
  refine ⟨β * (α / β - algebraMap k F c), fun w hw => ?_, fun w => ?_⟩
  · have : ¬ _ ∈ w.1.nonunits := hc' w (.inr hw)
    rw [mem_nonunits_iff_ord (hF.isDiscreteValuationRingPlace w)] at this
    rw [key]; omega
  · rw [key]
    by_cases h : 2 ≤ ord w.1 (α / β - algebraMap k F c)
    · have : ¬ _ ∈ w.1.nonunits := hc' w (.inl ⟨c, h⟩)
      rw [mem_nonunits_iff_ord (hF.isDiscreteValuationRingPlace w)] at this
      omega
    · omega

theorem bertini (rr : RiemannRochStatement) : Bertini := by
  intro k F _ _ _ _ t x y hc ht hx hxy
  have hF := rr k F hc
  obtain ⟨N, H⟩ := exists_simple_section hc hF
  obtain ⟨hfin, D, hD, hd⟩ := hF.poles t ht
  refine eventually_atTop.2 ⟨N.toNat + 1, fun m hm => ?_⟩
  have hN : 0 < finrank k⟮t⟯ F := finrank_pos
  have h1 : m ≤ m * finrank k⟮t⟯ F := Nat.le_mul_of_pos_right _ hN
  rw [deg_eq] at hd
  obtain ⟨h, hT, hh⟩ := H (m • D - Finsupp.single x 1)
    (by rw [map_sub, map_nsmul, hd, nsmul_eq_mul, Finsupp.degree_single]; zify at h1; omega)
    (insert x (insert y D.support)) ((D.support.finite_toSet.insert y).insert x)
  have hD0 (w : Place k F) (hw : t ∈ w.1) : D w = 0 := by
    rw [mem_iff_ord (hF.isDiscreteValuationRingPlace w)] at hw; rw [hD]; omega
  have hx1 : ord x.1 h = 1 := by simpa [hD0 x hx] using hT x (by simp)
  refine ⟨h, hx1, ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · have : 0 ≤ D y := by rw [hD]; omega
    rw [hT y (by simp)]
    simp [Finsupp.single_eq_of_ne hxy.symm]; positivity
  · rcases eq_or_ne w x with rfl | hwx
    · exact .inr hx1
    · simpa [hD0 w hw, Finsupp.single_eq_of_ne hwx] using hh w
  · have hwx : w ≠ x := fun e => hw (e ▸ hx)
    rw [mem_iff_ord (hF.isDiscreteValuationRingPlace w)] at hw
    have : D w = -ord w.1 t := by rw [hD]; omega
    rw [hT w (.inr (.inr (Finsupp.mem_support_iff.2 (by omega))))]
    simp [Finsupp.single_eq_of_ne hwx, this]

end SectionsAndComplements.FunctionField₂
