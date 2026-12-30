import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces.DerivativeConstantExtension

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem ord_constExt_of_over (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) (a : F) :
    ord V' (ι a) = ord V a := by
  by_cases ha : a = 0
  · rw [ha, map_zero, ord_zero, ord_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have ht' := isUnif_over_thm hι h ht
  have htn : t ^ ord V a ≠ 0 := zpow_ne_zero _ ht.1
  have hu0 : a / t ^ ord V a ≠ 0 := div_ne_zero ha htn
  have hu : ord V (a / t ^ ord V a) = 0 := by
    rw [ord_div V ha htn, ord_zpow, ord_unif V ht]; ring
  have hmem : ∀ b : F, 0 ≤ ord V b → 0 ≤ ord V' (ι b) := fun b hb =>
    (mem_iff_ord V' _).1 ((ext_mem_over h b).2 ((mem_iff_ord V b).2 hb))
  have h1 := hmem _ (le_of_eq hu.symm)
  have h2 := hmem (a / t ^ ord V a)⁻¹ (by rw [ord_inv, hu]; simp)
  rw [map_inv₀, ord_inv] at h2
  have hu' : ord V' (ι (a / t ^ ord V a)) = 0 := by omega
  have key : ι a = ι (a / t ^ ord V a) * ι t ^ ord V a := by
    rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ a htn]
  rw [key, ord_mul V' ((_root_.map_ne_zero ι).2 hu0) (zpow_ne_zero _ ht'.1), hu', ord_zpow,
    ord_unif V' ht']
  ring

def pt_up (hι : IsConstExt k k' ι) (V : Place k F) : Place k' F' :=
  (existsUnique_place_over_of_isConstExt hι V).exists.choose

theorem pt_up_over (hι : IsConstExt k k' ι) (V : Place k F) : Over ι (pt_up hι V) V :=
  (existsUnique_place_over_of_isConstExt hι V).exists.choose_spec

theorem pt_up_eq (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) :
    V' = pt_up hι V :=
  (existsUnique_place_over_of_isConstExt hι V).unique h (pt_up_over hι V)

theorem pt_up_inj (hι : IsConstExt k k' ι) : Function.Injective (pt_up (F := F) (F' := F') hι) := by
  intro V1 V2 he
  have h1 := pt_up_over hι V1
  have h2 := pt_up_over hι V2
  rw [he] at h1
  exact Subtype.ext (h1.symm.trans h2)

theorem finsum_places_constExt_split (hι : IsConstExt k k' ι) {M : Type} [AddCommMonoid M] (g : Place k' F' → M)
    (hg : (Function.support g).Finite) :
    ∑ᶠ V' : Place k' F', g V' = ∑ᶠ V : Place k F, g (pt_up hι V) +
      ∑ᶠ (V' : Place k' F') (_ : ∀ V : Place k F, ¬ Over ι V' V), g V' := by
  have hU : (Set.univ : Set (Place k' F')) =
      Set.range (pt_up hι) ∪ {V' | ∀ V : Place k F, ¬ Over ι V' V} := by
    ext V'
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, Set.mem_setOf_eq, true_iff]
    by_cases hV : ∀ V : Place k F, ¬ Over ι V' V
    · exact Or.inr hV
    · simp only [not_forall, not_not] at hV
      obtain ⟨V, hV⟩ := hV
      exact Or.inl ⟨V, (pt_up_eq hι hV).symm⟩
  have hD : Disjoint (Set.range (pt_up hι)) {V' : Place k' F' | ∀ V : Place k F, ¬ Over ι V' V} := by
    rw [Set.disjoint_left]
    rintro _ ⟨V, rfl⟩ h
    exact h V (pt_up_over hι V)
  rw [← finsum_mem_univ, hU, finsum_mem_union' hD (hg.subset Set.inter_subset_right)
    (hg.subset Set.inter_subset_right), finsum_mem_range (pt_up_inj hι)]
  rfl

theorem not_over_iff_forall_mem (hι : IsConstExt k k' ι) (V' : Place k' F') :
    (∀ V : Place k F, ¬ Over ι V' V) ↔ ∀ a : F, ι a ∈ V'.1 := by
  constructor
  · intro h
    by_contra hn
    have hne : V'.1.comap ι ≠ ⊤ := by
      intro he
      apply hn
      intro a
      have : a ∈ V'.1.comap ι := by rw [he]; trivial
      exact this
    have hk : ∀ c : k, algebraMap k F c ∈ V'.1.comap ι := by
      intro c
      show ι (algebraMap k F c) ∈ V'.1
      rw [hι.const]
      exact V'.2.1 _
    exact h ⟨V'.1.comap ι, hk, hne⟩ rfl
  · intro h V hV
    apply V.2.2
    rw [eq_top_iff]
    intro a _
    have e : V'.1.comap ι = V.1 := hV
    rw [← e]
    exact h a

theorem pt_const_eq {V' : Place k' F'} {z : F'} {c1 c2 : k'}
    (h1 : V'.1.valuation (z - algebraMap k' F' c1) < 1)
    (h2 : V'.1.valuation (z - algebraMap k' F' c2) < 1) : c1 = c2 := by
  by_contra hne
  have e : algebraMap k' F' (c1 - c2) = (z - algebraMap k' F' c2) - (z - algebraMap k' F' c1) := by
    rw [map_sub]; ring
  have h := Valuation.map_sub V'.1.valuation (z - algebraMap k' F' c2) (z - algebraMap k' F' c1)
  rw [← e, places_val_const V' (sub_ne_zero.2 hne)] at h
  exact absurd (lt_of_le_of_lt h (max_lt h2 h1)) (lt_irrefl _)

theorem pt_lt_mul {V' : Place k' F'} {x y : F'} (hx : x ∈ V'.1) (hy : V'.1.valuation y < 1) :
    V'.1.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V'.1.valuation_le_one_iff _).2 hx)) hy

def pt_phi (hι : IsConstExt k k' ι) (V' : Place k' F') (hV : ∀ a : F, ι a ∈ V'.1) : F →ₐ[k] k' where
  toFun a := (exists_value_thm V' (hV a)).choose
  map_one' := by
    refine pt_const_eq (exists_value_thm V' (hV 1)).choose_spec ?_
    rw [map_one, map_one, sub_self, map_zero]; exact zero_lt_one
  map_mul' a b := by
    refine pt_const_eq (exists_value_thm V' (hV (a * b))).choose_spec ?_
    have ha := (exists_value_thm V' (hV a)).choose_spec
    have hb := (exists_value_thm V' (hV b)).choose_spec
    set ca := (exists_value_thm V' (hV a)).choose
    set cb := (exists_value_thm V' (hV b)).choose
    have e : ι (a * b) - algebraMap k' F' (ca * cb) =
        ι b * (ι a - algebraMap k' F' ca) + algebraMap k' F' ca * (ι b - algebraMap k' F' cb) := by
      rw [map_mul, map_mul]; ring
    rw [e]
    exact Valuation.map_add_lt _ (pt_lt_mul (hV b) ha) (pt_lt_mul (V'.2.1 _) hb)
  map_zero' := by
    refine pt_const_eq (exists_value_thm V' (hV 0)).choose_spec ?_
    rw [map_zero, map_zero, sub_self, map_zero]; exact zero_lt_one
  map_add' a b := by
    refine pt_const_eq (exists_value_thm V' (hV (a + b))).choose_spec ?_
    have ha := (exists_value_thm V' (hV a)).choose_spec
    have hb := (exists_value_thm V' (hV b)).choose_spec
    have e : ι (a + b) - algebraMap k' F' ((exists_value_thm V' (hV a)).choose +
        (exists_value_thm V' (hV b)).choose) =
        (ι a - algebraMap k' F' (exists_value_thm V' (hV a)).choose) +
          (ι b - algebraMap k' F' (exists_value_thm V' (hV b)).choose) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ ha hb
  commutes' c := by
    refine pt_const_eq (exists_value_thm V' (hV (algebraMap k F c))).choose_spec ?_
    rw [hι.const, sub_self, map_zero]; exact zero_lt_one

theorem pt_phi_spec (hι : IsConstExt k k' ι) (V' : Place k' F') (hV : ∀ a : F, ι a ∈ V'.1) :
    IsVal ι V' (pt_phi hι V' hV) := fun a => (exists_value_thm V' (hV a)).choose_spec

theorem pt_isVal_mem {V' : Place k' F'} {φ : F →ₐ[k] k'} (h : IsVal ι V' φ) (a : F) : ι a ∈ V'.1 := by
  have e : ι a = (ι a - algebraMap k' F' (φ a)) + algebraMap k' F' (φ a) := by ring
  rw [e]
  exact V'.1.add_mem _ _ ((V'.1.valuation_le_one_iff _).1 (le_of_lt (h a))) (V'.2.1 _)

theorem pt_isVal_eq {V' : Place k' F'} {φ φ' : F →ₐ[k] k'} (h : IsVal ι V' φ) (h' : IsVal ι V' φ') :
    φ = φ' := AlgHom.ext fun a => pt_const_eq (h a) (h' a)

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
