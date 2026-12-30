import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces.CountingPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Traces.PolesByResidues

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem linearCoordinate_eq_X_sub_algebraMap (a : k) : pt_t M a = algebraMap (RatFunc k) M RatFunc.X - algebraMap k M a := algebraMap_X_sub_C_eq a

theorem algebraMap_X_sub_C_eq_linearCoordinate (a : k) : algebraMap (RatFunc k) M (RatFunc.X - RatFunc.C a) = pt_t M a := by
  rw [pt_t, map_sub (algebraMap k[X] (RatFunc k)), RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem liesOver_X_sub_C_iff_one_le_ord (V : Place k M) (a : k) : LiesOver V (X - C a) ↔ 1 ≤ ord V (pt_t M a) :=
  (val_lt_one_iff V (pt_t M a)).trans (or_iff_right (pt_t_ne a))

theorem liesOverInfty_iff_ord_neg (V : Place k M) : LiesOverInfty V ↔ ord V (pt_t M (0 : k)) < 0 := by
  rw [linearCoordinate_eq_X_sub_algebraMap, map_zero, sub_zero, ← not_le, ← mem_iff_ord, ← ValuationSubring.valuation_le_one_iff, not_le]
  rfl

theorem ord_linearCoordinate_eq_of_neg (V : Place k M) (h : ord V (pt_t M (0 : k)) < 0) (a : k) :
    ord V (pt_t M a) = ord V (pt_t M (0 : k)) := by
  have : pt_t M a = pt_t M (0 : k) + algebraMap k M (-a) := by rw [linearCoordinate_eq_X_sub_algebraMap, linearCoordinate_eq_X_sub_algebraMap, map_zero, map_neg]; ring
  rw [this]
  exact (ord_add_of_lt V (pt_t_ne _) (Or.inr (by rw [ord_const]; exact h))).2

theorem ord_linearCoordinate_eq_zero_of_ne (V : Place k M) {a a' : k} (h : 1 ≤ ord V (pt_t M a)) (ha : a' ≠ a) : ord V (pt_t M a') = 0 := by
  have : pt_t M a' = algebraMap k M (a - a') + pt_t M a := by rw [linearCoordinate_eq_X_sub_algebraMap, linearCoordinate_eq_X_sub_algebraMap, map_sub]; ring
  rw [this, (ord_add_of_lt V (by simpa [sub_eq_zero] using ha.symm) (Or.inr (by rw [ord_const]; omega))).2, ord_const]

theorem exists_one_le_ord_of_not_liesOverInfty (V : Place k M) (h : ¬ LiesOverInfty V) : ∃ a : k, 1 ≤ ord V (pt_t M a) := by
  have hx : algebraMap (RatFunc k) M RatFunc.X ∈ V.1 := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact not_lt.1 h
  obtain ⟨a, ha⟩ := exists_value_thm V hx
  exact ⟨a, ((val_lt_one_iff V (pt_t M a)).1 (by rw [linearCoordinate_eq_X_sub_algebraMap]; exact ha)).resolve_left (pt_t_ne a)⟩

theorem ordw_one_eq_ord_sub_one (V : Place k M) {a : k} (h : ord V (pt_t M a) ≠ 0) : formOrder₂ V (1 : M) = ord V (pt_t M a) - 1 := by
  rw [← (ordw_dx_eq_ord_sub_one V h).2, dx_coordinate_sub_const_eq_one]

theorem divisor_deg_finset_sum₂ {ι : Type} (s : Finset ι) (f : ι → Dv k M) : deg (∑ i ∈ s, f i) = ∑ i ∈ s, deg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using deg_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, deg_add, ih]

theorem deg_poleDivisor_parameter_eq_finrank : deg (poleDivisor₆ k (pt_t M (0 : k))) = Module.finrank (RatFunc k) M := by
  classical
  let Z := (finite_liesOver_thm (F := M) (monic_X_sub_C (0 : k)) (irreducible_X_sub_C 0)).toFinset
  have h1 : ∑ V ∈ Z, ord V (pt_t M (0 : k)) = Module.finrank (RatFunc k) M := by
    have := pt_sum_ord (F' := M) (0 : k)
    exact_mod_cast this
  have h2 : dv k (pt_t M (0 : k)) + poleDivisor₆ k (pt_t M (0 : k)) = ∑ V ∈ Z, Finsupp.single V (ord V (pt_t M (0 : k))) := by
    ext W
    rw [Finsupp.add_apply, principal_divisor_apply_eq_ord, poleDivisor_apply₄, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq']
    have : W ∈ Z ↔ 1 ≤ ord W (pt_t M (0 : k)) := (Set.Finite.mem_toFinset _).trans (liesOver_X_sub_C_iff_one_le_ord W 0)
    split_ifs with h <;> rw [this] at h <;> omega
  have h3 := congrArg deg h2
  rw [deg_add, deg_principal_divisor_eq_zero₂, zero_add, divisor_deg_finset_sum₂] at h3
  simp only [deg_single] at h3
  rw [h3, h1]

theorem riemann_hurwitz_branchLocus_count (D : Finset k) (S : Finset (Place k M)) (h : IsBranchLocusOverLine D S) :
    Module.finrank (RatFunc k) M * (D.card - 1) + 2 = 2 * gen k M + S.card := by
  classical
  obtain ⟨h1, h2, h3, -⟩ := h
  have key : dw k (1 : M) + ∑ V ∈ S, Finsupp.single V 1 =
      ∑ a ∈ D, dv k (pt_t M a) + ((D.card : ℤ) - 1) • poleDivisor₆ k (pt_t M (0 : k)) := by
    ext W
    simp only [Finsupp.add_apply, form_divisor_apply_eq_formOrder, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      principal_divisor_apply_eq_ord, Finsupp.smul_apply, poleDivisor_apply₄, smul_eq_mul]
    by_cases hi : LiesOverInfty W
    · have h0 := (liesOverInfty_iff_ord_neg W).1 hi
      rw [if_pos ((h2 W).2 (Or.inl hi)), ordw_one_eq_ord_sub_one W h0.ne, Finset.sum_congr rfl fun a _ => ord_linearCoordinate_eq_of_neg W h0 a,
        max_eq_right (by omega)]
      simp
      ring
    · obtain ⟨a, ha⟩ := exists_one_le_ord_of_not_liesOverInfty W hi
      rw [max_eq_left (by rw [liesOverInfty_iff_ord_neg] at hi; omega), mul_zero, add_zero, ordw_one_eq_ord_sub_one W (a := a) (by omega)]
      by_cases hD : a ∈ D
      · rw [if_pos ((h2 W).2 (Or.inr ⟨a, hD, (liesOver_X_sub_C_iff_one_le_ord W a).2 ha⟩)),
          Finset.sum_eq_single a (fun b _ hb => ord_linearCoordinate_eq_zero_of_ne W ha hb) (fun h => absurd hD h)]
        ring
      · have hb : ∀ b ∈ D, ord W (pt_t M b) = 0 := fun b hb => ord_linearCoordinate_eq_zero_of_ne W ha (by rintro rfl; exact hD hb)
        have h4 := ord_unif W (h3 a W hD ((liesOver_X_sub_C_iff_one_le_ord W a).2 ha))
        rw [algebraMap_X_sub_C_eq_linearCoordinate] at h4
        rw [if_neg, Finset.sum_eq_zero hb, h4]
        · rfl
        · rw [h2]
          rintro (h | ⟨b, hbD, h⟩)
          · exact hi h
          · have := hb b hbD
            rw [liesOver_X_sub_C_iff_one_le_ord] at h
            omega
  have h5 := congrArg deg key
  rw [deg_add, deg_add, deg_form_divisor_one, divisor_deg_finset_sum₂, divisor_deg_finset_sum₂, deg_smul, deg_poleDivisor_parameter_eq_finrank] at h5
  simp only [deg_single, deg_principal_divisor_eq_zero₂, Finset.sum_const, smul_zero, nsmul_eq_mul, mul_one] at h5
  zify [show 1 ≤ D.card by omega]
  linarith

theorem exists_isBranchLocusOverLine (S : Finset (Place k M)) : ∃ (D : Finset k) (S' : Finset (Place k M)), S ⊆ S' ∧ IsBranchLocusOverLine D S' := by
  classical
  have hal : ∀ V : Place k M, ∃ a : k, ¬ LiesOverInfty V → 1 ≤ ord V (pt_t M a) := fun V => by
    by_cases h : LiesOverInfty V
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨a, ha⟩ := exists_one_le_ord_of_not_liesOverInfty V h
      exact ⟨a, fun _ => ha⟩
  choose al hal using hal
  let D0 : Finset k := insert 0 ((S ∪ (dw k (1 : M)).support).image al)
  have hun : ∀ (a : k) (V : Place k M), a ∉ D0 → LiesOver V (X - C a) →
      IsUnif V (algebraMap (RatFunc k) M (RatFunc.X - RatFunc.C a)) := by
    intro a V ha hV
    have h1 := (liesOver_X_sub_C_iff_one_le_ord V a).1 hV
    have h2 : al V = a := by
      by_contra h
      have := ord_linearCoordinate_eq_zero_of_ne V h1 h
      have := hal V (not_liesOverInfty_of_liesOver hV)
      omega
    have h3 : formOrder₂ V (1 : M) = 0 := by
      by_contra h
      exact ha (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨V, Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h), h2⟩))
    rw [ordw_one_eq_ord_sub_one V (a := a) (by omega)] at h3
    rw [algebraMap_X_sub_C_eq_linearCoordinate]
    exact isUnif_of_ord V (by omega)
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset D0
  have hfin : {V : Place k M | LiesOverInfty V ∨ ∃ a ∈ insert d D0, LiesOver V (X - C a)}.Finite := by
    refine (finite_liesOverInfty_thm.union ((insert d D0).finite_toSet.biUnion fun a _ =>
      finite_liesOver_thm (F := M) (monic_X_sub_C a) (irreducible_X_sub_C a))).subset ?_
    rintro V (h | ⟨a, ha, h⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 ha) h)
  refine ⟨insert d D0, hfin.toFinset, fun V hV => (Set.Finite.mem_toFinset _).2 ?_, ?_,
    fun V => Set.Finite.mem_toFinset _, fun a V ha => hun a V fun h => ha (Finset.mem_insert_of_mem h),
    d, Finset.mem_insert_self _ _, fun V => hun d V hd⟩
  · by_cases h : LiesOverInfty V
    · exact Or.inl h
    · exact Or.inr ⟨al V, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hV))), (liesOver_X_sub_C_iff_one_le_ord V _).2 (hal V h)⟩
  · rw [Finset.card_insert_of_notMem hd]
    have : 0 < D0.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
    omega

theorem layer_statement_holds : Lay_Cut := fun _ _ _ _ _ _ _ _ _ _ => ⟨exists_isBranchLocusOverLine, riemann_hurwitz_branchLocus_count⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
