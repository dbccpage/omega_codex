import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem ex_up_inj (hι : IsConstExt k k' ι) : Function.Injective (pt_up (F' := F') hι) := by
  intro V W h
  have h1 : (pt_up hι V).1.comap ι = V.1 := pt_up_over hι V
  have h2 : (pt_up hι W).1.comap ι = W.1 := pt_up_over hι W
  rw [h] at h1
  exact Subtype.ext (h1.symm.trans h2)

def ex_up (hι : IsConstExt k k' ι) (D : Dv k F) : Dv k' F' := Finsupp.mapDomain (pt_up hι) D

theorem ex_up_apply_up (hι : IsConstExt k k' ι) (D : Dv k F) (V : Place k F) :
    ex_up hι D (pt_up hι V) = D V :=
  Finsupp.mapDomain_apply_of_injective (ex_up_inj hι) D V

theorem ex_up_apply_not (hι : IsConstExt k k' ι) (D : Dv k F) {V' : Place k' F'}
    (h : ∀ V : Place k F, ¬ Over ι V' V) : ex_up hι D V' = 0 := by
  classical
  by_contra hne
  have hmem : V' ∈ (ex_up hι D).support := Finsupp.mem_support_iff.mpr hne
  have := Finsupp.mapDomain_support hmem
  obtain ⟨V, -, hV⟩ := Finset.mem_image.mp this
  exact h V (hV ▸ pt_up_over hι V)

theorem ex_eq_up (hι : IsConstExt k k' ι) (D : Dv k F) (D' : Dv k' F')
    (h1 : ∀ (V' : Place k' F') (V : Place k F), Over ι V' V → D' V' = D V)
    (h2 : ∀ V' : Place k' F', (∀ V : Place k F, ¬ Over ι V' V) → D' V' = 0) : D' = ex_up hι D := by
  ext V'
  by_cases h : ∃ V : Place k F, Over ι V' V
  · obtain ⟨V, hV⟩ := h
    rw [h1 V' V hV, pt_up_eq hι hV, ex_up_apply_up]
  · push Not at h
    rw [h2 V' h, ex_up_apply_not hι D h]

theorem ex_deg (hι : IsConstExt k k' ι) (D : Dv k F) : deg (ex_up hι D) = deg D := by
  unfold deg ex_up
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem ex_add (hι : IsConstExt k k' ι) (D E : Dv k F) : ex_up hι (D + E) = ex_up hι D + ex_up hι E :=
  Finsupp.mapDomain_add

theorem ex_pts (hι : IsConstExt k k' ι) {V' : Place k' F'} (h : ∀ V : Place k F, ¬ Over ι V' V) :
    (∃ φ : F →ₐ[k] k', IsVal ι V' φ) ∧ formOrder₂ V' (1 : F') = 0 := by
  have hp := pts (k := k) (F := F)
  unfold ClassPointsExist at hp
  obtain ⟨-, hV⟩ := hp k' F' ι hι
  obtain ⟨h1, -, h3⟩ := hV V'
  exact ⟨h1.mp h, h3 h⟩

theorem ex_ord_not (hι : IsConstExt k k' ι) {V' : Place k' F'} (h : ∀ V : Place k F, ¬ Over ι V' V)
    {a : F} (ha : a ≠ 0) : ord V' (ι a) = 0 := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := ex_pts hι h
  have hφa : φ a ≠ 0 := (map_ne_zero φ).mpr ha
  have hc : V'.1.valuation (algebraMap k' F' (φ a)) = 1 := places_val_const V' hφa
  have hs := hφ a
  have e : ι a = algebraMap k' F' (φ a) + (ι a - algebraMap k' F' (φ a)) := by ring
  have hv : V'.1.valuation (ι a) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact hs), hc]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V'
  exact ord_eq_of_val V' ht (by rw [hv, zpow_zero])

theorem ordw_constExt_eq_zero_of_not_over (hι : IsConstExt k k' ι) {V' : Place k' F'} (h : ∀ V : Place k F, ¬ Over ι V' V)
    {a : F} (ha : a ≠ 0) : formOrder₂ V' (ι a) = 0 := by
  have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
  rw [ordw_eq_ord_add_ordw_one V' ha', ex_ord_not hι h ha, (ex_pts hι h).2]
  rfl

theorem ordw_constExt_eq_of_over (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V)
    (a : F) : formOrder₂ V' (ι a) = formOrder₂ V a := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have ht' : IsUnif V' (ι t) := isUnif_over_thm hι h ht
  rw [ordw_eq_ord_div_dx_uniformizer V' ht', dx_constExt_comm hι, ← map_div₀, pt_ord hι h, ← ordw_eq_ord_div_dx_uniformizer V ht]

theorem ex_K (hι : IsConstExt k k' ι) : dw k' (1 : F') = ex_up hι (dw k (1 : F)) := by
  refine ex_eq_up hι _ _ (fun V' V hV => ?_) (fun V' hV => ?_)
  · rw [form_divisor_apply_eq_formOrder, form_divisor_apply_eq_formOrder, ← map_one ι, ordw_constExt_eq_of_over hι hV]
  · rw [form_divisor_apply_eq_formOrder, ← map_one ι]
    exact ordw_constExt_eq_zero_of_not_over hι hV one_ne_zero

theorem image_riemannRoch_subset_constExt (hι : IsConstExt k k' ι) (D : Dv k F) : ι '' LL D ⊆ LL (ex_up hι D) := by
  rintro _ ⟨f, hf, rfl⟩
  by_cases hf0 : f = 0
  · left
    rw [hf0, map_zero]
  have hf' : ∀ V : Place k F, -D V ≤ ord V f := (show f = 0 ∨ _ from hf).resolve_left hf0
  right
  intro V'
  by_cases h : ∃ V : Place k F, Over ι V' V
  · obtain ⟨V, hV⟩ := h
    rw [pt_up_eq hι hV, ex_up_apply_up, pt_ord hι (pt_up_over hι V)]
    exact hf' V
  · push Not at h
    rw [ex_up_apply_not hι D h, ex_ord_not hι h hf0, neg_zero]

theorem image_formsWithDivisorGe_subset_constExt (hι : IsConstExt k k' ι) (D : Dv k F) : ι '' WW D ⊆ WW (ex_up hι D) := by
  rintro _ ⟨f, hf, rfl⟩
  by_cases hf0 : f = 0
  · left
    rw [hf0, map_zero]
  have hf' : ∀ V : Place k F, D V ≤ formOrder₂ V f := (show f = 0 ∨ _ from hf).resolve_left hf0
  right
  intro V'
  by_cases h : ∃ V : Place k F, Over ι V' V
  · obtain ⟨V, hV⟩ := h
    rw [pt_up_eq hι hV, ex_up_apply_up, ordw_constExt_eq_of_over hι (pt_up_over hι V)]
    exact hf' V
  · push Not at h
    rw [ex_up_apply_not hι D h, ordw_constExt_eq_zero_of_not_over hι h hf0]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
