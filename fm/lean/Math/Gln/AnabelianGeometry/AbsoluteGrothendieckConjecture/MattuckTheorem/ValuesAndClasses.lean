import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.KummerCharacters.ValuesAtPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceTransport.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Picard.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Pullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k} {W : Place k X.F} {f g : X.F} {a b : k}

theorem place_val_unique₃ (ha : Val W f a) (hb : Val W f b) : a = b := GoodReductionLogForms.kap_uniq ha hb
theorem place_val_algebraMap (W : Place k X.F) (c : k) : Val W (algebraMap k X.F c) c := GoodReductionLogForms.kap_cst W c
theorem place_val_mul₃ (ha : Val W f a) (hb : Val W g b) : Val W (f * g) (a * b) := GoodReductionLogForms.kap_mul ha hb
theorem mem_place_of_val₈ (ha : Val W f a) : f ∈ W.1 := by
  have h1 : f - algebraMap k X.F a ∈ W.1 := (W.1.valuation_le_one_iff _).1 (le_of_lt ha)
  have h2 := W.1.add_mem _ _ h1 (W.2.1 a)
  rwa [sub_add_cancel] at h2
theorem place_val_add₂ (ha : Val W f a) (hb : Val W g b) : Val W (f + g) (a + b) := by
  unfold Val at *
  have : f + g - algebraMap k X.F (a + b) = (f - algebraMap k X.F a) + (g - algebraMap k X.F b) := by
    rw [map_add]; ring
  rw [this]; exact Valuation.map_add_lt _ ha hb
theorem place_val_neg (ha : Val W f a) : Val W (-f) (-a) := by
  unfold Val at *
  have : -f - algebraMap k X.F (-a) = -(f - algebraMap k X.F a) := by rw [map_neg]; ring
  rw [this, Valuation.map_neg]; exact ha
theorem place_val_sub (ha : Val W f a) (hb : Val W g b) : Val W (f - g) (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact place_val_add₂ ha (place_val_neg hb)
theorem place_val_smul (c : k) (ha : Val W f a) : Val W (c • f) (c * a) := by
  rw [Algebra.smul_def]; exact place_val_mul₃ (place_val_algebraMap W c) ha
theorem place_val_zero (W : Place k X.F) : Val W (0 : X.F) 0 := by simpa using place_val_algebraMap W 0
theorem place_val_one (W : Place k X.F) : Val W (1 : X.F) 1 := by simpa using place_val_algebraMap W 1
theorem place_val_sum₂ {I : Type} (s : Finset I) (f : I → X.F) (a : I → k) (h : ∀ i ∈ s, Val W (f i) (a i)) :
    Val W (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using place_val_zero W
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact place_val_add₂ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem vl_eq_of_val (ha : Val W f a) : vl W f = a := by
  have h : ∃ c : k, Val W f c := ⟨a, ha⟩
  unfold vl; rw [dif_pos h]; exact place_val_unique₃ h.choose_spec ha
theorem val_vl_of_mem (hf : f ∈ W.1) : Val W f (vl W f) := by
  obtain ⟨c, hc⟩ := exists_value_thm W hf
  have hc' : Val W f c := hc
  rw [vl_eq_of_val hc']; exact hc'
theorem place_val_zero_iff : Val W f 0 ↔ f = 0 ∨ 1 ≤ ord W f := by
  unfold Val; rw [map_zero, sub_zero]; exact FunctionFieldAdelesRiemannRoch.val_lt_one_iff W f
theorem ne_zero_and_ord_eq_zero_of_val_ne_zero (ha : Val W f a) (h0 : a ≠ 0) : f ≠ 0 ∧ ord W f = 0 := GoodReductionLogForms.kap_ord ha h0
theorem place_val_inv₂ (ha : Val W f a) (h0 : a ≠ 0) : Val W f⁻¹ a⁻¹ := by
  obtain ⟨h1, h2⟩ := ne_zero_and_ord_eq_zero_of_val_ne_zero ha h0
  have h3 : f⁻¹ ∈ W.1 := (FunctionFieldAdelesRiemannRoch.mem_iff_ord W _).2 (by rw [FunctionFieldAdelesRiemannRoch.ord_inv, h2, neg_zero])
  have h4 := place_val_mul₃ ha (val_vl_of_mem h3)
  rw [mul_inv_cancel₀ h1] at h4
  have h5 := place_val_unique₃ h4 (place_val_one W)
  rw [← eq_inv_of_mul_eq_one_right h5]; exact val_vl_of_mem h3
theorem place_val_inv_zero_of_not_mem (hf : f ∉ W.1) : Val W f⁻¹ 0 := by
  rw [FunctionFieldAdelesRiemannRoch.mem_iff_ord, not_le] at hf
  exact place_val_zero_iff.2 (Or.inr (by rw [FunctionFieldAdelesRiemannRoch.ord_inv]; omega))
theorem rep_cl_single_sub_single (W Z : Place k X.F) : Rep (cl W Z) (Finsupp.single W 1 - Finsupp.single Z 1) := ⟨_, rfl⟩
theorem eq_of_rep_of_rep {x y : J X} {D : Dv k X.F} (hx : Rep x D) (hy : Rep y D) : x = y := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  rfl
theorem cl_self₂ (W : Place k X.F) : cl W W = 0 :=
  eq_of_rep_of_rep (rep_cl_single_sub_single W W) (by rw [sub_self]; exact GoodReductionLogForms.pic_zero)
theorem cl_add_cl (W Z V : Place k X.F) : cl W Z + cl Z V = cl W V :=
  eq_of_rep_of_rep (GoodReductionLogForms.pic_add (rep_cl_single_sub_single W Z) (rep_cl_single_sub_single Z V)) (by rw [sub_add_sub_cancel]; exact rep_cl_single_sub_single W V)
theorem rep_finset_sum {I : Type} (s : Finset I) (x : I → J X) (D : I → Dv k X.F) (h : ∀ i ∈ s, Rep (x i) (D i)) :
    Rep (∑ i ∈ s, x i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (GoodReductionLogForms.pic_zero : Rep (0 : J X) 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact GoodReductionLogForms.pic_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem isPull_of_semi {τ : k ≃+* k} {σ : RingAut X.F} (h : Semi (X := X) (Y := X) τ σ) :
    IsPull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom (aJ σ) :=
  (conormProperties_holds k k X X _ ((actionOnCurveDatum_holds₂ k X).2 τ σ h).1).1
theorem placeDifferenceClass_of_semi {τ : k ≃+* k} {σ : RingAut X.F} {W W' Z Z' : Place k X.F} (h : Semi (X := X) (Y := X) τ σ)
    (h1 : Tr σ W W') (h2 : Tr σ Z Z') : aJ σ (cl W Z) = cl W' Z' := by
  obtain ⟨π, p1, -, -, p4⟩ := GoodReductionLogForms.semilinear_preserves_place_orders X τ σ h
  have h3 := p4 _ (isPull_of_semi h) _ _ (rep_cl_single_sub_single W Z)
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← (p1 _ _).1 h1, ← (p1 _ _).1 h2] at h3
  exact eq_of_rep_of_rep h3 (rep_cl_single_sub_single W' Z')
theorem placeValue_tr {τ : k ≃+* k} {σ : RingAut X.F} (h : Semi (X := X) (Y := X) τ σ) (W : Place k X.F) :
    ∃ W' : Place k X.F, Tr σ W W' := by
  obtain ⟨π, p1, -⟩ := GoodReductionLogForms.semilinear_preserves_place_orders X τ σ h
  exact ⟨π W, (p1 _ _).2 rfl⟩
theorem placeValue_tr_val {τ : k ≃+* k} {σ : RingAut X.F} {W W' : Place k X.F} (h : Semi (X := X) (Y := X) τ σ)
    (h1 : Tr σ W W') (ha : Val W f a) : Val W' (σ f) (τ a) := by
  obtain ⟨π, p1, p2, -⟩ := GoodReductionLogForms.semilinear_preserves_place_orders X τ σ h
  rw [(p1 _ _).1 h1]; exact ((p2 W f).2.2.1 a).2 ha

variable (X) in
theorem placeValuesAndClasses_holds : BasicStatement X :=
  ⟨fun _ _ _ => ⟨fun h => ⟨mem_place_of_val₈ h, vl_eq_of_val h⟩, fun h => h.2 ▸ val_vl_of_mem h.1⟩, rep_cl_single_sub_single,
    fun _ _ _ _ _ _ h h1 h2 => placeDifferenceClass_of_semi h h1 h2⟩

end
end AbsoluteGrothendieck.CurvePlaceCharts
