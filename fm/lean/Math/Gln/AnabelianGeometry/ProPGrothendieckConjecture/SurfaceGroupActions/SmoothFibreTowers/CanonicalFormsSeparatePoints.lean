import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SharpCountStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open ProPGrothendieck.NodalCurveReduction AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical Matrix
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem ord_map_of_surjective₂ {M N : CoordinatisedFunctionField k} (φ : M.F →+* N.F) (hs : Function.Surjective φ) (P : M.FunctionFieldPlace) (Q : N.FunctionFieldPlace) (h : ∀ f, φ f ∈ Q.1 ↔ f ∈ P.1) (f : M.F) :
    ord Q (φ f) = ord P f := by
  obtain ⟨t, t0, t1⟩ := exists_ord_eq P 1
  have key : ∀ f : M.F, f ≠ 0 → ord Q (φ f) = ord P f * ord Q (φ t) := by
    intro f hf
    have hz : t ^ ord P f ≠ 0 := zpow_ne_zero _ t0
    have h0 : ord P (f / t ^ ord P f) = 0 := by rw [ord_div P hf hz, ord_zpow, t1]; ring
    have h1 := (mem_iff_ord Q _).1 ((h _).2 ((mem_iff_ord P _).2 h0.ge))
    have h2 := (mem_iff_ord Q _).1 ((h (f / t ^ ord P f)⁻¹).2 ((mem_iff_ord P _).2 (by rw [ord_inv, h0]; simp)))
    rw [map_inv₀, ord_inv] at h2
    rw [map_div₀, map_zpow₀, ord_div Q ((map_ne_zero φ).2 hf) (zpow_ne_zero _ ((map_ne_zero φ).2 t0)), ord_zpow] at h1 h2
    linarith
  obtain ⟨s, s0, s1⟩ := exists_ord_eq Q 1
  obtain ⟨s', rfl⟩ := hs s
  have h3 := key s' ((map_ne_zero φ).1 s0)
  have h4 := (mem_iff_ord Q _).1 ((h t).2 ((mem_iff_ord P _).2 (by rw [t1]; norm_num)))
  have h5 : ord Q (φ t) = 1 := Int.eq_one_of_mul_eq_one_left h4 (h3.symm.trans s1)
  by_cases hf : f = 0
  · simp [hf, ord_zero]
  · rw [key f hf, h5, mul_one]

theorem dx_x_sub_const (M : CoordinatisedFunctionField k) (c : k) : dx k M.F (M.x - M.κ c) = 1 := by
  rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact dx_algebraMap_ratFunc_X

theorem ordw_map_of_surjective {M N : CoordinatisedFunctionField k} (φ : M.F →+* N.F) (hs : Function.Surjective φ) (P : M.FunctionFieldPlace) (Q : N.FunctionFieldPlace) (h : ∀ f, φ f ∈ Q.1 ↔ f ∈ P.1)
    (hx : ∀ c, φ (M.x - M.κ c) = N.x - N.κ c) (f : M.F) : formOrder₂ Q (φ f) = formOrder₂ P f := by
  by_cases hf : f = 0
  · simp [hf, ordw_zero_eq_zero]
  obtain ⟨c, hc⟩ : ∃ c, ord P (M.x - M.κ c) ≠ 0 := by
    by_cases hm : M.x ∈ P.1
    · obtain ⟨c, hc⟩ := exists_value_thm P hm
      rcases (val_lt_one_iff P _).1 hc with h0 | h0
      · have := dx_x_sub_const M c
        rw [h0, map_zero] at this; exact absurd this zero_ne_one
      · exact ⟨c, (lt_of_lt_of_le one_pos h0).ne'⟩
    · refine ⟨0, ?_⟩
      rw [mem_iff_ord] at hm
      rw [map_zero, sub_zero]; omega
  have e := ord_map_of_surjective₂ φ hs P Q h (M.x - M.κ c)
  rw [hx] at e
  have h1 := (ordw_dx_eq_ord_sub_one P hc).2
  have h2 := (ordw_dx_eq_ord_sub_one Q (e ▸ hc)).2
  rw [dx_x_sub_const] at h1 h2
  rw [ordw_eq_ord_add_ordw_one Q ((map_ne_zero φ).2 hf), ordw_eq_ord_add_ordw_one P hf, ord_map_of_surjective₂ φ hs P Q h, h1, h2, e]

theorem act_mem_range_nd_iff {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (γ : Γ) (z : X.Pt) : A.P γ z ∈ Set.range X.nd ↔ z ∈ Set.range X.nd := by
  have a : ∀ γ z, z ∈ Set.range X.nd → A.P γ z ∈ Set.range X.nd := by
    rintro γ _ ⟨η, rfl⟩; exact ⟨_, A.ph γ η⟩
  refine ⟨fun h => ?_, a γ z⟩
  simpa using a γ⁻¹ _ h

theorem zr_act_iff {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (γ : Γ) (f : X.Fn) (z : X.Pt) : NodalCurve.NodalVanishesAt (A.F γ f) (A.P γ z) ↔ NodalCurve.NodalVanishesAt f z := by
  have h0 : ∀ f, A.F γ f (A.P γ z).1 = 0 ↔ f z.1 = 0 := fun f => by
    have := A.fv γ f z.1
    have e := A.pv γ z
    exact (Iff.of_eq (congrArg (fun w : X.V => A.F γ f w = 0) e)).trans this
  let α : X.Fn →+* (X.C z.1).F := Pi.evalRingHom (fun v => (X.C v).F) z.1
  let β : X.Fn →+* (X.C (A.P γ z).1).F := (Pi.evalRingHom (fun v => (X.C v).F) _).comp (A.F γ : X.Fn →+* X.Fn)
  have hα : Function.Surjective α := Function.surjective_eval _
  obtain ⟨φ, hφ⟩ : ∃ φ : (X.C z.1).F →+* (X.C (A.P γ z).1).F, ∀ f : X.Fn, φ (f z.1) = A.F γ f (A.P γ z).1 :=
    ⟨α.liftOfSurjective hα ⟨β, fun f hf => (h0 f).2 hf⟩, fun f => RingHom.liftOfRightInverse_comp_apply α _ _ _ f⟩
  have hs : Function.Surjective φ := fun y => by
    obtain ⟨g, rfl⟩ := Function.surjective_eval (β := fun v => (X.C v).F) (A.P γ z).1 y
    obtain ⟨g, rfl⟩ := (A.F γ).surjective g
    exact ⟨_, hφ g⟩
  have e := ordw_map_of_surjective φ hs z.2 (A.P γ z).2 (fun a => by
    obtain ⟨g, rfl⟩ := hα a
    exact (hφ g).symm ▸ A.fp γ g z) (fun c => by
    have := hφ (algebraMap (RatFunc k) X.Fn (RatFunc.X - algebraMap k _ c))
    rw [AlgEquiv.commutes] at this
    simpa [CoordinatisedFunctionField.x, ← IsScalarTower.algebraMap_apply, -RatFunc.algebraMap_eq_C] using this) (f z.1)
  rw [hφ] at e
  unfold NodalCurve.NodalVanishesAt NodalCurve.lo
  rw [h0, e]; simp only [act_mem_range_nd_iff]

theorem exists_eq_smul_of_dotProduct_eq_zero {n : Type} [Fintype n] {y y' : n → k} (hy : y ≠ 0) (h : ∀ a, a ⬝ᵥ y = 0 → a ⬝ᵥ y' = 0) : ∃ c : k, y' = c • y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi : y i ≠ 0 := hi
  refine ⟨y' i / y i, funext fun j => ?_⟩
  have := h (Pi.single j (y i) - Pi.single i (y j)) (by simp [sub_dotProduct, mul_comm])
  simp only [sub_dotProduct, single_dotProduct] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this

theorem exists_zr_sum_iff_dotProduct_eq_zero {X : NodalCurve k} {h : ℕ} (ω : Fin h → X.Fn) (hω : ∀ j, ω j ∈ X.W) (z : X.Pt) : ∃ y : Fin h → k, ∀ a : Fin h → k, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) z ↔ a ⬝ᵥ y = 0 := by
  obtain ⟨g, g0, g1⟩ := exists_ord_eq z.2 (NodalCurve.lo 1 z)
  have e : ∀ f : X.Fn, f z.1 ≠ 0 → ord z.2 (f z.1 * g) = NodalCurve.lo f z := fun f hf => by
    rw [ord_mul _ hf g0, g1]; unfold NodalCurve.lo; rw [ordw_eq_ord_add_ordw_one _ hf, add_assoc]; rfl
  have m : ∀ j, ω j z.1 * g ∈ z.2.1 := fun j => by
    by_cases hf : ω j z.1 = 0
    · rw [hf, zero_mul]; exact zero_mem _
    · rw [mem_iff_ord, e _ hf]; exact ((hω j).1 z).resolve_left hf
  choose y hy using fun j => exists_value_thm z.2 (m j)
  refine ⟨y, fun a => ?_⟩
  have h1 : z.2.1.valuation ((∑ j, a j • ω j) z.1 * g - algebraMap k _ (a ⬝ᵥ y)) < 1 := by
    have : (∑ j, a j • ω j) z.1 * g - algebraMap k _ (a ⬝ᵥ y) = ∑ j, algebraMap k _ (a j) * (ω j z.1 * g - algebraMap k _ (y j)) := by
      simp [dotProduct, Finset.sum_apply, Algebra.smul_def, Finset.sum_mul, mul_sub, mul_assoc]
    rw [this]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((z.2.1.valuation_le_one_iff _).2 (z.2.2.1 _)) zero_le (hy j)
  have h2 : NodalCurve.NodalVanishesAt (∑ j, a j • ω j) z ↔ z.2.1.valuation ((∑ j, a j • ω j) z.1 * g) < 1 := by
    rw [val_lt_one_iff]; unfold NodalCurve.NodalVanishesAt
    by_cases hf : (∑ j, a j • ω j) z.1 = 0
    · simp only [hf, zero_mul, true_or]
    · rw [e _ hf]; simp only [hf, mul_eq_zero, g0, false_or]; rfl
  rw [h2]
  constructor
  · intro h3
    have h4 := Valuation.map_sub_lt _ h3 h1
    rw [sub_sub_cancel, val_lt_one_iff, ord_const] at h4
    simpa using h4
  · intro h3
    rwa [h3, map_zero, sub_zero] at h1

theorem not_ordw_pos_imp_three_places (M : CoordinatisedFunctionField k) (hg : 2 ≤ gen k M.F) (P Q R : M.FunctionFieldPlace) (h1 : P ≠ Q) (h2 : P ≠ R) (h3 : Q ≠ R)
    (h : ∀ f : M.F, f ≠ 0 → (∀ V : M.FunctionFieldPlace, 0 ≤ formOrder₂ V f) → 0 < formOrder₂ P f → 0 < formOrder₂ Q f ∧ 0 < formOrder₂ R f) : False := by
  set D : Dv k M.F := Finsupp.single P 1 + Finsupp.single Q 1 + Finsupp.single R 1 with hD
  have hd : deg D = 3 := by rw [hD, deg_add, deg_add, deg_single, deg_single, deg_single]; norm_num
  have hle : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : Dv k M.F) ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := fun f hf => by
    rw [mem_formSubspaceOfDivisor_iff] at hf ⊢
    by_cases f0 : f = 0
    · exact Or.inl f0
    have hf := hf.resolve_left f0
    have n : ∀ V : M.FunctionFieldPlace, 0 ≤ formOrder₂ V f := fun V => le_trans (by rw [Finsupp.single_apply]; split_ifs <;> norm_num) (hf V)
    have p : 0 < formOrder₂ P f := by have := hf P; rw [Finsupp.single_eq_same] at this; omega
    obtain ⟨q, r⟩ := h f f0 n p
    refine Or.inr fun V => ?_
    have := n V
    simp only [hD, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> subst_vars <;> first | omega | contradiction
  have := (rr D).2.1
  have a1 : dm k (WW (Finsupp.single P 1 : Dv k M.F)) ≤ dm k (WW D) := Submodule.finrank_mono hle
  have a2 := (sep (k := k) (F := M.F) (by omega)).1 P
  have a3 := riemann_roch₂ D
  have a4 := cliffordInequality_holds₃ (k := k) (F := M.F) D (by omega) (by omega)
  omega

theorem exists_regular_not_ordw_pos (M : CoordinatisedFunctionField k) (hg : 1 ≤ gen k M.F) (P : M.FunctionFieldPlace) : ∃ f : M.F, f ≠ 0 ∧ (∀ V : M.FunctionFieldPlace, 0 ≤ formOrder₂ V f) ∧ ¬ 0 < formOrder₂ P f := by
  by_contra hc
  push Not at hc
  have hle : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : Dv k M.F) ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : Dv k M.F) := fun f hf => by
    rw [mem_formSubspaceOfDivisor_iff] at hf ⊢
    by_cases f0 : f = 0
    · exact Or.inl f0
    have hf : ∀ V : M.FunctionFieldPlace, 0 ≤ formOrder₂ V f := hf.resolve_left f0
    refine Or.inr fun V => ?_
    have := hc f f0 hf
    have := hf V
    rw [Finsupp.single_apply]; split_ifs <;> subst_vars <;> omega
  have := (rr (Finsupp.single P 1 : Dv k M.F)).2.1
  have a1 : gen k M.F ≤ dm k (WW (Finsupp.single P 1 : Dv k M.F)) := Submodule.finrank_mono hle
  have a2 := (sep (k := k) (F := M.F) hg).1 P
  omega

theorem exists_le_of_subset_iUnion_submodule {V ι : Type} [AddCommGroup V] [Module k V] [Finite ι] (K : Submodule k V) (p : ι → Submodule k V) (h : ∀ a ∈ K, ∃ i, a ∈ p i) : ∃ i, K ≤ p i := by
  by_contra hc
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => (p i).comap K.subtype) fun i e => hc ⟨i, Submodule.comap_subtype_eq_top.1 e⟩
  obtain ⟨i, hi⟩ := h x x.2
  exact hx i hi

theorem finite_zr_of_ne_zero {X : NodalCurve k} (f : X.Fn) (hf : ∀ v, f v ≠ 0) : {z | NodalCurve.NodalVanishesAt f z}.Finite := by
  refine ((Set.finite_range X.nd).union (Set.finite_iUnion fun v => (finite_support_ordw (k := k) (f v)).image (Sigma.mk v))).subset fun z hz => ?_
  by_cases hn : z ∈ Set.range X.nd
  · exact Or.inl hn
  refine Or.inr (Set.mem_iUnion.2 ⟨z.1, z.2, ?_, rfl⟩)
  have := Or.resolve_left hz (hf _)
  unfold NodalCurve.lo at this
  rw [if_neg hn, add_zero] at this
  exact this.ne'

theorem single_mem_W_of_ordw_nonneg {X : NodalCurve k} (v : X.V) (g : (X.C v).F) (hg : ∀ V : (X.C v).FunctionFieldPlace, 0 ≤ formOrder₂ V g) : (Pi.single v g : X.Fn) ∈ X.W := by
  have a : ∀ z : X.Pt, 0 ≤ formOrder₂ z.2 ((Pi.single v g : X.Fn) z.1) := by
    rintro ⟨w, P⟩
    by_cases e : w = v
    · subst e; simpa using hg P
    · simp [Pi.single_eq_of_ne e, ordw_zero_eq_zero]
  refine ⟨fun z => Or.inr (add_nonneg (a z) (by split_ifs <;> norm_num)), fun η => ?_⟩
  unfold NodalCurve.re
  rw [dlog_resF_eq_zero_of_isRegularAt _ ((regular_iff _ _).2 (a _)), dlog_resF_eq_zero_of_isRegularAt _ ((regular_iff _ _).2 (a _)), neg_zero]

theorem zr_single_iff_ordw_pos {X : NodalCurve k} (v : X.V) (g : (X.C v).F) (g0 : g ≠ 0) (P : (X.C v).FunctionFieldPlace) (hn : (⟨v, P⟩ : X.Pt) ∉ Set.range X.nd) :
    NodalCurve.NodalVanishesAt (Pi.single v g : X.Fn) ⟨v, P⟩ ↔ 0 < formOrder₂ P g := by
  unfold NodalCurve.NodalVanishesAt NodalCurve.lo
  rw [if_neg hn]; simp [g0]

theorem not_zr_imp_three_points {X : NodalCurve k} (hg : ∀ v, 2 ≤ X.G.g v) (z z1 z2 : X.Pt) (n : z ∉ Set.range X.nd) (n1 : z1 ∉ Set.range X.nd) (n2 : z2 ∉ Set.range X.nd)
    (h1 : z ≠ z1) (h2 : z ≠ z2) (h3 : z1 ≠ z2) (h : ∀ f ∈ X.W, NodalCurve.NodalVanishesAt f z → NodalCurve.NodalVanishesAt f z1 ∧ NodalCurve.NodalVanishesAt f z2) : False := by
  have c : ∀ w : X.Pt, w ∉ Set.range X.nd → (∀ f ∈ X.W, NodalCurve.NodalVanishesAt f z → NodalCurve.NodalVanishesAt f w) → z.1 = w.1 := by
    rintro ⟨w, P⟩ nw hw
    by_contra e
    obtain ⟨g, g0, g1, g2⟩ := exists_regular_not_ordw_pos (X.C w) (le_trans one_le_two (hg w)) P
    exact g2 ((zr_single_iff_ordw_pos w g g0 P nw).1 (hw _ (single_mem_W_of_ordw_nonneg w g g1) (Or.inl (Pi.single_eq_of_ne e _))))
  have e1 := c z1 n1 fun f a b => (h f a b).1
  have e2 := c z2 n2 fun f a b => (h f a b).2
  obtain ⟨v, P⟩ := z; obtain ⟨_, Q⟩ := z1; obtain ⟨_, R⟩ := z2
  cases e1; cases e2
  refine not_ordw_pos_imp_three_places (X.C v) (hg v) P Q R (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e])) (fun e => h3 (by rw [e])) fun f f0 a b => ?_
  have := h _ (single_mem_W_of_ordw_nonneg v f a) ((zr_single_iff_ordw_pos v f f0 P n).2 b)
  exact ⟨(zr_single_iff_ordw_pos v f f0 Q n1).1 this.1, (zr_single_iff_ordw_pos v f f0 R n2).1 this.2⟩
end ProPGrothendieck.SurfaceActionLimitTower.J
