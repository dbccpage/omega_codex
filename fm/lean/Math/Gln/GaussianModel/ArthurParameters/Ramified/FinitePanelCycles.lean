import Gln.GaussianModel.ArthurParameters.Ramified.ChamberPanelClasses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Soergel LaurentPolynomial Satake Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} {s t : C.Node} {u : List C.Node} {y : C.AffWeyl} {A : Set C.AffWeyl} {d i j : ℤ} {a b : Frac ι}

theorem exists_axis : ∃ e : Frac ι →ₗ[ℂ] ℂ, ∀ p, e (frac p) = atCo 0 1 p :=
  let ⟨g, e⟩ := (frac (ι := ι)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 frac_injective)
  ⟨(atCo 0 1).toLinearMap ∘ₗ g, fun p => congr(atCo 0 1 ($e p))⟩

def axis : Frac ι →ₗ[ℂ] ℂ := exists_axis.choose

theorem axis_frac (p : Pol ι) : axis (frac p) = atCo 0 1 p := exists_axis.choose_spec p

theorem axis_mul (p : a ∈ forms ι i) (q : b ∈ forms ι j) : axis (a * b) = axis a * axis b := by
  obtain ⟨⟨a, -, rfl⟩, b, -, rfl⟩ := And.intro p q
  simpa only [map_mul, ← axis_frac] using! axis_frac (a * b)

theorem axis_root (r : C.AffRoot) (q : b ∈ forms ι j) : axis (root r * b) = r.level * axis b := by
  rw [axis_mul (root_mem r) q, ← frac_affineRootPolynomial, axis_frac]; simp [affineRootPolynomial]

theorem axis_pow (n : ℕ) : axis (δ ^ n : Frac ι) = 1 := by rw [δ, ← map_pow, axis_frac]; simp

variable (u) in
def null : Submodule ℂ (Sub u → Frac ι) := (axis.compLeft _).ker

theorem mem_null {v} : v ∈ null u ↔ ∀ x, axis (v x) = 0 := funext_iff

abbrev stay (s : C.Node) : (Sub (s :: u) → Frac ι) →ₗ[ℂ] Sub u → Frac ι := .funLeft ℂ _ fun x => .cons (false, x)

variable (u A d) in
def finiteFirstStepClasses : Submodule ℂ (Sub u → Frac ι) := ⨆ i, (onto (.inl i :: u) A d).map (stay _)

theorem slidingCycles_le_onto : finiteFirstStepClasses u A d ≤ onto u A d := iSup_le fun _ => Submodule.map_le_iff_le_comap.2 fun _ m =>
  mem_over.2 ⟨(mem_cons.1 m.1).1, fun _ _ => (mem_over.1 m).2 _ (by simpa)⟩

instance : FiniteDimensional ℂ (finiteFirstStepClasses u A d) := Submodule.finiteDimensional_of_le slidingCycles_le_onto

theorem slidingCycles_le_null : finiteFirstStepClasses u {y} d ≤ null u := iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun v m => mem_null.2 fun x => by
  by_cases e : walk u x.1 = y
  · have := axis_root (Node.aff (.inl i : C.Node)) (word_forms (mem_cons.1 m.1).2 x)
    rw [Obj.diff_apply, mul_div_cancel₀ _ (root_ne_zero _), (mem_over.1 m).2 (.cons (true, x)) (by simp [e])] at this
    simpa [Node.aff] using this
  · simp [(mem_over.1 m).2 (.cons (false, x)) (by simpa)]

theorem slidingCycles_map_prolongByNode : (finiteFirstStepClasses u {y, y * t.refl} d).map (prolongByNode t y) = finiteFirstStepClasses (u ++ [t]) {y} (d + 1) := by
  refine (Submodule.map_iSup ..).trans (iSup_congr fun i => .trans ?_ (congrArg _ (map_prolongByNode (u := .inl i :: u))))
  rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1
  exact LinearMap.ext fun v => funext (forall_snoc fun x b => .trans (by simp) (prolongByNode_apply v (.cons (false, x)) b).symm)

theorem slidingCycles_map_mask (p : ¬(y • t.aff).Pos) : (finiteFirstStepClasses u {y, y * t.refl} d).map (mask t y) = finiteFirstStepClasses u {y} (d + 1) := by
  simp only [finiteFirstStepClasses, Submodule.map_iSup, ← map_mask p, ← Submodule.map_comp]
  congr! 3; ext; simp

theorem prolongByNode_null (ne : (y • t.aff).level ≠ 0) {v} (m : v ∈ onto u {y, y * t.refl} d) : prolongByNode t y v ∈ null _ ↔ v ∈ null u := by
  have (x : _) : axis (root (y • t.aff) * v x) = 0 ↔ axis (v x) = 0 := by rw [axis_root _ (word_forms m.1 x), mul_eq_zero_iff_left (mod_cast ne)]
  simp only [mem_null]
  refine ⟨fun h x => ?_, fun h => forall_snoc fun x b => by simp [apply_ite, this, h]⟩
  obtain (e | e) | e := em (walk u x.1 = y ∨ walk u x.1 = y * t.refl)
  exacts [by simpa [e, this] using h (snoc t x false), by simpa [e, this] using h (snoc t x true), by simp [(mem_over.1 m).2 x e]]

theorem slidingCycles_append_eq_onto {i} (e : y • t.aff = Node.aff (.inl i)) : finiteFirstStepClasses (u ++ [t]) {y} (d + 1) = onto (u ++ [t]) {y} (d + 1) := by
  refine slidingCycles_le_onto.antisymm (map_prolongByNode (u := u) ▸ Submodule.map_le_iff_le_comap.2 fun v m => ?_)
  suffices ∀ (u), ∀ z ∈ onto u {y, y * t.refl} d, mask t y z ∈ finiteFirstStepClasses u {y} (d + 1) from this _ _ <| mem_over.2 ⟨sub_add_cancel d 1 ▸ mem_snoc.2 (by
    simpa [snoc] using ⟨m.1, zero_mem _⟩), forall_snoc fun x b no => by
      simpa [snoc] using (mem_over.1 m).2 x (by cases b <;> simp [← eq_mul_inv_iff_mul_eq, mul_assoc] at no <;> simp [no])⟩
  intro u z m
  have r : (Node.aff (.inl i)).refl * y = y * t.refl := by simp [← e, AffRoot.refl_smul]
  refine Submodule.mem_iSup_of_mem i ⟨(fun x : Bool × Sub u => bif x.1 then Node.refl (.inl i : C.Node) • (mask t y z x.2 - root (y • t.aff) * z x.2) else mask t y z x.2) ∘ Sub.cons.symm,
    mem_over.2 ⟨mem_cons.2 ⟨(mask_mem m).1, Obj.congr m.1 (by simp [-mask_apply, e])⟩, Sub.cons.surjective.forall.2 fun ⟨b, x⟩ no => ?_⟩, rfl⟩
  cases b <;> simp [← eq_inv_mul_iff_mul_eq, r] at no
  · simp [no]
  by_cases k : walk u x.1 = y
  exacts [by simp [k], by simp [(mem_over.1 m).2 x (by simp [k, no])]]

theorem onto_inf_null_eq_slidingCycles_panel (ne : (y • t.aff).level ≠ 0) (p : ¬(y • t.aff).Pos) (a : onto u {y} (d + 1) ⊓ null u ≤ finiteFirstStepClasses u {y} (d + 1))
    (b : onto u {y * t.refl} d ⊓ null u ≤ finiteFirstStepClasses u {y * t.refl} d) : onto u {y, y * t.refl} d ⊓ null u = finiteFirstStepClasses u {y, y * t.refl} d := by
  have le : finiteFirstStepClasses u {y, y * t.refl} d ≤ null u := fun v m => (prolongByNode_null ne (slidingCycles_le_onto m)).1 (slidingCycles_le_null (slidingCycles_map_prolongByNode.le ⟨v, m, rfl⟩))
  refine le_antisymm (fun v ⟨m, z⟩ => ?_) (le_inf slidingCycles_le_onto le)
  obtain ⟨x, k, e⟩ := (slidingCycles_map_mask p).ge (a ⟨mask_mem m, mem_null.2 fun x => by simp [apply_ite, axis_root _ (word_forms m.1 x), mem_null.1 z]⟩)
  refine sub_add_cancel v x ▸ add_mem ((show finiteFirstStepClasses u {y * t.refl} d ≤ finiteFirstStepClasses u {y, y * t.refl} d from iSup_mono fun _ => Submodule.map_mono fun _ m => ⟨m.1, fun x n => m.2 x (n <| .inr ·)⟩)
    (b ⟨ker_mask.le ⟨sub_mem m (slidingCycles_le_onto k), by simp [e]⟩, sub_mem z (le k)⟩)) k

theorem onto_inf_null_le_slidingCycles_nil : onto ([] : List C.Node) {y} d ⊓ null [] ≤ finiteFirstStepClasses [] {y} d := fun v ⟨m, z⟩ => by
  obtain ⟨r, rfl⟩ : ∃ r, (fun _ => r) = v := ⟨v default, funext (Unique.forall_iff.2 rfl)⟩
  obtain ne | rfl := ne_or_eq 1 y
  · exact (show r = 0 from m.2 default ne) ▸ zero_mem _
  let S (d) := (finiteFirstStepClasses ([] : List C.Node) {1} d).comap (LinearMap.pi fun _ => .id)
  have simple {d r} (m : r ∈ forms ι d) (i) : wt (C.A i) * r ∈ S (d + 1) := Submodule.mem_iSup_of_mem i ⟨_,
    (map_prolongByNode (u := []) (t := .inl i) (y := 1)).le ⟨fun _ => r, mem_over.2 ⟨const_mem_word m _, by simp⟩, rfl⟩, by ext; simp [prolongByNode, Node.aff, root]⟩
  obtain ⟨c, -, k⟩ : ∃ c : ℂ, (d < 0 → c = 0) ∧ r - c • δ ^ d.toNat ∈ S d := by
    refine forms_induction (P := fun d r => ∃ c : ℂ, (d < 0 → c = 0) ∧ r - c • δ ^ d.toNat ∈ S d) (word_forms m.1 default) (fun _ => ⟨0, by simp⟩) ⟨1, by simp⟩
      (fun d r s ⟨a, x, p⟩ ⟨b, y, q⟩ => ⟨a + b, by simp +contextual [x, y], by convert add_mem p q using 1; module⟩)
      (fun d r c ⟨a, x, p⟩ => ⟨c * a, by simp +contextual [x], by convert (S d).smul_mem c p using 1; module⟩) fun d r s m _ e ⟨c, _, p⟩ => ?_
    obtain l | l := lt_or_ge d 0
    · exact ⟨0, by simp [forms_neg m]⟩
    obtain rfl | ⟨μ, rfl⟩ := e
    · refine ⟨c, by omega, ?_⟩
      have : finiteFirstStepClasses ([] : List C.Node) {1} d ≤ (finiteFirstStepClasses [] {1} (d + 1)).comap (DistribSMul.toLinearMap ℂ _ (δ : Frac ι)) := iSup_le fun i =>
        Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_iSup_of_mem i ⟨_, mem_over.2 ⟨Obj.left _ δ_mem m.1, fun x n => mul_eq_zero_of_right _ (m.2 x n)⟩, rfl⟩
      rw [show (d + 1).toNat = d.toNat + 1 by omega, pow_succ', ← mul_smul_comm, ← mul_sub]; exact this p
    refine ⟨0, by simp, ((S _).smul_mem_iff (s := (C.A.det : ℂ)) (mod_cast C.finite.det_pos.ne')).1 ?_⟩
    rw [zero_smul, sub_zero, Int.cast_smul_eq_zsmul, ← smul_mul_assoc, ← map_zsmul, show C.A.det • μ = Matrix.vecMul (Matrix.vecMul μ C.A.adjugate) C.A by
      rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one], Matrix.vecMul_eq_sum, map_sum, Finset.sum_mul]
    exact sum_mem fun i _ => by rw [map_zsmul, smul_mul_assoc]; exact zsmul_mem (simple m i) _
  obtain rfl : c = 0 := by simpa [axis_pow, mem_null.1 z default] using mem_null.1 (slidingCycles_le_null k) default
  rwa [zero_smul, sub_zero] at k

theorem pair_refl : ({y * t.refl, y * t.refl * t.refl} : Set _) = {y, y * t.refl} := by simp [mul_assoc, Set.pair_comm]

theorem onto_inf_null_eq_slidingCycles_of_inCone (h : InCone y) : onto u {y} d ⊓ null u = finiteFirstStepClasses u {y} d := by
  refine le_antisymm ?_ (le_inf slidingCycles_le_onto slidingCycles_le_null)
  induction u using List.reverseRecOn generalizing y d with
  | nil => exact onto_inf_null_le_slidingCycles_nil
  | append_singleton u t ih =>
    obtain ⟨d, rfl⟩ := add_right_surjective 1 d
    obtain ⟨i, e⟩ | ⟨ne, k, -⟩ := h.cases t
    · exact inf_le_left.trans (slidingCycles_append_eq_onto e).ge
    rw [← map_prolongByNode, ← slidingCycles_map_prolongByNode]
    rintro _ ⟨⟨v, m, rfl⟩, z⟩
    refine ⟨v, Eq.le (α := Submodule _ _) (a := _ ⊓ _) ?_ ⟨m, (prolongByNode_null ne m).1 z⟩, rfl⟩
    by_cases p : (y • t.aff).Pos
    · exact pair_refl (y := y) ▸ onto_inf_null_eq_slidingCycles_panel (by simpa [mul_smul, -AffRoot.smul_level]) (by simpa [mul_smul]) (ih k) (ih (by simpa [mul_assoc]))
    · exact onto_inf_null_eq_slidingCycles_panel ne p (ih h) (ih k)

variable (u A d) in
def spare : ℤ := finrank ℂ (onto u A d) - finrank ℂ (finiteFirstStepClasses u A d)

theorem spare_snoc : spare (u ++ [t]) {y} (d + 1) = spare u {y, y * t.refl} d := by
  rw [spare, spare, finrank_split (onto u _ _) (prolongByNode t y), finrank_split (finiteFirstStepClasses u _ _) (prolongByNode t y), map_prolongByNode, slidingCycles_map_prolongByNode,
    le_bot_iff.1 ((inf_le_inf_right _ slidingCycles_le_onto).trans ker_prolongByNode.le), ker_prolongByNode]; simp

theorem spare_panel_eq_add (ne : (y • t.aff).level ≠ 0) (p : ¬(y • t.aff).Pos) (h : InCone y) (k : InCone (y * t.refl)) :
    spare u {y, y * t.refl} d = spare u {y} (d + 1) + spare u {y * t.refl} d := by
  rw [spare, finrank_split (onto u _ _) (mask t y), finrank_split (finiteFirstStepClasses u _ _) (mask t y), map_mask p, slidingCycles_map_mask p,
    ← onto_inf_null_eq_slidingCycles_panel ne p (onto_inf_null_eq_slidingCycles_of_inCone h).le (onto_inf_null_eq_slidingCycles_of_inCone k).le, inf_right_comm _ (null u), ker_mask, onto_inf_null_eq_slidingCycles_of_inCone k, spare, spare]; omega

theorem spare_nil (h : InCone y) : spare [] {y} d = if y = 1 ∧ 0 ≤ d then 1 else 0 := by
  rw [spare, ← onto_inf_null_eq_slidingCycles_of_inCone h, finrank_split (onto _ _ _) (axis.compLeft _), null, Nat.cast_add, add_sub_cancel_right]
  split_ifs with p
  · obtain ⟨rfl, l⟩ := p
    lift d to ℕ using l
    rw [show Submodule.map _ _ = ⊤ from top_unique fun f _ => ⟨fun _ => f default • δ ^ d, mem_over.2 ⟨const_mem_word (Submodule.smul_mem _ _ (pow_mem_forms δ_mem d)) _, by simp⟩,
      funext (Unique.forall_iff.2 (by simp [axis_pow]))⟩]; simp
  rw [(Submodule.eq_bot_iff (onto [] {y} d)).2 fun v m => funext fun x => (not_and_or.1 p).elim (fun n => m.2 x (Ne.symm n)) fun _ => forms_neg (word_forms m.1 x)]; simp

theorem spare_eq (h : InCone y) : spare u {y} (d + 1) - spare u {y} d = ((u.reverse.map onRight).prod skew y).coeff (2 * (d + 1) - u.length - y.length) := by
  classical
  induction u using List.reverseRecOn generalizing y d with
  | nil =>
    obtain rfl | ne := eq_or_ne y 1
    · simp [spare_nil h, skew, AddMonoidAlgebra.one_def, Finsupp.single_apply, -single_eq_C_mul_T]; omega
    · simp [spare_nil h, ne, skew_eq h ne]
  | append_singleton u t ih =>
    obtain ⟨d, rfl⟩ := add_right_surjective 1 d
    simp only [List.reverse_concat', List.map_cons, List.prod_cons, End.mul_apply, List.length_append, List.length_singleton]
    obtain ⟨i, e⟩ | ⟨ne, k, -⟩ := h.cases t
    · rw [onRight_boundary (by rw [map_word _ (onLeft_onRight _), low_skew.skew, map_zero]) e, spare, spare, slidingCycles_append_eq_onto e, slidingCycles_append_eq_onto e]; simp
    simp only [spare_snoc, onRight_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul]
    obtain ⟨p, r, l⟩ | ⟨p, r, l⟩ := right_cases t y
    · have (d : _) := spare_panel_eq_add (u := u) (d := d) (y := y * t.refl) (t := t) (by simpa [mul_smul, -AffRoot.smul_level]) (by simpa [mul_smul]) k (by simpa [mul_assoc])
      simp only [pair_refl] at this
      convert congr($(ih k (d := d + 1)) + $(ih h (d := d))) using 1
      · simp [this, mul_assoc]; ring
      · congr 2 <;> omega
    convert congr($(ih k (d := d)) + $(ih h (d := d + 1))) using 1
    · simp only [spare_panel_eq_add ne p h k]; ring
    · congr 2 <;> omega

end ArthurParameters.Ramified
