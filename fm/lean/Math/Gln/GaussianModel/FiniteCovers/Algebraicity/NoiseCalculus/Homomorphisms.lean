import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Coordinates

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Carrier Index

variable {I : Index} {A B C D : Carrier I} {F : Elements I} {S : Type*} [Plots I S] {n j k : I.N}

namespace Carrier.Hom

instance instNeg : Neg (A.Hom B) := ⟨fun f => (-1 : I.Z) • f⟩
instance instSub : Sub (A.Hom B) := ⟨fun f g => f + -g⟩

def inl (A B : Carrier I) : A.Hom (A.prod B) := (Hom.id A).prod 0
def inr (A B : Carrier I) : B.Hom (A.prod B) := Hom.prod 0 (.id B)
def coprod (f : A.Hom C) (g : B.Hom C) : (A.prod B).Hom C := f.comp (fst A B) + g.comp (snd A B)
def prodMap (f : A.Hom C) (g : B.Hom D) : (A.prod B).Hom (C.prod D) := (f.comp (fst A B)).prod (g.comp (snd A B))

theorem exists_pi (n : I.N) (f : I.N → A.Hom B) : ∃ g : A.Hom (B.pow n), Internal f →
    ∀ j < n, ∀ᶠ i in I.𝒰, ((eval B n j).comp g).out i = (f j).out i := by
  by_cases hf : Internal f
  swap; exact ⟨0, fun h => (hf h).elim⟩
  obtain ⟨r, h⟩ := hf.indexedHom.exists_list n
  have key (j) (lt : j < n) : ∀ᶠ i in I.𝒰, ∀ x, (eval B n j).out i (fun k => r i k.1 x) = (f j).out i x := by
    filter_upwards [h j lt.le, N.lt_iff_out.1 lt] with i h lt x
    rw [eval_out lt, h]
  exact ⟨⟨fun i => .pi fun k => r i k.1, fun s => short_of_eval fun j lt => ((f j).short s).congr ((key j lt).mono fun _ h => h _)⟩,
    fun _ j lt => (key j lt).mono fun _ h => AddMonoidHom.ext h⟩

def pi (n : I.N) (f : I.N → A.Hom B) : A.Hom (B.pow n) := (exists_pi n f).choose

def total (A : Carrier I) (n : I.N) : (A.pow n).Hom A := ⟨fun i => ∑ j, Pi.evalAddMonoidHom (fun _ => A i) j, fun {x} ⟨N, s, h⟩ =>
  ⟨_, (Tame.short (u := fun i => n.out i) (by simpa using n.is_out.tame)).mul s, h.mono fun i h j => by
    simpa using (Finset.abs_sum_le_sum_abs (fun k => A.coord i (x i k) j) .univ).trans (Finset.sum_le_sum fun k _ => h (k, j))⟩⟩

def sum (n : I.N) (f : I.N → A.Hom B) : A.Hom B := (total B n).comp (pi n f)

@[simp] theorem hom_eq (f : A.Hom B) (x : F.E A) : F.hom f x = f x := rfl
@[simp] theorem app_zero (f : A.Hom B) : f (0 : F.E A) = 0 := map_zero _
@[simp] theorem app_add (f : A.Hom B) (x y : F.E A) : f (x + y) = f x + f y := map_add _ _ _
@[simp] theorem app_neg (f : A.Hom B) (x : F.E A) : f (-x) = -f x := map_neg _ _
@[simp] theorem app_sub (f : A.Hom B) (x y : F.E A) : f (x - y) = f x - f y := map_sub _ _ _
@[simp] theorem app_smul (f : A.Hom B) (N : I.Z) (x : F.E A) : f (N • x) = N • f x :=
  (F.hom_comp _ _ x).symm.trans ((app_congr (.of_forall fun _ _ => by simp) x).trans (F.hom_comp _ _ x))

@[simp] theorem id_app (x : F.E A) : Hom.id A x = x := F.hom_id x
@[simp] theorem comp_app (g : B.Hom C) (f : A.Hom B) (x : F.E A) : g.comp f x = g (f x) := F.hom_comp g f x
@[simp] theorem add_app (f g : A.Hom B) (x : F.E A) : (f + g) x = f x + g x := F.hom_add f g x
@[simp] theorem zero_app (x : F.E A) : (0 : A.Hom B) x = 0 :=
  (app_congr (g := (0 : A.Hom B).comp ((0 : I.Z) • .id A)) (.of_forall fun _ _ => rfl) x).trans <| by
    rw [comp_app]; exact (congrArg _ (zero_smul I.Z x)).trans (app_zero _)
@[simp] theorem smul_app (N : I.Z) (f : A.Hom B) (x : F.E A) : (N • f) x = N • f x := F.hom_comp (N • Hom.id B) f x
@[simp] theorem neg_app (f : A.Hom B) (x : F.E A) : (-f) x = -f x := (smul_app _ f x).trans (neg_one_smul _ _)
@[simp] theorem sub_app (f g : A.Hom B) (x : F.E A) : (f - g) x = f x - g x :=
  (add_app _ _ x).trans (by rw [neg_app, sub_eq_add_neg])

theorem proj_none {j : ∀ i, Option (A.J i)} (h : ∀ᶠ i in I.𝒰, j i = none) (x : F.E A) : proj A j x = 0 :=
  (app_congr (h.mono fun i h x => by rw [proj_out, h]; rfl) x).trans (zero_app x)

theorem app_eq_of_points {f g : A.Hom B} (h : ∀ α : Point A, f α = g α) (x : F.E A) : f x = g x :=
  app_congr (out_eq_of_points h) x

end Carrier.Hom

def couple (x : F.E A) (y : F.E B) : F.E (A.prod B) := Hom.inl A B x + Hom.inr A B y

section
variable (x x' : F.E A) (y y' : F.E B) (z : F.E (A.prod B))

@[simp] theorem fst_couple : Hom.fst A B (couple x y) = x := by
  rw [couple, Hom.app_add, ← Hom.comp_app, ← Hom.comp_app]
  exact (congrArg₂ (· + ·) (Hom.id_app x) (Hom.zero_app y)).trans (add_zero x)
@[simp] theorem snd_couple : Hom.snd A B (couple x y) = y := by
  rw [couple, Hom.app_add, ← Hom.comp_app, ← Hom.comp_app]
  exact (congrArg₂ (· + ·) (Hom.zero_app x) (Hom.id_app y)).trans (zero_add y)
@[simp] theorem couple_eta : couple (Hom.fst A B z) (Hom.snd A B z) = z := by
  rw [couple, ← Hom.comp_app, ← Hom.comp_app, ← Hom.add_app]
  exact (Hom.app_congr (.of_forall fun _ _ => by simp [Hom.inl, Hom.inr]) z).trans (Hom.id_app z)
theorem exists_couple : ∃ x y, z = couple x y := ⟨_, _, (couple_eta z).symm⟩
@[ext] theorem prod_ext {z z' : F.E (A.prod B)} (h : Hom.fst A B z = Hom.fst A B z') (k : Hom.snd A B z = Hom.snd A B z') :
    z = z' := by rw [← couple_eta z, h, k, couple_eta]
@[simp] theorem couple_inj : couple x y = couple x' y' ↔ x = x' ∧ y = y' := by simp [DivisibilityMarkings.prod_ext_iff]
@[simp] theorem couple_eq_zero : couple x y = 0 ↔ x = 0 ∧ y = 0 := by simp [DivisibilityMarkings.prod_ext_iff]
@[simp] theorem couple_add : couple x y + couple x' y' = couple (x + x') (y + y') := by ext <;> simp
@[simp] theorem couple_sub : couple x y - couple x' y' = couple (x - x') (y - y') := by ext <;> simp
@[simp] theorem couple_neg : -couple x y = couple (-x) (-y) := by ext <;> simp
@[simp] theorem smul_couple (N : I.Z) : N • couple x y = couple (N • x) (N • y) := by ext <;> simp

namespace Carrier.Hom
@[simp] theorem prod_app (f : A.Hom B) (g : A.Hom C) : f.prod g x = couple (f x) (g x) := by
  ext <;> rw [← comp_app] <;> simp only [fst_couple, snd_couple] <;> rfl
@[simp] theorem inl_app : inl A B x = couple x 0 := by simp [inl]
@[simp] theorem inr_app : inr A B y = couple 0 y := by simp [inr]
@[simp] theorem coprod_app (f : A.Hom C) (g : B.Hom C) : f.coprod g z = f (fst A B z) + g (snd A B z) := by simp [coprod]
@[simp] theorem prodMap_app (f : A.Hom C) (g : B.Hom D) : f.prodMap g z = couple (f (fst A B z)) (g (snd A B z)) := by
  simp [prodMap]
end Carrier.Hom
end

class Elements.Separated (F : Elements I) : Prop where
  eq_zero {A : Carrier I} {n} {x : F.E (A.pow n)} : (∀ j < n, Hom.eval A n j x = 0) → x = 0

instance : (points I).Separated := ⟨fun {A n x} h => Point.eq_iff_out.2 <| by
  have : ∀ᶠ i in I.𝒰, ∀ k < n.out i, ∀ lt : k < n.out i, x.out i ⟨k, lt⟩ = 0 := n.eventually_forall_lt fun j lt => by
    filter_upwards [Point.out_app (.eval A n j) x, Point.out_zero A] with i a b l
    rw [← Hom.eval_out l (x.out i), ← a, h j lt, b]
  filter_upwards [this, Point.out_zero (A.pow n)] with i a b
  exact (funext fun k => a k.1 k.2 k.2).trans b.symm⟩

theorem pow_ext [F.Separated] {x y : F.E (A.pow n)} (h : ∀ j < n, Hom.eval A n j x = Hom.eval A n j y) : x = y :=
  sub_eq_zero.1 (Elements.Separated.eq_zero fun j lt => by simp [h j lt])

namespace Carrier.Hom

@[simp] theorem eval_single (x : F.E A) : eval A n j (single A n k x) = if j = k ∧ j < n then x else 0 := by
  rw [← comp_app]
  split_ifs with h
  · obtain ⟨rfl, lt⟩ := h
    exact (app_congr ((N.lt_iff_out.1 lt).mono fun i lt x => by simp [eval_out lt, single_out lt]) x).trans (id_app x)
  · rw [N.eq_iff_out, N.lt_iff_out, ← eventually_and, ← Ultrafilter.eventually_not] at h
    refine (app_congr (h.mono fun i h x => ?_) x).trans (zero_app x)
    simp only [comp_out, eval, single]
    split_ifs with a b
    exacts [Pi.single_eq_of_ne (M := fun _ => A i) (fun e => h ⟨congrArg Fin.val e, a⟩) x, rfl, rfl, rfl]
theorem eval_of_le (h : n ≤ j) (x : F.E (A.pow n)) : eval A n j x = 0 :=
  (app_congr ((N.le_iff_out.1 h).mono fun _ h _ => by simp [eval, h.not_gt]) x).trans (zero_app x)
theorem single_of_le (h : n ≤ j) (x : F.E A) : single A n j x = 0 :=
  (app_congr ((N.le_iff_out.1 h).mono fun _ h _ => by simp [single, h.not_gt]) x).trans (zero_app x)
theorem eval_pi {f : I.N → A.Hom B} (h : j < n) (x : F.E A) (hf : Internal f := by fun_prop) :
    eval B n j (pi n f x) = f j x := (comp_app ..).symm.trans congr($(F.hom_congr ((exists_pi n f).choose_spec hf j h)) x)
theorem total_single (h : j < n) (x : F.E A) : total A n (single A n j x) = x := (comp_app ..).symm.trans <|
  (app_congr ((N.lt_iff_out.1 h).mono fun _ h _ => by simp [single_out h, total]) x).trans (id_app x)

theorem pi_out {f : I.N → A.Hom B} (hf : Internal f) {r : ∀ i, ℕ → A i →+ B i}
    (h : ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) : ∀ᶠ i in I.𝒰, (pi n f).out i = .pi fun k => r i k.1 := by
  have : ∀ᶠ i in I.𝒰, ∀ k < n.out i, ∀ (lt : k < n.out i) x, (pi n f).out i x ⟨k, lt⟩ = r i k x :=
    n.eventually_forall_lt fun j lt => by
      filter_upwards [h j lt, (exists_pi n f).choose_spec hf j lt] with i a b lt x
      rw [← a, ← b, comp_out, eval_out lt]; rfl
  exact this.mono fun i h => AddMonoidHom.ext fun x => funext fun k => h k.1 k.2 k.2 x

theorem sum_out {f : I.N → A.Hom B} (hf : Internal f) {r : ∀ i, ℕ → A i →+ B i}
    (h : ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) : ∀ᶠ i in I.𝒰, (sum n f).out i = ∑ k ∈ .range (n.out i), r i k :=
  (pi_out hf h).mono fun i h => AddMonoidHom.ext fun x => by simp [sum, h, total, Finset.sum_range]

@[simp] theorem sum_zero (f : I.N → A.Hom B) (x : F.E A) : sum 0 f x = 0 :=
  (app_congr ((N.out_zero I).mono fun i h _ => by
    have : IsEmpty (Fin ((0 : I.N).out i)) := h ▸ Fin.isEmpty
    simp [sum, total]) x).trans (zero_app x)
theorem sum_succ {f : I.N → A.Hom B} (x : F.E A) (hf : Internal f := by fun_prop) : sum (n + 1) f x = sum n f x + f n x := by
  obtain ⟨r, h⟩ := hf.indexedHom.exists_list n
  refine (app_congr ?_ x).trans (add_app _ _ x)
  filter_upwards [sum_out hf fun j lt => h j (N.lt_add_one_iff.1 lt), sum_out hf fun j lt => h j lt.le, h n le_rfl, n.out_succ]
    with i a b c d y
  rw [add_out, a, b, c, d, Finset.sum_range_succ]; rfl
theorem app_sum {f : I.N → A.Hom B} (g : B.Hom C) (x : F.E A) (hf : Internal f := by fun_prop) :
    g (sum n f x) = sum n (fun j => g.comp (f j)) x := by
  obtain ⟨r, h⟩ := hf.indexedHom.exists_list n
  have hg : Internal fun j => g.comp (f j) :=
    (hf.indexedHom.map fun i => (g.out i).comp).internalHom fun _ => .of_forall fun _ => rfl
  refine (comp_app ..).symm.trans (app_congr ?_ x)
  filter_upwards [sum_out hf fun j lt => h j lt.le,
    sum_out (n := n) hg (r := fun i k => (g.out i).comp (r i k)) fun j lt => (h j lt.le).mono fun i h => congrArg (g.out i).comp h]
    with i a b y
  simp [a, b]
theorem sum_congr [F.Separated] {f : I.N → A.Hom C} {g : I.N → B.Hom C} {x : F.E A} {y : F.E B} (h : ∀ j < n, f j x = g j y)
    (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) : sum n f x = sum n g y := by
  simp only [sum, comp_app]
  exact congrArg _ (pow_ext fun j lt => by rw [eval_pi lt x, eval_pi lt y, h j lt])
theorem sum_add {f g : I.N → A.Hom B} (x : F.E A) (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    sum n (fun j => f j + g j) x = sum n f x + sum n g x := by
  have : Internal fun j => f j + g j := (hf.indexedHom.map₂ hg.indexedHom fun _ => (· + ·)).internalHom fun _ => .of_forall fun _ => rfl
  refine (app_eq_of_points (fun α => ?_) x).trans (add_app _ _ x)
  simp only [sum, comp_app, add_app, ← app_add]
  exact congrArg _ (pow_ext fun j lt => by rw [app_add, eval_pi lt α, eval_pi lt α, eval_pi lt α, add_app])

end Carrier.Hom

theorem Carrier.exists_frame (A : Carrier I) : ∃ (n : I.N) (c : I.N → ∀ i, Option (A.J i)) (f : A.Hom ((int I).pow n))
    (g : ((int I).pow n).Hom A), Indexed c ∧ (∀ (F : Elements I) (x : F.E A), g (f x) = x) ∧
    (∀ (F : Elements I) (y : F.E _), f (g y) = y) ∧ (∀ k < n, ∀ (F : Elements I) (x : F.E A), Hom.eval _ n k (f x) = Hom.proj A (c k) x) ∧
    ∀ j : ∀ i, Option (A.J i), (∀ᶠ i in I.𝒰, j i = none) ∨ ∃ k < n, ∀ᶠ i in I.𝒰, c k i = j i := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : I.N, ∀ᶠ i in I.𝒰, Fintype.card (A.J i) = n.out i := ⟨_, (N.out_mk A.tame).mono fun _ => Eq.symm⟩
  obtain ⟨c, d, h⟩ : ∃ (c : ∀ i, ℕ → Option (A.J i)) (d : ∀ i, A.J i → Option (Fin (n.out i))), ∀ᶠ i in I.𝒰,
      ∃ e : A.J i ≃ Fin (n.out i), (∀ k : Fin _, c i k = some (e.symm k)) ∧ ∀ j, d i j = some (e j) :=
    ⟨fun i k => if h : Fintype.card (A.J i) = n.out i ∧ k < n.out i then (Fintype.equivFinOfCardEq h.1).symm ⟨k, h.2⟩ else none,
      fun i j => if h : Fintype.card (A.J i) = n.out i then Fintype.equivFinOfCardEq h j else none,
      hn.mono fun i h => ⟨Fintype.equivFinOfCardEq h, fun k => dite_eq_left ⟨h, k.2⟩, fun _ => dite_eq_left h⟩⟩
  let f : A.Hom ((int I).pow n) :=
    { out i := .mk' (fun x k => (c i k).elim 0 (A.coord i x)) fun x y => funext fun k => by
        rw [Pi.add_apply]; cases c i k <;> simp
      short s := s.of_coord <| .of_forall fun i k => by
        change (c i k.1).elim 0 _ = (0 : ℤ) ∨ ∃ j, (c i k.1).elim 0 _ = (_ : ℤ)
        cases c i k.1 <;> simp }
  let g : ((int I).pow n).Hom A :=
    { out i := .mk' (fun y => (A.coord i).symm fun j => (d i j).elim 0 y) fun x y => by
        rw [← map_add]; congr 1; funext j; rw [Pi.add_apply]; cases d i j <;> simp
      short s := s.of_coord <| .of_forall fun i j => by
        rw [AddMonoidHom.mk'_apply, AddEquiv.apply_symm_apply]
        rcases d i j with _ | k
        · exact .inl rfl
        · exact .inr ⟨(k, ()), rfl⟩ }
  refine ⟨n, fun k i => c i (k.out i), f, g, internal_id.indexedN.map c, fun F x => ?_, fun F y => ?_, fun k lt F x => ?_, fun j => ?_⟩
  · simpa using Hom.app_congr (f := g.comp f) (g := .id A) (h.mono fun i ⟨e, a, b⟩ x => by simp [f, g, a, b]) x
  · simpa using Hom.app_congr (f := f.comp g) (g := .id _) (h.mono fun i ⟨e, a, b⟩ x => by simp [f, g, a, b]) y
  · rw [← Hom.comp_app]
    exact Hom.app_congr ((N.lt_iff_out.1 lt).mono fun i lt x => by rw [Hom.comp_out, Hom.eval_out lt, Hom.proj_out]; rfl) x
  · refine (I.𝒰.em _).imp_right fun ne => ?_
    obtain ⟨k, e⟩ := n.exists_out_eq (k := fun i => ((j i).bind (d i)).elim 0 (·.1))
      (.of_forall fun i => by cases (j i).bind (d i) <;> simp)
    have : ∀ᶠ i in I.𝒰, k.out i < n.out i ∧ c i (k.out i) = j i := by
      filter_upwards [e, ne, h] with i e ne ⟨_, a, b⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ne
      simp [e, hx, a, b]
    exact ⟨k, N.lt_iff_out.2 (this.mono fun _ => And.left), this.mono fun _ => And.right⟩

theorem proj_ext [F.Separated] {x y : F.E A} (h : ∀ j, Hom.proj A j x = Hom.proj A j y) : x = y := by
  obtain ⟨n, c, f, g, -, inv, -, e, -⟩ := A.exists_frame
  rw [← inv F x, ← inv F y, pow_ext (x := f x) (y := f y) fun k lt => by rw [e k lt, e k lt, h]]

def Elements.E.val (α : Point (int I)) : I.Z := .mk α.out

def Point.one (I : Index) : Point (int I) := .of _ (short_int.2 (I.short_const 1))

namespace Point

theorem out_val (α : Point (int I)) : ∀ᶠ i in I.𝒰, α.val.out i = α.out i := Z.out_mk (short_int.1 (short α))

@[ext] theorem val_ext {α α' : Point (int I)} (h : α.val = α'.val) : α = α' :=
  eq_iff_out.2 (by filter_upwards [out_val α, out_val α'] with i a b; rw [← a, ← b, h])
@[simp] theorem val_one : (one I).val = 1 := Z.eq_iff_out.2 <| by
  filter_upwards [out_val (one I), Z.out_one I, out_of (short_int.2 (I.short_const 1))] with i a b c using a.trans (c.trans b.symm)
@[simp] theorem val_zero : (0 : Point (int I)).val = 0 := Z.eq_iff_out.2 <| by
  filter_upwards [out_val (0 : Point (int I)), Z.out_zero I, out_zero (int I)] with i a b c; rw [a, b, c]
@[simp] theorem val_add (α α' : Point (int I)) : (α + α').val = α.val + α'.val := Z.eq_iff_out.2 <| by
  filter_upwards [out_val (α + α'), out_val α, out_val α', α.val.out_add α'.val, out_add α α'] with i a b c d e; rw [a, d, b, c, e]
@[simp] theorem val_smul (N : I.Z) (α : Point (int I)) : (N • α).val = N * α.val := Z.eq_iff_out.2 <| by
  filter_upwards [out_val (N • α), out_val α, N.out_mul α.val, out_smul N α] with i a b c d; rw [a, c, b, d]; rfl
@[simp] theorem val_neg (α : Point (int I)) : (-α).val = -α.val := by simpa using val_smul (-1) α
@[simp] theorem val_sub (α α' : Point (int I)) : (α - α').val = α.val - α'.val := by simp [sub_eq_add_neg]
@[simp] theorem val_eq_zero {α : Point (int I)} : α.val = 0 ↔ α = 0 := by rw [Point.val_ext_iff, val_zero]

@[simp] theorem app_hom (f : A.Hom B) (α : Point A) (x : F.E (int I)) : f (α.hom x) = (f α).hom x :=
  (Hom.comp_app ..).symm.trans (Hom.app_congr ((out_app f α).mono fun _ h _ => by simp [h]) x)
@[simp] theorem hom_int (α : Point (int I)) (x : F.E (int I)) : α.hom x = α.val • x :=
  Hom.app_congr ((out_val α).mono fun _ h _ => by simp [h, mul_comm]) x
@[simp] theorem hom_zero (x : F.E (int I)) : (0 : Point A).hom x = 0 :=
  (Hom.app_congr ((out_zero A).mono fun _ h _ => by simp [h]) x).trans (Hom.zero_app x)
@[simp] theorem hom_add (α α' : Point A) (x : F.E (int I)) : (α + α').hom x = α.hom x + α'.hom x :=
  (Hom.app_congr ((out_add α α').mono fun _ h _ => by simp [h]) x).trans (Hom.add_app _ _ x)
@[simp] theorem hom_smul (N : I.Z) (α : Point A) (x : F.E (int I)) : (N • α).hom x = N • α.hom x := (app_hom (N • Hom.id A) α x).symm
@[simp] theorem hom_couple (α : Point A) (α' : Point B) (x : F.E (int I)) :
    (couple α α').hom x = couple (α.hom x) (α'.hom x) := by ext <;> simp
theorem hom_point (α : Point A) (x : Point (int I)) : α.hom x = x.val • α := eq_iff_out.2 <| by
  filter_upwards [out_app α.hom x, out_smul x.val α, out_val x] with i a b c; rw [a, b, c]; rfl
theorem hom_one (α : Point A) : α.hom (one I) = α := by rw [hom_point, val_one, one_smul]

end Point

namespace Internal

@[fun_prop] theorem hom_comp {g : S → B.Hom C} {f : S → A.Hom B} (hg : Internal g) (hf : Internal f) :
    Internal fun x => (g x).comp (f x) :=
  (hg.indexedHom.map₂ hf.indexedHom fun _ => .comp).internalHom fun _ => .of_forall fun _ => rfl
@[fun_prop] theorem hom_add {f g : S → A.Hom B} (hf : Internal f) (hg : Internal g) : Internal fun x => f x + g x :=
  (hf.indexedHom.map₂ hg.indexedHom fun _ => (· + ·)).internalHom fun _ => .of_forall fun _ => rfl
@[fun_prop] theorem hom_smul {N : S → I.Z} {f : S → A.Hom B} (hN : Internal N) (hf : Internal f) :
    Internal fun x => N x • f x :=
  (hN.indexedZ.map₂ hf.indexedHom fun _ => (· • ·)).internalHom fun _ => .of_forall fun _ => rfl
@[fun_prop] theorem hom_neg {f : S → A.Hom B} (hf : Internal f) : Internal fun x => -f x := (internal_const _).hom_smul hf
@[fun_prop] theorem hom_sub {f g : S → A.Hom B} (hf : Internal f) (hg : Internal g) : Internal fun x => f x - g x :=
  hf.hom_add hg.hom_neg
@[fun_prop] theorem hom_prod {f : S → A.Hom B} {g : S → A.Hom C} (hf : Internal f) (hg : Internal g) :
    Internal fun x => (f x).prod (g x) :=
  (hf.indexedHom.map₂ hg.indexedHom fun _ => AddMonoidHom.prod).internalHom (B := B.prod C) fun _ => .of_forall fun _ => rfl
@[fun_prop] theorem hom_coprod {f : S → A.Hom C} {g : S → B.Hom C} (hf : Internal f) (hg : Internal g) :
    Internal fun x => (f x).coprod (g x) := by unfold Hom.coprod; fun_prop
@[fun_prop] theorem hom_prodMap {f : S → A.Hom C} {g : S → B.Hom D} (hf : Internal f) (hg : Internal g) :
    Internal fun x => (f x).prodMap (g x) := by unfold Hom.prodMap; fun_prop
@[fun_prop] theorem hom_eval {j : S → I.N} (h : Internal j) : Internal fun x => Hom.eval A n (j x) :=
  (h.indexedN.map fun i k => if h : k < n.out i then Pi.evalAddMonoidHom (fun _ => A i) ⟨k, h⟩ else 0).internalHom
    (A := A.pow n) fun _ => .of_forall fun _ => rfl
@[fun_prop] theorem hom_single {j : S → I.N} (h : Internal j) : Internal fun x => Hom.single A n (j x) :=
  (h.indexedN.map fun i k => if h : k < n.out i then AddMonoidHom.single (fun _ => A i) (⟨k, h⟩ : Fin _) else 0).internalHom
    (B := A.pow n) fun _ => .of_forall fun _ => rfl
@[fun_prop] theorem hom_pi {f : S → I.N → A.Hom B} (h : Internal fun x : S × I.N => f x.1 x.2) :
    Internal fun x => Hom.pi n (f x) := ⟨fun {_ p} hp =>
  let ⟨r, e⟩ := h.indexedHom.exists_lists (f := fun x j => (f x j).out) n hp
  ⟨fun i x => .pi fun k => r i x k.1, fun x => Hom.pi_out (f := f (p x)) (by fun_prop) (r := fun i => r i (x i)) fun j lt => e x j lt.le⟩⟩
@[fun_prop] theorem hom_sum {n : S → I.N} {f : S → I.N → A.Hom B} (hn : Internal n)
    (h : Internal fun x : S × I.N => f x.1 x.2) : Internal fun x => Hom.sum (n x) (f x) := ⟨fun {_ p} hp => by
  obtain ⟨m, le⟩ := (hn.plot hp).exists_ge
  obtain ⟨r, e⟩ := h.indexedHom.exists_lists (f := fun x j => (f x j).out) m hp
  obtain ⟨k, hk⟩ := hn.indexedN.plot hp
  refine ⟨fun i x => ∑ j ∈ .range (k i x), r i x j, fun x => ?_⟩
  filter_upwards [hk x, Hom.sum_out (f := f (p x)) (by fun_prop) (r := fun i => r i (x i)) fun j lt => e x j (lt.le.trans (le x))]
    with i a b
  exact a ▸ b⟩

@[fun_prop] theorem point_app {f : S → A.Hom B} {α : S → Point A} (hf : Internal f) (h : Internal α) :
    Internal fun x => f x (α x) :=
  (hf.indexedHom.map₂ h.indexedPoint fun _ f x => f x).internalPoint fun _ => Point.out_app _ _
@[fun_prop] theorem point_add {α α' : S → Point A} (h : Internal α) (h' : Internal α') : Internal fun x => α x + α' x :=
  (h.indexedPoint.map₂ h'.indexedPoint fun _ => (· + ·)).internalPoint fun _ => Point.out_add _ _
@[fun_prop] theorem point_smul {N : S → I.Z} {α : S → Point A} (hN : Internal N) (h : Internal α) :
    Internal fun x => N x • α x := (hN.hom_smul (internal_const (Hom.id A))).point_app h
@[fun_prop] theorem point_couple {α : S → Point A} {α' : S → Point B} (h : Internal α) (h' : Internal α') :
    Internal fun x => couple (α x) (α' x) := ((internal_const _).point_app h).point_add ((internal_const _).point_app h')
@[fun_prop] theorem point_hom {α : S → Point A} (h : Internal α) : Internal fun x => (α x).hom :=
  (h.indexedPoint.map fun i => zmultiplesHom (A i)).internalHom (A := int I) fun _ => .of_forall fun _ => rfl
@[fun_prop] theorem point_val {α : S → Point (int I)} (h : Internal α) : Internal fun x => (α x).val :=
  h.indexedPoint.internalZ fun _ => Point.out_val _

end Internal

theorem Point.val_sum {f : I.N → A.Hom (int I)} (α : Point A) (hf : Internal f := by fun_prop) :
    (Hom.sum n f α).val = Z.sum n fun j => (f j α).val :=
  N.induction (P := fun n => (Hom.sum n f α).val = Z.sum n fun j => (f j α).val) n (by simp) fun j _ h => by
    rw [Hom.sum_succ α, Z.sum_succ j, val_add, h]

namespace Carrier.Widths

def const (A : Carrier I) (w : I.K) : A.Widths := ⟨fun i _ => w.out i, _, w.is_out.tame.abs, fun _ _ => le_rfl⟩
protected def prod (w : A.Widths) (w' : B.Widths) : (A.prod B).Widths := ⟨fun i => Sum.elim (w.out i) (w'.out i),
  let ⟨_, s, h⟩ := w.tame; let ⟨_, t, k⟩ := w'.tame
  ⟨_, s.max t, fun i => Sum.rec (fun j => le_max_of_le_left (h i j)) fun j => le_max_of_le_right (k i j)⟩⟩
protected def pow (w : A.Widths) (n : I.N) : (A.pow n).Widths := ⟨fun i j => w.out i j.2,
  w.tame.imp fun _ h => ⟨h.1, fun i j => h.2 i j.2⟩⟩

theorem is_val (w : A.Widths) (j : ∀ i, Option (A.J i)) : I.IsTameRepresentative (fun i => (j i).elim 0 (w.out i)) (w.val j) :=
  let ⟨_, s, h⟩ := w.tame
  (s.abs.of_le (.of_forall fun i => by cases j i; exacts [by simp, (h i _).trans (le_abs_self _)])).is

def Holds (w : A.Widths) (α : Point A) : Prop :=
  ∀ᶠ i in I.𝒰, ∀ j, |A.coord i (α.out i) j| ≤ Real.exp (w.out i j * I.U i)

theorem Holds.fst {w : A.Widths} {w' : B.Widths} {α} (h : (w.prod w').Holds α) : w.Holds (Hom.fst A B α) :=
  (h.and (Point.out_app (.fst A B) α)).mono fun _ h j => h.2 ▸ h.1 (.inl j)
theorem Holds.snd {w : A.Widths} {w' : B.Widths} {α} (h : (w.prod w').Holds α) : w'.Holds (Hom.snd A B α) :=
  (h.and (Point.out_app (.snd A B) α)).mono fun _ h j => h.2 ▸ h.1 (.inr j)
theorem Holds.eval {w : A.Widths} {α} (h : (w.pow n).Holds α) (j : I.N) : w.Holds (Hom.eval A n j α) := by
  filter_upwards [h, Point.out_app (.eval A n j) α] with i h e k
  by_cases lt : j.out i < n.out i
  · rw [e, Hom.eval_out lt]; exact h (_, k)
  · rw [e]; simp [Hom.eval, lt, Real.exp_nonneg]
theorem Holds.size_le {w : I.K} {α} (h : (const (int I) w).Holds α) (k : α ≠ 0 ∨ 0 ≤ w) : α.val.size ≤ w := by
  have le : ∀ᶠ i in I.𝒰, |(α.val.out i : ℝ)| ≤ Real.exp (w.out i * I.U i) :=
    (h.and (Point.out_val α)).mono fun _ h => by rw [h.2, ← Int.cast_abs]; exact h.1 ()
  refine Z.size_le_of_abs_le w.is_out (k.elim (fun ne => I.is_zero.le w.is_out ?_) id) le
  filter_upwards [le, Z.ne_zero_iff.1 (Point.val_eq_zero.not.2 ne)] with i le ne
  exact nonneg_of_mul_nonneg_left (Real.one_le_exp_iff.1 (le.trans' (by exact_mod_cast Int.one_le_abs ne))) (I.U_pos i)

end Carrier.Widths
end FiniteCoverTheory.DivisibilityMarkings
