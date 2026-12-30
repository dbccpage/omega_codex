import Gln.GaussianModel.ArthurParameters.Chow.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open CategoryTheory
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {S T : Set X.Point} {x y : X.Point} {s t : X.Form} {U V W : X.Mod} {d : ℕ}
  {B : Type*} [AddCommGroup B] {l l' : X.Mod → B} {z : Cycle X}

theorem covBy_iff : x ⋖ y ↔ x ≤ y ∧ x.dim = y.dim + 1 := ⟨fun h => ⟨h.le, Point.dim_covBy h⟩, fun ⟨l, e⟩ =>
  ⟨l.lt_of_ne (by rintro rfl; omega), fun _ a b => by have := Point.dim_lt a; have := Point.dim_lt b; omega⟩⟩

@[elab_as_elim] theorem on_induction {P : Cycle X → Prop} (o : z ∈ on S) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : ℂ) a, P a → P (c • a)) (single : ∀ x ∈ S, P (.single x 1)) : P z := by
  rw [on, Finsupp.supported_eq_span_single] at o
  exact Submodule.span_induction (p := fun z _ => P z) (by rintro _ ⟨x, m, rfl⟩; exact single x m) zero (fun a b _ _ => add a b) (fun c a _ => smul c a) o

section
variable [Module ℂ B] {N : Submodule ℂ B} (φ ψ : Cycle X →ₗ[ℂ] B) (o : z ∈ on S)
include o

theorem on_mem (h : ∀ x ∈ S, φ (.single x 1) ∈ N) : φ z ∈ N :=
  on_induction (P := (· ∈ N.comap φ)) o (zero_mem _) (fun _ _ => add_mem) (fun c _ => Submodule.smul_mem _ c) h

theorem on_smod (h : ∀ x ∈ S, φ (.single x 1) ≡ ψ (.single x 1) [SMOD N]) : φ z ≡ ψ z [SMOD N] :=
  SModEq.sub_mem.2 (on_mem (φ - ψ) o fun x m => SModEq.sub_mem.1 (h x m))

theorem on_eq (h : ∀ x ∈ S, φ (.single x 1) = ψ (.single x 1)) : φ z = ψ z := SModEq.bot.1 (on_smod (N := ⊥) φ ψ o fun x m => SModEq.bot.2 (h x m))

end

theorem single_on (m : x ∈ S) (c : ℂ) : .single x c ∈ on S := Finsupp.single_mem_supported ℂ c m
theorem on_mono (o : z ∈ on S) (l : S ⊆ T) : z ∈ on T := Finsupp.supported_mono l o
theorem on_univ (z : Cycle X) : z ∈ on univ := fun _ _ => trivial

theorem finsum_single_apply {α : Type} {P : α → Prop} [DecidablePred P] {f : α → ℂ} (h : {y | P y ∧ f y ≠ 0}.Finite) (y) :
    (∑ᶠ (y) (_ : P y), Finsupp.single y (f y)) y = if P y then f y else 0 := by
  simp only [finsum_eq_if]
  refine ((Finsupp.applyAddHom (M := ℂ) y).map_finsum (f := fun y => if P y then Finsupp.single y (f y) else 0) (h.subset (by simp [subset_def]))).trans ?_
  rw [finsum_eq_single _ y fun x n => by split_ifs <;> simp [n]]
  split_ifs <;> simp

abbrev upTo (d : ℕ) : Set X.Point := {y | y.dim ≤ d}

theorem isUpperSet_upTo : IsUpperSet (upTo d : Set X.Point) := fun _ _ l h => (Point.dim_anti l).trans h

def cycle (X : Variety k) (d : ℕ) (M : Type) [AddCommGroup M] [Module X.A M] : Cycle X := ∑ᶠ (y : X.Point) (_ : y.dim = d), .single y (y.mult M)

theorem cycle_apply (o : V.IsCoherentSupportedIn (upTo d)) (y) : cycle X d V y = if y.dim = d then (y.mult V : ℂ) else 0 :=
  finsum_single_apply ((finite_top_dim o.1.isClosed_supp o.2).subset fun y h => ⟨by_contra fun n => h.2 (by simp [Point.mult_of_notMem n]), h.1⟩) y

theorem cycle_on (o : V.IsCoherentSupportedIn (upTo d)) : cycle X d V ∈ on {y ∈ X.supp V | y.dim = d} := (Finsupp.mem_supported' ..).2 fun y n => by
  rw [cycle_apply o, ite_eq_right_iff]
  exact fun e => by simp [Point.mult_of_notMem fun m => n ⟨m, e⟩]

theorem cycle_eq_zero (o : V.IsCoherentSupportedIn {y | y.dim < d}) : cycle X d V = 0 := by
  simpa using on_mono (T := ∅) (cycle_on (o.mono fun _ => Nat.le_of_lt)) fun y h => (o.2 h.1).ne h.2

theorem isAdditive_cycle (d) : IsAdditive (upTo d) fun V : X.Mod => cycle X d V := .of_ext (fun _ n => cycle_eq_zero (.of_null n)) fun U V W o e => by
  ext y
  rw [Finsupp.add_apply, cycle_apply o, cycle_apply (o.left e), cycle_apply (o.right e)]
  split_ifs with h
  · exact_mod_cast (Point.isAdditive_mult (x := y) (S := upTo d) fun x m l => (Point.dim_lt l).not_ge (h ▸ m)).ext o e
  · simp

theorem sheaf_on (u : IsUpperSet S) (m : x ∈ S) : x.sheaf.IsCoherentSupportedIn S := x.over.on.mono (u.Ici_subset m)

theorem cycle_sheaf (e : x.dim = d) : cycle X d x.sheaf = .single x 1 := by
  have o := sheaf_on isUpperSet_upTo e.le
  refine Finsupp.eq_single_iff.2 ⟨fun y m => ?_, by simp [cycle_apply o, e]⟩
  obtain ⟨a, b⟩ := cycle_on o m
  simp [Point.eq_of_dim_le (x.over.on.2 a) (by omega)]

theorem exists_forms_deg (x : X.Point) (g : X.G) : ∃ r p : X.Form, r.val ∉ x.ideal ∧ p.val ∉ x.ideal ∧ r.deg = p.deg + g :=
  have ⟨_, ⟨_, p, a⟩, _, r, b⟩ := x.exists_add_mem_cone g; ⟨⟨_, _, r⟩, ⟨_, _, p⟩, b, a, add_comm ..⟩

theorem smul_injective {a : X.A} (n : a ∉ x.ideal) : Injective (LinearMap.lsmul X.A (X.A ⧸ x.ideal) a) := fun _ _ e =>
  mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 n) (by simpa [Algebra.smul_def] using e : Ideal.Quotient.mk x.ideal a * _ = Ideal.Quotient.mk x.ideal a * _)

theorem coker_on (o : V.IsCoherentSupportedIn S) (s : X.Form) : (Mod.coker (V.mul s)).IsCoherentSupportedIn {y ∈ S | s.val ∈ y.ideal} :=
  have h := (o.twist s.deg).quot (V.mul s).hom.range
  ⟨h.1, fun _ m => ⟨h.2 m, by_contra fun n => Test.supp_coker_mul V s n m⟩⟩

theorem ker_on (o : V.IsCoherentSupportedIn S) (s : X.Form) : (Mod.ker (V.mul s)).IsCoherentSupportedIn {y ∈ S | s.val ∈ y.ideal} :=
  have h := o.sub (V.mul s).hom.ker
  ⟨h.1, fun _ m => ⟨h.2 m, by_contra fun n => Test.supp_ker_mul V s n m⟩⟩

theorem coker_on_Ioi (o : V.IsCoherentSupportedIn (Ici x)) (n : s.val ∉ x.ideal) : (Mod.coker (V.mul s)).IsCoherentSupportedIn (Ioi x) :=
  (coker_on o s).mono fun y h => lt_of_le_of_ne h.1 fun (e : x = y) => n (e ▸ h.2)

theorem isExt_coker (f : U ⟶ V) (i : Injective f.hom) : Mod.IsExt U V (Mod.coker f) :=
  ⟨f, V.toQuot _, i, LinearMap.exact_map_mkQ_range f.hom, Submodule.mkQ_surjective _⟩

theorem isExt_mul (n : s.val ∉ x.ideal) (g) : Mod.IsExt (x.sheaf.twist g) ((x.sheaf.twist g).twist s.deg) (Mod.coker ((x.sheaf.twist g).mul s)) :=
  isExt_coker _ (smul_injective n)

theorem additive_ext (h : IsAdditive S l) (h' : IsAdditive S l') (u : IsUpperSet S) (e : ∀ x ∈ S, l x.sheaf = l' x.sheaf) (o : V.IsCoherentSupportedIn S) : l V = l' V := by
  suffices ∀ x ∈ S, ∀ g, l (x.sheaf.twist g) = l' (x.sheaf.twist g) from h.eq h' o fun x m => this x (o.2 m)
  intro x
  induction x using WellFoundedGT.induction with | _ x ih
  intro m g
  have o := sheaf_on u m
  have key (g) (s : X.Form) (n : s.val ∉ x.ideal) : l (x.sheaf.twist (s.deg + g)) = l' (x.sheaf.twist (s.deg + g)) ↔ l (x.sheaf.twist g) = l' (x.sheaf.twist g) := by
    have c := coker_on_Ioi (x.over.on.twist g) n
    rw [← h.twist_twist o, ← h'.twist_twist o, h.ext ((o.twist _).twist _) (isExt_mul n g), h'.ext ((o.twist _).twist _) (isExt_mul n g),
      h.eq h' (c.mono (u.Ioi_subset m)) fun y a => ih y (c.2 a) (u (c.2 a).le m), add_left_inj]
  obtain ⟨r, p, a, b, c⟩ := exists_forms_deg x g
  rw [← key g p b, ← c, ← add_zero r.deg, key 0 r a, h.twist_zero o, h'.twist_zero o, e x m]

theorem additive_eq_cycle [Module ℂ B] (h : IsAdditive S l) (u : IsUpperSet S) (le : S ⊆ upTo d) (φ : Cycle X →ₗ[ℂ] B)
    (top : ∀ x ∈ S, x.dim = d → l x.sheaf = φ (.single x 1)) (low : ∀ x ∈ S, x.dim < d → l x.sheaf = 0) (o : V.IsCoherentSupportedIn S) : l V = φ (cycle X d V) := by
  refine additive_ext h (((isAdditive_cycle d).mono le).map φ) u (fun x m => ?_) o
  obtain e | lt := eq_or_lt_of_le (α := ℕ) (le m)
  · rw [top x m e, cycle_sheaf e]
  · rw [low x m lt, cycle_eq_zero (x.over.on.mono fun _ l => (Point.dim_anti l).trans_lt lt), map_zero]

theorem isExt_comp (f : U ⟶ V) (g : V ⟶ W) (i : Injective g.hom) : Mod.IsExt (Mod.coker f) (Mod.coker (f ≫ g)) (Mod.coker g) := by
  refine ⟨⟨Submodule.mapQ _ _ g.hom (by rintro _ ⟨u, rfl⟩; exact ⟨u, rfl⟩), by rintro _ _ ⟨v, h, rfl⟩; exact ⟨_, g.map_mem h, rfl⟩⟩,
    ⟨Submodule.mapQ _ _ .id (by rintro _ ⟨u, rfl⟩; exact ⟨f u, rfl⟩), by rintro _ _ ⟨v, h, rfl⟩; exact ⟨v, h, rfl⟩⟩, ?_, ?_, by rintro ⟨w⟩; exact ⟨Submodule.mkQ _ w, rfl⟩⟩
  · refine (injective_iff_map_eq_zero (F := _ →ₗ[X.A] _) _).2 ((Submodule.mkQ_surjective _).forall.2 fun v e => ?_)
    obtain ⟨u, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, i e⟩
  · refine (Submodule.mkQ_surjective _).forall.2 fun w => ⟨fun e => ?_, ?_⟩
    · obtain ⟨v, rfl : _ = w⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
      exact ⟨Submodule.mkQ _ v, rfl⟩
    · rintro ⟨⟨v⟩, e⟩
      rw [← e]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩

theorem cycle_comp (f : U ⟶ V) (g : V ⟶ W) (i : Injective g.hom) (a : (Mod.coker f).IsCoherentSupportedIn (upTo d)) (b : (Mod.coker g).IsCoherentSupportedIn (upTo d)) :
    cycle X d (W ⧸ (g.hom ∘ₗ f.hom).range) = cycle X d (V ⧸ f.hom.range) + cycle X d (W ⧸ g.hom.range) := by
  have e := isExt_comp f g i
  have := (isAdditive_cycle (X := X) d).ext (a.middle b e) e
  exact this

theorem Ioi_subset (e : x.dim ≤ d + 1) : Ioi x ⊆ upTo d := fun _ l => Nat.le_of_lt_succ ((Point.dim_lt l).trans_le e)

theorem mult_coker (x y : X.Point) (s : X.Form) : y.mult (Mod.coker (x.sheaf.mul s)) = x.order y s.val := by
  rw [Point.order_eq_mult, Point.mult_congr (x.cokerMul s)]

theorem mem_supp_coker : y ∈ X.supp (Mod.coker (x.sheaf.mul s)) ↔ x ≤ y ∧ s.val ∈ y.ideal := by
  rw [← supp_congr (x.cokerMul s), supp_quot_ring, mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem]; rfl

theorem div_of_isMax (h : IsMax x) (s) : div x s = 0 := by simp [div, show ∀ y, ¬x ⋖ y from fun _ c => h.not_lt c.lt]

theorem div_eq_cycle (e : x.dim = d + 1) (s) : div x s = cycle X d (Mod.coker (x.sheaf.mul s)) := finsum_congr fun y => by
  by_cases l : x ≤ y
  · rw [mult_coker, show x ⋖ y ↔ y.dim = d by simp [covBy_iff, l, e, eq_comm]]
  · simp [covBy_iff, l, Point.mult_of_notMem (mt (fun h => (mem_supp_coker (s := s) |>.1 h).1) l)]

open Classical in
theorem div_apply (n : s.val ∉ x.ideal) (y) : div x s y = if x ⋖ y then (x.order y s.val : ℂ) else 0 := by
  have o := (coker_on_Ioi x.over.on n).mono (Ioi_subset (d := x.dim - 1) (by omega))
  refine finsum_single_apply ((finite_top_dim o.1.isClosed_supp o.2).subset fun y h => ⟨by_contra fun n => h.2 ?_, by simp [Point.dim_covBy h.1]⟩) y
  simp [← mult_coker, Point.mult_of_notMem n]

theorem div_apply_ne_zero (n : s.val ∉ x.ideal) : div x s y ≠ 0 ↔ x ⋖ y ∧ s.val ∈ y.ideal := by
  simp only [div_apply n, ite_ne_right_iff, Nat.cast_ne_zero, ← mult_coker]
  have o := coker_on_Ioi x.over.on n
  exact and_congr_right fun c => ⟨fun h => (mem_supp_coker.1 (by_contra fun n => h (Point.mult_of_notMem n))).2,
    fun h => (Point.mult_pos o.1 (fun _ m => c.2 (o.2 m)) (mem_supp_coker.2 ⟨c.le, h⟩)).ne'⟩

theorem div_apply_eq_zero (l : x ≤ y) (n : s.val ∉ y.ideal) : div x s y = 0 := by_contra fun h => n ((div_apply_ne_zero (mt (@l _) n)).1 h).2

theorem div_on (n : s.val ∉ x.ideal) : div x s ∈ on {y | x ⋖ y ∧ s.val ∈ y.ideal} := fun _ m => (div_apply_ne_zero n).1 (Finsupp.mem_support_iff.1 m)

theorem div_on_Ici (n : s.val ∉ x.ideal) : div x s ∈ on (Ici x) := on_mono (div_on n) fun _ h => h.1.le

@[simp] theorem div_form_one (x : X.Point) : div x 1 = 0 := Finsupp.ext fun y => by_contra fun h => y.ideal.one_notMem ((div_apply_ne_zero (s := 1) x.ideal.one_notMem).1 h).2

theorem div_form_mul (a : s.val ∉ x.ideal) (b : t.val ∉ x.ideal) : div x (s * t) = div x s + div x t := by
  rcases e : x.dim with _ | d
  · simp [div_of_isMax (Point.dim_eq_zero.1 e)]
  simp only [div_eq_cycle e]
  refine .trans ?_ (cycle_comp (x.sheaf.mul s) ((x.sheaf.twist _).mul t) (smul_injective b) ((coker_on_Ioi x.over.on a).mono (Ioi_subset e.le))
    ((coker_on_Ioi (x.over.on.twist _) b).mono (Ioi_subset e.le)))
  exact congrArg (fun f : Module.End X.A (X.A ⧸ x.ideal) => cycle X d (_ ⧸ f.range)) (LinearMap.ext fun v => (mul_smul s.val t.val v).trans (smul_comm ..))

theorem div_form_pow (a : s.val ∉ x.ideal) (n : ℕ) : div x (s ^ n) = n • div x s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, div_form_mul (mt (x.isPrime.mem_of_pow_mem n) a) a, ih, succ_nsmul]

theorem div_rat (m : x ∈ S) (a : s.val ∉ x.ideal) (b : t.val ∉ x.ideal) (e : s.deg = t.deg) : div x s ≡ div x t [SMOD rat S] :=
  SModEq.sub_mem.2 (Submodule.subset_span ⟨x, m, s, t, e, a, b, rfl⟩)

theorem rat_le_on (u : IsUpperSet S) : rat S ≤ on S := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, s, t, -, a, b, rfl⟩
  exact on_mono (sub_mem (div_on_Ici a) (div_on_Ici b)) (u.Ici_subset m)

theorem map_rat [Module ℂ B] {N : Submodule ℂ B} (φ : Cycle X →ₗ[ℂ] B) {z'} (r : z ≡ z' [SMOD rat S])
    (h : ∀ x ∈ S, ∀ s t : X.Form, s.val ∉ x.ideal → t.val ∉ x.ideal → s.deg = t.deg → φ (div x s) ≡ φ (div x t) [SMOD N]) : φ z ≡ φ z' [SMOD N] := by
  simp only [SModEq.sub_mem, ← map_sub] at *
  exact (Submodule.span_le (p := N.comap φ)).2 (by rintro _ ⟨x, m, s, t, e, a, b, rfl⟩; exact h x m s t a b e) r

variable [IsAlgClosed k]

theorem eval_eq_zero {v : X.Coords k} (l : x ≤ v.pt) {a} (m : a ∈ x.ideal) : v.eval a = 0 := (v.mem_zeros (I := x.ideal)).1 l a m

theorem mem_iff_eval {a} : a ∈ x.ideal ↔ ∀ v : X.Coords k, x ≤ v.pt → v.eval a = 0 :=
  ⟨fun m _ l => eval_eq_zero l m, fun h => by_contra fun n => have ⟨v, l, ne⟩ := Point.exists_coords_ne n; ne (h v l)⟩

theorem div_congr {c : k} (ne : c ≠ 0) (h : ∀ v : X.Coords k, x ≤ v.pt → v.eval s.val = c * v.eval t.val) : div x s = div x t := by
  have le (a b : X.A) (c : k) (h : ∀ v : X.Coords k, x ≤ v.pt → v.eval a = c * v.eval b) : x.ideal ⊔ .span {a} ≤ x.ideal ⊔ .span {b} :=
    sup_le le_sup_left <| (Ideal.span_singleton_le_iff_mem _).2 <| Submodule.mem_sup.2
      ⟨a - c • b, mem_iff_eval.2 fun v l => by simp [h v l], c • b, Submodule.smul_of_tower_mem _ c (Ideal.mem_span_singleton_self b), by simp⟩
  unfold div Point.order
  rw [(le _ _ c h).antisymm (le _ _ c⁻¹ fun v l => by simp [h v l, ne])]

end ArthurParameters.Chow
