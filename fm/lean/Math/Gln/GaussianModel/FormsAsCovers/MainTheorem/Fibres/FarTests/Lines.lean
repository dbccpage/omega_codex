import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.HilbertPolynomial

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Filter Topology NumberField
open Grand (HasField Fld frank)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Exact (point Class)
open FormsAsCovers.Summit.Near (Meet Glues IsLimit lifted hilbertOf)
open MvPolynomial (X)

variable {P : Type} {G V D Z υ : P → ℝ} {c : ℝ} {l : List (P → ℝ)}

def strict (D : P → ℝ) (l : List (P → ℝ)) : P → ℝ := l.foldr (fun υ R => (R - υ ⊔ 0) ⊔ 0) D

def points (l : List (P → ℝ)) : Tests.Poly P := (l.map fun υ => X (υ ⊔ 0)).prod

theorem strict_mem (pos : 0 ≤ D) : ∀ l, strict D l ∈ Set.Icc 0 D
  | [] => ⟨pos, le_rfl⟩
  | _ :: l => ⟨le_sup_right, sup_le ((sub_le_self _ le_sup_right).trans (strict_mem pos l).2) pos⟩

theorem lt_of_strict (pos : 0 ≤ D) (m : υ ∈ l) {p} (q : 0 < strict D l p) : υ p < D p := by
  have key {υ l} (q : 0 < strict D (υ :: l) p) := max_lt_iff.1 (sub_pos.1 ((lt_max_iff.1 q).resolve_right (lt_irrefl _)))
  induction m with
  | head l => exact (key q).1.trans_le ((strict_mem pos l).2 p)
  | tail _ _ i => exact i (key q).2

variable [Divisors P] {d : ℕ} [NeZero d]

variable (d V) in
def lifts (H : (convex P).Convex) (k : List (Class P × (P → ℝ))) : Module.End ℝ (Deg H → ℝ) := (k.map fun x => lifted (hilbertTest H d x.1 (point V x.2))).prod

variable (d V D) in
def lineTest (H : (convex P).Convex) (k : List (Class P × (P → ℝ))) (l : List (P → ℝ)) : (Deg H → ℝ) →ₗ[ℝ] ℝ :=
  .proj 0 ∘ₗ derive H (Cox.const d 0) (points l * X (strict D (k.map (·.2) ++ l))) ∘ₗ lifts V d H k

theorem unit_div (m : υ ∈ units P) : υ ⊔ 0 ∈ (whole P).Div := sup_div (Space.mem_div (Y := whole P) (Divisors.unit_mem m)) (zero_mem _)

theorem strict_div (div : D ∈ (whole P).Div) : ∀ {l}, (∀ υ ∈ l, υ ∈ units P) → strict D l ∈ (whole P).Div
  | [], _ => div
  | _ :: _, h => have h := List.forall_mem_cons.1 h; sup_div (sub_mem (strict_div div h.2) (unit_div h.1)) (zero_mem _)

theorem points_null (m : υ ∈ l) (u : υ ∈ units P) : points l ∈ (whole P).null (υ ⊔ 0) :=
  have a : υ ∈ (whole P).Convex := Divisors.unit_mem u
  Ideal.mem_of_dvd _ (List.dvd_prod (List.mem_map_of_mem m)) <| cls_eq_zero.1 <|
    (cls_congr (v := υ) (fun _ q => max_eq_left ((lt_max_iff.1 q).resolve_right (lt_irrefl _)).le) (unit_div u) (Space.mem_div a)).trans
      (cls_flat ⟨⟨_, a, fun _ _ => rfl⟩, -υ, Divisors.unit_mem (neg_mem u), fun _ _ => rfl⟩ (Space.mem_div a))

variable (d V Z) in
def Lifts (k : List (Class P × (P → ℝ))) (Φ : Operator P) : Prop := IsLocal Z d Φ ∧ ∀ᶠ T in theories P d, ∀ ⦃H a χ⦄, T.Div = Deg H → T.Additive (fun _ => True) χ →
  T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn Z M → lifts V d H k (hilbertOf H χ M) 0 = Φ T (T.op (k.map fun x => X (point V x.2)).prod χ) M

theorem IsTrue.const_eq {T : Sheaves P} (h : IsTrue d T) : T.C = Cox.const d 0 := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h; rfl

theorem lifts_cons {H k x F} : lifts V d H (x :: k) F = lifted (hilbertTest H d x.1 (point V x.2)) (lifts V d H k F) := rfl

theorem exists_lifts {T : Sheaves P} {H χ} (true : IsTrue d T) (div : T.Div = Deg H) (add : T.Additive (fun _ => True) χ) :
    ∀ k, ∃ t, T.Additive (fun _ => True) t ∧ ∀ M, lifts V d H k (hilbertOf H χ M) = hilbertOf H t M
  | [] => ⟨χ, add, fun _ => rfl⟩
  | x :: k => let ⟨_, a, e⟩ := exists_lifts true div add k
    ⟨_, ((Near.agrees_hilbertTest d x.1 (point V x.2)).isLimit div true.const_eq a).1, fun M => by rw [lifts_cons, e, Near.lifted_eq div]⟩

theorem lifts_nil : Lifts V Z d [] fun _ χ => χ := ⟨isLocal_id, by simp [lifts, hilbertOf, Sheaves.twist_zero]⟩

theorem Lifts.cons {k Φ Ψ ζ m} (h : Lifts V Z d k Ψ) (computes : Near.Computes d V Z ζ Φ) (valid : ζ.IsValid m) (loc : IsLocal Z d Φ) (z : Z ∈ (whole P).Div)
    (v : V ∈ (whole P).Div) (u : υ ∈ units P) : Lifts V Z d ((ζ, υ) :: k) fun T χ => Φ T (Ψ T χ) := by
  refine ⟨loc.comp h.1 z, ?_⟩
  filter_upwards [h.2, eventually_true, computes.limit valid loc h.1 z (Exact.point_div v u) le_sup_right (Exact.point_le le_rfl)] with T old true limit H a χ div sum test M on
  obtain ⟨t, add, e⟩ := exists_lifts (V := V) true div sum k
  have eq (χ M) : hilbertOf H χ M 0 = χ M := congrArg χ (T.twist_zero _)
  rw [List.map_cons, List.prod_cons, op_mul, ← limit (((thick_liesOn Z).exists_op test _).choose_spec) (fun M m => by rw [← old div sum test M m, e, eq])
    ((Near.agrees_hilbertTest d ζ _).isLimit div true.const_eq add) M on]
  rw [lifts_cons, e, Near.lifted_eq div, eq]

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr : P → Pair n} {s : Finset (GaussianFoundations.Ideles.Place (Fld n))}
  (h : Meet G D c pr s)
include h

theorem eq_of_special {R} (div : R ∈ (whole P).Div) (le : R ≤ D) : ∀ᶠ T in (whole P).rich, ∀ ⦃t u⦄, T.Additive (T.LiesOn (∑ 𝔭 ∈ s, special pr 𝔭)) t →
    T.Additive (T.LiesOn (∑ 𝔭 ∈ s, special pr 𝔭)) u → (∀ 𝔭 ∈ s, ∀ M, T.LiesOn R M → T.LiesOn (special pr 𝔭) M → t M = u M) → ∀ M, T.LiesOn G M → T.LiesOn R M → t M = u M := by
  filter_upwards [Near.eventually_induct s h.special_div (inf_div h.left div) c h.pos, eventually_inf h.left div] with T ind inf t u a b eq M x y
  have sub {M} (k : T.LiesOn (G ⊓ R) M) := h.liesOn (k.mono fun p _ => inf_le_inf_left _ (le p))
  refine ind (fun M => t M = u M) (fun _ _ _ e x y z p q => by rw [a e (sub x) (sub y) (sub z), b e (sub x) (sub y) (sub z), p, q])
    (fun 𝔭 i M x => eq 𝔭 i M (x.mono fun _ _ => inf_le_right)) (fun M x y => ?_) M (inf M x y)
  have z := y.mass_eq (sub_nonpos.2 ((inf_le_inf_left _ le).trans h.le))
  rw [a.zero (sub x) z, b.zero (sub x) z]

theorem lineTest_eq' {k} {Φ : _ → Operator P} (le : D ≤ V ⊔ 0) (v : V ∈ (whole P).Div) (unit : ∀ υ ∈ k.map (·.2) ++ l, υ ∈ units P)
    (same : ∀ 𝔭 ∈ s, Lifts V (special pr 𝔭) d k (Φ 𝔭)) : ∀ᶠ T in theories P d, ∀ ⦃H χ M u⦄, T.Div = Deg H → T.Additive (fun _ => True) χ →
      (∀ 𝔭 ∈ s, ∃ a, T.IsTest (T.LiesOn (special pr 𝔭)) a χ) → T.LiesOn G M →
      Glues pr T s (Φ · T (T.op (points (k.map (·.2) ++ l)) χ)) u → lineTest V D d H k l (hilbertOf H χ M) = T.res D u M := by
  have chow : points l * (k.map fun x => X (point V x.2)).prod - points (k.map (·.2) ++ l) ∈ (whole P).null (strict D (k.map (·.2) ++ l)) := toChow_eq.1 <| by
    simp only [points, List.map_append, List.prod_append, map_mul, map_list_prod, List.map_map]
    refine (mul_comm ..).trans (congrArg (List.prod · * _) (List.map_congr_left fun x i => ?_))
    replace i := List.mem_append_left l (List.mem_map_of_mem (f := (·.2)) i)
    exact cls_congr (fun p q => by have := lt_of_strict h.nonneg i q; have := le p; dsimp [point] at *; grind only [max_def, min_def])
      (Exact.point_div v (unit _ i)) (unit_div (unit _ i))
  unfold lineTest
  generalize k.map (·.2) ++ l = all at unit chow
  have key {ζ R} (m : ζ ∈ (whole P).null R) (r : R ∈ (whole P).Div) := s.eventually_all.2 fun 𝔭 _ =>
    eventually_null (null_mono (D' := R ⊓ special pr 𝔭) m fun _ _ => inf_le_left) (inf_div r (h.special_div 𝔭)) |>.and (eventually_inf r (h.special_div 𝔭))
  have null := (eventually_all_finite all.finite_toSet).2 fun υ i => key (points_null i (unit υ i)) (unit_div (unit υ i))
  have steps (l : List (P → ℝ)) (sub : l ⊆ all) : ∀ᶠ T in (whole P).rich, ∀ ⦃u⦄, T.Additive (T.LiesOn (∑ 𝔭 ∈ s, special pr 𝔭)) u →
      (∀ υ ∈ all, ∀ 𝔭 ∈ s, ∀ M, T.LiesOn (υ ⊔ 0) M → T.LiesOn (special pr 𝔭) M → u M = 0) → ∀ ⦃M⦄, T.LiesOn G M → T.res (strict D l) u M = T.res D u M := by
    induction l with
    | nil => exact .of_forall fun _ _ _ _ _ _ => rfl
    | cons υ l i =>
      obtain ⟨mem, rest⟩ := List.cons_subset.1 sub
      have a := strict_div h.div fun _ m => unit _ (sub m); have b := strict_div h.div fun _ m => unit _ (rest m)
      have x := strict_mem h.nonneg (υ :: l); have y := strict_mem h.nonneg l
      filter_upwards [i rest, eventually_div a, eventually_div b, eventually_div h.div, eventually_inf h.left h.div, eq_of_special h (sup_div (sub_mem a b) (neg_mem (sub_mem a b)))
        fun p => abs_sub_le_of_nonneg_of_le (x.1 p) (x.2 p) (y.1 p) (y.2 p), eventually_div (sup_div a b)] with T i a b _ inf eq both u add zero M on
      refine (FormsAsCovers.Near.res_eq_of_zero (thick_liesOn G) ⟨a, x.1⟩ ⟨b, y.1⟩ both (add.mono fun N k => h.liesOn (inf N k.1 (k.2.mono fun p _ => sup_le x.2 y.2 p)))
        (eq (u := 0) add (fun _ _ _ _ _ _ _ => (add_zero 0).symm) fun 𝔭 i M k => zero υ mem 𝔭 i M (k.mono fun p _ => ?_)) on).trans (i add zero on)
      change |max (strict D l p - max (υ p) 0) 0 - strict D l p| ≤ max (υ p) 0
      have : 0 ≤ strict D l p := y.1 p
      grind only [abs, max_def]
  have div := strict_div h.div unit
  filter_upwards [eventually_true, s.eventually_all.2 fun 𝔭 i => (same 𝔭 i).2.and ((same 𝔭 i).1.bound.and (same 𝔭 i).1.act), eventually_theories_of_rich null, eventually_theories_of_rich (steps all (.refl _)),
    eventually_theories_of_rich (key chow div), eventually_theories_of_rich (eq_of_special h div (strict_mem h.nonneg _).2), eventually_theories_of_rich (eventually_div div)]
    with T true each null steps chow eq div H χ M u deg' sum test on g
  have plain (𝔭 i) := (each 𝔭 i).2.1.choose_spec (test 𝔭 i).choose_spec
  obtain ⟨t, add, e⟩ := exists_lifts (V := V) true deg' sum k
  have comm (𝔭 i ζ M m) : Φ 𝔭 T (T.op ζ χ) M = T.op ζ (Φ 𝔭 T χ) M := (each 𝔭 i).2.2 (test 𝔭 i).choose_spec _ M m
  have value (𝔭 i M m) := (g.eq i m).trans (comm 𝔭 i _ M m)
  have eff : T.Eff (strict D all) := ⟨div, (strict_mem h.nonneg _).1⟩
  have restrict {R} (𝔭 i) := (plain 𝔭 i).mono (Q' := T.LiesOn (R ⊓ special pr 𝔭)) fun _ m => m.mono fun _ _ => inf_le_right
  refine .trans ?_ (((thick_liesOn G).res_congr eff (eq ((thick_top.additive_op add (points l)).mono (by simp)) g.1 fun 𝔭 i M x y => ?_) on).trans
    (steps g.1 (fun υ m 𝔭 i M x y => (value 𝔭 i M y).trans ((null υ m 𝔭 i).1 (restrict 𝔭 i) ((null υ m 𝔭 i).2 M x y))) on))
  · rw [thick_top.res_eq_op eff (thick_top.additive_op add _) trivial, ← op_mul, mul_comm, LinearMap.comp_apply, LinearMap.comp_apply, e, ← true.const_eq]
    exact (congrFun (derive_eq deg' _ t M) 0).trans (congrArg _ (T.twist_zero _))
  have := (chow 𝔭 i).1 (restrict 𝔭 i) ((chow 𝔭 i).2 M x y)
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul] at this
  refine ((thick_liesOn _).act_congr (fun M m => ?_) _ y).trans (this.trans (value 𝔭 i M y).symm)
  rw [← comm 𝔭 i _ M m, ← (each 𝔭 i).1 deg' sum (test 𝔭 i).choose_spec M m, e]
  exact congrArg t (T.twist_zero _).symm

theorem lineTest_eq {k} {Φ : _ → Operator P} (le : D ≤ V ⊔ 0) (v : V ∈ (whole P).Div) (unit : ∀ υ ∈ k.map (·.2) ++ l, υ ∈ units P)
    (same : ∀ 𝔭 ∈ s, Lifts V (special pr 𝔭) d k (Φ 𝔭)) : ∀ᶠ T in theories P d, ∀ ⦃H a χ M u⦄, T.Div = Deg H → T.IsTest (fun _ => True) a χ → T.LiesOn G M →
      Glues pr T s (Φ · T (T.op (points (k.map (·.2) ++ l)) χ)) u → lineTest V D d H k l (hilbertOf H χ M) = T.res D u M :=
  (lineTest_eq' h le v unit same).mono fun _ e _ _ _ _ _ div t => e div t.1 fun _ _ => ⟨_, t.mono (by simp)⟩

end FormsAsCovers.Summit.Fibres
