import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.WeightedCycleDegree

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Support Half Finset Filter
open FormsAsCovers.Tests.Sheaves (thick_liesOn thick_top)
open MvPolynomial (X)
variable {n k : ℕ} {P Λ : Type} [Divisors P] [PseudoMetricSpace Λ] {S : Support P n} {π : Patch (allPlaces P) k Λ} {u v B B' D D' Z ψ : P → ℝ}
  {l m : Multiset (P → ℝ)} {ι : Type*} {F : Filter ι} (A : Family S F)

variable (S) in
structure Fine (B D : P → ℝ) : Prop where
  div : IsDivisor D
  nonneg : 0 ≤ D
  le : ∃ Z, Small S.chain Z ∧ ∀ p, D p ≤ B p + Z p

theorem Fine.of_small (d : IsDivisor D) (o : 0 ≤ D) (s : Small S.chain (D - u)) (le : u ≤ B) : Fine S B D := ⟨d, o, _, s, fun p => by simp; linarith [le p]⟩

theorem Fine.trans : Fine S B D → Fine S B' B → Fine S B' D
  | ⟨d, o, _, s, a⟩, ⟨_, _, _, t, b⟩ => ⟨d, o, _, s.add t, fun p => by simp; linarith [a p, b p]⟩

theorem Fine.areEffectiveDivisors_of_fine (h : Fine S B D) : AreEffectiveDivisors {D} := by simpa [AreEffectiveDivisors] using ⟨h.1, h.2⟩

theorem Fine.vertical (h : Fine S B D) (v : S.Vertical {B}) : S.Vertical {D} := have ⟨_, s, le⟩ := h.le; vertical_of_le v s <| by
  simpa using fun p => (abs_of_nonneg (h.2 p)).trans_le ((le p).trans (add_le_add (le_abs_self _) (le_abs_self _)))

include A in
theorem exists_below (d : S.IsDiv u) (s : Small S.chain Z) :
    ∃ v, IsDivisor v ∧ 0 ≤ v ∧ Small S.chain (v - u⁺) ∧ ∀ p, 0 < v p → v p ≤ u p - |Z p| := by
  obtain ⟨v, d, t⟩ := isDiv_iff.1 d
  obtain ⟨N, z, C, q, le⟩ := s.abs.add t.abs
  replace le (p) : |Z p| + |u p - v p| ≤ C * legs (S.chain p) N := le_of_abs_le (le p)
  refine ⟨_, (d.sub ((A.generic z).1.const_mul C)).max .zero, fun _ => le_max_right .., ⟨N, z, C + C, by positivity, fun p => ?_⟩, fun p => ?_⟩
  · have := le p; simp only [Pi.sub_apply, posPart, Pi.sup_apply, Pi.zero_apply, add_mul]; grind
  · have := le p; grind

def res (D : P → ℝ) (t : ∀ i, (A.T i).Ob → ℝ) : Germ F ℝ := (fun i => (A.T i).act ((A.T i).todd D) (t i) ((A.sheaf i).obj {D}) : ι → ℝ)

theorem liesOn (h : Fine S B D) (v : S.Vertical {D}) (d : IsDivisor B) (o : 0 ≤ B) : ∀ᶠ i in F, (A.T i).LiesOn B ((A.sheaf i).obj {D}) := by
  obtain ⟨Z, s, le⟩ := h.le
  filter_upwards [(A.eventually_isKilledBy h.areEffectiveDivisors_of_fine v).choose_spec, A.cancel (s.add s), A.eff h.1 h.2, A.eff d o] with i k c a b
  exact ((A.sheaf i).kills k (c _ _ _ (eff_nsmul b 2) ((A.sheaf i).self (l := 0) a (by simp)) fun p => by simp; linarith [le p])).liesOn.of_le 2 (by simp) (by simp)

section
variable {t s : ∀ i, (A.T i).Ob → ℝ} (d : IsDivisor B) (o : 0 ≤ B) (V : S.Vertical {B}) (add : ∀ᶠ i in F, (A.T i).Additive ((A.T i).LiesOn B) (t i))
include d o V add

theorem res_add (a : Fine S B D) (b : Fine S B D') : res A (D + D') t = res A D t + res A D' t := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [add, liesOn A a (a.vertical V) d o, liesOn A b (b.vertical V) d o, (A.eventually_isKilledBy a.areEffectiveDivisors_of_fine (a.vertical V)).choose_spec,
    (A.eventually_isKilledBy b.areEffectiveDivisors_of_fine (b.vertical V)).choose_spec, A.div a.1, A.div b.1] with i add x y k k' a b
  exact (thick_liesOn B).todd_add add a b x y ((A.sheaf i).add (l := 0) k k') (add_comm D' D ▸ (A.sheaf i).add (l := 0) k' k)

theorem res_null (a : IsDivisor D) (q : 0 ≤ D) (s : Small S.chain D) : Fine S B D ∧ res A D t = 0 := by
  have f : Fine S B D := .of_small a q (by simpa) o
  refine ⟨f, Germ.coe_eq.2 ?_⟩
  filter_upwards [add, A.mass_zero f.areEffectiveDivisors_of_fine (null_of_small s (by simp))] with i add z
  exact ((thick_liesOn B).additive_act add _).zero ((thick_liesOn B).zero z) z

theorem res_small (a : Fine S B D) (b : Fine S B D') (s : Small S.chain (D' - D)) : res A D t = res A D' t := by
  have {D D'} (a : Fine S B D) (b : Fine S B D') (s : Small S.chain (D' - D)) : res A (D' ⊔ D) t = res A D t := by
    obtain ⟨f, z⟩ := res_null (D := (D' - D)⁺) A d o V add ((b.1.sub a.1).max .zero) le_sup_right (s.of_le fun p => by change |max _ 0| ≤ _; grind)
    rw [sup_eq_add_posPart_sub, res_add A d o V add a f, z, add_zero]
  rw [← this a b s, sup_comm, this b a (by simpa using s.neg)]

theorem res_sum {κ : Type} {G : κ → P → ℝ} (g : ∀ x, IsDivisor (G x) ∧ 0 ≤ G x) (s : Finset κ) (h : Fine S B (∑ x ∈ s, G x)) :
    res A (∑ x ∈ s, G x) t = ∑ x ∈ s, res A (G x) t := by
  induction s using Finset.cons_induction with
  | empty => exact (res_null A d o V add .zero le_rfl .zero).2
  | cons x s _ ih =>
    rw [sum_cons] at h
    have q : 0 ≤ ∑ x ∈ s, G x := sum_nonneg fun x _ => (g x).2
    have f {D} (a : IsDivisor D) (b : 0 ≤ D) (le : D ≤ _) := (Fine.of_small a b (by simpa using .zero) le).trans h
    have b := f (mem_div.1 (sum_mem fun x _ => mem_div.2 (g x).1)) q (le_add_of_nonneg_left (g x).2)
    rw [sum_cons, sum_cons, res_add A d o V add (f (g x).1 (g x).2 (le_add_of_nonneg_right q)) b, ih b]

end

variable [CountableInterFilter F]

theorem deg_eq_value (h : AreEffectiveDivisors l) (V : S.Vertical l) (d : ∀ u ∈ m, IsDivisor u) : (A.degree.deg (m + l)).1 = A.value (m.map X).prod l := by
  induction m using Multiset.induction generalizing l with
  | empty => simpa using A.degree_eq h V
  | cons u m ih =>
    obtain ⟨a, d'⟩ := Multiset.forall_mem_cons.1 d
    have x := h.cons (u := u⁺) (a.max .zero) le_sup_right
    have y := h.cons (u := u⁻) (a.neg.max .zero) le_sup_right
    have W {u} := isLower_vertical V (.of_subset (Multiset.subset_cons l u))
    have p : S.Proper (u ::ₘ m + l) := ⟨fun v e => .of_divisor ((Multiset.mem_add.1 e).elim (d v) (h v · |>.1)),
      isLower_vertical V (.of_subset fun _ => by simp +contextual)⟩
    rw [Multiset.cons_add] at p ⊢
    rw [deg_parts _ p, ← Multiset.add_cons, ← Multiset.add_cons, Submodule.coe_sub, ih x W d', ih y W d']
    exact Germ.coe_eq.2 (by simpa using! A.value_sub (ζ := (m.map X).prod) x y V)

variable (V : S.Proper {π.e})
include V

theorem value_form (h : IsBoundedDivisor S π u) (o : 0 ≤ u) (w x) :
    (A.value (π.form w x.1 x.2) {S.rep u} : Germ F ℝ) = (theta A.degree π (ofWeight π w * u) x).1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
  let φ : Tests.Poly P →ₗ[ℝ] Germ F ℝ := ⟨⟨fun ζ => A.value ζ {S.rep u}, fun _ _ => Germ.coe_eq.2 (.of_forall fun _ => by simp [Family.value, Cones.deg, add_mul])⟩,
    fun _ _ => Germ.coe_eq.2 (.of_forall fun _ => by simp [Family.value, Cones.deg])⟩
  have key {v} (on : IsBoundedDivisor S π v) (q : 0 ≤ v) (d : weigh π.label w v ∈ (allPlaces P).Div) (a b : ℕ) :
      φ (X (weigh π.label w v) * (X (π.a x.1) ^ a * (-X (π.b x.2)) ^ b)) = (-1 : ℝ) ^ b • (A.degree.deg ((ofWeight π w * u) ::ₘ v ::ₘ monomial π x a b)).1 := by
    rw [← deg_slide _ V h on q (ofWeight_mem π w) div_monomial, ← weigh_eq π w on.2,
      ← deg_small _ (h.proper V (Multiset.forall_mem_cons.2 ⟨isDiv d, div_monomial⟩)) (h.1.rep o), ← Multiset.singleton_add, Multiset.add_comm,
      deg_eq_value (l := {S.rep u}) A (S.areEffectiveDivisors_map_rep {u}) (proper_small (h.proper (l := 0) V (by simp)) (h.1.rep o)).2]
    · refine .trans (congrArg φ ?_) (map_smul φ ..)
      simp [monomial, MvPolynomial.smul_eq_C_mul, neg_pow (X (π.b x.2) : Tests.Poly P)]; ring
    refine Multiset.forall_mem_cons.2 ⟨mem_div.1 d, fun v m => ?_⟩
    obtain m | m := Multiset.mem_add.1 m <;> rw [Multiset.eq_of_mem_replicate m]
    exacts [mem_div.1 (π.left.div _), mem_div.1 (π.right.div _)]
  change φ _ = _
  have last := key (on_b x.2) (π.right.nonneg _) (π.weigh_b w _) 0 j
  rw [pow_zero, one_mul] at last
  rw [theta, sum_range_succ', Patch.form, map_sub, geom, mul_sum, map_sum, Submodule.coe_add, Submodule.coe_sum, sub_eq_add_neg]
  refine congrArg₂ _ (sum_congr rfl fun a _ => ?_) ?_
  · rw [key (on_a _) (π.left.nonneg _) (π.weigh_a w _)]; simp [monomial]
  · rw [Nat.add_sub_cancel, last]; simp [monomial, pow_succ]

theorem res_eq_cycle {c e R w} {t : ∀ i, (A.T i).Ob → ℝ} (d : IsDivisor B') (o : 0 ≤ B') (W : S.Vertical {B'}) (b : Fine S B' B) (lab : ψ ∈ labelled π)
    (mem : ∀ p, ψ p ∈ Set.Icc 0 1) (tc : c ∈ tame S π) (one : ∀ p, c p ∈ Set.Icc 0 1) (de : IsDivisor e) (oe : 0 ≤ e) (se : Small S.chain (e - c * π.e))
    (dR : IsDivisor R) (oR : 0 ≤ R) (sR : Small S.chain (ψ * c * π.e + R - B))
    (h : ∀ᶠ i in F, (A.T i).Additive ((A.T i).LiesOn B') (t i) ∧ (∀ M, (A.T i).LiesOn B' M → (A.T i).LiesOn R M → t i M = 0) ∧
      ∀ a b M, (A.T i).LiesOn B' M → (A.T i).LiesOn (e ⊓ π.piece a b) M → t i M = (A.T i).op (π.form w a b) (A.χ i) M) :
    res A B t = (cycle A.degree π (ofWeight π w * (ψ * c))).1 := by
  have on := tame_mul lab tc
  have pos (x) : 0 ≤ ψ * c * part π x := fun p => mul_nonneg (mul_nonneg (mem p).1 (one p).1) (part_nonneg x p)
  have s (x) := (on x).1.rep (pos x)
  let G (x : Option _) := x.elim R fun x => S.rep (ψ * c * part π x)
  have g : ∀ x, IsDivisor (G x) ∧ 0 ≤ G x := Option.forall.2 ⟨⟨dR, oR⟩, fun _ => S.rep_spec _⟩
  have near : Small S.chain (∑ x, G x - B) := by
    convert sR.add (Finset.sum_induction (s := univ) _ (Small S.chain) (fun _ _ => .add) .zero fun x _ => s x) using 1
    simp only [G, Fintype.sum_option, Option.elim, sum_sub_distrib, ← mul_sum, sum_part]; abel
  have all := (Fine.of_small (mem_div.1 (sum_mem fun x _ => mem_div.2 (g x).1)) (sum_nonneg fun x _ => (g x).2) near le_rfl).trans b
  have f (x) := (Fine.of_small (g x).1 (g x).2 (by simpa using .zero) (single_le_sum (fun x _ => (g x).2) (mem_univ x))).trans all
  have add := h.mono fun _ => And.left
  rw [res_small A d o W add b all near, res_sum A d o W add g _ all, Fintype.sum_option, cycle, Submodule.coe_sum]
  refine (congrArg₂ (· + ·) (Germ.coe_eq.2 ?_) (sum_congr rfl fun x _ => .trans (Germ.coe_eq.2 ?_) (value_form A V (on x) (pos x) w x))).trans
    ((zero_add _).trans (by simp only [mul_assoc]))
  · filter_upwards [h, liesOn A (f none) ((f none).vertical W) d o, liesOn A (.of_small dR oR (by simpa using .zero) le_rfl) ((f none).vertical W) dR oR] with i h a b
    exact (((thick_liesOn B').and (thick_liesOn R)).act_congr (fun M m => h.2.1 M m.1 m.2) _ ⟨a, b⟩).trans (congrFun (map_zero _) _)
  have le : Fine S (e ⊓ π.piece x.1 x.2) (G x) := ⟨(g x).1, (g x).2, _, (s x).add se.abs, fun p => by
    have ⟨a, b⟩ := le_inf_iff.1 (part_le (π := π) x p)
    have q : 0 ≤ part π x p := part_nonneg x p
    have := mul_le_of_le_one_left (mul_nonneg (one p).1 q) (mem p).2
    simp only [G, Option.elim, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.abs_apply, Pi.inf_apply, ← min_add_add_right, le_min_iff]
    constructor <;> nlinarith [neg_abs_le (e p - c p * π.e p), abs_nonneg (e p - c p * π.e p), (one p).1, (one p).2]⟩
  filter_upwards [h, liesOn A (f x) ((f x).vertical W) d o,
    liesOn A le ((f x).vertical W) (de.min (mem_div.1 (π.piece_div _ _))) (le_inf oe (π.piece_nonneg _ _))] with i h a b
  rw [((thick_liesOn B').and (thick_liesOn _)).act_congr (fun M m => h.2.2 _ _ M m.1 m.2) _ ⟨a, b⟩, Family.value, Cones.deg, mul_comm, map_mul]
  simp only [Multiset.map_singleton, Multiset.prod_singleton]; rfl

end FormsAsCovers.Boundary.FinitePlaceVanishing
