import Gln.GaussianModel.Arakelov.GradedModules.MappingCone

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open QuaternionForms (Gauge)
open scoped ENNReal

attribute [local instance 10] AddCommGroup.toIntModule

section
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r c m L : ℕ} {x : 𝒜.Axes r} {d p h t : ℤ} {a b : G} {N T : 𝒜.Mod Λ}

variable (T) in
abbrev times (s : 𝒜.Central) : (T.twist (-s.deg)).Hom T := T.mul ⟨s.val, Subring.mem_center_iff.2 (s.comm · |>.symm)⟩ s.mem

theorem range_times {s : 𝒜.Central} (e : a + s.deg = b) : (times T s b).range = (T.act a b s.val).range := by
  obtain rfl : a = -s.deg + b := by simp [← e]
  rfl

variable (x p h t) in
abbrev inside (I : T.Sub) := Sieve.within x p h (I.map (T.toCofree (x.above t)))

theorem inside_le (I : T.Sub) : inside x p h t I ≤ whole x p h t T := fun _ _ k => ⟨k.1, fun a i z => LinearMap.map_le_range (k.2 a i z)⟩

theorem range_le (Z : Zone x c d p h t) (μ : Gauge Λ) (f : N.Hom T) {I q ε} (le : f.range ≤ I) (pos : 0 < m) (i : a ∈ x.window q (p - c + m))
    (small : ∀ b ∈ x.near ((r + 1) * m) {a}, N.koszulDefect μ x b ≤ ε) : μ (f a).range ((inside x p h t I).sub a) ≤ 2 ^ ((r + 1) * m) * ε := by
  refine (μ.range_left ..).trans_le ((top_le_homology μ (x := x) (m := m) (a := a - ((r + 1) * m) • x.unit) ((inside x p h t I).sub.comap f)
    (eq_top_iff.2 fun z _ => ?_) (by module)).trans (homology_jump μ pos fun q _ => small _ (mem_near (Set.mem_singleton a) (q - ((r + 1) * m : ℕ)) (by module))))
  exact ⟨𝒜.self.twist _, ((T.toCofree _).comp f).forget.comp (N.forget.span z), ⟨1, cast 𝒜.one_mem (neg_add_cancel _).symm⟩,
    ⟨Z.regular_free (q := q - m) (move i (-m) (by module)), fun b _ _ => ⟨_, le b ⟨_, rfl⟩, rfl⟩⟩, congrArg (T.toCofree _ _ <| f _ ·) (N.act_one _ z)⟩

theorem sub_le (μ : Gauge Λ) {C : Sieve x p h (T.cofree (x.above t))} (u : Injective (T.toCofree (x.above t) a)) (v : Injective (x.raise m (T.cofree (x.above t)) a))
    {I} (le : C.image (a + m • x.unit) ≤ .map (T.toCofree _ _) I) : μ (C.sub a) ⊥ ≤ (r + 1) * μ I ⊥ :=
  (μ.le_of_map (T.toCofree _ a) (Y' := ⊥) (fun _ => id) fun _ _ e => (map_eq_zero_iff _ u).1 e).trans <| (sub_le_raise μ v C.image).trans <|
    mul_le_mul_right ((μ.mono le (by simp)).trans (μ.map_le _ I ⊥)) _

namespace Sieve
variable (C : Sieve x p h (T.cofree (x.above t))) (Z : Zone x c d p h t)

def next (s : 𝒜.Central) : Sieve x p h (T.cofree (x.above t)) := closure fun _ ψ => C.has ψ ∧ ∃ g, (C.image.incl.comp (times _ s)).forget.comp g = ψ

theorem next_le (s) : C.next s ≤ C := inter_le fun _ _ => And.left

theorem next_le_within (s) : C.next s ≤ within x p h (C.image.incl.comp (times _ s)).range :=
  inter_le <| by rintro _ _ ⟨k, g, rfl⟩; exact ⟨C.regular k, fun a _ z => ⟨g a z, rfl⟩⟩

variable (L) in
def Deep (b : G) : Prop := C.image.mod.Regular x {a | ∃ i : ℤ, -r ≤ i ∧ i ≤ L ∧ a = b + i • x.unit}

include Z

theorem sections (pos : 0 < m) (i : a ∈ x.window d (h - c - (r + 1) * m)) : Surjective (x.toCycles m C.image.mod a) := by
  rintro ⟨v, cy⟩
  obtain ⟨P, ψ, has, z, k, e⟩ := C.lift_cycles Z pos i cy
  have l := Z.le
  have bij {a} := bijective_toCycles (a := a) (C.regular has) pos
  obtain ⟨θ, rfl⟩ := exists_extend (x.toCycles m P) ψ (fun _ j => (bij (climb j 0)).2) fun _ j z e => by rw [(map_eq_zero_iff _ (bij (climb j 0)).1).1 e, map_zero]
  refine ⟨⟨_, C.mem_image (C.quot _ ((Regular.congr _ fun _ j V => bij (climb j #V)).1 (C.regular has)) (fun _ j => (bij (climb j 0)).2) has) ⟨z, k⟩⟩,
    Subtype.ext (term_ext (raise_mem _).1 cy.1 fun j => (raise_single ..).trans (Eq.trans (Subtype.ext ?_) (congrFun e {j})))⟩
  exact (θ.comm ..).symm.trans (congrArg (θ _) (Subtype.ext (raise_cycle k j).symm))

theorem Deep.next {s : 𝒜.Central} (deep : C.Deep L (b - s.deg)) (i : b ∈ x.window (d + r) (p - c)) (inj : ∀ a ∈ x.window d h, Injective (x.raise m (T.cofree (x.above t)) a))
    (l : p - d + slack r c ≤ m ∧ p - d + r + 1 + (r + 1) * m ≤ L ∧ p + L + r + 1 ≤ h ∧ r ≤ m) :
    (C.next s).Deep L b ∧ ∀ q : ℤ, 0 ≤ q ∧ q ≤ L → ∀ {a}, b + q • x.unit = a → ∀ z, C.image.incl.comp (times _ s) a z ∈ (C.next s).image a := by
  have le := Z.le
  have pos : p - d < m := by unfold slack at l; omega
  have cast : ((r + 1) * m : ℕ) = (r + 1 : ℤ) * m := by simp
  have mul {i} (u : 1 ≤ i) : m ≤ i * m ∧ (i ≤ r + 1 → i * m ≤ (r + 1) * m) := ⟨Nat.le_mul_of_pos_left _ u, Nat.mul_le_mul_right _⟩
  have := @mul (r + 1) (by simp)
  let f := C.image.incl.comp (times _ s)
  have reg : (C.image.mod.twist (-s.deg)).Regular x {a | ∃ i : ℤ, -r ≤ i ∧ i ≤ L ∧ a = b + i • x.unit} := Regular.twist deep fun _ ⟨i, u, v, e⟩ => ⟨i, u, v, by rw [e]; abel⟩
  have gen (q : ℤ) (u : 0 ≤ q ∧ q ≤ L) {a} (e : b + q • x.unit = a) (z) : f a z ∈ (C.next s).image a := by
    lift q to ℕ using u.1
    have := top_le (.strict Λ) reg ((C.next s).image.comap f) q (a := b) (b := a) (by simpa using e) fun i _ => ⟨_, by omega, by omega, rfl⟩
    rw [Gauge.eq_zero _ (Y := (C.next s).image.comap f b), mul_zero] at this
    · exact Gauge.strict_eq_zero.1 (le_bot_iff.1 this) trivial
    rintro z -
    obtain ⟨P, ψ, y, has, e⟩ := z.2
    have u := Z.regular_free i
    refine ⟨𝒜.self.twist _, f.forget.comp (span (forget _) z), ⟨1, Graded.cast 𝒜.one_mem (neg_add_cancel _).symm⟩,
      has_closure u ⟨C.congr (C.comp (P.span (P.act _ b s.val y)) u has) fun a g => ?_, _, rfl⟩, congrArg (f b) (act_one _ b z)⟩
    exact (ψ.comm ..).trans ((congrArg _ ((ψ.comm ..).trans (congrArg _ e))).trans (f.comm b a g z).symm)
  refine ⟨?_, gen⟩
  rintro _ ⟨q, _, _, rfl⟩
  by_cases high : p - d ≤ q
  · exact regular_image _ Z _ (move i q)
  have mem (V) : x.from (b + q • x.unit) V ∈ x.window d (h - c - (r + 1) * m) := have := card_le V; move i (q + #V) (by module)
  refine (Regular.congr (W := {b + q • x.unit}) (x.toCycles m _) ?_).2 (regular_cycles (regular_image _ Z) ?_ ?_) _ rfl <;> rintro _ rfl
  · exact fun V => ⟨fun y z e => Subtype.ext (inj _ (widen (mem V)) ((raise_map (Sub.incl _) y).trans
      ((congrArg (x.chainMap m (Sub.incl _) _ ·.1) e).trans (raise_map (Sub.incl _) z).symm))), sections _ Z (by omega) (mem V)⟩
  · exact fun k o _ => have := mul o; move i (q + (k * m : ℕ)) (by module)
  intro V k o
  obtain rfl | o := o.eq_or_lt
  swap; exact vanishes_two _ Z l.1 (mem V) o
  intro v cy
  have := card_le V
  obtain ⟨y, k, w, u, e⟩ := closure_onto Z (C.next s) rfl f (fun _ _ k => ⟨C.regular k.1, k.2⟩) pos (mem V) cy
  obtain ⟨y, k', rfl⟩ := Axes.vanishes reg (by omega) (fun j _ => ⟨q + #V + j, by omega, by omega, by module⟩) y k
  obtain ⟨z, u', e'⟩ := exists_lift (C.next s).image.incl (chainMap_mem f k') fun U e => ⟨⟨_, gen (q + #V + m) (by omega) (by simp only [jump, e]; module) (y U)⟩, rfl⟩
  rw [← diff_chainMap, ← e', diff_chainMap] at e
  exact ⟨z + w, add_mem u' u, by rw [map_add]; exact add_eq_of_eq_sub (funext fun U => Subtype.ext (congrFun e U))⟩

end Sieve
end

variable (r c w : ℕ)

theorem exists_killing : ∃ k n : ℕ, ∀ {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] [Fintype ι] {𝒜 : Graded G A} {x : 𝒜.Axes r} {T : 𝒜.Mod Λ} (s : ι → 𝒜.Central),
    x.IsHereditary c n → T.Regular x (x.ball n) → (∀ j, (s j).deg ∈ x.ball w) → ∃ M : T.Sub, M.mod.Regular x (x.ball w) ∧ ∀ a ∈ x.ball w,
    (∀ j, (T.act (a - (s j).deg) a (s j).val).range ≤ M a) ∧ ∀ μ : Gauge Λ, μ (M a) ⊥ ≤ (r + 1) * ∑ j, rank (a + k • x.unit - (s j).deg) (a + k • x.unit) T μ (s j).val := by
  obtain ⟨t, k, n, _, zone⟩ := exists_zone r c (-w) (w + c + r + 1) (-w) (by omega)
  refine ⟨k, n + 2 * w + (r + 1) * k, fun {G A Λ ι _ _ _ _ 𝒜 x T} s H u mem => ?_⟩
  obtain ⟨Z, F, inj, inj'⟩ := zone H u (by omega)
  let I := ⨆ j, (times T (s j)).range
  refine ⟨_, (F.regular Z (inside_le I)).mono window_mono, fun a i => ⟨fun j => ?_, fun μ => ?_⟩⟩
  · rw [← range_times (sub_add_cancel ..), ← Gauge.strict_eq_zero]
    exact le_bot_iff.1 ((range_le Z _ _ (le_iSup (fun j => (times T (s j)).range) j) (m := k) (q := -w) (by omega) (widen i) fun b k => (koszulDefect_twist ..).trans_le (u.koszulDefect_eq_zero_of_regular _
      (add_mem (neg_mem (mem j)) (near_subset (Set.singleton_subset_iff.2 i) ⟨le_rfl, le_rfl⟩ k))).le).trans (by simp))
  · refine (sub_le μ (inj' a (widen i)) (inj k le_rfl (by omega) a (widen i)) (Sieve.le_within.1 le_rfl _ (climb (p := -w) i.1 k))).trans (mul_le_mul_right ?_ _)
    simpa only [I, Sub.iSup_obj, Hom.range_obj, range_times (sub_add_cancel ..)] using μ.iSup_le_sum ..

theorem exists_chain : ∃ k n : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r} {T : 𝒜.Mod Λ} (s : ℕ → 𝒜.Central) (e : ℕ → G) (J),
    x.IsHereditary c n → T.Regular x (x.ball n) → (∀ j, e j ∈ x.cone ∧ e j + (s j).deg ∈ x.cone ∧ e j - (s j).deg ∈ x.cone) → x.unit - ∑ j ∈ range J, e j ∈ x.cone →
    ∃ M : ℕ → T.Sub, Antitone M ∧ (∀ j, (M j).mod.Regular x (x.ball w)) ∧ ∀ a ∈ x.ball w, M 0 a = ⊤ ∧
    (∀ j < J, (M j (a - (s j).deg)).map (T.act _ a (s j).val) ≤ M (j + 1) a) ∧
    ∀ μ : Gauge Λ, μ (M J a) ⊥ ≤ (r + 1) * μ (times T (∏ j ∈ range J, s j) (a + k • x.unit)).range ⊥ := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = -3 * w - c - 2 - r := ⟨_, rfl⟩
  obtain ⟨m, _⟩ := exists_nat_gt (-w - d + slack r c)
  obtain ⟨L, _⟩ := exists_nat_gt (-w - d + r + 1 + (r + 1) * m)
  obtain ⟨t, k, n, _, zone⟩ := exists_zone r c (-w) (w + c + L + r + 1) d (by omega)
  have : (0 : ℤ) ≤ (r + 1) * m := by positivity
  refine ⟨k, n + k, fun {G A Λ _ _ _ 𝒜 x T} s e J H u cone sum => ?_⟩
  obtain ⟨Z, F, inj, inj'⟩ := zone H u (by omega)
  obtain ⟨C, zero, succ⟩ : ∃ C : ℕ → Sieve .., C 0 = whole x (-w) (w + c + L + r + 1) t T ∧ ∀ j, C (j + 1) = (C j).next (s j) :=
    ⟨Nat.rec _ fun j C => C.next (s j), rfl, fun _ => rfl⟩
  have anti : Antitone C := antitone_nat_of_succ_le fun j => succ j ▸ Sieve.next_le ..
  have le (j) := (anti (Nat.zero_le j)).trans zero.le
  have pos (j) : ∑ i ∈ range j, e i ∈ x.cone := sum_mem fun i _ => (cone i).1
  have step (j b) (deep) (i) := Sieve.Deep.next (C j) Z (L := L) (b := b) (s := s j) deep i (inj m (by nlinarith) (by omega)) (by omega)
  have deep (j) : ∀ b, (∀ v, ∑ i ∈ range j, e i + v ∈ x.cone → ∑ i ∈ range j, e i - v ∈ x.cone → b - v ∈ x.window (d + r) (-w - c)) → (C j).Deep L b := by
    induction j <;> intro b h <;> have i := sub_zero b ▸ h 0 (by rw [add_zero]; exact pos _) (by rw [sub_zero]; exact pos _)
    · exact zero ▸ (F.regular_whole (u.mono window_mono)).mono fun _ ⟨q, _, _, e⟩ => move i q e
    next j ih =>
      refine succ j ▸ (step j b (ih _ fun v p q => sub_sub b _ v ▸ h _ ?_ ?_) i).1 <;> rw [sum_range_succ]
      · convert x.cone.add_mem p (cone j).2.1 using 1; abel
      · convert x.cone.add_mem q (cone j).2.2 using 1; abel
  have high (j) : ∀ a, a - ∑ i ∈ range j, e i ∈ x.above (w + c + L + r + 1) → (C j).image a ≤ (times T (∏ i ∈ range j, s i) a).range.map (T.toCofree _ a) := by
    have up {a v q} (h : a ∈ x.above q) (k : v - a ∈ x.cone) : v ∈ x.above q := by simpa [above] using x.cone.add_mem k h
    induction j <;> intro a h z k <;> have i : a ∈ x.above _ := up h (by rw [sub_sub_cancel]; exact pos _)
    · obtain ⟨y, rfl⟩ := Sieve.le_within.1 (le 0) a i k
      rw [range_times (a := a) (by simp)]; exact ⟨y, ⟨y, T.act_one ..⟩, rfl⟩
    next j ih =>
      obtain ⟨⟨y, o⟩, rfl⟩ := Sieve.le_within.1 ((C j).next_le_within _) a i (succ j ▸ k)
      obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := ih (-(s j).deg + a) (up h (by rw [sum_range_succ]; convert (cone j).2.2 using 1; abel)) o
      rw [prod_range_succ, range_times (a := -(∏ i ∈ range j, s i).deg + (-(s j).deg + a)) (by rw [Central.mul_deg]; abel)]
      exact ⟨_, ⟨v, (T.act_act (b := -(s j).deg + a) (Central.maps _) (s j).maps v).symm⟩, Hom.comm ..⟩
  refine ⟨(C · |>.sub), fun _ _ l a => Submodule.comap_mono (Sieve.image_mono (anti l) a), fun j => (F.regular Z (le j)).mono window_mono, fun a i =>
    ⟨eq_top_iff.2 fun z _ => ?_, fun j l => ?_, fun μ => sub_le μ (inj' a (widen i)) (inj k le_rfl (by omega) a (widen i)) (high J _ ?_)⟩⟩
  · simp only [zero]; exact (F a (widen i)).2.ge ⟨z, rfl⟩
  · have part : x.unit - ∑ i ∈ range (j + 1), e i ∈ x.cone := by
      convert x.cone.add_mem sum (sum_mem (t := Ico (j + 1) J) fun i _ => (cone i).1) using 1; rw [sum_Ico_eq_sub _ l]; abel
    have o : a - (2 * w + c + 1) • x.unit ∈ x.window (d + r + 1) (-w - c - 1) := move i (-(2 * w + c + 1)) (by module)
    rw [sub_eq_neg_add]
    rintro _ ⟨z, k, rfl⟩
    change T.toCofree _ a _ ∈ (C (j + 1)).image a
    rw [Hom.comm, succ]
    refine (step j _ (deep j _ fun v p q => ?_) (widen o)).2 (2 * w + c + 1) (by omega) (show _ = a by module) ⟨_, k⟩
    rw [sum_range_succ] at part
    rw [sub_sub _ _ v, sub_eq_add_neg _ (_ + v)]
    exact Axes.add_mem (m' := -1) (n' := 1) o ⟨by convert x.cone.add_mem (x.cone.add_mem part q) (cone j).2.2 using 1; module,
      by convert x.cone.add_mem (x.cone.add_mem part p) (cone j).2.1 using 1; module⟩ ⟨by simp, by simp⟩
  · convert x.cone.add_mem sum (climb (p := -w) (q := w + c + L + r + 2) i.1 k rfl) using 0; rw [above, Set.mem_ofPred_eq]; congr! 1; module

end Arakelov.Layers.Inner
