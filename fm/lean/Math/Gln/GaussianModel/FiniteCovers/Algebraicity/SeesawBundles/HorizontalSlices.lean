import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.GatedBundles
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle.Gates
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory Filter Topology NeutralBundleDegrees
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [Terms W K] [Nonempty G] [Finite G]
  (g : Gates K) {lo hi lo' hi' X Y : W.Sub Unit} {m : GaussianFoundations.Flag (W.Sub Unit)}

structure Flat (Y : W.Sub Unit) : Prop where
  mem : Y ∈ g.fixed
  ht : extendedHeight Y = 0

def price (lo hi : W.Sub Unit) : ℝ := (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * GaussianFoundations.Flag.pair g.z (av g.L) - ∫ x, dg g.E (g.subquotientTensor lo hi (g.z x))

def net (lo hi : W.Sub Unit) : ℝ := g.gain g.E 0 lo hi - g.price lo hi

def ceiling (m : GaussianFoundations.Flag (W.Sub Unit)) : ℝ := (‖m‖ ^ 2 + ‖g.z‖ ^ 2 + g.s ^ 2) / 2 - GaussianFoundations.Flag.pair g.z (av g.L)

theorem ceiling_eq : g.ceiling (av g.L) = (dist g.z (av g.L) ^ 2 + g.s ^ 2) / 2 := by rw [ceiling, dist_sq_eq]; ring

variable {g}

namespace Flat

theorem sup (h : g.Flat X) (k : g.Flat Y) : g.Flat (X ⊔ Y) := ⟨g.fixed.supClosed h.mem k.mem, ht_sup_zero h.ht k.ht⟩

theorem inf (h : g.Flat X) (k : g.Flat Y) : g.Flat (X ⊓ Y) := ⟨g.fixed.infClosed h.mem k.mem, ht_inf_zero h.ht k.ht⟩

theorem fin (h : g.Flat X) : extendedHeight X ≠ ∞ := ht_ne_of_zero h.ht

theorem nest (h : g.Flat X) (k : g.Flat Y) (le : X ≤ Y) : Nest X Y := ⟨le, h.fin, k.fin⟩

theorem dg_eq_zero_of_flat (h : g.Flat X) : dg g.E (g.Φ X) = 0 := by rw [← g.star_zero, g.marks_zero.dg_star_eq h.mem]; simp [NeutralBundleDegrees.dg_eq_loc_sub_eht, h.ht]

theorem splits (h : g.Flat X) : g.Splits (fun _ => 0) X :=
  ⟨h.fin, h.mem, fun v => by simp [J_neutral v (neutral_indic h.ht) g.is.neutral_c]⟩

theorem price_defect_self_eq_zero_of_flat (h : g.Flat X) : g.price X X = 0 := by simp [price, h.dg_eq_zero_of_flat]

end Flat

section
variable (a : g.Flat lo) (b : g.Flat hi) (le : lo ≤ hi)
include a b le

theorem integrable_degree_subquotientTensor : Integrable fun x => dg g.E (g.subquotientTensor lo hi (g.z x)) :=
  g.integrable (fun Z => dg g.E (g.subquotientTensor lo hi Z)) (by simp [a.dg_eq_zero_of_flat]) (by simp [g.subquotientTensor_top le, b.dg_eq_zero_of_flat])

theorem price_horizontalSliceTerm_nonneg : 0 ≤ g.price lo hi := by
  have p := pair_steps g.z (av g.L)
  simp only [g.is.mean_av_eq_zero_of_graded, ite_self, sub_zero] at p
  rw [price, sub_nonneg, p.2, ← integral_const_mul]
  exact integral_mono (integrable_degree_subquotientTensor a b le) (p.1.const_mul _) fun x => by
    simpa [NeutralBundleDegrees.dg_eq_loc_sub_eht fun _ => 0, a.ht, b.ht] using g.marks_zero.degree_cylinder_le a.splits b.splits le (g.fin x)

theorem exists_integrable_functional_cylinder_eq (e : GaussianFoundations.Flag.mean m = 0) (t : ℝ) : ∃ f : ℝ → ℝ, Integrable f ∧
    ∫ x, f x = (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * (g.ceiling m + (t ^ 2 - g.s ^ 2) / 2) + g.price lo hi ∧
    ∀ x, subbundleObjective g.E x (g.subquotientTensor lo hi (g.z (x - t))) = (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * GaussianFoundations.Flag.excess m 0 x - x * GaussianFoundations.rk lo - f x := by
  have p := energy_add (m := (0 : GaussianFoundations.Flag (W.Sub Unit))) GaussianFoundations.Flag.mean_zero (GaussianFoundations.Flag.shift g.z t)
  have q := energy total_eq m
  have r := energy total_eq (0 : GaussianFoundations.Flag (W.Sub Unit))
  have i := ((p.1.fun_add q.1).sub' r.1).const_mul (GaussianFoundations.rk hi - GaussianFoundations.rk lo)
  have j := (integrable_degree_subquotientTensor a b le).comp_sub_right t
  refine ⟨_, i.sub' j, ?_, fun x => ?_⟩
  · rw [integral_sub i j, integral_const_mul, integral_sub (p.1.fun_add q.1) r.1, integral_add p.1 q.1, p.2, q.2, r.2,
      integral_sub_right_eq_self fun x => dg g.E (g.subquotientTensor lo hi (g.z x)), GaussianFoundations.Flag.norm_shift_sq, g.len_z, rate_one, price, ceiling]
    ring
  · simp only [subbundleObjective, g.rk_cyl le, GaussianFoundations.Flag.shift_apply, e, GaussianFoundations.Flag.mean_zero]; ring

theorem net_le_of (e : GaussianFoundations.Flag.mean m = 0) (h : Within g.E m (g.Φ lo) (g.Φ hi)) : g.net lo hi ≤ (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * g.ceiling m := by
  obtain ⟨f, i, int, val⟩ := exists_integrable_functional_cylinder_eq a b le e g.s
  have := integral_mono (g.integrable_level g.is.marking 0 (a.nest b le)) i fun x => by
    have := (g.nest (a.nest b le) x).best_le fun X p q f => h X x (le_sup_left.trans p) (q.trans (g.cylinder_le le _)) f
    simp only [Window.level, h1, add_zero, val, g.emb.rk_eq] at this ⊢
    linarith
  rw [net, Window.gain]
  linarith

theorem net_le : g.net lo hi ≤ (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * g.ceiling (av g.L) := net_le_of a b le g.is.mean_av_eq_zero_of_graded (g.is.within lo hi)

theorem gain_into (c : g.Flat Y) : g.gain g.E 0 (lo ⊓ Y) (hi ⊓ Y) ≤ g.gain g.E 0 lo hi := by
  have h0 {lo hi} (a : g.Flat lo) (b : g.Flat hi) (le : lo ≤ hi) : ∃ f : ℝ → ℝ, Integrable f ∧ g.gain g.E 0 lo hi = ∫ x, f x ∧
      ∀ x, f x = best g.E x (g.subquotientTensor lo hi (g.z (x + g.s))) (g.subquotientTensor lo hi (g.z (x - g.s))) -
        subbundleObjective g.E x (g.subquotientTensor lo hi (g.z (x + g.s))) := by
    obtain ⟨f, i, int, val⟩ := exists_integrable_functional_cylinder_eq a b le g.is.mean_av_eq_zero_of_graded g.s
    obtain ⟨f', i', int', val'⟩ := exists_integrable_functional_cylinder_eq a b le g.is.mean_av_eq_zero_of_graded (-g.s)
    have j := g.integrable_level g.is.marking 0 (a.nest b le)
    refine ⟨_, (j.sub' i).fun_add i', ?_, fun x => ?_⟩
    · rw [integral_add (j.sub' i) i', integral_sub j i, int, int', Window.gain]; ring
    · simp only [sub_neg_eq_add] at val'
      simp only [Window.level, h1, add_zero, val, val']; ring
  have le' := inf_le_inf_right Y le
  obtain ⟨f, i, int, val⟩ := h0 (a.inf c) (b.inf c) le'
  obtain ⟨f', i', int', val'⟩ := h0 a b le
  rw [int, int']
  refine integral_mono i i' fun x => ?_
  have n := g.nest ((a.inf c).nest (b.inf c) le') x
  have n' := g.nest (a.nest b le) x
  have := best_cut g.is.marking x n n'.lo
  have e (Z) (h : g.z (x + g.s) ≤ Z) : g.subquotientTensor (lo ⊓ Y) (hi ⊓ Y) Z ⊓ g.subquotientTensor lo hi (g.z (x + g.s)) =
      g.subquotientTensor (lo ⊓ Y) (hi ⊓ Y) (g.z (x + g.s)) := by
    rw [← g.subquotientTensor_inf le, inf_right_comm, inf_eq_right.2 (g.cylinder_mono le_rfl le_rfl h), g.subquotientTensor_inf le]
  rw [e _ le_rfl, e _ (g.step_le x), best_self g.is.marking x n.lo] at this
  rw [val, val']
  linarith [best_mono g.is.marking x (n.sup (.self n'.lo)) le_sup_right (sup_le (g.cylinder_mono inf_le_left inf_le_left le_rfl) n'.le)]

theorem grade (c : g.Flat Y) (le' : hi ≤ Y) :
    g.price lo hi + g.price hi Y ≤ g.price lo Y ∧ g.net lo Y ≤ g.net lo hi + g.net hi Y := by
  have l := le.trans le'
  have meet (Z) : g.subquotientTensor lo Y Z ⊓ g.Φ hi = g.subquotientTensor lo hi Z := by rw [g.subquotientTensor_inf l, inf_eq_left.2 le, inf_eq_right.2 le']
  have join (Z) : g.subquotientTensor lo Y Z ⊔ g.Φ hi = g.subquotientTensor hi Y Z := by rw [g.cylinder_sup l, sup_eq_right.2 le, sup_eq_left.2 le']
  constructor
  · have := integral_mono (integrable_degree_subquotientTensor a c l) ((integrable_degree_subquotientTensor a b le).fun_add (integrable_degree_subquotientTensor b c le')) fun x => by
      simpa [meet, join, b.dg_eq_zero_of_flat] using degree_supermodular g.is.marking (g.eht_cyl_ne_top (a.nest c l) x) (g.ht_Φ b.fin)
    rw [integral_add (integrable_degree_subquotientTensor a b le) (integrable_degree_subquotientTensor b c le')] at this
    unfold price
    linarith
  have k {lo hi} (a : g.Flat lo) (b : g.Flat hi) (le : lo ≤ hi) := And.intro
    ((g.integrable_level g.is.marking 0 (a.nest b le)).fun_add ((integrable_degree_subquotientTensor a b le).comp_sub_right g.s))
    ((integral_add (g.integrable_level g.is.marking 0 (a.nest b le)) ((integrable_degree_subquotientTensor a b le).comp_sub_right g.s)).trans
      (congrArg _ (integral_sub_right_eq_self (fun x => dg g.E (g.subquotientTensor lo hi (g.z x))) g.s)))
  have := integral_mono (k a c l).1 ((k a b le).1.fun_add (k b c le').1) fun x => by
    have := best_cut g.is.marking x (g.nest (a.nest c l) x) (g.ht_Φ b.fin)
    simp only [Window.level, h1, add_zero, meet, join, subbundleObjective, b.dg_eq_zero_of_flat, g.emb.rk_eq, g.rk_cyl l, g.rk_cyl le, g.rk_cyl le'] at this ⊢
    linarith
  rw [integral_add (k a b le).1 (k b c le').1, (k a b le).2, (k b c le').2, (k a c l).2] at this
  unfold net price Window.gain
  linarith

theorem net_layer_le (x : g.Flat X) (a' : g.Flat lo') (b' : g.Flat hi') (y : g.Flat Y) (p : X ≤ lo') (q : lo' ≤ hi') (r : hi' ≤ Y) :
    g.net (lo ⊔ X ⊓ hi) (lo ⊔ Y ⊓ hi) ≤ g.gain g.E 0 lo' hi' + (GaussianFoundations.exc (Y ⊓ hi) hi' + GaussianFoundations.exc lo' (lo ⊔ X)) * g.ceiling (av g.L) := by
  have f {X} (x : g.Flat X) := a.sup (x.inf b)
  have mono {X Y} (p : X ≤ Y) : lo ⊔ X ⊓ hi ≤ lo ⊔ Y ⊓ hi := sup_le_sup_left (inf_le_inf_right _ p) _
  have u := (FiniteCoverTheory.Flags.rank_sub_rank_le_excess _ _).trans ((FiniteCoverTheory.Flags.exc_sup_sup_le₂ lo (Y ⊓ hi) (hi' ⊓ hi)).trans (GaussianFoundations.excess_inf_le₂ ..))
  have d := (FiniteCoverTheory.Flags.rank_sub_rank_le_excess _ _).trans ((FiniteCoverTheory.Flags.exc_sup_sup_le₂ lo _ _).trans (GaussianFoundations.excess_inf_right_le lo' (lo ⊔ X) hi))
  rw [FiniteCoverTheory.Flags.exc_eq_zero_of_le inf_le_right] at u
  rw [sup_inf_assoc_of_le _ le, sup_left_idem] at d
  have c : 0 ≤ g.ceiling (av g.L) := by rw [ceiling_eq]; positivity
  have e : g.net (lo ⊔ lo' ⊓ hi) (lo ⊔ hi' ⊓ hi) ≤ g.gain g.E 0 lo' hi' := (sub_le_self _ (price_horizontalSliceTerm_nonneg (f a') (f b') (mono q))).trans
    ((g.gain_onto g.is.marking ((f a').nest (f b') (mono q)) ((a'.inf b).nest (b'.inf b) (inf_le_inf_right _ q)) le_sup_right
      (by rw [sup_assoc, sup_eq_right.2 (inf_le_inf_right _ q)])).trans (gain_into a' b' q b))
  linarith [(grade (f x) (f a') (mono p) (f y) (mono (q.trans r))).2, (grade (f a') (f b') (mono q) (f y) (mono r)).2,
    net_le (f x) (f a') (mono p), net_le (f b') (f y) (mono r), mul_le_mul_of_nonneg_right (add_le_add u d) c]

end

theorem grade_chain {V : ℕ → W.Sub Unit} (f : ∀ j, g.Flat (V j)) (anti : Antitone V) (n : ℕ) :
    ∑ j ∈ .range n, g.price (V (j + 1)) (V j) ≤ g.price (V n) (V 0) ∧
      g.net (V n) (V 0) ≤ ∑ j ∈ .range n, g.net (V (j + 1)) (V j) := by
  induction n with
  | zero => simp [net, (f 0).price_defect_self_eq_zero_of_flat, g.gain_self g.is.marking (f 0).fin]
  | succ n ih =>
    have := grade (f (n + 1)) (f n) (anti n.le_succ) (f 0) (anti n.zero_le)
    simp only [Finset.sum_range_succ]
    constructor <;> linarith [ih.1, ih.2, this.1, this.2]

theorem sum_gain_le {U U' o : ℕ → W.Sub Unit} {n N : ℕ} (f : ∀ j, g.Flat (U j)) (f' : ∀ j, g.Flat (U' j)) (fo : ∀ i, g.Flat (o i))
    (anti : Antitone U) (anti' : Antitone U') (ao : Antitone o) (top : o 0 = ⊤) (all : U 0 ⊔ o N = ⊤)
    (all' : ∀ i < N, U' 0 ⊓ o i ⊔ o (i + 1) = o i) (bot : U n = ⊥) (bot' : U' n = ⊥) (e : GaussianFoundations.Flag.mean m = 0)
    (within : ∀ i j, Within g.E m (g.Φ (U' (j + 1) ⊓ o i ⊔ o (i + 1))) (g.Φ (U' j ⊓ o i ⊔ o (i + 1)))) :
    ∑ j ∈ .range n, g.gain g.E 0 (U (j + 1) ⊔ o N) (U j ⊔ o N) ≤ (1 - GaussianFoundations.rk (o N)) * g.ceiling m + 2 * g.price (o N) ⊤ +
      (∑ i ∈ .range N, ∑ j ∈ .range (n + 1), dist (U j ⊓ o i ⊔ o (i + 1)) (U' j ⊓ o i ⊔ o (i + 1))) * g.ceiling (av g.L) := by
  have c : 0 ≤ g.ceiling (av g.L) := by rw [ceiling_eq]; positivity
  have a := (grade_chain (fun j => (f j).sup (fo N)) (anti.sup antitone_const) n).1
  have b := (grade_chain fo ao N).1
  rw [bot, bot_sup_eq, all] at a
  have s := Finset.sum_le_sum (s := .range n) fun j _ => le_trans (α := ℝ) (a := g.net (U (j + 1) ⊔ o N) (U j ⊔ o N)) (by
    simp only [top, top_inf_eq, inf_eq_left.2 (le_sup_right (a := U j) (b := o N)), sup_right_idem,
      sup_eq_right.2 (sup_le_sup_right (anti j.le_succ) (o N)), le_refl])
    (grade_chain (V := fun i => U (j + 1) ⊔ o N ⊔ o i ⊓ (U j ⊔ o N)) (fun i => ((f _).sup (fo N)).sup ((fo i).inf ((f j).sup (fo N))))
      (antitone_const.sup (ao.inf antitone_const)) N).2
  rw [Finset.sum_comm] at s
  replace s := s.trans <| Finset.sum_le_sum (g := fun i => (GaussianFoundations.rk (o i) - GaussianFoundations.rk (o (i + 1))) * g.ceiling m + g.price (o (i + 1)) (o i) +
      (∑ j ∈ .range (n + 1), dist (U j ⊓ o i ⊔ o (i + 1)) (U' j ⊓ o i ⊔ o (i + 1))) * g.ceiling (av g.L)) fun i lt => by
    rw [Finset.mem_range] at lt
    have fV (j) := ((f' j).inf (fo i)).sup (fo (i + 1))
    have aV : Antitone fun j => U' j ⊓ o i ⊔ o (i + 1) := (anti'.inf antitone_const).sup antitone_const
    have up (j) : U' j ⊓ o i ⊔ o (i + 1) ≤ o i := sup_le inf_le_right (ao i.le_succ)
    have p := (grade_chain fV aV n).1
    have t := Finset.sum_le_sum (s := .range n) fun j _ => (net_layer_le ((f (j + 1)).sup (fo N)) ((f j).sup (fo N))
      (sup_le_sup_right (anti j.le_succ) _) (fo _) (fV (j + 1)) (fV j) (fo i) le_sup_right (aV j.le_succ) (up j)).trans <|
      add_le_add (sub_le_iff_le_add.1 (net_le_of (fV _) (fV j) (aV j.le_succ) e (within i j))) <| mul_le_mul_of_nonneg_right
        (add_le_add (FiniteCoverTheory.Flags.excess_mono_left (x := o i ⊓ (U j ⊔ o N)) (y := U j ⊓ o i ⊔ o (i + 1)) (by
          rw [← inf_sup_assoc_of_le _ (ao lt.le), inf_comm]; exact sup_le_sup_left (ao lt) _) _)
          (FiniteCoverTheory.Flags.excess_anti_right _ (y := U (j + 1) ⊓ o i ⊔ o (i + 1)) (sup_le_sup_right (le_sup_of_le_left inf_le_left) _))) c
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub' fun j => GaussianFoundations.rk (U' j ⊓ o i ⊔ o (i + 1)), all' i lt, bot',
      bot_inf_eq, bot_sup_eq] at p t
    simp only [GaussianFoundations.dist_eq_excess_add_excess, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    nlinarith [mul_nonneg (GaussianFoundations.exc_nonneg (U n ⊓ o i ⊔ o (i + 1)) (U' n ⊓ o i ⊔ o (i + 1))) c,
      mul_nonneg (GaussianFoundations.exc_nonneg (U' 0 ⊓ o i ⊔ o (i + 1)) (U 0 ⊓ o i ⊔ o (i + 1))) c]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_range_sub' fun i => GaussianFoundations.rk (o i)] at s
  simp only [net, Finset.sum_sub_distrib, top, len_top, total_eq] at s b
  linarith

end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle.Gates
