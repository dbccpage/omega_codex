import Gln.GaussianModel.FiniteCovers.Shadows.Products.RandomThinning
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Defs

noncomputable section
namespace FiniteCoverTheory.Shadows.Products
open GaussianFoundations GaussianFoundations.Sheaf Finset
variable {L : Lin} [World L] [Sheaves L] {S : Set Site} {E F : L.Sheaf Unit} {X Y : L.Sub Unit} {J V : L.Div} {s : ℝ}

theorem sat_eq_top (h : ideal V ≤ F) : sat F = ⊤ := top_unique (sat_ideal V ▸ sat.mono h)

theorem le_height_mul (j : 0 ≤ J) (v : 0 ≤ V) (lo : ideal (J + V) ≤ E) (hi : E ≤ ideal J) (full : sat F = ⊤) (e : Lies S E) (f : Lies Sᶜ F)
    (y : Bdl Y) (flat : ∀ X, On S X → rk (Y ⊓ X) ≤ rk Y * rk X + s) (w : ℝ) :
    rk Y * (height E + w) - ddeg V * s - H0 ⊥ F w ≤ height (sheaf Y ⊓ E * F) := by
  have piece {A B : L.Sheaf Unit} {x : ℝ} (a : Lies S A) (b : Lies S B) (l : A ≤ B) (h : Below A B (-x)) :
      height (sheaf Y ⊓ A * F) - height (sheaf Y ⊓ B * F) + (x + w) * (rk (Y ⊓ sat B) - rk (Y ⊓ sat A)) ≤ (rk (sat B) - rk (sat A)) * H0 ⊥ F w := by
    have m := (Lies.apart_compl b f).mul_le_mul_left l
    have k := H0_quotProduct_le a b (Lies Sᶜ).bot f (h.saturated l) (by simp) x w
    rw [← H0_quotSmul (Lies.apart_compl b f) l bot_le, h.H0_eq l (by simp), Sheaf.smul_bot, sup_bot_eq, mul_zero, zero_add] at k
    have i := (le_H0 (inf_le_inf_left (sheaf Y) m) le_rfl (x + w)).trans (H0_inf_inf le_rfl m _)
    simp only [Hom.map_inf, sat_sheaf y, sat_mul (Lies.apart_compl a f), sat_mul (Lies.apart_compl b f), full, inf_top_eq, H0_self, zero_add] at i
    exact i.trans k
  let A x := Step ⊥ E (-x)
  have a x : Lies S (A x) := Lies.Step (Lies S).bot e _
  let Φ x := height (sheaf Y ⊓ A x * F) - rk Y * (height (A x) - x * rk (sat (A x))) - (x + w) * rk (Y ⊓ sat (A x)) + rk (sat (A x)) * H0 ⊥ F w
  have key {η : ℝ} (p : 0 ≤ η) (k : ℕ) : -(k * η * s) - η * (rk Y * rk (sat (A (ddeg J + k * η)))) ≤ Φ (ddeg J + k * η) := by
    induction k with
    | zero =>
      have i := piece (Lies S).bot (a (ddeg J)) bot_le ((below_ideal j).sub ((Step_le bot_le _).trans hi))
      have k := mul_le_mul_of_nonneg_left (above_Step (F := E) bot_le (-ddeg J) ⊥ le_rfl bot_le) (rk_nonneg Y)
      simp only [Sheaf.bot_mul, inf_bot_eq, height_bot, Lax.map_bot, rk_bot, Nat.cast_zero, zero_mul, add_zero, Φ, A] at i k ⊢
      linarith [mul_nonneg p (mul_nonneg (rk_nonneg Y) (rk_nonneg (sat (Step ⊥ E (-ddeg J)))))]
    | succ k ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      generalize ddeg J + k * η = x at *
      have l : A x ≤ A (x + η) := Step_anti bot_le (by linarith)
      have i := piece (a x) (a (x + η)) l ((below_Step bot_le _).sub (Step_le bot_le _))
      have k := mul_le_mul_of_nonneg_left (above_Step (F := E) bot_le (-(x + η)) (A x) bot_le l) (rk_nonneg Y)
      have m := mul_le_mul_of_nonneg_left (flat _ (Lies.on_sat (a (x + η)))) p
      simp only [Φ, A] at ih i k m ⊢
      linarith
  have last : A (ddeg J + ddeg V) = E := (Step_eq_right bot_le).2 <| Above.of_sat_le (G := ideal (J + V)) (fun G _ l => by
    have := below_ideal (add_nonneg j v) G bot_le l
    simp [sat_ideal, height_ideal (add_nonneg j v)] at this ⊢
    linarith) bot_le lo (by simp [sat_ideal])
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨n, h⟩ := exists_nat_gt (ddeg V / ε)
  have d : 0 ≤ ddeg V := Divisors.degree_nonneg _ _ v
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) h
  have k := key (div_nonneg d n0.le) n
  simp only [Φ, mul_div_cancel₀ _ n0.ne', last, sat_eq_top lo, inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one] at k
  linarith [(div_lt_comm₀ pos n0).1 h, mul_le_of_le_one_right (div_nonneg d n0.le) (rk_le_one Y)]

def loss (J : L.Div) (F : L.Sheaf Unit) (X : L.Sub Unit) : ℝ := height (sheaf X ⊓ F) - ht X - rk X * ddeg J

theorem height_twist (v : 0 ≤ V) (x : Bdl X) : height (sheaf X ⊓ ideal V) = ht X + rk X * ddeg V := by
  simpa using height_inf_ideal v x

theorem loss_top : loss J F ⊤ = height F - ddeg J := by simp [loss]

theorem loss_rise (j : 0 ≤ J) (v : 0 ≤ V) (lo : ideal (J + V) ≤ F) (hi : F ≤ ideal J) (x : Bdl X) (y : Bdl Y) (l : X ≤ Y) :
    loss J F Y - loss J F X ∈ Set.Icc 0 (ddeg V * (rk Y - rk X)) := by
  have key {A B : L.Sheaf Unit} (a : sat A = ⊤) (h : A ≤ B) :
      height (sheaf X ⊓ A) - height (sheaf X ⊓ B) ≤ height (sheaf Y ⊓ A) - height (sheaf Y ⊓ B) := by
    simpa only [len_eq, inf_assoc, inf_eq_right.2 h] using len_mono_left (G := A) (inf_le_inf_right B (sheaf_mono y l)) (by simp [a])
  have a := key (sat_eq_top lo) hi
  have b := key (sat_ideal _) lo
  simp only [height_twist, j, add_nonneg j v, x, y, map_add] at a b
  constructor <;> unfold loss <;> linarith

variable {ι : Type} {V : ι → L.Div} {E F : ι → L.Sheaf Unit} {a b : ℝ}

structure Lattices (J : L.Div) (V : ι → L.Div) (a : ℝ) (S : Set Site) (F : ι → L.Sheaf Unit) : Prop where
  base : 0 ≤ J
  nonneg (l) : 0 ≤ V l
  disjoint {c : ℝ} : 0 ≤ c → ∀ {l T}, l ∉ T → ddeg (c • V l ⊓ ∑ i ∈ T, c • V i) = 0
  depth : 0 ≤ a
  lo (l) : ideal (J + a • V l) ≤ F l
  hi (l) : F l ≤ ideal J
  lies (l) : Lies S (F l)

def bundle (J : L.Div) (F : ι → L.Sheaf Unit) (T : Finset ι) : L.Sheaf Unit := ideal J ⊓ T.inf F

namespace Lattices
variable (h : Lattices J V a S E) (T : Finset ι)
include h

theorem smul_nonneg (l) : 0 ≤ a • V l := fun p => mul_nonneg h.depth (h.nonneg l p)

theorem sum_nonneg : 0 ≤ ∑ l ∈ T, a • V l := Finset.sum_nonneg fun l _ => h.smul_nonneg l

theorem le_bundle : ideal (J + ∑ l ∈ T, a • V l) ≤ bundle J E T :=
  le_inf (ideal_anti (le_add_of_nonneg_right (h.sum_nonneg T))) <| Finset.le_inf fun l m =>
    (ideal_anti (add_le_add le_rfl (single_le_sum (fun l _ => h.smul_nonneg l) m))).trans (h.lo l)

theorem lies_bundle : Lies S (bundle J E T) := (Lies S).inf (lies_ideal _) ((Lies S).finsetInf fun l _ => h.lies l)

theorem height_inf (x : Bdl X) : height (sheaf X ⊓ bundle J E T) = ht X + rk X * ddeg J + ∑ l ∈ T, loss J (E l) X := by
  classical
  induction T using Finset.induction with
  | empty => simp [bundle, height_twist h.base x]
  | insert l T new ih =>
    have e := height_sup_add_inf (sheaf X ⊓ E l) (sheaf X ⊓ bundle J E T)
    have p := add_nonneg h.base (h.smul_nonneg l)
    have q := add_nonneg h.base (h.sum_nonneg T)
    have up := height_anti (F := sheaf X ⊓ E l ⊔ sheaf X ⊓ bundle J E T) (G := sheaf X ⊓ ideal J)
      (sup_le (inf_le_inf_left _ (h.hi l)) (inf_le_inf_left _ inf_le_left)) (by simp [sat_eq_top (h.lo l)])
    have down := height_anti (G := sheaf X ⊓ E l ⊔ sheaf X ⊓ bundle J E T) (F := sheaf X ⊓ ideal ((J + a • V l) ⊓ (J + ∑ i ∈ T, a • V i))) (by
      rw [← sheaf_mul Apart.ideal_right, ideal_inf p q, Apart.mul_sup Apart.ideal_right Apart.ideal_right, sheaf_mul Apart.ideal_right,
        sheaf_mul Apart.ideal_right]
      exact sup_le_sup (inf_le_inf_left _ (h.lo l)) (inf_le_inf_left _ (h.le_bundle T))) (by simp [sat_ideal])
    rw [height_twist h.base x] at up
    rw [height_twist (le_inf p q) x, ← add_inf, map_add, h.disjoint h.depth new] at down
    rw [← inf_inf_distrib_left, show E l ⊓ bundle J E T = bundle J E (insert l T) by rw [bundle, bundle, inf_insert, inf_left_comm]] at e
    rw [sum_insert new, loss]; linarith

theorem height_eq : height (bundle J E T) = ddeg J + ∑ l ∈ T, loss J (E l) ⊤ := by simpa using h.height_inf T Bdl.top

variable (k : Lattices J V b Sᶜ F)
include k

theorem mul : Lattices (J + J) V (a + b) .univ fun l => E l * F l where
  base := add_nonneg h.base h.base
  nonneg := h.nonneg
  disjoint := h.disjoint
  depth := add_nonneg h.depth k.depth
  lo l := by
    rw [add_smul, add_add_add_comm, ideal_add (add_nonneg h.base (h.smul_nonneg l)) (add_nonneg h.base (k.smul_nonneg l))]
    exact (Apart.mul_le_mul_left Apart.ideal_right (h.lo l)).trans ((Lies.apart_compl (h.lies l) (k.lies l)).mul_le_mul_right (k.lo l))
  hi l := by
    rw [ideal_add h.base h.base]
    exact (Apart.mul_le_mul_left Apart.ideal_left (h.hi l)).trans (Apart.mul_le_mul_right Apart.ideal_left (k.hi l))
  lies _ := lies_univ _

theorem bundle_mul : bundle J E T * bundle J F T = bundle (J + J) (fun l => E l * F l) T := by
  have p := Lies.apart_compl (h.lies_bundle T) (k.lies_bundle T)
  have mono {A B} (a : Lies S A) (b : Lies Sᶜ B) (l : bundle J E T ≤ A) (l' : bundle J F T ≤ B) : bundle J E T * bundle J F T ≤ A * B :=
    ((Lies.apart_compl a (k.lies_bundle T)).mul_le_mul_left l).trans ((Lies.apart_compl a b).mul_le_mul_right l')
  refine eq_of_le (le_inf ?_ (Finset.le_inf fun l m => ?_)) ?_ ?_
  · rw [ideal_add h.base h.base]; exact mono (lies_ideal _) (lies_ideal _) inf_le_left inf_le_left
  · exact mono (h.lies l) (k.lies l) (inf_le_right.trans (inf_le m)) (inf_le_right.trans (inf_le m))
  · simp [sat_mul p, sat_eq_top (h.le_bundle T), sat_eq_top (k.le_bundle T)]
  · have e l : loss (J + J) (E l * F l) ⊤ = loss J (E l) ⊤ + loss J (F l) ⊤ := by
      simp [loss_top, height_mul (Lies.apart_compl (h.lies l) (k.lies l)), sat_eq_top (h.lo l), sat_eq_top (k.lo l)]; ring
    simp [height_mul p, sat_eq_top (h.le_bundle T), sat_eq_top (k.le_bundle T), h.height_eq, k.height_eq, (h.mul k).height_eq, e, sum_add_distrib]
    linarith

theorem le_loss_mul [Fintype ι] {p w e η : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (pos : 0 < η) (small : ∑ l, (b * ddeg (V l)) ^ 2 ≤ η ^ 2) (y : Bdl Y)
    (flat : ∀ X, On S X → rk (Y ⊓ X) ≤ rk Y * rk X + s) (low : ∀ X, Bdl X → w * rk X - e ≤ ht X + p * ∑ l, loss J (F l) X) :
    w * rk Y - e - 2 * η ≤ ht Y + p * ∑ l, (loss (J + J) (E l * F l) Y - rk Y * loss J (E l) ⊤ + a * ddeg (V l) * s) := by
  classical
  let A l := loss (J + J) (E l * F l) Y - rk Y * loss J (E l) ⊤ + a * ddeg (V l) * s
  obtain ⟨T, key⟩ := exists_thin (P := fun X : L.Sub Unit => Bdl X) (f := fun X => ht X - w * rk X) (g := fun l X => loss J (F l) X - A l)
    (m := -e - p * ∑ l, A l) p0 p1 (fun l X X' x x' le => by simpa using loss_rise k.base (k.smul_nonneg l) (k.lo l) (k.hi l) x x' le) pos
    (fun T X X' x x' => ⟨Bdl.sup x x', Bdl.inf x x', by
      have i := height_sup_add_inf (sheaf X ⊓ bundle J F T) (sheaf X' ⊓ bundle J F T)
      have u := height_anti (F := sheaf X ⊓ bundle J F T ⊔ sheaf X' ⊓ bundle J F T) (G := sheaf (X ⊔ X') ⊓ bundle J F T)
        (sup_le (inf_le_inf_right _ (sheaf_mono (Bdl.sup x x') le_sup_left)) (inf_le_inf_right _ (sheaf_mono (Bdl.sup x x') le_sup_right)))
        (by simp [sat_sheaf, x, x', sat_sheaf_le, sat_eq_top (k.le_bundle T)])
      rw [← inf_inf_distrib_right, ← sheaf_inf x x', k.height_inf T x, k.height_inf T x', k.height_inf T (Bdl.inf x x')] at i
      rw [k.height_inf T (Bdl.sup x x')] at u
      simp only [sum_sub_distrib]
      linarith [congrArg (· * (w + ddeg J)) (rk_sup_add_inf X X')]⟩)
    (fun X x => by rw [sum_sub_distrib (f := fun l => loss J (F l) X)]; linarith [low X x]) rk_le_one small
  have top : H0 ⊥ (bundle J F T) (w + ddeg J) ≤ e + p * ∑ l, A l + 2 * η - ∑ l ∈ T, A l := H0_le bot_le fun G _ l => by
    have i := height_anti (le_inf (le_sheaf_sat G) l) (by simp [sat_sheaf (isBundle_sat G)])
    have j := key _ (isBundle_sat G)
    rw [k.height_inf T (isBundle_sat G)] at i
    simp only [sum_sub_distrib, height_bot, Lax.map_bot, rk_bot] at j ⊢
    linarith
  have main := le_height_mul h.base (h.sum_nonneg T) (h.le_bundle T) inf_le_left (sat_eq_top (k.le_bundle T)) (h.lies_bundle T) (k.lies_bundle T) y flat
    (w + ddeg J)
  rw [h.bundle_mul T k, (h.mul k).height_inf T y, h.height_eq] at main
  simp only [A, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, map_add, map_sum, map_smul, smul_eq_mul] at top main ⊢
  linarith

end Lattices
end FiniteCoverTheory.Shadows.Products
