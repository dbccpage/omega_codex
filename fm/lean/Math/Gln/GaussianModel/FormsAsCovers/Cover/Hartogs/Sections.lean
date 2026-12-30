import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.FormulaSlices
import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.ThinCells

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter

variable {L : Lin} [World L] {R S : Set Site} {A C E K P X Y k : L.Sub Unit} {B e e' δ η ρ : ℝ}

def lack (B : ℝ) (X : L.Sub Unit) : ℝ := B * (1 - rk X) - ht X

theorem excess_sup_of_indep (i : Indep k X) (j : Indep k Y) : exc (k ⊔ X) (k ⊔ Y) = (1 - rk k) * exc X Y := by
  rw [exc, exc, ← sup_sup_distrib_left, j.rk_sup, Indep.rk_sup ((Apart k).sup i.symm j.symm).symm]; ring

variable (R K P) in
structure Beside : Prop where
  bdl : Bdl K
  on : On R K
  neutral : Neutral P
  off : On Rᶜ P

namespace Beside
variable (h : Beside R K P) (n : Neutral C) (o : On Rᶜ C) (l : C ≤ P)
include h n o l

theorem lack_le (y : Bdl Y) (le : C ⊔ K ⊓ P ≤ Y) : lack B Y ≤ (rk P - rk C) * h1 K ⊤ (-B) + B * (1 - rk (Y ⊔ P)) := by
  obtain ⟨s, r, d, z⟩ := Rules.layer (S := Rᶜ) ⟨n.1, h.neutral.1, l⟩ (isSubbundlePair_top h.bdl) o h.off (by simpa using h.on) (Class.top _)
  specialize z (-B) 0
  simp only [top_inf_eq, sup_eq_right.2 l, n.2, h.neutral.2, h0_neutral n h.neutral l, sub_zero, neg_zero, max_self, zero_mul, add_zero] at s r d z
  have a := (le_h0 s (Bdl.inf y h.neutral.1) (le_inf le (sup_le l inf_le_right)) inf_le_right (-B)).trans z
  have b := congr((rk P - rk C) * $(h0_sub_h1 K ⊤ (-B)))
  rw [lack]
  linarith [ht_inf_neutral y h.neutral, congr(B * $r), congr(B * $(rk_sup_add_inf Y P))]

theorem h1_le (p : 0 ≤ δ) : h1 ⊥ (C ⊔ K ⊓ P) δ ≤ h1 ⊥ K δ := by
  obtain ⟨s, r, d, z⟩ := Rules.layer (S := Rᶜ) ⟨n.1, h.neutral.1, l⟩ (isSubbundlePair_bot h.bdl) o h.off (Class.bot _) (by simpa using h.on)
  specialize z δ 0
  simp only [bot_inf_eq, sup_bot_eq, n.2, h.neutral.2, h0_neutral n h.neutral l, sub_zero, neg_zero, max_self, zero_mul, add_zero] at s r d z
  have a := mul_le_of_le_one_left (h1_nonneg (isSubbundlePair_bot h.bdl) δ) (show rk P - rk C ≤ 1 by linarith [rk_le_one P, rk_nonneg C])
  linarith [h1_subadd (isSubbundlePair_bot n.1) s δ, h1_le_ht (isSubbundlePair_bot n.1) p, n.2, congr((rk P - rk C) * $(h0_sub_h1 ⊥ K δ)), h0_sub_h1 C (C ⊔ K ⊓ P) δ, congr(δ * $r)]

end Beside

variable (R K P B) in
def Tight (e : ℝ) (X : L.Sub Unit) : Prop :=
  Bdl X ∧ ∃ C, (Neutral C ∧ On Rᶜ C ∧ C ≤ P) ∧ C ⊔ K ⊓ P ≤ X ∧ (rk P - rk C) * h1 K ⊤ (-B) ≤ lack B X + e

namespace Tight

theorem mono (t : Tight R K P B e X) (l : e ≤ e') : Tight R K P B e' X := ⟨t.1, t.2.imp fun _ h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩⟩

variable (h : Beside R K P)
include h

protected theorem inf (b : 0 ≤ B) : Tight R K P B e X → Tight R K P B e' A → Tight R K P B (e + (e' + B * (1 - rk (A ⊔ P)))) (X ⊓ A) := by
  rintro ⟨x, C, ⟨n, o, l⟩, le, t⟩ ⟨a, C', ⟨n', o', l'⟩, le', t'⟩
  refine ⟨Bdl.inf x a, C ⊓ C', ⟨Class.inf _ n n', Class.inf _ o o', inf_le_left.trans l⟩, by order, ?_⟩
  have u := h.lack_le (B := B) (Class.sup _ n n') (Class.sup _ o o') (sup_le l l') (Bdl.sup x a) (by order)
  simp only [lack] at *
  linarith [ht_sup_add_inf x a, congr(B * $(rk_sup_add_inf X A)), congr($(rk_sup_add_inf C C') * h1 K ⊤ (-B)),
    mul_le_mul_of_nonneg_left (rk_mono (sup_le_sup_right (le_sup_right : A ≤ X ⊔ A) P)) b]

theorem sections (b : 0 ≤ B) (p : 0 ≤ δ) : Tight R K P B e X → h0 ⊥ (X ⊓ P) δ ≤ h0 ⊥ X δ - δ * (1 - rk P) + ((δ + B) * (1 - rk (X ⊔ P)) + e + h1 ⊥ K δ) := by
  rintro ⟨x, C, ⟨n, o, l⟩, le, t⟩
  refine h0_le (isSubbundlePair_bot (Bdl.inf x h.neutral.1)) fun W w _ sub => ?_
  have y := Bdl.sup n.1 (Bdl.inf h.bdl h.neutral.1)
  have u := h.lack_le (B := B) n o l (Bdl.sup w y) le_sup_right
  have v := (le_h1 (isSubbundlePair_bot y) (Bdl.inf w y) bot_le inf_le_right δ).trans (h.h1_le n o l p)
  replace sub := sup_le sub (le_inf le (sup_le l inf_le_right))
  rw [sup_eq_right.2 (sub.trans inf_le_right)] at u
  have := le_h0 (isSubbundlePair_bot x) x bot_le le_rfl δ
  simp only [lack, ht_bot, rk_bot] at *
  linarith [ht_sup_add_inf w y, congr(δ * $(rk_sup_add_inf W (C ⊔ K ⊓ P))), congr((δ + B) * $(rk_sup_add_inf X P)),
    mul_le_mul_of_nonneg_left (rk_mono sub) (add_nonneg p b)]

omit h in
theorem of_sup (x : Bdl X) (n : Neutral C) (o : On Rᶜ C) (l : C ≤ P) (le : C ⊔ K ⊓ P ≤ X) (t : (rk P - rk C) * h1 K ⊤ (-B) ≤ lack B X + e) (h : Beside R K P)
    (nk : Neutral k) (ok : On Rᶜ k) (i : Indep k X) (iC : Indep k C) (iP : Indep k P) : Tight R K P B ((1 - rk k) * e) (k ⊔ X) := by
  refine ⟨Bdl.sup nk.1 x, C ⊔ k ⊓ P, ⟨Class.sup _ n (Class.inf _ nk h.neutral), Class.sup _ o (Class.inf _ ok h.off), sup_le l inf_le_right⟩, by order, ?_⟩
  have r := rk_sup_add_inf C (k ⊓ P)
  rw [show C ⊓ (k ⊓ P) = k ⊓ C by order, iC.rk_inf, iP.rk_inf] at r
  rw [lack, i.rk_sup, i.ht_sup nk.1 x, nk.2]
  rw [lack] at t
  linarith [mul_le_mul_of_nonneg_left t (sub_nonneg.2 (rk_le_one k)), congr($r * h1 K ⊤ (-B))]

end Tight

variable [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z}

theorem exists_sieve (h : Beside R K P) (b : 0 ≤ B) (pos : 0 < η) (A : Formula c Unit) (e0 : 0 ≤ e + B * e')
    (tight : ∀ᶠ x in c.generic, On S (A.second x) ∧ Tight R K P B e (A.second x) ∧ 1 - rk (A.second x ⊔ P) ≤ e') :
    ∃ X, c.Alg X ∧ On S X ∧ Tight R K P B ((e + B * e') / η) X ∧ (∀ᶠ x in c.generic, exc X (A.second x) ≤ η) ∧
      ∀ᶠ y : c.Point in c.generic, ∀ G, c.C G → η * exc G (y X) ≤ exc G (A.first y) := by
  by_contra no
  have key (m : ℕ) : ∃ X, c.Alg X ∧ On S X ∧ Tight R K P B (m * (e + B * e')) X ∧ m * η ≤ 1 - rk X ∧
      ∀ᶠ y : c.Point in c.generic, ∀ G, c.C G → exc G (y X) ≤ m * exc G (A.first y) := by
    induction m with
    | zero => exact ⟨⊤, Class.top _, Class.top _, ⟨Class.top _, P, ⟨h.neutral, h.off, le_rfl⟩, le_top, by simp [lack]⟩, by simp, by simp [exc]⟩
    | succ m ih =>
      obtain ⟨X, a, o, t, r, near⟩ := ih
      have few : m * η ≤ 1 := by linarith [rk_nonneg X]
      obtain ⟨s, eq⟩ := (Formula.right X a t.1).exists_excess_slices_eq A
      obtain le | lt := le_or_gt s η
      · refine (no ⟨X, a, o, t.mono ((le_div_iff₀ pos).2 (by nlinarith)), eq.mono fun _ e => e.2.trans_le le, near.mono fun y l G g => ?_⟩).elim
        nlinarith [l G g, exc_nonneg G (A.first y)]
      obtain ⟨x, ⟨-, eq : exc X _ = s⟩, ⟨o', t', onto⟩, val⟩ := (eq.and (tight.and A.excess_value_le)).exists
      have a' := (A.mem x).2.1
      refine ⟨_, Class.inf _ a a', Class.inf _ o o', (t.inf h b t').mono (by grw [onto]; push_cast; linarith), ?_, ?_⟩
      · rw [exc] at eq; push_cast; linarith [rk_sup_add_inf X (A.second x)]
      filter_upwards [near, val, c.eventually_dom a, c.eventually_dom a'] with y near val d d' G g
      grw [PHom.map_inf _ d d', excess_inf_le₂, near G g, val G g]; push_cast; linarith
  obtain ⟨m, lt⟩ := exists_lt_nsmul pos 1
  obtain ⟨X, -, -, -, r, -⟩ := key m
  rw [nsmul_eq_mul] at lt; linarith [rk_nonneg X]

theorem exists_sections (h : Beside R K P) (b : 0 ≤ B) (p : c.C P) (count : S.Countable) (sub : R ⊆ S) (oP : On S P) (δ0 : 0 < δ) (η0 : 0 < η) (e0 : 0 ≤ e)
    (E : Formula c Unit) (first : ∀ᶠ y in c.generic, On S (E.first y) ∧ h0 ⊥ (E.first y ⊓ P) δ ≤ h0 ⊥ (E.first y) δ - δ * (1 - rk P - ρ))
    (second : ∀ᶠ x in c.generic, On S (E.second x) ∧ 1 - rk (E.second x ⊔ P) ≤ e ∧
      ∃ C, (Neutral C ∧ On Rᶜ C ∧ C ≤ P) ∧ On S C ∧ C ⊔ K ⊓ P ≤ E.second x ∧ (rk P - rk C) * h1 K ⊤ (-B) ≤ lack B (E.second x) + e) :
    ∃ (T₁ T₂ : Set Site) (k₁ k₂ I : L.Sub Unit), IsCell c δ T₁ k₁ ∧ IsCell c δ T₂ k₂ ∧ Disjoint S T₁ ∧ Disjoint (S ∪ T₁) T₂ ∧ c.C I ∧
      δ * (1 - rk P) - ((δ + B) * (ρ + η) + (e + B * e) / η + h1 ⊥ K δ) ≤ δ * exc I P ∧ ∀ᶠ x : c.Point in c.generic,
        exc I (k₂ ⊔ (x k₁ ⊔ E.second x)) ≤ 2 * η * ((1 - rk k₂) * (1 - rk k₁)) ∧ (1 - rk k₂) * (1 - rk k₁) * exc I P ≤ exc I (k₂ ⊔ (x k₁ ⊔ P)) := by
  obtain ⟨T₁, k, c₁, d₁, cell, Γ⟩ := exists_cells c count δ0
  obtain ⟨n, often⟩ : ∃ n, ∃ᶠ y in c.generic, ∃ G, c.C G ∧ 1 - rk P - ρ ≤ exc G P ∧ exc G (k n ⊔ E.first y) ≤ η * η * (1 - rk (k n)) := by
    by_contra! no
    obtain ⟨y, no, o, l⟩ := ((eventually_countable_forall.2 no).and first).exists
    obtain ⟨G, g, r, near⟩ := Γ (E.mem y).1.1 o p oP
    obtain ⟨n, near⟩ := near _ (mul_pos η0 η0)
    exact (no n G g (le_of_mul_le_mul_left (by linarith) δ0)).not_ge near
  replace cell := cell n
  generalize k n = k₁ at *
  clear Γ
  have q := sub_pos.2 cell.lt
  have on₁ : ∀ᶠ x : c.Point in c.generic, On (S ∪ T₁) (x k₁ ⊔ E.second x) :=
    second.mono fun x o => Class.sup _ (On.mono (x.on cell.on) Set.subset_union_right) (On.mono o.1 Set.subset_union_left)
  obtain ⟨X, a, oX, t, share, near⟩ := exists_sieve (S := S ∪ T₁) (e := (1 - rk k₁) * e) (e' := (1 - rk k₁) * e) h b (mul_pos η0 q) (.sup (.left k₁ cell.alg cell.bdl) E)
    (by positivity) (by
      filter_upwards [second, on₁, c.eventually_dom cell.alg] with x ⟨o, onto, C, ⟨n, off, l⟩, oC, le, t⟩ on₁ d
      have i {Y : L.Sub Unit} (o : On S Y) : Indep (x k₁) Y := On.indep (x.on cell.on) o d₁.symm
      rw [← show rk (x k₁) = _ from x.emb.rk_eq d]
      refine ⟨on₁, .of_sup (E.mem x).2.2 n off l le t h (x.neutral _) (On.mono (x.on cell.on) (d₁.mono_left sub).subset_compl_left) (i o) (i oC) (i oP), ?_⟩
      change 1 - rk (x k₁ ⊔ E.second x ⊔ P) ≤ _
      rw [sup_assoc, (i (Class.sup _ o oP)).rk_sup, sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left onto (sub_nonneg.2 (rk_le_one _)))
  have onto : 1 - rk (X ⊔ P) ≤ ρ + η := by
    obtain ⟨y, ⟨G, g, big, small⟩, near, d, d'⟩ := (often.and_eventually (near.and ((c.eventually_dom a).and (c.eventually_dom (c.alg_of_const p))))).exists
    have l : exc G (y X) ≤ η := le_of_mul_le_mul_left (((near G g).trans small).trans_eq (by ring)) (mul_pos η0 q)
    have eq := y.emb.exc_apply_apply d d'
    rw [y.map_const p] at eq
    have := excess_triangle₄ G (y X) P
    rw [eq, exc.eq_1 X] at this; linarith
  obtain ⟨T₂, k, -, d₂, cell', Γ⟩ := exists_cells c (count.union c₁) δ0
  obtain ⟨I, i, r, follow⟩ := Γ a oX p (On.mono oP Set.subset_union_left)
  obtain ⟨n, follow⟩ := follow _ (mul_pos η0 q)
  refine ⟨T₁, T₂, k₁, k n, I, cell, cell' n, d₁, d₂, i, ?_, ?_⟩
  · have := t.sections h b δ0.le
    rw [show ((1 - rk k₁) * e + B * ((1 - rk k₁) * e)) / (η * (1 - rk k₁)) = (e + B * e) / η by field_simp] at this
    grw [onto] at this; linarith
  have q' := sub_pos.2 (cell' n).lt
  filter_upwards [share, on₁, c.eventually_dom cell.alg, c.eventually_dom (c.alg_of_const i), c.eventually_dom (c.alg_of_const p)] with x share o d dI dP
  constructor
  · have eq := excess_sup_of_indep (On.indep (cell' n).on oX d₂.symm) (On.indep (cell' n).on o d₂.symm)
    linarith [excess_triangle₄ I (k n ⊔ X) (k n ⊔ (x k₁ ⊔ E.second x)), mul_le_mul_of_nonneg_left (show exc X (x k₁ ⊔ E.second x) ≤ _ from share) q'.le]
  have eq := x.emb.exc_apply_apply dI (Class.sup _ d dP)
  rw [PHom.map_sup _ d dP, x.map_const i, x.map_const p] at eq
  grw [mul_assoc, cell.fair i p (On.mono oP d₁.subset_compl_right), ← eq]
  exact (cell' n).fair i (Class.sup _ (x.const _) p)
    (On.mono (Class.sup _ (On.mono (x.on cell.on) Set.subset_union_right) (On.mono oP Set.subset_union_left)) d₂.subset_compl_right)

end FormsAsCovers.Cover.Hartogs
