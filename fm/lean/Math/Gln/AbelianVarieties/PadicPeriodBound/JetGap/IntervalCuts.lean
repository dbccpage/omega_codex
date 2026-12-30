import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Ground

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
namespace Gq
variable {ι : Type}
def pz (E : ι → Prop) : Matrix ι ι ℤ := .of fun a b => if a = b ∧ E a then (1 : ℤ) else 0
theorem prj_eq (E : ι → Prop) : prj E = intCastMatrix₂ ℚ (pz E) := rfl
theorem coordProjection_apply (E : ι → Prop) (a b) : pz E a b = if a = b then (if E a then 1 else 0) else 0 := by
  by_cases h : a = b <;> by_cases h' : E a <;> simp [pz, h, h'] <;> simp_all
variable [Fintype ι]
theorem coordProjection_mul_apply (E : ι → Prop) (t : Matrix ι ι ℤ) (a b) : (pz E * t) a b = if E a then t a b else 0 := by
  simp [Matrix.mul_apply, coordProjection_apply]
theorem mul_coordProjection_apply (E : ι → Prop) (t : Matrix ι ι ℤ) (a b) : (t * pz E) a b = if E b then t a b else 0 := by
  simp [Matrix.mul_apply, coordProjection_apply]
theorem coordProjection_mul_coordProjection {E E' E'' : ι → Prop} (h : ∀ a, E'' a ↔ E a ∧ E' a) : pz E * pz E' = pz E'' := by
  ext a b
  rw [coordProjection_mul_apply, coordProjection_apply, coordProjection_apply]
  by_cases e : E a <;> by_cases e' : E' a <;> simp [h, e, e']

variable {A : Arith} {q : Nat.Primes} {d : ℕ} [DecidableEq ι] [Nonempty ι] (w : Wn A q d ι)
theorem mp_bot (t) : w.mp t ⊥ = ⊥ := (w.le_ker t ⊥).1 bot_le
theorem mp_zero (x) : w.mp 0 x = ⊥ := by simpa using w.mp_pow 0 x
variable {w}
theorem kill {y : w.T} {p s s' : Matrix ι ι ℤ} (u) (h : y ≤ w.ker p) (e : s' = s + u * p) : w.mp s' y ≤ w.mp s y := by
  rw [e]
  refine (w.mp_add _ _ _).trans (sup_le le_rfl ?_)
  rw [w.mp_mul, (w.le_ker _ _).1 h, mp_bot]
  exact bot_le
theorem ker_of {y : w.T} {p s t : Matrix ι ι ℤ} (u) (h : y ≤ w.ker p) (e : s * t = u * p) : w.mp t y ≤ w.ker s := by
  rw [w.le_ker, ← w.mp_mul]
  exact le_bot_iff.1 ((kill u h (e.trans (zero_add _).symm)).trans (mp_zero w y).le)
theorem ker_anti {E E' : ι → Prop} (h : ∀ a, E' a → E a) : w.ker (pz E) ≤ w.ker (pz E') := by
  have := ker_of (w := w) (t := 1) (s := pz E') (pz E') (le_refl (w.ker (pz E)))
    ((mul_one _).trans (coordProjection_mul_coordProjection fun a => ⟨fun e => ⟨e, h a e⟩, And.left⟩).symm)
  rwa [w.mp_one] at this
theorem img_ker {E E' : ι → Prop} (h : ∀ a, E a → ¬E' a) (x) : w.mp (pz E) x ≤ w.ker (pz E') := by
  rw [w.le_ker, ← w.mp_mul, coordProjection_mul_coordProjection (E'' := fun _ => False) fun a => ⟨False.elim, fun e => h a e.2 e.1⟩,
    show pz (fun _ : ι => False) = 0 by ext; simp [pz], mp_zero]
theorem ker_inf {E E' E'' : ι → Prop} (h : ∀ a, E'' a → E a ∨ E' a) : w.ker (pz E) ⊓ w.ker (pz E') ≤ w.ker (pz E'') := by
  rw [w.le_ker]
  refine le_bot_iff.1 ((kill (s := pz E'' * pz E) (pz fun a => E'' a ∧ ¬E a) inf_le_right ?_).trans
    ((kill (s := 0) (pz E'') inf_le_left (zero_add _).symm).trans (mp_zero w _).le))
  ext a b
  have := h a
  simp only [Matrix.add_apply, coordProjection_mul_apply, coordProjection_apply]
  clear h
  rcases eq_or_ne a b with rfl | n
  · by_cases e : E a <;> by_cases e' : E' a <;> by_cases e'' : E'' a <;> simp_all
  · simp [n]
theorem ker_all {E : ι → Prop} (h : ∀ a, E a) : w.ker (pz E) = ⊥ := by
  have : pz E = 1 := by ext a b; simp [coordProjection_apply, h, one_apply]
  have k := (w.le_ker (pz E) _).1 le_rfl
  rwa [this, w.mp_one, ← this] at k
theorem val_sup {E : ι → Prop} {x : w.T} (y) (h : x ≤ w.ker (pz E)) :
    val (x ⊔ w.mp (pz E) y) = val x + val (w.mp (pz E) y) := by
  have : x ⊓ w.mp (pz E) y = ⊥ := le_bot_iff.1 ((inf_le_inf h (img_ker (E' := fun a => ¬E a) (fun _ e n => n e) y)).trans
    ((ker_inf (E'' := fun _ => True) fun a _ => _root_.em _).trans (ker_all fun _ => trivial).le))
  have m := ValLat.modular x (w.mp (pz E) y)
  rwa [this, RkLat.val_bot, add_zero] at m

variable (w)
def cutW (E : ι → Prop) : LengthPreservingMonotoneMap w.T w.T :=
  have hv : ∀ x, val (x ⊓ w.ker (pz E) ⊔ w.mp (pz E) x) = val x := fun x => by
    rw [val_sup _ inf_le_right, add_comm, w.rank]
  ⟨⟨fun x => x ⊓ w.ker (pz E) ⊔ w.mp (pz E) x, fun _ _ l => sup_le_sup (inf_le_inf_right _ l) ((w.mp _).monotone l)⟩, hv,
    RkLat.eq_top_of_val (hv ⊤).ge⟩
def intervalCuts (E : ℕ → ι → Prop) : ℕ → LengthPreservingMonotoneMap w.T w.T
  | 0 => ⟨OrderHom.id, fun _ => rfl, rfl⟩
  | k + 1 => (intervalCuts E k).comp (cutW w (E k))
def pc (g : ι → ℕ) (b : ℕ) (x : w.T) : w.T := w.mp (pz fun a => g a = b) (x ⊓ w.ker (pz fun a => g a < b))
variable {w} {g : ι → ℕ}
theorem intervalCut_le (b : ℕ) : ∀ (k : ℕ) (x : w.T),
    w.mp (pz fun a => g a = b) (x ⊓ w.ker (pz fun a => ¬(g a / 2 ^ k = b / 2 ^ k ∧ b ≤ g a))) ≤
      (intervalCuts w (fun i a => g a / 2 ^ i % 2 = 0) k).f x
  | 0, x => by
    refine (kill (s := 1) (-1) inf_le_right ?_).trans ((w.mp_one _).le.trans inf_le_left)
    ext a c
    simp only [neg_mul, one_mul, Matrix.add_apply, Matrix.neg_apply, coordProjection_apply, one_apply]
    rcases eq_or_ne a c with rfl | n
    · by_cases e : g a = b <;> simp [e]
    · simp [n]
  | k + 1, x => by
    refine le_trans ?_ (intervalCut_le b k ((cutW w fun a => g a / 2 ^ k % 2 = 0).f x))
    simp only [pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases e : b / 2 ^ k % 2 = 0
    · rw [← coordProjection_mul_coordProjection (E := fun a => g a = b) (E' := fun a => g a / 2 ^ k % 2 = 0) (E'' := fun a => g a = b)
        fun a => ⟨fun h => ⟨h, h ▸ e⟩, And.left⟩, w.mp_mul, coordProjection_mul_coordProjection (E'' := fun a => g a = b) fun a => ⟨fun h => ⟨h, h ▸ e⟩, And.left⟩]
      refine (w.mp _).monotone (le_inf (((w.mp _).monotone inf_le_left).trans le_sup_right)
        (ker_of (pz fun a => ¬(g a / 2 ^ k = b / 2 ^ k ∧ b ≤ g a) ∧ g a / 2 ^ k % 2 = 0) inf_le_right ?_))
      exact (coordProjection_mul_coordProjection fun _ => Iff.rfl).trans (coordProjection_mul_coordProjection fun a => ⟨fun h => ⟨h, fun n => h.1 ⟨by omega, n.2⟩⟩, And.left⟩).symm
    · refine (w.mp _).monotone (le_inf ((inf_le_inf_left _ (ker_anti fun a h n => ?_)).trans le_sup_left)
        (inf_le_right.trans (ker_anti fun a h n => h ⟨?_, n.2⟩))) <;>
      · have := Nat.div_le_div_right (c := 2 ^ k) n.2
        omega
theorem piece_le_intervalCuts_binary_digits {k : ℕ} (h : ∀ a, g a < 2 ^ k) (b) (x : w.T) : pc w g b x ≤ (intervalCuts w (fun i a => g a / 2 ^ i % 2 = 0) k).f x :=
  le_trans ((w.mp _).monotone (inf_le_inf_left _ (ker_anti fun a n => by
    by_contra l
    rw [not_lt] at l
    exact n ⟨by rw [Nat.div_eq_of_lt (h a), Nat.div_eq_of_lt (l.trans_lt (h a))], l⟩))) (intervalCut_le b k x)
theorem val_le_val_sup_pieces_add (x : w.T) : ∀ n, val x ≤ val ((Finset.range n).sup fun b => pc w g b x) + val (x ⊓ w.ker (pz fun a => g a < n))
  | 0 => by
    have : x ≤ w.ker (pz fun a => g a < 0) := by
      rw [w.le_ker, show pz (fun a => g a < 0) = 0 by ext; simp [pz], mp_zero]
    rw [inf_eq_left.2 this]
    exact le_add_of_nonneg_left (RkLat.val_nonneg _)
  | n + 1 => by
    have a := val_le_val_sup_pieces_add x n
    have r := w.rank (pz fun a => g a = n) (x ⊓ w.ker (pz fun a => g a < n))
    have m := ValLat.val_mono (inf_le_inf_left x (ker_inf (w := w) (E := fun a => g a < n) (E' := fun a => g a = n)
      (E'' := fun a => g a < n + 1) fun a h => by omega))
    rw [Finset.range_add_one, Finset.sup_insert, sup_comm]
    rw [inf_assoc] at r
    have s := val_sup (E := fun a => g a = n) (x := (Finset.range n).sup fun b => pc w g b x) (x ⊓ w.ker (pz fun a => g a < n))
      (Finset.sup_le fun b hb => img_ker (fun a e n => by have := Finset.mem_range.1 hb; omega) _)
    change val (_ ⊔ pc w g n x) = _ at s
    linarith
theorem map_diagonalBlock_piece_le {t t₀ : Matrix ι ι ℤ} (h : ∀ a c, (g a < g c → t a c = 0) ∧ t₀ a c = if g a = g c then t a c else 0) (b) (x : w.T) :
    w.mp t₀ (pc w g b x) ≤ pc w g b (w.mp t x) := by
  rw [pc, ← w.mp_mul]
  refine (kill (s := pz (fun a => g a = b) * t) (-(pz (fun a => g a = b) * t)) inf_le_right ?_).trans ?_
  · ext a c
    have := (h a c).1
    simp only [Matrix.add_apply, mul_coordProjection_apply, coordProjection_mul_apply, Matrix.neg_apply, (h a c).2]
    split_ifs <;> first | omega | simp | (rw [this (by omega)]; simp)
  · rw [w.mp_mul]
    refine (w.mp _).monotone (le_inf ((w.mp _).monotone inf_le_left) (ker_of (pz (fun a => g a < b) * t) inf_le_right ?_))
    ext a c
    have := (h a c).1
    simp only [mul_coordProjection_apply, coordProjection_mul_apply]
    split_ifs <;> first | rfl | exact this (by omega)
theorem mp_sum {J : Type} (s : Finset J) (t : J → Matrix ι ι ℤ) {x z : w.T} (h : ∀ i, w.mp (t i) x ≤ z) : w.mp (∑ i ∈ s, t i) x ≤ z :=
  Finset.sum_induction t (fun u => w.mp u x ≤ z) (fun _ _ a b => (w.mp_add _ _ _).trans (sup_le a b))
    ((mp_zero w x).le.trans bot_le) fun i _ => h i
theorem piece_le_of_split {ν : Type} [Fintype ν] {c : ι → ν} {g' : ι → ℕ} (h : ∀ a a', c a = c a' → (g a ≤ g a' ↔ g' a ≤ g' a')) {x z : w.T}
    (s : ∀ i, w.mp (pz fun a => c a = i) x ≤ x) (l : ∀ b, pc w g' b x ≤ z) (b) : pc w g b x ≤ z := by
  have e : (pz fun a => g a = b) = ∑ i, pz fun a => g a = b ∧ c a = i := by
    ext a a'
    simp only [Matrix.sum_apply, coordProjection_apply]
    rcases eq_or_ne a a' with rfl | n
    · by_cases e : g a = b <;> simp [e]
    · simp [n]
  rw [pc, e]
  refine mp_sum _ _ fun i => ?_
  by_cases o : ∃ a, g a = b ∧ c a = i
  · obtain ⟨a₀, rfl, rfl⟩ := o
    rw [← coordProjection_mul_coordProjection (E := fun a => g' a = g' a₀) (E' := fun a => c a = c a₀) fun a => and_congr_left fun e => by
      have := h a a₀ e; have := h a₀ a e.symm; omega, w.mp_mul]
    refine le_trans ((w.mp _).monotone (le_inf (((w.mp _).monotone inf_le_left).trans (s _))
      (ker_of (pz fun a => g' a < g' a₀ ∧ c a = c a₀) inf_le_right ?_))) (l (g' a₀))
    exact (coordProjection_mul_coordProjection fun _ => Iff.rfl).trans (coordProjection_mul_coordProjection fun a => ⟨fun e => ⟨e, by have := h a₀ a e.2.symm; omega⟩, And.left⟩).symm
  · rw [show pz (fun a => g a = b ∧ c a = i) = 0 by
      ext a a'; rw [coordProjection_apply, if_neg fun e => o ⟨a, e⟩]; simp, mp_zero]
    exact bot_le
theorem tri_cuts {ν : Type} [Fintype ν] {c : ι → ν} {g' : ι → ℕ} (h : ∀ a a', c a = c a' → (g a ≤ g a' ↔ g' a ≤ g' a'))
    {k k' : ℕ} (hk : ∀ a, g a < 2 ^ k) (hk' : ∀ a, g' a < 2 ^ k') {t t₀ : Matrix ι ι ℤ}
    (ht : ∀ a c, (g a < g c → t a c = 0) ∧ t₀ a c = if g a = g c then t a c else 0) {x : w.T}
    (s : ∀ i, w.mp (pz fun a => c a = i) x ≤ x) : w.mp t₀ ((intervalCuts w (fun i a => g' a / 2 ^ i % 2 = 0) k').f x) ≤
      (intervalCuts w (fun i a => g a / 2 ^ i % 2 = 0) k).f (w.mp t x) := by
  have v := val_le_val_sup_pieces_add (g := g) x (2 ^ k)
  rw [ker_all hk, inf_bot_eq, RkLat.val_bot, add_zero] at v
  rw [← ValLat.eq_of_le_of_val_le (Finset.sup_le fun b _ => piece_le_of_split h s (fun b => piece_le_intervalCuts_binary_digits hk' b x) b) ((LengthPreservingMonotoneMap.hv _ _).le.trans v)]
  exact Finset.sup_induction (p := fun y => w.mp t₀ y ≤ _) ((mp_bot w _).le.trans bot_le)
    (fun _ a _ b => (w.mp_sup _ _ _).le.trans (sup_le a b)) fun b _ => (map_diagonalBlock_piece_le ht b x).trans (piece_le_intervalCuts_binary_digits hk b _)

def tc (q : Nat.Primes) (E : ℕ → ι → Prop) : ℕ → A.M.Sub ι → ℝ
  | 0, _ => 0
  | k + 1, S => A.tauAt q (pz (E k)) S + tc q E k (cut (E k) S)
theorem dist_cut_le_torsion (dg : Degree A) (E : ι → Prop) {S : A.M.Sub ι} (h : A.Word S) :
    ValLat.d1 (w.red.f fun _ => cut E S) ((cutW w E).f (w.red.f fun _ => S)) ≤ 2 * (A.tauAt q (pz E) S / (d * card ι)) := by
  obtain ⟨a, b⟩ := w.red_map (pz E) S
  replace b := b (Arith.tauAtE_ne_top q (dg.summable _ _ h))
  have k : (w.red.f fun _ => kerQ (prj E) S) ≤ w.ker (pz E) := by
    rw [w.le_ker]
    refine le_bot_iff.1 ((w.red_map _ _).1.trans (le_trans (w.red.f.monotone fun _ => ?_) (Ov.valuedMap_bot w.red).le))
    exact Sub.map_le_iff_le_comap.2 inf_le_right
  have l₁ : (w.red.f fun _ => kerQ (prj E) S) ⊔ w.mp (pz E) (w.red.f fun _ => S) ≤ w.red.f fun _ => cut E S :=
    sup_le (w.red.f.monotone fun _ => le_sup_left) (a.trans (w.red.f.monotone fun _ => le_sup_right))
  have l₂ : (w.red.f fun _ => kerQ (prj E) S) ⊔ w.mp (pz E) (w.red.f fun _ => S) ≤ (cutW w E).f (w.red.f fun _ => S) :=
    sup_le_sup_right (le_inf (w.red.f.monotone fun _ => inf_le_left) k) _
  refine (ValLat.d1_triangle _ _ _).trans ((add_le_add ((ValLat.d1_comm _ _).trans (ValLat.d1_of_le l₁)).le
    (ValLat.d1_of_le l₂).le).trans ?_)
  have hv : ∀ S : A.M.Sub ι, val (w.red.f fun _ => S) = (card ι : ℝ)⁻¹ * lg S := fun S => (w.red.hv _).trans (val_eq_inv_card_mul_length _)
  rw [val_sup _ k, LengthPreservingMonotoneMap.hv, hv, hv, hv, length_cut₂, length_eq_map_add_ker (prj E) S, mul_add]
  rw [hv] at b
  change _ * lg (S.map (prj E) : A.M.Sub ι) ≤ _ at b
  linarith
theorem dist_intervalCuts_le (dg : Degree A) (E : ℕ → ι → Prop) : ∀ (k) {S : A.M.Sub ι}, A.Word S →
    ValLat.d1 (w.red.f fun _ => cuts E k S) ((intervalCuts w E k).f (w.red.f fun _ => S)) ≤ 2 * (tc q E k S / (d * card ι))
  | 0, _, _ => (ValLat.d1_self _).le.trans (by simp [tc])
  | k + 1, S, h => by
    rw [tc, add_div, mul_add, add_comm (2 * _)]
    exact (ValLat.d1_triangle _ _ _).trans (add_le_add (dist_intervalCuts_le dg E k (cut_word h))
      ((ValLat.d1_map_le (intervalCuts w E k).f.monotone (intervalCuts w E k).hv _ _).trans (dist_cut_le_torsion dg _ h)))

end Gq
end PeriodBoundJetGap
