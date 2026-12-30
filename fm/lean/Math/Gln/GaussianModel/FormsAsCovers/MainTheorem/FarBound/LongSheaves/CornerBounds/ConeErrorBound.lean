import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.ClosedLatticeFamily
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.ConeLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.WordSpanning

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Finset
open Far.Cone hiding Chain coarse twists contracted
open Boxes (Surface Cross Sheet)
open Ser (C)
open scoped ENNReal NNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r k n w u p Λ : ℕ} {D₁ : S.Excess} {v R D : P → ℝ} {ξ : Fˣ} {σ δ : ℝ≥0}

theorem exists_level {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {Z : ℕ → Submodule R N} (mono : Monotone Z) (pos : 0 < p) :
    ∃ i < p, p * G (Z (i + 1)) (Z i) ≤ G (Z p) ⊥ := by
  obtain ⟨i, m, least⟩ := (range p).exists_min_image (fun i => G (Z (i + 1)) (Z i)) ⟨0, mem_range.2 pos⟩
  have sum (p) : ∑ i ∈ range p, G (Z (i + 1)) (Z i) ≤ G (Z p) ⊥ := by
    induction p with
    | zero => simp
    | succ p ih => grw [sum_range_succ_comm, ih, G.add_of_le (mono p.le_succ) bot_le]
  exact ⟨i, mem_range.1 m, by simpa using (card_nsmul_le_sum _ _ _ least).trans (sum p)⟩

theorem Twisted.Divides.gap_le {B : Boxes.Bundle S r D₁} {Z : Twisted B} (h : Z.Divides v) (unit : IsScalar S v ξ) (m : D ∈ S.cone) (t e : ℕ) :
    t * B.G (Z.row (D + (t + e) • v⁺)) (Z.row (D + t • v⁺)) ≤ e * B.G (Z.row (D + t • v⁺)) ⊥ := by
  have anti : Antitone fun t : ℕ => B.G (Z.row (D + (t + 1) • v⁺)) (Z.row (D + t • v⁺)) := antitone_nat_of_succ_le fun t => by
    refine (gauge_trans B.G (Z.congr.trans ((h (D + (t + 1) • v⁺) (add_mem m (nsmul_mem (S.sup_mem unit.2.1 (zero_mem _)) _))).trans (sup_comm ..).le))).trans ?_
    grw [B.G.mono_left (Z.congr.trans (Z.map_row unit (D + (t + 1) • v⁺) 1).ge : Z.row (D + (t + 1) • v⁺ + v) ≤ _), B.G.map_left]
    exact B.G.anti_right (Submodule.map_le_iff_le_comap.1 ((Z.map_row unit ..).trans_le (Z.mono (sub_nonneg.1 ((sub_nonneg.2 (le_posPart v)).trans_eq (by module))))))
  have low (t : ℕ) : t * B.G (Z.row (D + (t + 1) • v⁺)) (Z.row (D + t • v⁺)) ≤ B.G (Z.row (D + t • v⁺)) ⊥ := by
    induction t with
    | zero => simp
    | succ t ih =>
    refine (mul_le_mul' le_rfl (anti t.le_succ)).trans ?_
    grw [Nat.cast_succ, add_one_mul, ih, add_comm, B.G.add_of_le (Z.mono (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg v) t.le_succ))) bot_le]
  induction e with
  | zero => simp
  | succ e ih =>
  grw [B.G.triangle _ (Z.row (D + (t + e) • v⁺)), mul_add, ih, Nat.cast_succ, add_one_mul, add_comm]
  exact add_le_add le_rfl ((mul_le_mul' le_rfl (anti (t.le_add_right e))).trans (low t))

variable {f : P → ℝ} {X : Cross S f} {B : Sheet S r D₁}

def Twisted.move (Z : Twisted B.rows.bundle) (J) : Twisted (B.rows.move J).bundle := { Z with keeps D m s := Z.keeps D m (S.copy _ s) }

def TwistedSubquotient.move {A} (β : TwistedSubquotient B.rows.bundle A R k) (J) : TwistedSubquotient (B.rows.move J).bundle A R k := ⟨β.Y.move J, β.N.move J, β.le, β.top, β.kill, β.free⟩

namespace TwistedSubquotient
variable {A₀ : P → ℝ} {c : ℕ} (β : TwistedSubquotient B.rows.bundle A₀ R k) (fits : Fits R X A₀ v Λ c) (unit : IsScalar S v ξ) (divides : β.Y.Divides v)
  (size : length B.V (β.Y.row ((n * (w + 1) * Λ) • v⁺ + (k + r + (n + 1) * (w + 1)) • R⁺)) ⊥ ≤ σ)
include size

theorem size_le {t a : ℕ} (l : t ≤ n * (w + 1)) (m : a ≤ (n + 1) * (w + 1)) : length B.V (β.Y.row ((t * Λ) • v⁺ + (k + r + a) • R⁺)) ⊥ ≤ σ :=
  (Gauge.mono_left _ (β.Y.mono (add_le_add (nsmul_le_nsmul_left (posPart_nonneg v) (by gcongr)) (nsmul_le_nsmul_left (posPart_nonneg R) (by gcongr))))).trans size

include fits unit divides

theorem exists_spare (pos : 0 < p) (narrow : p * ((c + 1) * u) ≤ w + 1) (i : ℕ) : ∃ T ≤ w + 1, letI D := (i * (w + 1) * Λ) • v⁺ + (k + r + (i * (w + 1) + T)) • R⁺
    0 < i → i < n → p * length B.V (β.Y.row (D + u • X.A)) (β.Y.row D) ≤ 2 * σ := by
  have room : p * (c * u) ≤ w + 1 ∧ p * u ≤ w + 1 := by constructor <;> nlinarith only [narrow, (p * u).zero_le, (p * (c * u)).zero_le]
  obtain ⟨j, lt, level⟩ := exists_level (length B.V) (Z := fun j => β.Y.row ((i * (w + 1) * Λ) • v⁺ + (k + r + (i * (w + 1) + j * (c * u))) • R⁺))
    (fun _ _ _ => β.Y.mono (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg R) (by gcongr)))) pos
  have less {j} (l : j ≤ p) := (Nat.mul_le_mul_right _ l).trans room.1
  refine ⟨_, less lt.le, fun i0 early => ?_⟩
  replace early := Nat.mul_le_mul_right (w + 1) early.le
  have top {j} (l : j ≤ p) := β.size_le size early ((add_le_add early (less l)).trans (Nat.succ_mul ..).ge)
  rw [two_mul]
  refine (mul_le_mul' le_rfl (Gauge.triangle ..)).trans ((mul_add ..).trans_le (add_le_add ?_ (level.trans (top le_rfl))))
  have gap := divides.gap_le unit (fits.cone 0 (k + r + (i * (w + 1) + (j + 1) * (c * u)))) (i * (w + 1) * Λ) (u * Λ)
  replace gap : (i * (w + 1) * Λ : ℕ) * length B.V (β.Y.row ((i * (w + 1) * Λ) • v⁺ + (k + r + (i * (w + 1) + j * (c * u))) • R⁺ + u • X.A))
      (β.Y.row ((i * (w + 1) * Λ) • v⁺ + (k + r + (i * (w + 1) + (j + 1) * (c * u))) • R⁺)) ≤ _ :=
    (mul_le_mul' le_rfl (Gauge.mono _ (β.Y.mono (sub_nonneg.1 ((nsmul_nonneg (sub_nonneg.2 fits.ge) u).trans_eq (by module)))) β.Y.congr)).trans
      (gap.trans (mul_le_mul' le_rfl ((Gauge.mono_left _ β.Y.congr).trans (top (j := j + 1) lt))))
  have := fits.pos
  refine (ENNReal.mul_le_mul_iff_right (a := (i * (w + 1) * Λ : ℕ)) (by positivity) (ENNReal.natCast_ne_top _)).1 ((mul_left_comm ..).trans_le
    ((mul_le_mul' le_rfl gap).trans ((mul_assoc ..).ge.trans (mul_le_mul' ?_ le_rfl))))
  norm_cast; grw [← mul_assoc, room.2, ← Nat.le_mul_of_pos_left _ i0]

variable [h : Variable B.φ]

theorem exists_cone_error_bound (pos : 0 < n) (narrow : n * ((c + 1) * u) ≤ w + 1) : ∃ T : ℕ →o ℕ, ∀ ⦃Q⦄ (b : Blocks Q) ⦃A j δ⦄,
    letI Y (i : ℕ) := β.Y.piece R ((i * (w + 1) * Λ) • v⁺); letI N (i : ℕ) := β.N.piece R ((i * (w + 1) * Λ) • v⁺)
    (∀ i < n, length B.V (Y i) (Y 0 ⊔ N i) ≤ (δ : ℝ≥0)) → (∀ J, ∀ o ∈ (range j).powerset.insertNone, ∀ i < n,
      length B.V (Y i ⊓ word (length B.V) (B.φ.comp (moveHom J)) (Wide.rings b A o) (N i)) (N i) ≤ δ) → End.IsSlim A (3 * σ + n * δ) (n * σ) b j u (β.chain n w fits T).lat := by
  choose τ short gap using β.exists_spare fits unit divides size pos narrow
  let T : ℕ →o ℕ := ⟨fun i => i * (w + 1) + τ i, monotone_nat_of_le_succ fun i => by have := short i; rw [Nat.succ_mul]; omega⟩
  refine ⟨T, fun Q b A j δ spans pure => ?_⟩
  have hi : @Eq (Submodule B.V.R (Amb B.φ)) (β.chain n w fits T).lat.hi (graded B.φ fun i => β.Y.piece R ((i * (w + 1) * Λ) • v⁺)) :=
    (Far.Cone.Chain.hi_eq _).trans (congrArg _ (funext (β.chain_hi n w fits T)))
  have sum {Y Z : ℕ → Submodule B.V.R B.N} {x y : ℝ≥0∞} (zero : ∀ i ≥ n, Y i ≤ Z i) (first : length B.V (Y 0) (Z 0) ≤ x + y) (each : ∀ i < n, 0 < i → length B.V (Y i) (Z i) ≤ y) :
      length B.V (graded B.φ Y) (graded B.φ Z) ≤ x + n * y := (gauge_graded fun i l => Gauge.eq_zero _ (zero i l)).trans_le <|
    (sum_le_sum (g := fun i => (if i = 0 then x else 0) + y) fun i m => by cases i; exacts [first, le_add_left (each _ (mem_range.1 m) (by omega))]).trans (by simp [sum_add_distrib, pos])
  obtain ⟨E, first, row, none⟩ : ∃ E : ℕ → Submodule B.V.R B.N, @Eq (Submodule B.V.R (Amb B.φ)) ((β.chain n w fits T).lat.row 0) (graded B.φ E) ∧
      (∀ {i}, i < n → E i = β.Y.row ((i * (w + 1) * Λ) • v⁺ + (k + r + T i) • R⁺)) ∧ ∀ {i}, n ≤ i → E i = ⊥ :=
    ⟨(β.chain n w fits T).rows 0, rfl, fun {i} l => (ite_eq_left l).trans
      ((inf_eq_right.2 (β.Y.le_piece (k + r + T i) (by simp))).trans (congrArg β.Y.row (by simp))), fun l => ite_eq_right l.not_gt⟩
  obtain ⟨N, lo, cut, late⟩ : ∃ N : ℕ → Submodule B.V.R B.N, @Eq (Submodule B.V.R (Amb B.φ)) (β.chain n w fits T).lat.lo (graded B.φ N) ∧
      (∀ {i}, i < n → N i = β.N.piece R ((i * (w + 1) * Λ) • v⁺)) ∧ ∀ {i}, n ≤ i → N i = β.Y.piece R ((i * (w + 1) * Λ) • v⁺) :=
    ⟨(β.chain n w fits T).cut, rfl, fun l => ite_eq_left l, fun l => (ite_eq_right l.not_gt).trans (β.chain_hi ..)⟩
  have one : length B.V (graded B.φ E) ⊥ ≤ ↑(n * σ) := by
    have each (i) (l : i < n) := (congrArg (length B.V · ⊥) (row l)).trans_le 
      (β.size_le size (Nat.mul_le_mul_right _ l.le) ((add_le_add (Nat.mul_le_mul_right _ l.le) (short i)).trans (Nat.succ_mul ..).ge))
    exact (Gauge.anti_right (length B.V) (graded_le (φ := B.φ) (X := ⊥) (Z := ⊥) |>.2 (by simp))).trans
      ((sum (x := 0) (fun _ l => (none l).le) (le_add_left (each 0 pos)) fun i l _ => each i l).trans (zero_add _).le)
  have two : length B.V (times (induced B.φ) (C '' X.degrees.sec u) (graded B.φ E)) (graded B.φ E) ≤ ↑(3 * σ + n * δ) := by
    have each {i} (l : i < n) : times B.φ (X.degrees.sec u) (E i) ≤ β.Y.row ((i * (w + 1) * Λ) • v⁺ + (k + r + T i) • R⁺ + u • X.A) :=
      times_le.2 fun _ m _ k => β.Y.keeps _ (nsmul_mem X.mem u) m ⟨_, (row l).le k, rfl⟩
    rw [times_graded]
    refine (sum (x := σ) (y := 2 * σ / n) (fun _ l => ?_) (le_add_right ?_) fun i l z => ?_).trans ?_
    · simp [none l, times]
    · have := (Nat.le_mul_of_pos_left _ pos).trans narrow; have more := Nat.le_mul_of_pos_left (w + 1) pos
      refine (Gauge.mono (length B.V) ((each pos).trans (β.Y.mono ?_)) bot_le).trans
        (β.size_le size (t := u) (a := τ 0 + c * u) (by linarith only [this, more, (c * u).zero_le]) (by linarith only [this, more, short 0, u.zero_le]))
      grw [fits.ge, show T 0 = 0 * (w + 1) + τ 0 from rfl]; exact le_of_eq (by module)
    · exact (Gauge.mono (length B.V) (each l) (row l).ge).trans ((ENNReal.le_div_iff_mul_le (by simp [pos.ne']) (by simp)).2 ((mul_comm ..).trans_le (gap i z l)))
    rw [ENNReal.mul_div_cancel (by positivity) (by simp)]
    push_cast; exact le_add_right (le_of_eq (by ring))
  have three : letI Y := graded B.φ fun i => β.Y.piece R ((i * (w + 1) * Λ) • v⁺); length B.V Y (Y.map (induced B.φ (var F)) ⊔ graded B.φ N) ≤ ↑(3 * σ + n * δ) := by
    refine (Gauge.anti_right (length B.V) (?_ : graded B.φ ((fun i => if i = 0 then ⊥ else β.Y.piece R ((0 * (w + 1) * Λ) • v⁺)) ⊔ N) ≤ _)).trans <|
      (sum (x := σ) (y := δ) (fun _ l => le_sup_of_le_right (late l).ge) (le_add_right ?_) fun i l z => ?_).trans (by push_cast; gcongr; exact le_mul_of_one_le_left' (by simp))
    · refine graded_sup.trans_le (sup_le_sup_right (graded_le.2 ?_) _)
      rintro (_ | i) x m
      · rw [show x = 0 from m, map_zero]; exact zero_mem _
      exact ⟨into B.φ i x, into_mem (β.Y.piece_mono (nsmul_le_nsmul_left (posPart_nonneg v) (by simp)) m), by simpa using! var_into (φ := B.φ) (m := 1) (n := i) x⟩
    · exact (Gauge.anti_right (length B.V) (le_sup_of_le_right (cut pos).ge)).trans ((gauge_trans (length B.V) (β.spans fits.mem.2.1 (nsmul_mem (show v⁺ ∈ _ from S.sup_mem fits.mem.2.2 (zero_mem _)) _))).trans
        ((Gauge.anti_right _ bot_le).trans (β.size_le (a := 0) size (by simp) bot_le)))
    exact (Gauge.anti_right (length B.V) (sup_le_sup (ite_eq_right z.ne').ge (cut l).ge)).trans (spans i l)
  rw [← first] at one two; rw [← hi, ← lo] at three
  refine ⟨one, two, three, fun J o m => ?_⟩
  suffices length B.V ((graded B.φ fun i => β.Y.piece R ((i * (w + 1) * Λ) • v⁺)) ⊓
    word (length B.V) ((induced B.φ).comp (moveHom J)) ((Wide.rings b A o).map C.toRingHom) (graded B.φ N)) (graded B.φ N) ≤ ↑(3 * σ + n * δ) by rwa [← hi, ← lo] at this
  have eq : times ((induced B.φ).comp (moveHom J)) ((Wide.rings b A o).map C.toRingHom) (graded B.φ N) = graded B.φ (times B.φ (moveHom J '' Wide.rings b A o) <| N ·) := by
    rw [← times_graded]; simp only [times, Subring.coe_map, iSup_image]
    exact iSup_congr fun x => iSup_congr fun _ => congrArg (fun y => Submodule.map (induced B.φ y) _) (moveHom_C J x)
  rw [word, eq]
  refine (Gauge.triangle ..).trans <| add_le_of_nonpos_of_le ((Gauge.inf_inf ..).trans (add_nonpos (Gauge.eq_zero _ le_rfl).le (Gauge.closure_self ..).le)) ?_
  have each (i) (l : i < n) : length B.V (β.Y.piece R ((i * (w + 1) * Λ) • v⁺) ⊓ times B.φ (moveHom J '' Wide.rings b A o) (N i)) (N i) ≤ δ := by
    rw [cut l]; exact (Gauge.mono_left _ (inf_le_inf_left _ (iSup_image.trans_le (Gauge.le_closure ..)))).trans (pure J o m i l)
  rw [← graded_inf]
  refine (sum (x := 0) (y := δ) ?_ ?_ ?_).trans (by simp)
  exacts [fun _ l => inf_le_left.trans (late l).ge, le_add_left (each 0 pos), fun i l _ => each i l]

end FormsAsCovers.Summit.Far.Long.TwistedSubquotient
