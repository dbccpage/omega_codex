import Gln.GaussianModel.Varieties.Pascal.Diagonal
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Line.DiagonalMultiples

noncomputable section
namespace Arakelov.Places
open GaussianFoundations Filter Finset Matrix RankTwoForms.Planes GaussianVarieties.Pascal
open RankTwoForms.Integers.Pascal.Intrinsic hiding step_eq_ker rk_step dist_step step_anti
open RankTwoForms.Integers.Pascal.Matching (coeffs triangle mem_triangle card_triangle independent_mon coeff_mon)
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open scoped Polynomial Kronecker

def head {α : Type*} [Lattice α] (X : Option Qbar → ℕ → α) (w : ℕ) (o : Option Qbar) (k : ℕ) : α := X o k ⊓ X none w

structure Ideals {α : Type*} [Lattice α] [OrderBot α] (X Y : Option Qbar → ℕ → α) (n : ℕ) (E : ℕ → ℕ → α) : Prop where
  mono (a) {w w'} : w ≤ w' → w' ≤ n → E a w ≤ E a w'
  inf_le (a) : X none a ⊓ E a n ≤ ⊥
  divide (o a c) {w} : w ≤ n → X o a ⊓ (X none (w - (c + 4)) ⊓ Y none c) ≤
    Y o (o.elim (a + (c + 6)) fun _ => a - (c + 6)) ⊓ X none (c + 6) ⊔ E (c + 6) n ⊓ GaussianVarieties.Pascal.diagonal (head X w) (head Y w) w c
  diagonal_le (c) : GaussianVarieties.Pascal.diagonal X Y n c ≤ E c n
  low (a) {w} : w + 2 ≤ n → E a w ≤ stair X Y none none (w + 2)
  order (a b) {w} : w + 2 ≤ n → E a (n - 1) ≤ E a (w + 2) ⊔ stair X Y (some b) (some b) w

def multiples (d a w : ℕ) : Submodule Qbar Qbar[X][X] := terms 1 0 0 fun x y => a * d ≤ x ∧ x + y < w * d

theorem terms_le_terms {r m b r' m' b' : Qbar} {Γ Γ' : ℕ → ℕ → Prop} (h : ∀ i j k l, Γ i j → k + l ≤ i + j → Γ' k l) : terms r m b Γ ≤ terms r' m' b' Γ' :=
  terms_le fun i j g => mem_terms.2 fun k l n => h i j k l g (mem_terms.1 (mon_mem_terms i j) k l n).2.1

theorem ideals_multiples {B : Submodule Qbar Qbar[X][X]} {d n : ℕ} (pos : 0 < d) (box : blocks d 0 0 0 (· < n ∧ · < n) ≤ B) :
    Ideals (fst (.id Qbar) B d) (snd (.id Qbar) B d) n (multiples d) := by
  have lo a w (b : Qbar) : (blocks d 1 0 b fun i j => a ≤ i ∧ i + j + 2 ≤ w) ≤ multiples d a w :=
    le_trans (b := blocks d (1 : Qbar) 0 0 fun i j => a ≤ i ∧ i + j + 2 ≤ w) (blocks_le (by grind)) <| terms_le fun x y h =>
      mon_mem ⟨(Nat.le_div_iff_mul_le pos).1 h.1, by nlinarith [h.2, Nat.lt_mul_div_succ x pos, Nat.lt_mul_div_succ y pos]⟩
  have hi a w (b : Qbar) : multiples d a w ≤ blocks d 1 0 b fun i j => a ≤ i ∧ i + j < w :=
    le_trans (b := blocks d (1 : Qbar) 0 0 fun i j => a ≤ i ∧ i + j < w) (terms_le fun x y h =>
      mon_mem ⟨(Nat.le_div_iff_mul_le pos).2 h.1, Nat.div_add_div_le_add_div.trans_lt ((Nat.div_lt_iff_lt_mul pos).2 h.2)⟩) (blocks_le (by grind))
  refine ⟨fun a w w' l _ => terms_le fun x y h => mon_mem ⟨h.1, h.2.trans_le (by gcongr)⟩, fun a => ?_, fun o a c w l => ?_, fun c => ?_, fun a w l => ?_, fun a b w l => ?_⟩
  · have low : fst (.id Qbar) B d none a ≤ blocks d (1 : Qbar) 0 1 fun i _ => i < a := inf_le_right.trans (blocks_le (by grind [Has, RingHom.id_apply]))
    exact (inf_le_inf low (hi ..)).trans (blocks_inf.le.trans (blocks_cover (by omega)))
  · have p : fst (.id Qbar) B d o a ≤ blocks d (0 : Qbar) (o.getD 0) (o.getD 0) fun i _ => Has o a i :=
      inf_le_right.trans (by cases o <;> exact blocks_le (by simp only [Has, Option.getD, Option.elim, RingHom.id_apply, zero_mul, one_mul, zero_add, add_zero]; grind))
    have q : fst (.id Qbar) B d none (w - (c + 4)) ⊓ snd (.id Qbar) B d none c ≤ blocks d (0 : Qbar) (o.getD 0) (o.getD 0) (· + c + 4 < w ∧ · < c) :=
      (fst_inf_snd ..).trans (blocks_le (by grind [Has, RingHom.id_apply]))
    refine (inf_le_inf p q).trans (blocks_inf.le.trans ?_)
    refine le_trans (b := blocks d (1 : Qbar) 0 (o.getD 0) fun i j => i + j + 4 ≤ w ∧ o.elim (i + j < a + c) fun _ => a ≤ i + j + 1)
      (by cases o <;> exact blocks_le (by simp only [Has, Option.getD, Option.elim, RingHom.id_apply, zero_mul, one_mul, zero_add, add_zero]; grind)) (blocks_cover fun i j h => ?_)
    by_cases c + 6 ≤ i
    · refine le_sup_of_le_right (le_inf ((lo _ _ (o.getD 0)).trans' (blocks_le (by grind))) ?_)
      refine ((le_diagonal (d := d) (n := w) (c := c) le_rfl (o.getD 0)).trans' (blocks_le (by grind))).trans ?_
      have sub : blocks d (0 : Qbar) 0 0 (· < w ∧ · < w) ≤ B := box.trans' (blocks_le (by grind))
      exact diagonal_rel (I := Unit) (X := fun _ => _) (Y := fun _ => _) w c (fun x y => x () ≤ y) le_rfl sup_le_sup inf_le_inf fun o k _ =>
        ⟨le_inf (inf_le_inf_right _ sub) (inf_le_of_left_le (le_inf sub (blocks_le (by grind [Has, RingHom.id_apply])))),
          le_inf (inf_le_inf_right _ sub) (inf_le_of_left_le (le_inf sub (blocks_le (by grind [Has, RingHom.id_apply]))))⟩
    cases o <;> simp only [Option.elim] at h <;>
      exact le_sup_of_le_left (le_inf (le_inf (le_trans (blocks_le (by grind [Has, RingHom.id_apply])) box) (blocks_le (by grind [Has, RingHom.id_apply])))
        (le_inf (le_trans (blocks_le (by grind [Has, RingHom.id_apply])) box) (blocks_le (by grind [Has, RingHom.id_apply]))))
  · refine Finset.sup_le fun w m f ⟨⟨p, q⟩, s⟩ => mem_terms.2 fun i j h => ⟨(Nat.le_div_iff_mul_le pos).1 ?_, ?_⟩
    · obtain ⟨k, l, t, y, x, z, e⟩ := exists_terms zero_ne_one h
      have := Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (c := d) e)
      have := mem_terms.1 (total_le p) _ _ z
      have := mem_terms.1 (order_le (r := 1) (m := 0) (by simp) q) _ _ y
      have := mem_terms.1 (order_le (r := 1) (m := 0) (by simp) s) _ _ x
      beta_reduce at *; omega
    refine mem_terms (Γ := fun i j => i + j < n * d) |>.1 (Finset.sup_le (a := terms (1 : Qbar) 0 0 _) (fun k m' => (fst_inf_snd ..).trans (terms_le_terms fun x y _ _ h l => ?_)) p) i j h
    have : k + (w + 4 - k) ≤ n := by grind
    simp only [Has, Nat.div_lt_iff_lt_mul pos] at h
    nlinarith
  · exact (hi a w 0).trans ((le_total (r := 1) (m := 0) (b := 0) box l).trans' (blocks_le (by grind)))
  · refine (hi _ _ b).trans (blocks_cover fun i j h => ?_)
    by_cases i + j ≤ w
    · exact le_sup_of_le_left ((lo _ _ b).trans' (blocks_le (by grind)))
    · exact le_sup_of_le_right ((le_order (r := 1) (m := 0) box (by simp)).trans' (blocks_le (by grind [RingHom.id_apply])))

theorem coeffs_poly (N) (c : Fin N × Fin N → Qbar) : coeffs N N (poly N c) = c := by
  ext u
  have := term_poly N (0 : Qbar) 0 c u.1 u.2
  simpa [term, Fintype.sum_prod_type, Fin.val_inj] using this

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {M : Width τ} [M.Linear] (F G : Frame W M) {n : ℕ}

theorem exists_ideals (dis : Disjoint F.sites G.sites) (n0 : (0 : ℝ) < n) :
    ∃ E, Ideals (grid (step F.toActs) n) (grid (step G.toActs) n) n E ∧ ∀ a, ∀ w ≤ n, rk (E a w) = ((w - a : ℕ) / n) ^ 2 / 2 := by
  let X := grid (step F.toActs) n; let Y := grid (step G.toActs) n
  obtain ⟨H, prod⟩ := exists_product F G dis
  obtain ⟨d, r, fit⟩ : ∃ d, M.Ratio d (n : ℝ)⁻¹ ∧ ∀ i, n * d i ≤ M i :=
    ⟨_, M.ratio_len (by positivity), fun i => mod_cast (le_inv_mul_iff₀ n0).1 (Nat.floor_le (a := (n : ℝ)⁻¹ * M i) (by positivity))⟩
  have pos : ∀ᶠ i in τ.𝒰, 0 < d i := (r.eventually_const_lt (inv_pos.2 n0)).mono fun i h => Nat.pos_of_ne_zero fun e => by simp [e] at h
  have times (k : ℕ) : M.Ratio (k * d ·) (k / n) := by simpa [Width.Ratio, div_eq_mul_inv, mul_assoc] using r.const_mul (k : ℝ)
  let B i := LinearMap.range (poly (K := Qbar) (M i))
  let P (Y : τ → Submodule Qbar Qbar[X][X]) Z := (∀ i, Y i ≤ B i) ∧ H.Rep (plane M) (fun i => (Y i).comap (poly (M i))) Z
  have inf {x y x' y'} (h : P x x') (k : P y y') : P (fun i => x i ⊓ y i) (x' ⊓ y') := ⟨fun i => inf_le_left.trans (h.1 i), h.2.inf k.2⟩
  have sup {x y x' y'} (h : P x x') (k : P y y') : P (fun i => x i ⊔ y i) (x' ⊔ y') := ⟨fun i => sup_le (h.1 i) (k.1 i), (h.2.sup k.2).congr (.of_forall fun i => by
    refine (Submodule.comap_map_eq_self (f := poly (M i)) (le_sup_of_le_left (LinearMap.ker_le_comap _))).symm.trans ?_
    rw [Submodule.map_sup, Submodule.map_comap_eq_self (h.1 i), Submodule.map_comap_eq_self (k.1 i)])⟩
  have le {x y x' y'} (h : P x x') (k : P y y') (l : ∀ i, Ideals (fst (.id Qbar) (B i) (d i)) (snd (.id Qbar) (B i) (d i)) n (multiples (d i)) → x i ≤ y i) : x' ≤ y' :=
    h.2.le k.2 (pos.mono fun i p => Submodule.comap_mono (l i (ideals_multiples p (blocks_le_range _ p (fit i)))))
  have base o k : P (fun i => fst (.id Qbar) (B i) (d i) o k) (X o k) ∧ P (fun i => snd (.id Qbar) (B i) (d i) o k) (Y o k) := by
    have s (F : Frame W M) := step_eq_ker F o (times k)
    have top : H.sub (plane M) = ⊤ := top_unique fun x _ => by
      have := (prod _ .one).1
      simp only [one_kronecker_one, F.act_one] at this
      simp [Acts.mem_sub, this]
    have ker {a b} (h : Entries Adm a) (h' : Entries Adm b) := Acts.Rep.ker H.toActs (plane M) (plane M) (h.kronecker h' fun _ _ => RingClosed.mul)
    have has {i} (p : 0 < d i) u : Has o (k * d i) u ↔ Has o k (u / d i) := by cases o <;> simp [Nat.div_lt_iff_lt_mul p, Nat.le_div_iff_mul_le p]
    have u := ker (s F).1 .one
    have v := ker .one (s F).1
    rw [(prod _ (s F).1).1, top, top_inf_eq, ← (s F).2] at u
    rw [(prod _ (s F).1).2, top, top_inf_eq, ← (s G).2] at v
    refine ⟨⟨fun _ => inf_le_left, u.congr (pos.mono fun i p => ?_)⟩, fun _ => inf_le_left, v.congr (pos.mono fun i p => ?_)⟩ <;>
      rw [← outside_zero, ker_outside] <;> simp only [fst, snd, blocks, has p, or_false, false_or, Submodule.comap_inf, B, ← Submodule.map_top,
        Submodule.comap_map_eq, top_sup_eq, top_inf_eq, RingHom.id_apply]
  have bot : P (fun _ => ⊥) ⊥ := by
    convert (base none 0).1
    · exact .symm (bot_unique (inf_le_right.trans (terms_le (by simp))))
    · simp [X, grid, GaussianVarieties.Pascal.step]
  have e w c := diagonal_rel w c P bot sup inf fun o k _ => base o k
  have e' w c := diagonal_rel w c P bot sup inf fun o k _ => ⟨inf (base o k).1 (base none w).1, inf (base o k).2 (base none w).2⟩
  have sum {x : τ → ℕ → _} {x' : ℕ → _} (s : Finset ℕ) (h : ∀ k, P (x · k) (x' k)) : P (fun i => s.sup (x i)) (s.sup x') := by
    induction s using Finset.cons_induction with
    | empty => exact bot
    | cons a s _ ih => simpa only [sup_cons] using sup (h a) ih
  have stair o w : P (fun i => stair (fst (.id Qbar) (B i) (d i)) (snd (.id Qbar) (B i) (d i)) o o w) (stair X Y o o w) := sum _ fun _ => inf (base ..).1 (base ..).2
  have key a w (l : w ≤ n) : ∃ E, P (fun i => multiples (d i) a w) E ∧ rk E = ((w - a : ℕ) / n) ^ 2 / 2 := by
    replace l i : w * d i ≤ M i := (fit i).trans' (by gcongr)
    have inside i : multiples (d i) a w ≤ B i := (blocks_le_range (d := 1) (n := M i) _ one_pos (by simp)).trans' (terms_le_terms (by have := l i; simp; omega))
    obtain ⟨A⟩ := Space.nonempty (Q := M.mul M) (ι := fun i => triangle (a * d i) (w * d i)) (κ := Unit) <| .of_forall fun i => by
      grw [Fintype.card_coe, triangle, card_filter_le, card_product, card_range, Nat.mul_le_mul (l i) (l i)]; simp
    let c i : Matrix (Fin (M i) × Fin (M i)) (triangle (a * d i) (w * d i)) Qbar := .of fun u v => coeffs _ _ (mon 1 0 0 v.1.1 v.1.2) u
    have e : Entries Adm c := by
      refine .of_fun (fun _ (x : ℕ × ℕ × ℕ × ℕ) => ((mon 1 0 0 x.1 x.2.1).coeff x.2.2.1).coeff x.2.2.2) (fun i x => x.1 ≤ M i)
        (.of_forall fun i u v => ⟨(v.1.1, v.1.2, u.1, u.2), by have := mem_triangle.1 v.2; have := l i; dsimp only; omega, rfl⟩) fun x h => ?_
      have s := Width.Linear.short.mono h
      simp only [coeff_mon]
      exact SumClosed.ite (P := Adm) (fun _ => (Adm.pow _ (s.mono (.of_forall fun _ => Nat.sub_le ..))).mul (.choose s _)) fun _ => SumClosed.zero
    have R := Acts.Rep.range H.toActs A (plane M) e
    simp only [Matrix.range_mulVecLin] at R
    refine ⟨_, ⟨inside, R.congr (.of_forall fun i => le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun u => ?_)) fun x h => ?_)⟩, R.rk_eq ?_⟩
    · have m : mon 1 0 0 u.1.1 u.1.2 ∈ multiples (d i) a w := mon_mem (mem_triangle.1 u.2)
      obtain ⟨x, e⟩ := inside i m
      change poly _ (coeffs _ _ _) ∈ multiples ..
      rwa [← e, coeffs_poly, e]
    · rw [← coeffs_poly _ x]
      exact terms_le (Y := (Submodule.span Qbar (Set.range (c i).col)).comap (coeffs ..)) (fun x y h => Submodule.subset_span ⟨⟨(x, y), mem_triangle.2 h⟩, rfl⟩) h
    have := ((times (w - a)).mul ((times (w - a)).add (tendsto_inv_atTop_nhds_zero_nat.comp M.tendsto))).div_const 2
    rw [add_zero, ← sq] at this
    refine this.congr fun i => ?_
    dsimp only; rw [finrank_span_eq_card (b := (c i).col) (independent_mon (l i) (l i)), Fintype.card_coe, card_triangle, ← Nat.sub_mul]
    simp; ring
  choose! E h r using key
  exact ⟨E, ⟨fun a w w' l l' => le (h a w (l.trans l')) (h a w' l') fun _ I => I.mono a l l', fun a => le (inf (base ..).1 (h a n le_rfl)) bot fun _ I => I.inf_le a,
    fun o a c w l => le (inf (base ..).1 (inf (base ..).1 (base ..).2)) (sup (inf (base ..).2 (base ..).1) (inf (h _ n le_rfl) (e' w c))) fun _ I => I.divide o a c l,
    fun c => le (e n c) (h c n le_rfl) fun _ I => I.diagonal_le c, fun a w l => le (h a w (by omega)) (stair ..) fun _ I => I.low a l,
    fun a b w l => le (h a _ (by omega)) (sup (h a _ l) (stair ..)) fun _ I => I.order a b l⟩, r⟩

end Arakelov.Places
