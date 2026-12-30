import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.GenericRanks

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} {D : P → ℝ} {γ : ℝ} {A : ℕ → Set X.F} {κ : ℕ → ℕ}

theorem exists_seed_of_long (f : ∀ m, (A m).Finite) (pos : ∀ m, 0 < κ m) (fin : (generic pos).IsFinite B.L A)
    (long : ∀ ⦃D⦄, IsConvex D → ∀ β > 0, ∃ ε ≤ β, ∃ δ > 0, ∃ b > 0, ∀ η > 0, ∀ᶠ V in X.systems D, ∀ᶠ m in late, Long B b δ η ε (κ m) (tens V (A m))) :
    ∃ Z : B.Seed, Z.A = A ∧ Z.κ = κ := by
  refine ⟨⟨A, κ, f, pos, fun {D ε} c p => ?_⟩, rfl, rfl⟩
  obtain ⟨ε, rfl⟩ : ∃ x, ε = 23 * x := ⟨ε / 23, by ring⟩
  replace p : 0 < ε := by linarith
  obtain ⟨r, r0, up, β, β0, low⟩ : ∃ r ≥ 0, (∀ δ > 0, (generic pos).Row B.L A δ (r + ε) D) ∧ ∃ β > 0, ¬(generic pos).Row B.L A β (r - ε) D :=
    ⟨_, Terms.rank_nonneg, fun _ => fin.row c (lt_add_of_pos_right _ p), Terms.exists_low (sub_lt_self _ p)⟩
  obtain ⟨α, tiny, δ, δ0, b, b0, long⟩ := long c (ε / (r + ε + 1)) (by positivity)
  obtain ⟨Λ, Λ0, price⟩ : ∃ Λ > 0, (r + ε) / Λ = β / 2 := ⟨2 * (r + ε) / β, by positivity, by field_simp⟩
  obtain ⟨θ, θ0, small⟩ := exists_between (show 0 < min (ε / (2 * Λ)) (β / 4) by positivity)
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at small
  rw [le_div_iff₀ (by positivity)] at tiny
  refine ⟨b, r + 22 * ε, β, β0, fun η η0 => ?_⟩
  obtain ⟨ν, ν0, h⟩ := (hasBasis_systems D).eventually_iff.1 ((long (min θ (η / 4)) (by positivity)).and ((up δ δ0).and (up θ θ0)))
  obtain ⟨U, low, u⟩ := ((Terms.not_row low).and_eventually (eventually_isSystem D (half_pos ν0))).exists
  filter_upwards [eventually_isSystem D (half_pos ν0)] with V v W w
  replace v := (v.union u).mono (add_halves ν).le
  filter_upwards [low, (h v).1, (h v).2.1, (h v).2.2] with m low long few up
  replace low : ¬HasFewFunctions B.L β ((r - ε) * κ m) (tens (V ∪ U) (A m)) := mt (·.of (.of_subset (tens_mono subset_union_right le_rfl))) low
  refine ⟨V ∪ U, subset_union_left, v.1, ?_, mt (·.weaken le_rfl (by linarith)) low⟩
  have κ0 : (0 : ℝ) < κ m := mod_cast pos m
  obtain ⟨T, fT, sub, size, no⟩ := up.exists_part (Λ := Λ * κ m) B.ground_le (finite_tens v.1 (f m)) low (by positivity) θ0 (by rw [mul_div_mul_right _ _ κ0.ne']; linarith)
  replace no := Ultrafilter.eventually_not.2 fun h => no ((few_of_eventually_few_tens_pad B (r := (r - 3 * ε) * κ m) b0 fT (by nlinarith) h).up B.le)
  obtain ⟨i, no, few, rich, mem⟩ := (no.and ((long _ (by positivity) few).and ((eventually_one_sub_le_excess₂ B b0 (ε := 1 / 4) (by simp)).and
    ((B.chart.variety.tendsto_pad _).eventually (eventually_const _ w))))).exists
  have c0 := B.count_pos b0 i; have fP := B.finite_pad b i
  obtain ⟨z, y, ny, rank⟩ := (few.of (((Under.comm fP (f m)).tens_left _).left (.assoc ..))).weaken (r' := (r + 2 * ε) * κ m * B.count b i) le_rfl (by gcongr ?_ * _ * _; linarith)
  rw [le_min_iff] at ny
  obtain ⟨t, ft, extra, c, σ, -, unit, cover⟩ := exists_odd_cover (y := 0) (s := 20 * ε * κ m) v.1 fP (f m) fT c0 (half_pos η0) z ((Rk.anti_right le_sup_right).trans rank) sub
    (fun h => no ((h.of (.comm fT fP)).weaken (by simpa using ny.1) le_rfl)) (by linarith) (by linarith)
  refine ⟨_, mem c, _, ft.union fT, (extra.union size).weaken (by simp) (by nlinarith), ((Under.tens_left ?_ _).left ((cover 1 (by simp) (by simp)).right
    (.of_subset (tens_mono (Eq.le ?_) le_rfl)))).weaken (by linarith)⟩
  · simpa using (Under.unit (K := X.k) (f m) unit).left (.comm (f m) (finite_singleton σ))
  simp [Fibration.pad, image_union, image_image, ← B.tower]

theorem exists_slow {ι : Type} [Countable ι] (p : ι → ℕ → ℕ → Prop) : ∃ J : ℕ → ℕ, ∀ a, (∀ᶠ j in atTop, ∀ᶠ m in late, p a j m) → ∀ᶠ m in late, p a (J m) m :=
  let ⟨e, inj⟩ := exists_injective_nat ι
  (exists_saturate (p := fun k m j => ∀ a, e a ≤ k → (∀ᶠ j in atTop, ∀ᶠ m in late, p a j m) → p a j m) fun n =>
    have f := ((finite_le_nat n).preimage inj.injOn).sep fun a => ∀ᶠ j in atTop, ∀ᶠ m in late, p a j m
    let ⟨j, h⟩ := (f.eventually_all.2 fun _ m => m.2).exists
    (f.eventually_all.2 h).mono fun _ h => ⟨j, fun _ l a k g => h a ⟨k.trans l, g⟩⟩).imp fun _ h a g => (h (e a)).mono fun _ h => h a le_rfl g

theorem Terms.exists_filling (T : Terms) (K : Type) [OpField K] [Consts K X.F] (M) {N} (n : ∀ ε > 0, X.IsSystem ε D N) : ∃ W : ℕ → _, Tendsto W atTop (X.systems D) ∧
    (∀ j, (W j).Finite ∧ N ⊆ W j) ∧ ∀ r < T.rank K M D, ∃ δ > 0, ∀ᶠ j in atTop, ∀ᶠ q in T.l, ¬HasFewFunctions K δ (r * T.κ q) (tens (W j) (M q)) := by
  choose δ δ0 low using fun k : ℕ => exists_low (sub_lt_self (T.rank K M D) (Nat.one_div_pos_of_nat (n := k)))
  have this (j : ℕ) : ∀ ε > 0, ∃ W ⊇ N, X.IsSystem ε D W ∧ ∀ k < j, ∀ᶠ q in T.l, ¬HasFewFunctions K (δ k) ((T.rank K M D - 1 / (k + 1)) * T.κ q) (tens W (M q)) := by
    induction j with
    | zero => exact fun ε p => ⟨N, le_rfl, n ε p, nofun⟩
    | succ j ih =>
    intro ε p
    obtain ⟨⟨W, sub, w, h⟩, V, k, v⟩ := And.intro (ih _ (half_pos p)) ((not_row (low j)).and_eventually (eventually_isSystem D (half_pos p))).exists
    exact ⟨W ∪ V, sub.trans subset_union_left, (w.union v).mono (add_halves ε).le, Nat.forall_lt_succ_right.2
      ⟨fun i l => (h i l).mono fun _ => mt (·.of (.of_subset (tens_mono subset_union_left le_rfl))), k.mono fun _ => mt (·.of (.of_subset (tens_mono subset_union_right le_rfl)))⟩⟩
  choose W sub w h using fun j => this j _ (Nat.one_div_pos_of_nat (n := j))
  refine ⟨W, tendsto_systems.2 fun ε p => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun j l => (w j).mono l, fun j => ⟨(w j).1, sub j⟩, fun r l => ?_⟩
  obtain ⟨k, l⟩ := exists_nat_one_div_lt (sub_pos.2 l)
  exact ⟨_, δ0 k, (eventually_gt_atTop k).mono fun j lt => (h j k lt).mono fun q => mt (·.weaken le_rfl (mul_le_mul_of_nonneg_right (by linarith) (T.pos q).le))⟩

namespace Germ

variable (g : Germ B γ)

def Low (r : ℝ) (N : ℕ × ℕ × ℕ → Set X.F) : Prop := ∀ s < r, ∃ δ > 0, ∀ᶠ q : ℕ × ℕ × ℕ in tripleUltrafilter, ¬HasFewFunctions B.L δ (s * g.κ q.2.2) (N q)
def High (r : ℝ) (N : ℕ × ℕ × ℕ → Set X.F) : Prop := ∀ ε > 0, ∀ᶠ q : ℕ × ℕ × ℕ in tripleUltrafilter, HasFewFunctions B.L ε ((r + ε) * g.κ q.2.2) (N q)

structure Fills (V : ℕ → Set X.F) : Prop where
  finite (m) : (V m).Finite
  one (m) : 1 ⊆ V m
  low : g.Low (g.rank majorant) fun q => tens (V q.2.2) (g.Y q.2.2)
  same : ∃ W : ℕ → _, Tendsto W atTop (X.systems majorant) ∧ (∀ j, (W j).Finite) ∧ g.Low (g.rank majorant) (fun q => tens (W q.1) (g.Y q.2.2)) ∧
    g.High (g.rank majorant) fun q => tens (ev '' W q.1 ∪ od '' V q.2.2) (g.Y q.2.2)

theorem eventually_ends {p : ℕ → ℕ → Prop} (h : ∀ᶠ j in atTop, ∀ᶠ m in late, p j m) : ∀ᶠ q : ℕ × ℕ × ℕ in tripleUltrafilter, p q.1 q.2.2 :=
  eventually_outer.2 (tendsto_fst_pairFilter.eventually (p := fun j => ∀ᶠ m in late, p j m) (Nat.hyperfilter_le_atTop h))

theorem exists_seed : ∃ (Z : B.Seed) (V : _), g.Fills V ∧ Z.A = (fun m => tens (V m) (g.Y m)) ∧ Z.κ = g.κ := by
  have top : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  have z (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  obtain ⟨W, w, fW, low⟩ := (generic g.pos).exists_filling B.L g.Y (D := majorant) fun _ p => (isSystem_one (X := X) p).mono le_rfl (majorant_pos · |>.le)
  choose U fU u univ using fun k => X.exists_universal (Pairing.convex_majorant k)
  have c (k) := Divisors.add_mem (Divisors.add_mem (Divisors.add_mem (Pairing.convex_majorant k) X.isConvex_first) X.isConvex_first) top
  choose δ δ0 b b0 long using fun k e => g.long (c k) (z e)
  choose r row using fun k => g.isFinite (c k)
  choose β β0 lower using fun n => low _ (sub_lt_self _ (z n))
  obtain ⟨J, h⟩ := exists_slow fun ((k, e, n, i) : ℕ × ℕ × ℕ × ℕ) j m =>
    (∀ N : Set X.F, N.Finite → N ⊆ span X.kᵐᵒᵖ (tens (U k i) (W j)) → Long B (b k e) (δ k e) (1 / (n + 1)) (1 / (e + 1)) (g.κ m) (tens N (g.Y m))) ∧
    HasFewFunctions B.L (1 / (n + 1)) (r k * g.κ m) (tens (tens (U k i) (W j)) (g.Y m)) ∧ ¬HasFewFunctions B.L (β n) ((g.rank majorant - 1 / (n + 1)) * g.κ m) (tens (W j) (g.Y m)) ∧
    HasFewFunctions B.L (1 / (n + 1)) ((g.rank majorant + 1 / (n + 1)) * g.κ m) (tens (ev '' W i ∪ od '' W j) (g.Y m))
  replace h (k e n : ℕ) := (((systems_tens ((u k).comp tendsto_fst) (w.comp tendsto_snd)).eventually ((long k e _ (z n)).and (row k _ (z n)))).and
    ((systems_union (systems_move (w.comp tendsto_fst) even) (systems_move (w.comp tendsto_snd) odd)).eventually
      (g.isFinite.row top (lt_add_of_pos_right _ (z n)) (z n)))).curry.mono fun i a =>
        h (k, e, n, i) ((a.and (lower n)).mono fun _ a => a.1.1.1.and (a.1.1.2.and (a.2.and a.1.2)))
  have part {D k} (l : D ≤ (k : ℕ) • (majorant : P → ℝ)) (e n : ℕ) : ∀ᶠ V in X.systems D, ∀ᶠ m in late, ∃ N, letI A := tens V (tens (W (J m)) (g.Y m))
      Under X.k (1 / (n + 1)) A N ∧ Under X.k (1 / (n + 1)) N A ∧ Long B (b k e) (δ k e) (1 / (n + 1)) (1 / (e + 1)) (g.κ m) N ∧ HasFewFunctions B.L (1 / (n + 1)) (r k * g.κ m) N := by
    filter_upwards [systems_mono (l.trans (Nat.cast_smul_eq_nsmul ℝ ..).ge) (univ k _ (z n)), systems_finite D] with V frac f
    obtain ⟨i, frac, h⟩ := (Eventually.and frac (h k e n)).exists
    obtain ⟨N, f, sub, a, b⟩ := frac.exists_part f
    exact h.mono fun m h => ⟨_, (a.tens_right _).right (.assoc ..), (Under.assoc' ..).left (b.tens_right _),
      h.1 _ (finite_tens f (fW _).1) (tens_subset_span sub subset_span), h.2.1.of ((((Under.of_span sub).tens_right _).tens_right _).up B.ground_le)⟩
  simp only [← Nat.cast_smul_eq_nsmul ℝ] at part
  refine (exists_seed_of_long (B := B) (fun m => finite_tens (fW (J m)).1 (g.finite_Y m)) g.pos (fun D c => ?_) fun D c ε p => ?_).imp fun Z e =>
    ⟨(W <| J ·), ⟨fun _ => (fW _).1, fun _ => (fW _).2, fun s l => ?_, W, w, (fW · |>.1), fun s l => (low s l).imp fun _ => And.imp_right eventually_ends, fun ε p => ?_⟩, e⟩
  · obtain ⟨k, l⟩ := (Pairing.eventually_le_majorant c).exists
    exact ⟨r k, fun η p => let ⟨n, lt⟩ := exists_nat_one_div_lt (half_pos p)
      (part l 0 n).mono fun _ h => h.mono fun _ ⟨_, u, _, _, h⟩ => (h.under (u.up B.ground_le)).weaken (by linarith) le_rfl⟩
  · obtain ⟨⟨k, l⟩, e, lt⟩ := And.intro (Pairing.eventually_le_majorant c).exists (exists_nat_one_div_lt p)
    refine ⟨_, lt.le, _, half_pos (δ0 k e), _, b0 k e, fun η p => ?_⟩
    obtain ⟨n, lt⟩ := exists_nat_one_div_lt (lt_min (half_pos p) (half_pos (δ0 k e)))
    rw [lt_min_iff] at lt
    exact (part l e n).mono fun _ h => h.mono fun _ ⟨_, u, v, h, _⟩ s p few => (h s p ((few.under (v.up B.ground_le)).weaken (by linarith) le_rfl)).mono
      fun _ h => (h.under (u.tens_right _)).weaken (by linarith) le_rfl
  · obtain ⟨n, l⟩ := exists_nat_one_div_lt (sub_pos.2 l)
    exact ⟨_, β0 n, (eventually_ends (h 0 0 n)).mono fun _ h k => h.2.2.1 (k.weaken le_rfl (by gcongr; linarith))⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  exact (eventually_ends (h 0 0 n)).mono fun _ h => h.2.2.2.weaken l.le (by gcongr)

end FormsAsCovers.Summit.Far.Regular.Germ
