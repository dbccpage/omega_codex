import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section
namespace FormsAsCovers.Summit.Layers
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Finset Transport Toeplitz
open Summit.Model.Over hiding IsOver loss thin ground
open Matrix (single)
open scoped Pointwise

theorem exists_blocks (Φ : Finset ℚ) {γ : ℚ} {n : ℕ} (γ0 : 0 < γ) (n0 : 0 < n) : ∃ (p : ℚ → ℚ) (B : Finset Φ), n * #B ≤ 2 * #Φ ∧ (∀ a, |p a| ≤ n * γ) ∧
    ∀ a ∉ B, ∀ w, |w| ≤ γ → p (w + a) = w + p a := by
  have : NeZero n := ⟨n0.ne'⟩
  let B (e : ℤ) (k : ZMod n) : Finset Φ := {a | ((⌊a.1 / γ⌋ + e : ℤ) : ZMod n) = k}
  have total (e) : ∑ k, #(B e k) = #Φ := (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm.trans (by simp)
  obtain ⟨k, -, few⟩ := exists_le_of_sum_le (f := fun k => n * (#(B 0 k) + #(B 1 k))) (g := fun _ => 2 * #Φ) univ_nonempty
    (by simp [← mul_sum, sum_add_distrib, total, two_mul])
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  refine ⟨fun a => γ * (Int.fract (a / γ) + ((⌊a / γ⌋ - k) % n : ℤ)), B 0 k ∪ B 1 k, by grw [card_union_le, few], fun a => ?_, fun a m w l => ?_⟩
  · have low := Int.emod_nonneg (⌊a / γ⌋ - k) (b := n) (by omega)
    have high := Int.add_one_le_of_lt (Int.emod_lt_of_pos (⌊a / γ⌋ - k) (b := n) (by omega))
    have := Int.fract_nonneg (a / γ)
    rw [abs_of_nonneg (by positivity), mul_comm]
    qify at high
    dsimp only; gcongr; linarith [Int.fract_lt_one (a / γ)]
  simp only [B, mem_union, mem_filter_univ, not_or, eq_comm (b := (k : ZMod n)), ZMod.intCast_eq_intCast_iff_dvd_sub, add_zero] at m
  have next {x : ℤ} (h : ¬(n : ℤ) ∣ x + 1) : (x + 1) % n = x % n + 1 := by
    have := Int.emod_nonneg x (b := n) (by omega); have := Int.emod_lt_of_pos x (b := n) (by omega)
    rw [Int.dvd_iff_emod_eq_zero] at h
    rw [← Int.emod_add_emod] at h ⊢
    exact Int.emod_eq_of_lt (by omega) (lt_of_le_of_ne this fun e => h (by simp [e]))
  have near : |(w + a) / γ - a / γ| ≤ 1 := by rwa [← sub_div, add_sub_cancel_right, abs_div, abs_of_pos γ0, div_le_one γ0]
  have up : ⌊(w + a) / γ⌋ ≤ ⌊a.1 / γ⌋ + 1 := Int.floor_add_one (a.1 / γ) ▸ Int.floor_mono (by linarith [abs_le.1 near])
  have down : ⌊a.1 / γ⌋ ≤ ⌊(w + a) / γ⌋ + 1 := Int.floor_add_one ((w + a) / γ) ▸ Int.floor_mono (by linarith [abs_le.1 near])
  have same : (⌊(w + a) / γ⌋ - k) % n = (⌊a.1 / γ⌋ - k) % n + (⌊(w + a) / γ⌋ - ⌊a.1 / γ⌋) := by
    generalize ⌊(w + a) / γ⌋ = x, ⌊a.1 / γ⌋ = y at *
    obtain rfl | rfl | rfl : x = y ∨ x = y + 1 ∨ y = x + 1 := by omega
    · simp
    · rw [add_sub_right_comm] at m ⊢; rw [next m.2]; ring
    · rw [add_sub_right_comm x] at m ⊢; rw [next m.1]; ring
  simp only [same, Int.fract]; push_cast; field_simp; ring

variable {F Φ : Type} [OpField F] [Fintype Φ] [DecidableEq Φ]

theorem along_conj (κ : Matrix Φ Φ ℚ →+* F) (x : AddChar ℚ F) (cen : ∀ q s, Commute (x q) s) {p : Φ → ℚ} {w f m} (c : ∀ m, Commute (κ m) f)
    (h : ∀ i j, m i j ≠ 0 → p i = w + p j) : along' κ (x <| -p ·) * (x w * f * κ m) * along' κ (x <| p ·) = f * κ m := by
  rw [along'_mul κ (fun _ _ => (cen ..).symm) (fun _ _ => (cen ..).symm) fun m => (cen ..).symm.mul_right (c m)]
  conv_rhs => rw [m.matrix_eq_sum_single]; simp only [map_sum, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases z : m i j = 0
  · simp [z]
  rw [← (cen (p j) _).eq]; simp [← mul_assoc, ← x.map_add_eq_mul, h i j z]

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.line.Over} {A : P → ℝ} {c : ℝ}

def box (A : P → ℝ) (c : ℝ) (x : P × ℝ) : ℝ := A x.1 + c * |x.2|

theorem convex_box (a : IsConvex A) (p : 0 ≤ c) : IsConvex (box A c) :=
  (Line.isConvex_fst a).add (.const_mul (by simpa [abs_eq_max_neg] using (Line.isConvex_snd (P := P) 1).max (Line.isConvex_snd (-1))) p)

theorem near_box {Q} {c : ℚ} (h : X.Near A Q) (p : 0 ≤ c) : X.line.Near (box A c) fun n => Line.box (Q n) c :=
  ⟨convex_box h.1 (by simpa), fun n => Line.isPolytope_box (h.2 n) p, fun ε z => (h.3 ε z).mono fun n l x => by
    have e : Line.box (Q n) c (X.line.val n x) = Q n (X.val n x.1) + c * |x.2| := by change Line.box _ _ (X.lineVal n x) = _; simp [Line.box]
    grw [e, box, add_sub_add_right_eq_sub, l, Model.line_weak, ← abs_nonneg x.2, add_zero]⟩

variable (X) in
abbrev term (w : ℚ) (f : X.F) : X.line.F := (Line.rational X.k X.F ℚ).x w * emb X.F (Line.rational X.k X.F ℚ).G f

theorem mem_pad {n Q i f} (q : IsPolytope Q) (m : f ∈ (X.line.chart n).variety.pad (Line.box (E := X.E n) Q c) i) :
    ∃ w : ℚ, |(w : ℝ)| ≤ c ∧ ∃ g ∈ (X.chart n).variety.pad Q i, f = term X w g := by
  obtain ⟨_, ⟨(φ : X.E n × ℚ), ⟨grid, le⟩, rfl⟩, _, ⟨b, m, rfl⟩, rfl⟩ := m
  replace le (G υ) : Near.Line.pairVal G υ φ ≤ Line.box Q c (Near.Line.pairVal G υ) := le _
  have zero : Q 0 = 0 := by obtain ⟨_, -, h⟩ := isPolytope_iff.1 q; obtain ⟨_, -, e⟩ := h 0; simpa [eq_comm] using e
  exact ⟨φ.2, abs_le'.2 ⟨by simpa [Line.box, zero] using le 0 1, by simpa [Line.box, zero] using le 0 (-1)⟩, _,
    ⟨_, ⟨φ.1, ⟨grid.1, fun G => by simpa [Line.box] using le G 0⟩, rfl⟩, b, m, rfl⟩,
    (mul_assoc (G := (Line.rational X.k X.F ℚ).G) ..).trans (congrArg _ (map_mul ..).symm)⟩

variable (Y) in
def powers : AddChar ℚ Y.Fn := (Y.fn.toMonoidHom.compAddChar Y.coord).compAddMonoidHom (Rat.castHom ℝ).toAddMonoidHom

theorem commute_powers (q s) : Commute (powers Y q) s := by obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; exact (Y.commute_coord q s).map Y.fn

theorem ground_term (w f) : ev (ground Y (term X w f)) = powers Y w * ev (ground (X.toLine.under Y) f) := by
  let R := Line.rational X.k X.F ℚ
  have e : powers Y w = ground Y (R.x w) := congrArg Y.fn <| funext fun n => (Y.coord_rat w n).trans <|
    congrArg (fun f : R.G => UltraPower.diag late (Y.change.hom f)) (show R.x w * emb X.F R.G ((X.chart n).x 0) = _ by simp)
  obtain ⟨g, k⟩ := exists_copy TestsBoundedBy.even (Set.countable_singleton (R.x w))
  rw [show ground Y (term X w f) = ground Y (R.x w) * ground (X.toLine.under Y) f from map_mul (ground Y) .., map_mul, e]
  exact congrArg (· * _) ((map_ev (ground Y) _).symm.trans (congrArg (ground Y) ((k _ rfl).trans (R.fixed g w))))

theorem mk₃_mem {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {D a} (c : IsConvex D) (m : ∀ q, a q ∈ Y.secs D) : mk₃ a ∈ Y.wideSec D := by
  choose s m e using m
  exact (mem_wideSec c).2 ⟨a, rfl, (nearby_sec (.of_forall m)).congr e⟩

theorem mk₃_mem_of_tiny {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {D a} {δ : Model.Tiny} (c : IsConvex D)
    (m : ∀ᶠ q in tripleUltrafilter, Y.IsNearly (δ.1 q) D (a q)) : mk₃ a ∈ Y.wideSec D :=
  (mem_wideSec c).2 ⟨a, rfl, (hasBasis_nearby D).tendsto_right_iff.2 fun _ p => by filter_upwards [m, δ.2.2.eventually_le_const p] with q m l using m.mono l le_rfl⟩

set_option maxHeartbeats 800000 in
theorem exists_conjugate {T : Twist Y} {Z : Shifts Y.C ℚ} (even : T.J = TestsBoundedBy.even) (weight : ∀ w f, T.HasWeight Z (term X w f) w) (big : X.IsBig A) {γ : ℚ} {n : ℕ}
    (γ0 : 0 < γ) (n0 : 0 < n) {s} (m : s ∈ T.base.all.sec (box A γ)) (unit : IsUnit s) :
    ∃ Δ ∈ Y.wideSec (box 0 (n * (3 * γ))), ∃ Δ' ∈ Y.wideSec (box 0 (n * (3 * γ))), ∃ σ ∈ Y.wideSec (box A γ), ∃ e ∈ Y.wideSec 0,
      ∃ y : Y.flat.Fn, y ∈ (X.toLine.under Y).wideSec (A + A) ∧ Δ' * Δ = 1 ∧ 1 - 2 / (n : ℝ) ≤ ‖y‖ ∧ Δ * (σ * T.ring s * e) = y * Δ := by
  choose p B few small shift using fun j => exists_blocks (Z.Φ j) (mul_pos three_pos γ0) n0
  let κ (j) : Matrix (Z.Φ j) (Z.Φ j) ℚ →+* Y.Fn := (emb Y.C Y.Fn).toRingHom.comp (od.comp (Z.κ j))
  let Δ (j) (p : ℚ → ℚ) := along' (κ j) (powers Y <| p ·.1)
  let D (j) : Matrix (Z.Φ j) (Z.Φ j) ℚ := .diagonal fun a => if a ∈ B j then 0 else 1
  have apart (j f m) : Commute (κ j m) (ev f) := (congrArg (Commute · _) (map_oddEmbedding (emb Y.C Y.Fn) _)).mpr (commute_evenEmbedding_oddEmbedding ..).symm
  have inv (j p) : Δ j (-p) * Δ j p = 1 := by
    simpa [Δ] using along_conj (κ j) _ commute_powers (p := (p ·.1)) (w := 0) (f := 1) (m := 1) (by simp) fun i j h => by simp_all [Matrix.one_apply]
  have mem {p : ℕ → ℚ → ℚ} (l : ∀ j a, |p j a| ≤ n * (3 * γ)) : mk₃ (fun q => Δ q.2.2 (p q.2.2)) ∈ Y.wideSec (box 0 (n * (3 * γ))) :=
    mk₃_mem (convex_box convex_zero (by positivity)) fun q => sum_mem fun a _ => Set.mem_of_eq_of_mem (commute_powers (Y := Y) ..).eq.symm <|
      (Y.secs _).smul_mem (.op (od (Z.κ _ (single a a 1)))) ⟨_, Y.sec_le (fun x => by
      have := l q.2.2 a
      rify at this
      simpa [box] using (le_abs_self _).trans ((abs_mul _ x.2).trans_le (mul_le_mul_of_nonneg_right this (abs_nonneg _)))) (Y.coord_mem (p q.2.2 a)), rfl⟩
  obtain ⟨Q, near⟩ := X.exists_near big.convex
  replace near := sup_of_le_left big.nonneg ▸ near.sup .zero
  have Q0 : 0 ≤ Q ⊔ 0 := le_sup_right
  generalize Q ⊔ 0 = Q at near Q0
  have vol : 0 < X.line.vol (box A γ) := by
    have := X.vol_line_max big.convex big.convex (neg_le_self (Rat.cast_nonneg.2 γ0.le))
    simp only [← add_smul, sub_add_cancel, one_smul, intervalIntegral.integral_const, sub_zero, sub_neg_eq_add, max_add_add_left] at this
    exact (mul_pos (by positivity) big.pos).trans_eq (this.symm.trans (congrArg _ (funext fun x => by
      rw [box, abs_eq_max_neg, mul_max_of_nonneg _ _ (by positivity), max_comm, neg_mul, mul_neg])))
  obtain ⟨s, a, rfl, terms⟩ := T.exists_terms s
  obtain ⟨δ, x, h⟩ := exists_tiny (p := fun q ε (x : Y.Fn × Y.Fn) => Y.IsNearly ε (box A γ) x.1 ∧ (X.toLine.under Y).IsNearly ε (A + A) x.2 ∧ 1 - ε ≤ ‖x.1‖ ∧
      ‖Δ q.2.2 (-p q.2.2) * (x.1 * a q * κ _ (D q.2.2)) * Δ q.2.2 (p q.2.2) - x.2‖ ≤ ε) fun ε ε0 => by
    have q := near_box near γ0.le
    refine eventually_threefoldUltrafilter.2 ?_
    filter_upwards [T.eventually_fraction (s := fun _ : Unit => s) q q (fun i G => add_nonneg (Q0 i _) (by positivity)) vol ((hasBasis_nearby _).mem_of_mem ε0) (fun _ => m) ε0,
      eventually_mem_near (Y := X.toLine.under Y) (near.add near) ((hasBasis_nearby _).mem_of_mem ε0)] with i h v
    obtain ⟨t, v, t0, t1⟩ := (tendsto_inv_nat.eventually ((eventually_mem_nearby (X.isConvex ((near.add near).2 i)) (X.isConvex (X.chart i).polytope) v).and
      (Ioc_mem_nhdsGT (Rat.cast_pos.2 γ0)))).exists
    have poly := ((near.add near).2 i).add (show IsPolytope ((t : ℝ)⁻¹ • (X.chart i).H) by simpa using (X.chart i).variety.isPolytope_narrow t)
    refine eventually_pair_iff_eventually_eventually.2 ((h _ t0).mono fun k h => ?_)
    obtain ⟨l, ⟨σ, u, unit, h⟩, span⟩ := (h.and (((X.chart i).variety.tendsto_pad _).eventually (eventually_ground poly v TestsBoundedBy.even))).exists
    obtain ⟨β, m, close⟩ := h ()
    let W : Submodule Y.Cᵐᵒᵖ Y.Fn := .span _ ((ev <| ground (X.toLine.under Y) ·) '' (X.chart i).variety.pad ((Q + Q) i + (t : ℝ)⁻¹ • (X.chart i).H) l)
    obtain ⟨b, eq, good⟩ := T.exists_mem (fun j => ⟨⟨{z | Δ j (-p j) * (z * κ j (D j)) * Δ j (p j) ∈ W}, fun x y => by simpa [add_mul, mul_add] using add_mem x y⟩, by simp⟩)
      (fun j z m c => Set.mem_of_eq_of_mem (s := (W : Set Y.Fn)) (by
        have e : emb Y.C Y.Fn (move T.J c) = ev (emb Y.C Y.Fn c) := even ▸ map_ev ..
        change _ = _ * emb Y.C Y.Fn (move T.J c)
        simp only [e, mul_assoc]
        have k (z) : Commute (Δ j (p j)) (ev z) := .sum_left _ _ _ fun _ _ => (apart ..).mul_left (commute_powers ..)
        rw [← (apart ..).left_comm, (k _).eq]) (W.smul_mem (.op (move T.J c)) m))
      (fun f pad => by
        obtain ⟨f, old, rfl⟩ := ((X.line.chart i).pad_map (K := X.line.k) T.change.hom _ l).le pad
        obtain ⟨w, le, g, m, rfl⟩ := mem_pad (X := X) (c := γ + γ + (t : ℝ)⁻¹) (i := l) (f := f) poly (by
          refine Eq.subst (motive := (f ∈ (X.line.chart i).variety.pad · l)) (funext fun G => .symm ?_) old
          change _ = Line.box (Q i) γ G + Line.box (Q i) γ G + (t : ℝ)⁻¹ * Line.box (X.chart i).H 1 G
          simp [Line.box, Near.Line.up]; ring)
        refine ⟨_, (weight w g).terms, fun j => Set.mem_of_eq_of_mem (s := (W : Set Y.Fn)) ?_ (W.smul_mem (.op (od (Z.κ j (slide _ w * D j)))) (Submodule.subset_span ⟨g, m, rfl⟩))⟩
        refine .trans (by rw [ground_term, map_mul, mul_assoc _ _ (κ j (D j))]; rfl) (along_conj (κ j) _ commute_powers (p := (p j ·.1)) (w := w) (m := slide _ w * D j) (apart j _) fun x y ne => ?_)
        obtain ⟨out, e⟩ : y ∉ B j ∧ w + y = x := by simpa [D, slide] using ne
        exact e ▸ shift j y out w (by rify; linarith)) m
    filter_upwards [(UltraPower.tendsto_rank late σ).eventually_const_le ((sub_lt_self 1 ε0).trans_eq (isUnit_iff_rank.1 unit).symm),
      (UltraPower.tendsto_rank late (σ * (fun j => a (i, k, j)) - b)).eventually_le_const (u := ε) (by rwa [map_sub, map_mul, ← terms, ← eq])] with j one error
    refine ⟨(σ j, _), u j, span _ (good j), one, le_trans ?_ error⟩
    rw [← sub_mul, ← mul_sub, ← sub_mul]
    exact (rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans (rank_mul_le_left ..))
  have full : IsUnit (mk₃ (x · |>.1)) := isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm
    (le_of_tendsto_of_tendsto (by simpa using δ.2.2.const_sub 1) (tendsto_mk₃ _) (h.mono fun _ h => h.2.2.1)))
  have one : mk₃ (fun q => Δ q.2.2 (-p q.2.2)) * mk₃ (fun q => Δ q.2.2 (p q.2.2)) = 1 := by rw [← map_mul, ← map_one mk₃]; exact congrArg _ (funext fun _ => inv ..)
  have eq : mk₃ (fun q => Δ q.2.2 (-p q.2.2)) * (mk₃ (x · |>.1) * T.ring (fun n => .mk late (s n)) * mk₃ fun q => κ _ (D q.2.2)) * mk₃ (fun q => Δ q.2.2 (p q.2.2)) = mk₃ (x · |>.2) := by
    simp only [T.ring_eq terms, ← map_mul]
    exact mk₃_eq_iff.2 (squeeze_zero' (by simp) (h.mono fun _ h => h.2.2.2) δ.2.2)
  refine ⟨_, mem (p := (-p ·)) (by simpa using small), _, mem small, _, mk₃_mem_of_tiny (convex_box big.convex (by positivity)) (h.mono fun _ => And.left),
    mk₃ fun q => κ _ (D q.2.2), mk₃_mem convex_zero fun q => ?_, _, mk₃_mem_of_tiny (near.add near).1 (h.mono fun _ h => h.2.1), mul_eq_one_symm one, ?_,
    by rw [← eq, mul_assoc _ (mk₃ fun q => Δ q.2.2 (p q.2.2)), mul_eq_one_symm one, mul_one]⟩
  · exact Set.mem_of_eq_of_mem (one_mul _).symm ((Y.secs 0).smul_mem (.op (od (Z.κ _ (D q.2.2)))) ⟨1, Y.all.one le_rfl, map_one Y.fn⟩)
  rw [← eq, rank_mul_unit (.of_mul_eq_one_right _ one), rank_unit_mul (.of_mul_eq_one _ one), rank_unit_mul (full.mul (unit.map _))]
  refine ge_of_tendsto' (tendsto_mk₃ _) fun ⟨_, _, j⟩ => ?_
  have := (Z.nonempty j).to_subtype
  have rest := norm_le (κ j) (m := 1 - D j) (s := B j) fun a b m => by by_cases e : a = b <;> simp [D, e, m]
  have tri := norm_le_norm_sub_add 1 (κ j (D j))
  have size := few j
  rify at size
  rw [map_sub, map_one, Fintype.card_coe] at rest
  rw [norm_one] at tri
  have : ‖1 - κ j (D j)‖ ≤ 2 / n := (le_div_iff₀ (by positivity)).2 <| le_of_mul_le_mul_left (a := (#(Z.Φ j) : ℝ))
    (by linarith [mul_le_mul_of_nonneg_left rest n.cast_nonneg]) (Nat.cast_pos.2 (Z.nonempty j).card_pos)
  linarith

end FormsAsCovers.Summit.Layers
