import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.MajorantRow

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le map_le_iff_le_comap)
open scoped Pointwise ENNReal

local notation "I" => ℕ × ℕ × ℕ

section
variable {E R U ι : Type} [Ring E] [Ring R] [AddCommGroup U] [Module R U] (G : Gauge R) {n : ℕ}

theorem gauge_directed [Nonempty ι] {N : ι → Submodule R U} {r} (d : Directed (· ≤ ·) N) (h : ∀ i, G (N i) ⊥ ≤ r) : G (⨆ i, N i) ⊥ ≤ r := G.le_of_fg fun Z l ⟨s, e⟩ => by
  choose! j m using fun v (m : v ∈ s) => (Submodule.mem_iSup_of_directed N d).1 (l (e ▸ subset_span m))
  obtain ⟨i, l⟩ := d.finite_le fun v : s => j v
  exact (G.mono_left (e ▸ span_le.2 fun v k => l ⟨v, k⟩ (m v k))).trans (h i)

theorem closure_maps {f : Module.End R U} {N N'} (h : N ≤ (G.closure N').comap f) : G.closure N ≤ (G.closure N').comap f :=
  (G.closure_mono h).trans ((G.closed_closure _).comap f).closure_eq.le

theorem succ_le_of_flaw_eq_zero {ρ : E →+* Module.End R U} {x : Fin (n + 1) → E} {N W} (h : koszulHomologyLength₂ G ρ x N = 0) (c : G.Closed W) (k : ∀ i, ∀ v ∈ N n, ρ (x i) v ∈ W) : N (n + 1) ≤ W := by
  refine c (le_zero_iff.1 ((G.mono (fun v m => ?_) ?_).trans ((G.map_le (.proj Finset.univ) _ _).trans h.le)))
  · refine ⟨Pi.single Finset.univ v, ⟨fun T _ => ?_, funext fun T => (matrix_koszul ..).trans (Finset.sum_eq_zero fun i _ => ?_)⟩, by simp⟩
    · obtain rfl | ne := eq_or_ne T .univ <;> simp [*]
    simp [show T.erase i ≠ .univ from fun e => T.notMem_erase i (e ▸ Finset.mem_univ i)]
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  exact mem_of_eq_of_mem (matrix_koszul ..) (W.sum_mem fun i _ => zsmul_mem (k i _ (by simpa using m (Finset.univ.erase i) trivial)) _)

theorem ev_central {F : Type} [OpField F] {x : F} (m : x ∈ Subring.center F) : ev x = x := by
  obtain ⟨g, h⟩ := exists_move_on even (countable_singleton x)
  obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (fun _ => x) countable_empty (by simp)
  exact (h x rfl).trans (u.mul_left_injective ((e 0).symm.trans (Subring.mem_center_iff.1 m θ)))

theorem exists_diagonal_choice_pair {α : Type} [Nonempty α] {p : ℕ → ℕ × ℕ → α → Prop} (h : ∀ n, ∀ᶠ i in iteratedPairUltrafilter, ∃ x, ∀ k ≤ n, p k i x) : ∃ x : _ → α, ∀ k, ∀ᶠ i in iteratedPairUltrafilter, p k i (x i) := by
  classical
  refine ⟨fun i => Classical.epsilon fun x => ∀ k ≤ Nat.findGreatest (fun n => ∃ x, ∀ k ≤ n, p k i x) i.1, p k i x, fun k => ?_⟩
  filter_upwards [h k, tendsto_fst_pairFilter.eventually (Nat.hyperfilter_le_atTop (eventually_ge_atTop k))] with i h l
  exact Classical.epsilon_spec (Nat.findGreatest_spec (P := fun n => ∃ x, ∀ k ≤ n, p k i x) l h) k (Nat.le_findGreatest l h)

end

variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {B : Fibration X} {B' : Fibration X'} {D E L : P → ℝ} {γ r s : ℝ}
  (Z : B'.Seed) (S : B'.Square) (f : X.F →ₒ X'.F) {N N' : I → Set X.F}

def act : X.self.Fn →+* Module.End (UltraPower X'.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S) := (Module.toModuleEnd _ _).comp ((twice S.x).comp (twice f)).toRingHom

def rows (D : P → ℝ) : Submodule (UltraPower X'.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S) := Rk.closure (span _ (image2 (act Z S f ·) (secs X D) (Z.pairing S).seed))

def IsRegular : Prop := ∀ ⦃L x D⦄, X.self.all.IsChart L x → IsConvex D → 0 ≤ L → 0 ≤ D →
  koszulHomologyLength₂ Rk (act Z S f) (X.self.fn <| x ·) (fun n => rows Z S f (D + n • L)) = 0

theorem rows_maps {s} (m : s ∈ secs X E) (D) : rows Z S f D ≤ (rows Z S f (E + D)).comap (act Z S f s) := closure_maps _ <| span_le.2 <| image2_subset_iff.2 fun t k v n =>
  Rk.le_closure _ (subset_span ⟨_, mul_mem_sections₂ m k, v, n, LinearMap.congr_fun (map_mul _ s t) v⟩)

theorem const_mem (c : X.k) : ev (X.self.embed (emb X.k X.F c)) ∈ secs X 0 := by
  convert emb_const_mem_secs (X := X) (UltraPower.diag late (UltraPower.diag late (ev c))) le_rfl using 1
  change _ = UltraPower.map late (UltraPower.map late (emb X.k X.F)) _
  simp only [map_ev, UltraPower.map_diag]; rfl

def limit (N : I → Set X.F) := Z.of S fun q => S.x '' (f '' N q)

theorem limit_mono (h : ∀ q, N q ⊆ N' q) : limit Z S f N ≤ limit Z S f N' := Z.of_le S fun q => (image_mono (image_mono (h q))).trans subset_span

theorem limit_iUnion [Fintype ι] (N : ι → I → Set X.F) : limit Z S f (⋃ j, N j ·) ≤ ⨆ j, limit Z S f (N j) := by
  suffices ∀ s : Finset ι, limit Z S f (⋃ j ∈ s, N j ·) ≤ ⨆ j, limit Z S f (N j) by simpa using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [limit, Ambient.of_empty]
  | cons j s _ ih => exact le_trans (by simp only [limit, Finset.mem_cons, iUnion_iUnion_eq_or_left, image_union, Z.of_union S, le_rfl]) (sup_le (le_iSup _ j) ih)

theorem map_limit (z : ℕ × ℕ → X.F) (N) : (limit Z S f N).map (act Z S f (mk₂ z)) = limit Z S f fun q => (ev (z (outer q)) * ·) '' N q := by
  change ev (raise (twice S.x (twice f (mk₂ z)))) • Z.of S _ = _
  rw [twice_mk, twice_mk, raise_mk, ev_mk, Z.smul_of]
  simp only [limit, image_image, map_mul, map_ev]

namespace Germ

variable (g : Germ B γ)

abbrev piece (V : ℕ × ℕ → Set X.F) := limit Z S f fun q => tens (V (outer q)) (od '' g.Y q.2.2)

variable (X) in
abbrev _root_.FormsAsCovers.Summit.Far.Regular.Systems (D : P → ℝ) := {V : ℕ × ℕ → Set X.F // Tendsto V iteratedPairUltrafilter (X.systems D)}

def whole (D : P → ℝ) := Rk.closure (⨆ V : Systems X D, g.piece Z S f V)

theorem piece_le {V} (h : Tendsto V iteratedPairUltrafilter (X.systems D)) : g.piece Z S f V ≤ g.whole Z S f D :=
  (le_iSup (fun V : Systems X D => g.piece Z S f V) ⟨V, h⟩).trans (Rk.le_closure _)

theorem whole_le {W} (c : Rk.Closed W) (h : ∀ V, Tendsto V iteratedPairUltrafilter (X.systems D) → g.piece Z S f V ≤ W) : g.whole Z S f D ≤ W :=
  (Rk.closure_mono (iSup_le fun V : Systems X D => h V V.2)).trans c.closure_eq.le

theorem whole_mono (l : D ≤ E) : g.whole Z S f D ≤ g.whole Z S f E := g.whole_le Z S f (Rk.closed_closure _) fun _ h => g.piece_le Z S f (h.mono_right (systems_mono l))

theorem whole_maps {s} (c : IsConvex E) (m : s ∈ secs X E) (D) : g.whole Z S f D ≤ (g.whole Z S f (E + D)).comap (act Z S f s) :=
  g.whole_le Z S f ((Rk.closed_closure _).comap _) fun V h => by
    obtain ⟨z, rfl⟩ := mk₂_surjective s
    refine map_le_iff_le_comap.1 ((map_limit Z S f z _).trans_le ?_)
    simp only [← tens_lmul]
    exact g.piece_le Z S f (V := fun i => (z i * ·) '' V i) <| tendsto_systems.2 fun ε p => ((tendsto_systems.1 ((mk_mem_secs_iff_tendsto c).1 m) _ (half_pos p)).and
      (tendsto_systems.1 h _ (half_pos p))).mono fun _ h => (isSystem_lmul h.1 h.2).mono (add_halves ε).le

theorem high {V} (c : IsConvex D) (h : Tendsto V iteratedPairUltrafilter (X.systems D)) : g.High (g.rank D) fun q => tens (V (outer q)) (od '' g.Y q.2.2) := fun _ p =>
  eventually_outer.2 <| (h.eventually (g.isFinite.row c (lt_add_of_pos_right _ p) p)).mono fun _ h => h.mono fun m h => h.of ((Under.move odd (g.finite_Y m)).tens_left _)

structure Carries : Prop where
  κ : Z.κ = g.κ
  const (a) : f (emb B.L X.F a) ∈ range (emb B'.L X'.F)
  le {N : Set X.F} {Λ : ℝ} : N.Finite → 0 < Λ → excess B.L Λ N ∅ ≤ excess B'.L Λ (f '' N) ∅

namespace Carries

variable {Z f g} (h : g.Carries Z f)
include h

theorem dimLe (k : g.High r N) (r0 : 0 ≤ r) : DimLe X'.F tripleUltrafilter (Z.κ ·.2.2) (fun q => S.x '' (f '' N q)) (fun _ => ∅) r :=
  .of_near r0 fun ε p => (k ε p).mono fun _ k => (close_empty.2 ((S.hasFewFunctions_image (few_image_of_few f h.const k)).weaken le_rfl (by rw [h.κ, mul_comm]))).2

theorem Rk_le (k : g.High (g.rank D) N) : Rk (limit Z S f N) ⊥ ≤ .ofReal (g.rank D) :=
  (Rk.anti_right Ambient.of_empty.le).trans (Ambient.Rk_of_le (h.dimLe S k Terms.rank_nonneg))

theorem eventually_few_of_rank_limit_lt (k : g.High (g.rank D) N) (fin : ∀ q, (N q).Finite) (l : Rk (limit Z S f N) ⊥ < .ofReal r) {δ} (p : 0 < δ) : ∀ᶠ q : I in tripleUltrafilter, HasFewFunctions B.L δ (r * g.κ q.2.2) (N q) := by
  obtain ⟨t, t0, l, u⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  have dim := Ambient.dimLe_of_Rk (K := X'.F) (U := tripleUltrafilter) (κ := (Z.κ ·.2.2)) (B := fun _ => ∅) (fun q => Z.pos q.2.2) (fun q => ((fin q).image f).image S.x)
    (fun _ => finite_empty) (h.dimLe S k Terms.rank_nonneg) t0 ((Rk.anti_right bot_le).trans l.le)
  rw [h.κ] at dim
  replace dim : DimLe B.L tripleUltrafilter (g.κ ·.2.2) N (fun _ => ∅) t := fun Λ z ε p => (dim Λ z ε p).mono fun q k =>
    have pos := mul_pos ((generic g.pos).pos q.2.2) z
    (mul_le_mul_of_nonneg_left ((h.le (fin q) pos).trans (S.le ((fin q).image f) pos)) z.le).trans k
  replace u := sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 u).1
  exact (dim.near (lt_min p u)).mono fun q k => (close_empty.1 ⟨by positivity, k⟩).weaken (min_le_left ..) (by grw [min_le_right, add_sub_cancel, mul_comm])

theorem le_Rk (k : g.High (g.rank D) N) (fin : ∀ q, (N q).Finite) (low : g.Low r N') (u : ∀ q, Under B.L 0 (N' q) (N q)) : .ofReal r ≤ Rk (limit Z S f N) ⊥ :=
  not_lt.1 fun l =>
    let ⟨_, _, l, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 l; let ⟨_, p, no⟩ := low _ (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1
    let ⟨q, no, k⟩ := (no.and (h.eventually_few_of_rank_limit_lt S k fin l p)).exists; no (k.of (u q))

theorem Rk_whole_le (c : IsConvex D) : Rk (g.whole Z S f D) ⊥ ≤ .ofReal (g.rank D) :=
  have : Nonempty (Systems X D) := ⟨fun _ => ∅, tendsto_systems.2 fun _ p => .of_forall fun _ => isSystem_empty p⟩
  (Rk.closure_left ..).trans_le <| gauge_directed _ (fun V W => ⟨⟨_, systems_union V.2 W.2⟩, limit_mono Z S f fun _ => tens_mono subset_union_left le_rfl,
    limit_mono Z S f fun _ => tens_mono subset_union_right le_rfl⟩) fun V => h.Rk_le S (g.high c V.2)

theorem le_piece {W : ℕ → Set X.F} (c : IsConvex D) (w : Tendsto W atTop (X.systems D)) (fin : ∀ j, (W j).Finite) (low : g.Low (g.rank D) fun q => tens (W q.1) (g.Y q.2.2)) :
    .ofReal (g.rank D) ≤ Rk (g.piece Z S f (W ·.1)) ⊥ ∧ g.piece Z S f (W ·.1) ≤ g.whole Z S f D := by
  replace w : Tendsto (fun i : ℕ × ℕ => W i.1) iteratedPairUltrafilter (X.systems D) := (w.mono_left Nat.hyperfilter_le_atTop).comp tendsto_fst_pairFilter
  refine ⟨h.le_Rk S (g.high (V := (W ·.1)) c w) (fun q => ?_) low fun q => ?_, g.piece_le Z S f w⟩ <;> dsimp only [outer]
  · exact finite_tens (fin q.1) ((g.finite_Y _).image _)
  · exact .tens_left (Under.under_move_image (K := B.L) odd (g.finite_Y q.2.2)) _

theorem Rk_whole (c : IsConvex D) : Rk (g.whole Z S f D) ⊥ = .ofReal (g.rank D) :=
  let ⟨_, w, fin, low⟩ := (generic g.pos).exists_filling B.L g.Y (D := D) fun _ => isSystem_empty
  have k := h.le_piece S c w (fin · |>.1) fun s l => (low s l).imp fun _ => And.imp_right eventually_ends
  (h.Rk_whole_le S c).antisymm (k.1.trans (Rk.mono_left k.2))

theorem image [Fintype ι] {a : ι → _} {D : ι → _} (c : IsConvex L) (cv : ∀ j, IsConvex (D j)) (m : ∀ j, mk₂ (a j) ∈ secs X L)
    (l : Rk (⨆ j, (g.whole Z S f (D j)).map (act Z S f (ev (mk₂ (a j))))) ⊥ < .ofReal r) {δ} (p : 0 < δ) : (generic g.pos).Image B.L g.Y a δ r D := by_contra fun no => by
  obtain ⟨V, bad⟩ := exists_diagonal_choice_pair (p := fun k i (V : ι → Finset X.F) => (∀ j, X.IsSystem (1 / (k + 1)) (D j) (V j)) ∧
      ¬∀ᶠ m in late, HasFewFunctions B.L δ (r * g.κ m) (tens (comb (a · i) (V ·)) (g.Y m))) fun n =>
    (Ultrafilter.eventually_not.2 fun k => no ⟨_, Nat.one_div_pos_of_nat (n := n), k⟩).mono fun i k => by
      obtain ⟨V, v, k⟩ := not_forall₂.1 k
      lift V to ι → Finset X.F using fun j => (v j).1
      exact ⟨V, fun _ l => ⟨fun j => (v j).mono (by gcongr), k⟩⟩
  have lim (j) : Tendsto (fun i => (V i j : Set X.F)) iteratedPairUltrafilter (X.systems (D j)) :=
    tendsto_systems.2 fun ε z => let ⟨k, l⟩ := exists_nat_one_div_lt z; (bad k).mono fun _ h => (h.1 j).mono l.le
  obtain ⟨E, e, system⟩ := exists_comb c cv m
  have := h.eventually_few_of_rank_limit_lt S (g.high (V := fun i => comb (a · i) (V i ·)) e fun U u => let ⟨ε, z, h⟩ := system U u
      (h.and (eventually_all.2 fun j => tendsto_systems.1 (lim j) ε z)).mono fun _ h => h.1 _ h.2)
    (fun _ => finite_tens (finite_comb fun _ => Finset.finite_toSet _) ((g.finite_Y _).image _)) (l.trans_le' (Rk.mono_left ?_)) p
  · obtain ⟨i, k, bad⟩ := ((eventually_outer.1 this).and (bad 0)).exists
    exact bad.2 (k.mono fun m k => k.of ((Under.under_move_image odd (g.finite_Y m)).tens_left _))
  refine ((limit_mono Z S f fun q => ?_).trans (limit_iUnion Z S f fun j q => tens (tens {a j (outer q)} (V (outer q) j)) (od '' g.Y q.2.2))).trans
    (iSup_mono fun j => le_trans ?_ (Submodule.map_mono (g.piece_le Z S f (systems_move (lim j) odd))))
  · simp only [comb, tens_eq _ (od '' _), image2_iUnion_left, subset_rfl]
  rw [show ev (mk₂ (a j)) = mk₂ (ev <| a j ·) from move_mk₂ .., map_limit]
  exact limit_mono Z S f fun q => by rw [single_tens, tens_lmul]; rfl

theorem koszulHomologyLength_whole_eq_zero {x} (chart : X.self.all.IsChart L x) (c : IsConvex D) : koszulHomologyLength₂ Rk (act Z S f) (X.self.fn <| x ·) (fun n => g.whole Z S f (D + n • L)) = 0 := by
  obtain ⟨⟨e, -, u, -⟩, Q, q⟩ := And.intro (Hall.exists_units (Finset (Fin (d + 1))) X.k countable_empty) (X.exists_near c)
  obtain ⟨a, eq, R, near, spans⟩ := exists_spans chart u
  have row {D Q} (q : X.Near D Q) (n : ℕ) : X.Near (D + n • L) (Q + n • R) := q.add (by simpa only [Nat.cast_smul_eq_nsmul] using near.nat n)
  have central (i) : X.self.fn (x i) ∈ Subring.center _ := Subring.mem_center_iff.2 <| (UltraPower.mk_surjective late).forall.2 fun s =>
    Commute.map (Subring.mem_center_iff.1 (x i).2 s) X.self.fn
  have mem (i) : X.self.fn (x i) ∈ secs X L := by obtain ⟨_, x, near, k, rfl⟩ := chart; exact fn_mem_secs_of_near near fun n => (k n).mem i
  have sum := koszulHomologyLength_add_eq_sum Rk (act Z S f) (N := fun n => g.whole Z S f (D + n • L)) (u.map (ev.comp (X.self.embed.comp (emb X.k X.F)).toRingHom)) central
    (fun i j _ v m => g.whole_mono Z S f (zero_add _).le (g.whole_maps Z S f (Near.zero (X := X)).1 (const_mem (e i j)) _ m))
    fun i n v m => g.whole_mono Z S f (le_of_eq (by module)) (g.whole_maps Z S f near.1 (mem i) _ m)
  have same (T) : column (fun i j => ev.comp (X.self.embed.comp (emb X.k X.F)).toRingHom (e i j)) (X.self.fn <| x ·) T = ev (mk₂ (a T)) := by
    rw [(eq T).1, map_column]; simp only [ev_central (central _)]; rfl
  simp only [same, h.Rk_whole S (row q _).1] at sum
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Terms.rank_nonneg] at sum
  have n0 : (0 : ℝ) < 2 * Fintype.card (Finset (Fin (d + 1))) := by positivity
  refine le_zero_iff.1 (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans sum.le)) (sum.trans_le ?_))
  rw [zero_add, ← mul_inv_cancel_left₀ n0.ne' (Finset.sum ..), ENNReal.ofReal_mul n0.le]
  refine mul_le_mul' (by simp) (not_lt.1 fun lt => ?_)
  obtain ⟨r, -, l, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
  refine lt.not_ge (ENNReal.ofReal_le_ofReal ?_)
  have rows (T : Finset (Fin (d + 1))) := row q T.card
  have image (δ) := h.image S (δ := δ) near.1 (rows · |>.1) (eq · |>.2) l
  have := g.le_image near.1 (eq · |>.2) rows (ENNReal.ofReal_pos.1 (pos_of_gt l)) (inv_pos.2 n0).le (fun U W w ρ z lt => ?_) image (rows · |>.1) zero_le_one
    fun _ _ _ => (one_mul _).le
  · simpa only [one_mul] using this
  simpa only [add_right_comm Q W] using spans (q.add w) ρ z (by simpa only [add_right_comm D U] using (lt_inv_mul_iff₀ n0).1 lt)

variable {V : ℕ → Set X.F} (fills : g.Fills V) (seed : Z.A = fun m => f '' tens (V m) (g.Y m))
include fills seed

theorem closure_seed : Rk.closure (span _ (Z.gens S)) = g.whole Z S f majorant := by
  obtain ⟨W, w, fin, low, high⟩ := fills.same
  have top : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  have eq : span _ (Z.gens S) = limit Z S f fun q => od '' tens (V q.2.2) (g.Y q.2.2) := by simp only [Z.span_gens S, limit, seed, image_image, map_oddEmbedding]
  replace high : g.High (g.rank majorant) fun q => tens (W q.1) (od '' g.Y q.2.2) ∪ od '' tens (V q.2.2) (g.Y q.2.2) := fun ε p => (high ε p).mono fun q k => by
    obtain ⟨π, e⟩ := exists_regroup X.F
    have := k.of (.copy π _)
    dsimp only at this
    rwa [tens_eq (_ ∪ _), image2_union_left, ← tens_eq, ← tens_eq, ← tens_one, ← one_tens, image_union, e, e, one_tens, one_tens] at this
  have same {N N' : Submodule (UltraPower X'.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S)} (l : N ≤ N') (a : .ofReal (g.rank majorant) ≤ Rk N ⊥) (b : Rk N' ⊥ ≤ .ofReal (g.rank majorant)) :
      Rk.closure N = Rk.closure N' := (Rk.closed_closure _).eq_of_le (Rk.closure_mono l) bot_le (by simpa using b.trans a)
    (by simpa using ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono_left l).trans b))
  obtain ⟨large, le⟩ := h.le_piece S top w fin low
  rw [eq, same (limit_mono Z S f fun _ => subset_union_right) (h.le_Rk S (fun ε p => (high ε p).mono fun _ k => k.of (.of_subset subset_union_right))
      (fun _ => (finite_tens (fills.finite _) (g.finite_Y _)).image _) fills.low fun _ => .under_move_image odd (finite_tens (fills.finite _) (g.finite_Y _))) (h.Rk_le S high)]
  exact (same (limit_mono Z S f fun _ => subset_union_left) large (h.Rk_le S high)).symm.trans ((same le large (h.Rk_whole_le S top)).trans (Rk.closed_closure _).closure_eq)

theorem rows_eq (c : IsConvex D) (z : 0 ≤ D) : rows Z S f D = g.whole Z S f (D + majorant) := by
  have top : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  have base := h.closure_seed S fills seed
  have le : rows Z S f D ≤ g.whole Z S f (D + majorant) := le_trans (Rk.closure_mono <| span_le.2 <| image2_subset_iff.2 fun s m => forall_mem_image2.2 fun _ _ v k =>
    g.whole_maps Z S f c m _ (base.le (Rk.le_closure _ (Submodule.smul_mem _ _ (subset_span k))))) (Rk.closed_closure _).closure_eq.le
  have rank := h.Rk_whole S (Divisors.add_mem c top)
  refine (Rk.closed_closure _).eq_of_le le bot_le (rank.trans_le (not_lt.1 fun lt => ?_)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono_left le).trans rank.le))
  obtain ⟨r, -, l, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨θ, θ0, θ1, lt⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r < θ ^ d * g.rank (D + majorant) :=
    let ⟨θ, a, b, k⟩ := Terms.exists_shrink d (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1; ⟨θ, mod_cast a, mod_cast b, k⟩
  refine l.not_ge ((ENNReal.ofReal_le_ofReal (lt.le.trans (g.shrink c top θ0.le θ1.le))).trans
    ((h.Rk_whole S (Divisors.add_mem c (Divisors.smul_mem θ0.le top))).ge.trans (Rk.mono_left ?_)))
  obtain ⟨M, bound⟩ := Divisors.exists_le c
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop d).and ((tendsto_const_div_atTop_nhds_zero_nat (d * M)).eventually_le_const (sub_pos.2 θ1))).exists
  have cL : IsConvex ((n : ℝ)⁻¹ • D) := Divisors.smul_mem (by positivity) c
  obtain ⟨x, chart, mem, -⟩ := X.self.all.params cL
  have this (k : ℕ) : g.whole Z S f (θ • majorant + k • (n : ℝ)⁻¹ • D + d • (n : ℝ)⁻¹ • D) ≤ rows Z S f (k • (n : ℝ)⁻¹ • D) := by
    induction k with
    | zero =>
      refine (g.whole_mono Z S f fun p => ?_).trans (base.ge.trans (Rk.closure_mono (Submodule.span_mono fun v m =>
        ⟨1, one_mem_secs_of_nonneg (by simp), v, (Z.isPlain S).subset_seed m, by simp⟩)))
      have := majorant_pos p
      simp only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      grw [nsmul_eq_mul, le_abs_self (D p), bound]; linear_combination majorant p * small
    | succ k ih =>
      refine (g.whole_mono Z S f (le_of_eq (by module))).trans (succ_le_of_flaw_eq_zero Rk (h.koszulHomologyLength_whole_eq_zero S chart (Divisors.add_mem (Divisors.smul_mem θ0.le top)
        (nsmul_mem (S := (convex P).Convex) cL k))) (Rk.closed_closure _) fun i v m => ?_)
      rw [succ_nsmul']; exact rows_maps Z S f (mem_secs_of_mem_self_secs cL ⟨_, mem i, rfl⟩) _ (ih m)
  have last := this n
  rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ (by norm_cast; omega), add_comm _ D] at last
  exact (g.whole_mono Z S f (le_add_of_nonneg_right (nsmul_nonneg (smul_nonneg (by positivity) z) d))).trans last

theorem isRegular : IsRegular Z S f := fun L _ D chart c a b => by
  have cL : IsConvex L := let ⟨_, _, near, _⟩ := chart; near.1
  simpa only [h.rows_eq S fills seed (Divisors.add_mem c (nsmul_mem (S := (convex P).Convex) cL _)) (add_nonneg b (nsmul_nonneg a _)),
    add_right_comm D majorant] using h.koszulHomologyLength_whole_eq_zero S chart (Divisors.add_mem c Divisors.majorant_mem)

end FormsAsCovers.Summit.Far.Regular.Germ.Carries
