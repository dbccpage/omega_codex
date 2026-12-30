import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.ExtensionBoxes
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Main
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Seesaw
open Shtuka₂ FiniteCoverTheory.Flags Filter Av Fibre Carrier

variable {I : Index} {X : Primes} {W : Ground X.G} (L : X.Laws W) {ι : Type} [Fintype ι] {R A : Carrier I} {B B' : FinAb I}
  {C : Marks W B} {M : Marking X ι A} {π : A.To B} {t D r u : I.K}

theorem av_turn_one_zero (C : Marks W B) : (C.turn 1).av (0 : I.K).out = C.av 0 :=
  State.ext <| ((C.av_turn_is_translateAverage _ 1).congr ((Index.K.out_zero I).mono fun _ e => by rw [e]; rfl)).unique (C.av_is_translateAverage 0)

theorem loc_eq (h : C.Realises M t π D r) {Y} (le : Y ≤ (W.gen I).box M.width t) :
    C.loc 0 (Y.state π) = (W.pretheory I).gain M 0 Y + D * (Y.state π).dim := by
  have := h.loc_eq 1 0 le
  rw [Marking.turn_one, ← (h.faithful.mono le).dim_state] at this
  exact ((is_loc C (Flag.is_out _)).unique (Marks.is_loc _ _ (Flag.is_out _))
    ((Index.K.out_zero I).mono fun _ e => by simp [e])).trans this

theorem isLayer (h : C.Realises M t π D r) (le : u ≤ r) : (C.av 0).IsLayer (D - u) ((L.piece M t 0 u).state π) := by
  simpa only [av_turn_one_zero, Marking.turn_one] using (L.isPiece h le 1 0).isLayer

theorem dim_above (h : C.Realises M t π D r) (le : u ≤ r) : ((C.av 0).above (D - u)).dim = L.h0 M t u :=
  av_turn_one_zero C ▸ (h.isMax le 1 0).unique (L.isMax_turn M t u 1 0)

theorem above_mono {φ : Fibre I} {Y Z : φ.State B} (h : Y ≤ Z) (u) : Y.above u ≤ Z.above u :=
  State.above_le_iff.2 (h.trans (State.above_le_iff.1 le_rfl))

theorem mor_of_level {C' : Marks W B} {S p α u'} {Ω : Space I} {b : ∀ i, Ω i → ℤ} (h : L.HasLevel M p none t u Ω.size α)
    (real : C.Realises M t π D r) (lt : u < u') (le : u' ≤ r) (maps : C.Maps C' (.id B)) (marked : C'.IsSupportedAtGoodPrimes L.toLaws S)
    (free : ∀ᶠ i in I.𝒰, L.Good (p.out i) ∧ p.out i ∉ S i) (small : ∀ i x, |b i x| ≤ Nat.card (Ω i)) (ξ σ) :
    Flag.Mor (fun i x => b i x • π i (α.out i)) (Fibre.one _ Ω (D - u')) (((C'.turn σ).av ξ).red (L.toSpot p 1)).flag := by
  obtain ⟨ξ', σ', mem, -, e⟩ := marked.exists_period (v := fun i => (p.out i, 1)) free 0 ξ σ
  have s := (p.is_log.tame.of_le (f := ξ') (mem.mono fun i h => by simpa [abs_of_nonneg h.1] using h.2)).is
  have near := (C'.turn σ').average_le_shift ((I.st ξ').is_out.sub s).abs
  rw [sub_self (I.st ξ'), abs_zero, zero_mul, State.zero_smul, State.add_bot] at near
  have maps : (C.turn σ').Maps (C'.turn σ') (.id B) := Index.Tiny.mono maps <| .of_forall fun i =>
    (congrArg (|· ^ 2 / I.U i|) (mass_colour (fun v => W.sheared _ (C.flag i v) (C'.flag i v)) σ'⁻¹)).le
  have ray := ((State.smul_le_smul le_rfl (h.ray_le lt (I.st ξ') (.inl rfl) π)).trans
    ((L.isPiece real le σ' _).isLayer.red (L.toSpot p 1)).smul_le).trans
      ((State.red_mono _ ((State.map_id.ge.trans maps.map_av_le_av).trans near)).trans e.ge)
  have := ((spans_ray (φ := L.spot p 1) (α := fun i => π i (α.out i)) Ω.is_size _).1 le_rfl Ω _ (.of_forall fun i x =>
    ⟨b i x, by rw [Real.exp_log (mod_cast Nat.card_pos)]; exact mod_cast small i x, rfl⟩)).smul (D - u')
  rw [Flag.smul_one (by linarith [real.lt]), mul_one] at this
  exact Flag.Mor.comp (g := .id B) (State.le_iff_mor.1 ray) this

theorem filtered {G : Extension X ι R A} {w ε φ s} {Y : (W.gen I).Noise A}
    (h : G.Filtered (L.theory I) w t ε Y φ) (hs : 0 ≤ s) (pos : 0 < ε) (real : C.Realises G.sub t π D r)
    (le : ε⁻¹ + 1 ≤ r) (C' : Marks W B') (f) (eq : ∀ Z ≤ (W.gen I).box G.sub.width t, (extend C' C f).loc 0 (.prod 1 (Z.state π)) =
      (W.pretheory I).gain (G.total w) 0 (((W.gen I).box w s).prod Z) + D * (B'.size + (Z.state π).dim)) :
    ∃ Z : (W.generic I).State B, Z.flag.sqDist₂ (C.av 0).flag ≤ ε⁻¹ * (ε⁻¹ * ε⁻¹) ∧
      Z.StateTrueHeightLE 0 ((extend C' C f).loc 0 (.prod (D • 1) Z) - D * (D * B'.size) - Z.pair (C.av 0) + (D - (D - ε⁻¹ - 1)) * ε ^ 2) := by
  have pos := inv_pos.2 pos
  have lt := real.lt
  have sub : Y ≤ (W.gen I).box G.sub.width t := h.le_box
  have box := isLayer L real (show ε⁻¹ ≤ r by linarith)
  rw [show L.piece G.sub t 0 ε⁻¹ = (W.gen I).box G.sub.width t from h.whole] at box
  have gap (v) : (Y.state π).gap ((L.piece G.sub t 0 v).state π) = (W.generic I).rank.gap Y (L.piece G.sub t 0 v) := by
    rw [State.gap, ← Model.Noise.state_sup, (real.faithful.mono (sup_le sub (L.piece_le ..))).dim_state,
      (real.faithful.mono (L.piece_le ..)).dim_state, Model.Rank.gap]
  have layer {x} (k : D - ε⁻¹ ≤ x) : (C.av 0).IsLayer x ((L.piece G.sub t 0 (D - x)).state π) := by
    simpa using isLayer L real (show D - x ≤ r by linarith)
  refine ⟨_, ?_, ht_raised C' C f (Y.isSelfPairedNoise_state π) (Model.Noise.state_mono sub) box
    (Flag.Neutral.ht (Model.Noise.neutral_box _ _ _ π).flag) ⟨by linarith, by linarith⟩ (sq_nonneg ε) ?_ fun x k => ?_⟩
  · have := State.Seesaw.sqDist_sup_smul_le (b := ε⁻¹) (Y.isSelfPairedNoise_state π) (layer (by linarith))
      ((State.smul_le_smul le_rfl (Model.Noise.state_mono sub)).trans box.smul_le) box.pos.le pos.le
    rw [sub_add_cancel, sub_self, gap] at this
    exact this.trans (by gcongr; exact h.gap_le)
  · rw [eq _ le_rfl, loc_eq real le_rfl, mul_add, add_assoc, add_comm (D * _)]
    exact add_le_add (h.exact hs) le_rfl
  obtain ⟨H, ht, short⟩ := h.shortfall (v := D - x) ⟨by linarith [k.2], by linarith [k.1]⟩ hs
  have inside := sup_le (L.piece_le G.sub t 0 (D - x)) sub
  have int := h.internal
  have := State.Seesaw.pair_add_le (Y := C.av 0) (ψ := fun x => φ (D - x)) ((L.piece G.sub t 0 (D - x) ⊔ Y).isSelfPairedNoise_state π)
    (by fun_prop) box.pos.le k.1 fun y m => ⟨_, layer m.1, fun y' m' => by
      have : φ _ - φ _ ≤ _ * (W.generic I).rank.gap Y (L.piece G.sub t 0 (D - y)) :=
        h.sub_le (v := D - y) (v' := D - y') (by linarith [m.2, k.2]) (by linarith [m'.2]) (by linarith [m'.1])
      rw [← gap, sub_sub_sub_cancel_left] at this
      exact this.trans (mul_le_mul_of_nonneg_left (State.gap_mono (Model.Noise.state_mono le_sup_right) le_rfl) (sub_nonneg.2 m'.2))⟩
  refine ⟨_, H, layer k.1, ?_⟩
  rw [← Model.Noise.state_sup, eq _ inside]
  refine ⟨(ht _ π).mono_scale ((Index.K.out_zero I).mono fun _ => le_of_eq), ?_⟩
  have e := dim_above L real (show D - x ≤ r by linarith [k.1])
  rw [sub_sub_cancel] at this e
  change L.h0 _ _ _ ≤ (W.pretheory I).gain _ _ (((W.gen I).box w s).prod (L.piece _ _ _ _ ⊔ Y)) - _ +
    _ * (W.generic I).rank.dim (L.piece _ _ _ _ ⊔ Y) + _ + _ at short
  rw [← (real.faithful.mono inside).dim_state] at short
  linarith [h.last]

theorem box_const (N : Model I) (a s : I.K) : N.box (.const R a) s = N.box 0 (a + s) := by
  ext x
  simp only [Model.mem_box_iff]
  refine forall_congr' fun j => ?_
  by_cases z : ∀ᶠ i in I.𝒰, j i = none
  · simp [Hom.proj_none z]
  rw [BoxModel.val_zero, zero_add, ((Widths.const R a).is_val j).unique a.is_out ((Ultrafilter.eventually_not.2 z).mono fun i z => by
    obtain ⟨k, z⟩ := Option.ne_none_iff_exists'.1 z
    rw [z]; rfl)]

theorem energy_le {G : Extension X ι (int I) A} {N f a b c} (K : Frame L G.sub.primes) (fit : Fits W G.sub t N)
    (box : (W.gen I).box (0 : (int I).Widths) t ≤ (W.gen I).box 0 N.int.size)
    (hf : IsShear G N f) (z : Rep N ((W.gen I).box (0 : (int I).Widths) t)) (y : Rep N ((W.gen I).box G.sub.width t))
    (ht : 0 ≤ t) (le : a ≤ b) (lt : G.sub.up + b < |K.Δ|)
    (h : ∀ x ∈ Set.Icc a b, c ≤ L.h0 G.sub t x + x * t - L.h0 (G.total 0) t x) :
    let C := K.twisted G.sub rfl y; let Z := (extend (z.marks C.twist) C.marks f).av 0
    Z.pair Z - (C.marks.av 0).pair (C.marks.av 0) - C.twist.total ^ 2 * t ≤ -(2 * c * (b - a)) := by
  intro C Z
  let d := congruenceDepths L G.sub (A.toQuot N)
  have total : C.twist.total = G.sub.down + |K.Δ| := by simp [C]
  have real : C.marks.Realises G.sub t (A.toQuot N) _ b := K.realises rfl fit (A.toQuot_eq_zero N) y.is y.chart lt
    (.of_forall fun _ _ => rfl)
  have real' := K.realises_extend rfl (fit.total box) hf z y rfl lt ((d.twist _).add (z.marks K.weights)) fun i v => by
    rw [Marks.add_flag, twist_flag]; rfl
  rw [← total] at real real'
  have maps : (z.marks C.twist).Maps ((d.twist _).add (z.marks K.weights)) (.id _) := by
    have e (i v) : (z.marks C.twist).flag i v = _ := GaussianFoundations.Flag.add_smul (z.flag i) (d.nonneg i v) (K.weights.nonneg i v)
    simp only [Marks.Maps, e]
    exact Heights.Maps.add (z.marks d).maps_twist (z.marks K.weights).maps_self (z.marks d).isTame (z.marks K.weights).isTame
      (d.twist _).isTame (z.marks K.weights).isTame
  have n := ((W.gen I).box 0 t).isSelfPairedNoise_state ((int I).toQuot N)
  have dim : (((W.gen I).box 0 t).state ((int I).toQuot N)).dim = t := by
    rw [(Model.Noise.faithful box ((int I).separates_toQuot N le_rfl)).dim_state, Model.box_zero, Model.Rank.dim_β _ ht]
  have pos := C.twist.total_nonneg
  have := State.Seesaw.energy_le (c := c) (sub_nonneg.2 real.lt.le) (sub_le_sub_left le _)
    (fun _ => above_extend_le (z.marks C.twist) C.marks f) fun x m => by
      obtain ⟨x, rfl⟩ : ∃ y, C.twist.total - y = x := ⟨_, sub_sub_cancel _ _⟩
      have m : x ∈ Set.Icc a b := ⟨by linarith [m.2], by linarith [m.1]⟩
      have l := isLayer L real m.2
      have h₁ := State.dim_mono (above_mono (State.map_id.ge.trans (Marks.Maps.map_av_le_av (ξ := 0) (maps_extend C.marks f maps)))
        (C.twist.total - x))
      have h₂ := State.pair_le_above (Y := ((z.marks C.twist).prod C.marks).av 0) (n.prod l.isSelfPairedNoise).le_one l.pos.le
      rw [dim_above L real' m.2] at h₁
      nth_rw 1 [Marks.average_prod₂] at h₂
      rw [Marks.average_marks_eq_total_smul, State.pair_prod, State.smul_pair pos, n.pair_self, State.dim_prod, dim, ((State.isLayer_iff l.pos).1 l).2,
        dim_above L real m.2] at h₂
      linarith [h x m]
  rw [Marks.average_prod₂, Marks.average_marks_eq_total_smul, State.pair_prod, State.smul_pair pos, State.pair_smul pos, n.pair_self, dim] at this
  linarith

theorem conductor_le (M : Marking X ι A) {p₀ : I.P} {p : ℕ} {c : I.K} (out : ∀ᶠ i in I.𝒰, p₀.out i = p)
    (free : ∀ b, p₀ ∉ M.primes b) (pos : 0 < c) (h : M.logConductor p₀ ≤ c.log) : ∀ᶠ i in I.𝒰,
    let s (b) := (M.primes b).set i; let S := insert (L.fresh p s) (Finset.univ.biUnion s)
    p ∉ S ∧ Real.log (I.U i) + ∑ q ∈ S, Real.log q ≤ (5 * c).out i := by
  filter_upwards [out, eventually_all.2 fun b => Ultrafilter.eventually_not.2 (free b), M.out_disjoint, c.out_pos pos,
    (Real.tendsto_log_atTop.comp I.tendsto).eventually_ge_atTop L.exists_fresh.choose,
    ((I.is_ofNat 4).mul c.is_out).eventually_lt (5 * c).is_out (by linarith),
    (M.is_logConductor p₀).eventually_lt (((I.is_ofNat 2).mul c.is_out).log (by positivity))
      (h.trans_lt (Index.K.log_lt_log pos (by linarith)))] with i out free d pos (large : _ ≤ Real.log _) five h s S
  subst out
  have free : p₀.out i ∉ Finset.univ.biUnion s := by simpa using free
  obtain ⟨-, a, b⟩ := (L.exists_fresh.choose_spec (insert (p₀.out i) (.biUnion .univ s))).choose_spec
  replace b : Real.log (L.fresh (p₀.out i) s) ≤ _ := b.trans_eq (congrArg _ (Finset.sum_insert free))
  have e : ∑ q ∈ .biUnion .univ s, Real.log (q : ℕ) = ∑ b, ∑ q ∈ (M.primes b).set i, Real.log q :=
    Finset.sum_biUnion fun b _ b' _ ne => Finset.disjoint_left.2 fun k x y => ne (d b b' k x y)
  refine ⟨fun m => (Finset.mem_insert.1 m).elim (L.fresh_spec _ _).2.1.symm free, ?_⟩
  rw [Finset.sum_insert (show L.fresh (p₀.out i) s ∉ _ from mt Finset.mem_insert_of_mem a)]
  linarith [lt_of_not_ge fun k => h.not_ge (Real.log_le_log (by positivity) k), Real.log_natCast_nonneg (p₀.out i)]

theorem gain_total (T : Pretheory I X) (G : Extension X ι R A) (w w' ξ Y) : T.gain (G.total w) ξ Y = T.gain (G.total w') ξ Y := by
  simp only [Pretheory.gain, Extension.total_mark, Extension.total_primes]

namespace Frame
variable {L} {s : ι → PrimeSet I} (K : Frame L s) {N : Modulus I} {Y : (W.gen I).Noise A} {E : Extension X ι R A}
  (e : E.sub.primes = s) (y : Rep N Y) {f : ∀ i, ℕ → R.quot N i →+ A.quot N i}

theorem total_twist : (K.twisted E.sub e y).twist.total = E.sub.down + |K.Δ| := by simp

theorem mor_gated {w p α} {Ω : Space I} {b : ∀ i, Ω i → ℤ} (hY : Y = (W.gen I).box E.sub.width Ω.size) (hf : IsShear E N f)
    (fit : Fits W (E.total w) Ω.size N) (x : Rep N ((W.gen I).box w Ω.size)) (h : L.HasLevel (E.total w) p none Ω.size u Ω.size α)
    (lt : u < r) (deep : E.sub.up + r < |K.Δ|) (free : ∀ᶠ i in I.𝒰, L.Good (p.out i) ∧ p.out i ∉ K.supp i)
    (small : ∀ i x, |b i x| ≤ Nat.card (Ω i)) (ξ σ) :
    Flag.Mor (fun i x => b i x • toProd R A N i (α.out i)) (Fibre.one _ Ω ((K.twisted E.sub e y).twist.total - r))
      (((((K.twisted E.sub e y).gated f).marks.turn σ).av ξ).red (L.toSpot p 1)).flag := by
  let B := ((congruenceDepths L E.sub (A.toQuot N)).twist _).add (x.marks K.weights)
  rw [total_twist]
  exact mor_of_level L h (K.realises_extend e fit hf x y hY deep B fun i v => by rw [Marks.add_flag, twist_flag]; rfl) lt le_rfl
    (C' := ((K.twisted E.sub e y).gated f).marks) (maps_extend _ f B.maps_twist) (Twisted.marked _) free small ξ σ

theorem loc_gated {m} (hY : Y = (W.gen I).box E.sub.width t) (hf : IsShear E N f) (fit : Fits W E.sub t N)
    (Z) (le : Z ≤ (W.gen I).box E.sub.width t) :
    (extend ((K.twisted E.sub e y).twist.twist (R.quot N)) (K.twisted E.sub e y).marks f).loc 0 (.prod 1 (Z.state (A.toQuot N))) =
      (W.pretheory I).gain (E.total (.const R m)) 0 (((W.gen I).box (.const R m) (N.int.size - m)).prod Z) +
        (K.twisted E.sub e y).twist.total * ((R.quot N).size + (Z.state (A.toQuot N)).dim) := by
  have full : (W.gen I).box (.const R (N.int.size - t)) t = (W.gen I).box 0 N.int.size := by rw [box_const, sub_add_cancel]
  have real := K.realises_extend (u := -E.sub.up - 1) e (fit.total full.le) hf
    ⟨fun _ => W.whole _ (-1), by rw [full, state_full]; exact Fibre.is_one I.is_one, fun _ => isChartFlag_whole _ _⟩ y hY
    (by linarith [abs_nonneg K.Δ]) ((K.twisted E.sub e y).twist.twist _) fun i v => by
      rw [twist_flag, W.dil_whole _ (K.weights.nonneg i v), W.whole_add_whole, mul_neg_one, ← neg_add]; rfl
  have := loc_eq real (Y := ((W.gen I).box 0 N.int.size).prod Z) (by
    rw [Extension.total_width, Model.box_prod]; exact Model.Noise.prod_mono full.ge le)
  rw [state_prod, state_full, State.dim_prod, State.dim_one, gain_total _ _ _ (.const R m)] at this
  rwa [box_const, add_sub_cancel, total_twist]

end Frame

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Primes.Laws.hasSeesaw (I : Index) : (L.theory I).HasSeesaw := by
  intro p good
  obtain ⟨k, κ, energy⟩ := energy (I := I) L.toLaws (L.good good).1
  refine ⟨10 * κ + (9 + k), ?_⟩
  intro ι _ R A F G m p₀ ρ α t u c ε Y φ hp ht hu hc ⟨hε, half⟩ tight vec cond small filt v v' hv lt
  by_contra! big
  have out : ∀ᶠ i in I.𝒰, p₀.out i = p := (p₀.out_val.and (Index.Z.out_intCast I p)).mono fun i h =>
    Nat.cast_injective (h.1.symm.trans (by simpa [hp] using h.2))
  have level := (L.lack_eq_zero vec.free).1 (vec.lack t ht.le)
  rw [zero_add] at level
  obtain ⟨N, fitF, fitG, ⟨y⟩, ⟨r⟩, boxCrystallineQuotientExists_holds, boxZ, long, Ω', Ω, e, high, low, rfl, he, short, is⟩ :=
    ((eventually_fits L F t).and <| (eventually_fits L G t).and <| (eventually_rep W G.sub.width t).and <|
      (eventually_rep W (.const R m) t).and <| (eventually_box ((W.gen I).box (.const R m) t)).and <|
      (eventually_box ((W.gen I).box (0 : (int I).Widths) t)).and <| (eventually_size m).and (eventually_digits W ht.le)).exists
  obtain ⟨f, hf⟩ := exists_isShear G N
  obtain ⟨b, b₁, b₂, b₃⟩ := ((eventually_ge_atTop (ε⁻¹ + 1)).and <| (eventually_ge_atTop (2 * u)).and (eventually_ge_atTop v')).exists
  obtain ⟨Δ, deepF, deepG⟩ := (tendsto_abs_atTop_atTop.eventually ((eventually_gt_atTop (F.sub.up + b)).and
    (eventually_gt_atTop (G.sub.up + b)))).exists
  let K : Frame L G.sub.primes :=
    ⟨fun i => L.fresh p fun b => (G.sub.primes b).set i, fun _ => (L.fresh_spec _ _).1, fun _ => (L.fresh_spec _ _).2.2, Δ⟩
  have primes := conductor_le L _ out vec.free.unmarked hc cond
  rw [show (F.total _).primes = _ from tight.primes] at primes
  let C := K.twisted G.sub rfl y
  let C' := K.twisted F.sub tight.primes y
  have mor := K.mor_gated tight.primes y (f := f) (by rw [tight.width])
    ⟨tight.primes ▸ hf.zero, fun m => tight.shear ▸ hf.eq (tight.primes ▸ m)⟩ (fitF.total boxCrystallineQuotientExists_holds) r level (show u < 2 * u by linarith)
    (lt_of_le_of_lt (add_le_add le_rfl b₂) deepF) ((out.and primes).mono fun i h => h.1 ▸ ⟨(L.good good).1, h.2.1⟩) short
  have real : C.marks.Realises G.sub _ (A.toQuot N) _ b := K.realises rfl fitG (A.toQuot_eq_zero N) y.is y.chart deepG
    (.of_forall fun _ _ => rfl)
  rw [← K.total_twist rfl y] at real
  obtain ⟨Z, near, height⟩ := filtered L filt (sub_nonneg.2 long) hε real b₁ _ f (K.loc_gated rfl y rfl hf fitG)
  obtain ⟨g, hg⟩ := exists_quot N ρ.hom.out
  let z : Rep N ((W.gen I).box (0 : (int I).Widths) Ω.size) := ⟨_, is, fun _ => ((isChartFlag_zero _).oplus (isChartFlag_whole _ _)).move _⟩
  have upper := energy_le L (G := G.comap ρ.hom) (f := fun i q => (f i q).comp (g i)) K fitG boxZ
    ⟨hf.zero.mono fun _ h q k => by simp [h q k], fun m => ((hf.eq m).and hg).mono fun _ h x =>
      (congrArg _ (h.2 x)).trans (h.1 _)⟩ z y ht.le lt.le (lt_of_le_of_lt (add_le_add le_rfl b₃) deepG)
    fun x m => (div_le_iff₀' (sub_pos.2 lt)).2 (big x m).le
  have pow (n) : ε ^ n ≤ 2⁻¹ ^ n := by gcongr
  have lower := energy C C' f _ (ε := 2 * ε ^ 5) (D := (ε ^ 2)⁻¹) (c := 5 * c) out
    ((primes.and hf.zero).mono fun _ h => ⟨h.1.1, fun q k => h.2 q (K.notMem_supp.1 k).2, h.1.2⟩) (K.graded rfl hf y)
    (fun _ => K.lifts tight rfl y) mor height ⟨by positivity, by linarith [pow 5]⟩ (by positivity) (by positivity)
    (by field_simp; nlinarith) (near.trans_lt (by field_simp; linarith)) ?_
    (C.is_energy (fun i q => (f i q).comp (g i)) (B := z.marks C.twist) e (fun i q x => f i q (g i ((int I).toQuot N i (high i x))))
      (fun i q x => f i q (low i x • toProd R A N i ((couple ρ α).out i)).1) (fun _ _ => rfl) ?_)
  · have := lower.trans upper
    have pos := sub_pos.2 lt
    push_cast at this
    field_simp at this
    linarith [κ.cast_nonneg (α := I.K)]
  · have : 400 * ε ^ (9 + k) < 1 := by linarith [pow 9, pow_le_pow_of_le_one hε.le (by linarith) (Nat.le_add_right 9 k)]
    have one : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by linarith [pow 2])
    rw [div_pow, lt_div_iff₀ (by positivity)]
    calc _ ≤ ε ^ (10 * κ) * (400 * ε ^ (9 + k)) := by rw [pow_add] at small; linarith
      _ < ε ^ (10 * κ) := mul_lt_of_lt_one_right (by positivity) this
      _ = ((1 * ε ^ 5) ^ κ * 1) ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  · filter_upwards [hg, Point.out_app (.fst R A) (couple ρ α)] with i hg o q x
    rw [fst_couple] at o
    rw [he, map_add, map_add]
    refine congrArg (_ + f i q ·) ((hg _).trans ((map_zsmul (R.toQuot N i) (low i x.2) (ρ.out i)).trans ?_))
    rw [o]; rfl

end FiniteCoverTheory.DivisibilityMarkings.Seesaw
