import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.Sequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.StableCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.AveragingHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CornerBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Main Short Diagonal
open Transport (IsFine Dom cost cost_twist_constant_pos)
open Grand.Limit (Divisors IsConvex)
open scoped NNReal

variable {G : Given} {C : Choices G} {P I J α : Type} [Divisors P] [Fintype α] {d N : ℕ} [NeZero d] {X : Summit.Model P d} {turn : (α → Cover.Model.Special G.n) → P → P}
  {R : True.Footed C.𝓖 X turn} {H Z W z b O : P → ℝ} {K ε : ℝ} {β : Scales.Band P} {g : J → P → ℝ} (h : IsApt R H Z W ∅ N β g) (E : Sequence X H Z W ∅ K)

variable (ε) in
structure Bears (i : ℕ) (A : Deg (E.h i)) : Prop where
  nonneg : 0 ≤ A.1
  nef : IsConvex A.1
  fine : IsFine (insert ((4 ^ E.n i : ℝ) • W) ∅) (K • ((convex P).polar (E.h i) + A)) (E.E i)
  small : Transport.along ((convex P).polar (E.h i)) A (E.E i) ≤ ε

include h in
variable {E} in
set_option maxHeartbeats 800000 in
theorem eventually_bears (long : E.IsLong z b) (wide : 1 ≤ Layers.slight d * K) (pz : 0 ≤ z) (pO : 0 ≤ O) (apart : ∀ p, 0 < W p → O p = 0) {c : ℝ} (c0 : 0 ≤ c)
    (dom : ∀ u ∈ [z, b, O], (convex P).Dominates (c • Z) u) (T : ℕ) (pos : 0 < ε) : ∀ᶠ i in atTop, ∀ A : Deg (E.h i), IsConvex A.1 → A.1 ∈ Set.Icc 0 ((T * 4 ^ E.n i : ℝ) • (z + O)) →
      IsConvex ((T * 4 ^ E.n i : ℝ) • (z + b) - A.1) → Bears ε E i A := by
  have := cost_twist_constant_pos d (4 * (T * c)); have K0 := (pos_of_mul_pos_right (one_pos.trans_le wide) (Layers.slight_pos d).le)
  obtain ⟨η, η0, tiny⟩ := (eventually_mul_le (1 + cost d (4 * (T * c))) pos).exists_gt
  filter_upwards [long T η η0] with i ⟨fine, small⟩ A cA ⟨A0, le⟩ less
  let p := (convex P).polar (E.h i)
  have N0 : (0 : ℝ) ≤ T * 4 ^ E.n i := by positivity
  have deg (u) (m : u ∈ [z, b, O]) : ∃ v : Deg (E.h i), v.1 = (T * 4 ^ E.n i : ℝ) • u ∧ Dom ((E.Y i).all.rich (E.h i)) ((T * c) • p) v :=
    have k : (convex P).Dominates ((T * c) • (E.h i).1) _ := (dominates_smul (dom u m) N0).mono ((h.nef.const_mul (c := T * c) (by positivity)).congr fun _ => by simp [E.eq]; ring)
    ⟨⟨_, _, k⟩, rfl, k.1, k.2⟩
  obtain ⟨⟨u, eu, du⟩, ⟨v, ev, dv⟩, w, ew, dw⟩ := And.intro (deg z (by simp)) (And.intro (deg b (by simp)) (deg O (by simp)))
  rw [smul_add, ← eu, ← ew] at le; rw [smul_add, ← eu, ← ev] at less
  have u0 : 0 ≤ u.1 := eu ▸ smul_nonneg N0 pz; have w0 : 0 ≤ w.1 := ew ▸ smul_nonneg N0 pO
  have dA : Dom ((E.Y i).all.rich (E.h i)) ((T * c) • p + (T * c) • p) A := .of_nef cA (sub_add_sub_cancel _ (u + v) A ▸ add_mem (du.add dv).2 less)
  refine ⟨A0, cA, (fine (u + v) (by rw [smul_add, ← eu, ← ev]; rfl)).of_subset fun _ x => x.mono ((less.const_mul K0.le).congr fun q => by
    change K * (u.1 q + v.1 q - A.1 q) = K * (p.1 q + (u.1 q + v.1 q)) - K * (p.1 q + A.1 q); ring), (along_le_long (E := E.E i) (h := p) (G := u + w) (K := 4 * (T * c)) .polar A0 le
      (((du.add dw).sub dA).congr (by module) rfl)).trans (le_trans ?_ tiny)⟩
  obtain ⟨y0, y, ey, dy⟩ := h.areSmall E i _ (.inl rfl)
  have dies := annihilates_of_fine_sheaf (E.fine i) (E.big i) (Transport.IsAmple.polar.smul K0) (fun _ m => (h.areSmall E i _ m).imp_right (.imp fun _ => .imp_right fun k =>
    smul_smul (Layers.slight d) K p ▸ Dom.of_le (E.h i).2 (by rwa [one_smul]) wide)) (Z := y) (.inl ey)
  have plus : y.1 ⊔ 0 ∈ Deg (E.h i) := (sup_of_le_left (ey ▸ y0)).symm ▸ y.2
  have same : ⟨_, plus⟩ = y := Subtype.ext (sup_of_le_left (ey ▸ y0))
  have off := (along_eq_zero (h := p) .polar w0).2 (Scales.Lies.avoids ((Scales.lies_iff_nil (E := E.E i) plus).2
    (same.symm ▸ Tests.Mods.nil_of_kills dies)) plus w0 fun q l => by
      rw [ew, Pi.smul_apply, apart q (pos_of_mul_pos_right (l.trans_eq (congrFun ey q)) (by positivity)), smul_zero])
  gcongr
  refine le_trans ?_ (small u eu)
  simp only [Transport.along, Transport.loss_eq_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  obtain ⟨x, k⟩ := ((Transport.IsAmple.polar (A := ((E.Y i).all.rich (E.h i)))).eventually (n • p + u)).exists
  have split := Tests.Filtration.of_mul ((E.Y i).all.one w0) ((E.Y i).all.one u0) (add_comm _ _)
  rw [one_mul] at split
  rw [split, ← add_assoc]
  exact (Transport.lossAt_mul (b := n • p + u) (by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..) ..).trans
    (add_le_of_nonpos_right ((Transport.cost_lossAt_le_const_mul_loss (E.h i).2 k ..).trans (mul_nonpos_of_nonneg_of_nonpos (cost_twist_constant_pos ..).le off)))

variable {l : Filter I} {φ : I → ℕ} (lim : Tendsto φ l atTop)

abbrev scalesAt (T : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (E.h (φ i)))) (plain : ∀ i, (T i).IsPlain ∧ (T i).γ = (convex P).polar (E.h (φ i))) : Diagonal.Scales J R.map.base H l :=
  ⟨_, (E.h <| φ ·), (E.eq <| φ ·), (h.deep E).comp lim, fun _ => smul_nonneg (by positivity) h.nonneg, T, plain, (h.killer E <| φ ·)⟩

structure ApproximateTestSequence (k : List (Scales.LinePolynomialData d β)) (M a : ℝ) where
  T (i : I) : PartialClassEmbedding.Test (X.self.all.axes (E.h (φ i)))
  plain (i) : (T i).IsPlain ∧ (T i).γ = (convex P).polar (E.h (φ i))
  near (i) {Y : X.Over} {S : Type} [Ring S] [Algebra ℚ S] [RamanujanBound.BigLength S] {F : (Y.all.axes (E.h (φ i))).Mod S} : Scales.IsThickOnMajorant F →
    |(4 ^ E.n (φ i)) ^ k.length * Scales.global k _ F.obj.chi - M * (T i).t.sum fun a t => t * F.obj.chi a| ≤ a * Transport.size ((convex P).polar _) F
  steady {I' : Type} {l'} (ψ : I' → I) (late : Tendsto ψ l' l) : ∀ ε > 0, ∃ U ∈ 𝓝 1, (scalesAt h E (lim.comp late) (T <| ψ ·) (plain <| ψ ·)).IsSteady (R.cell U) ε 2 (a / M)

variable {h E lim} in
abbrev ApproximateTestSequence.comp {I' : Type} {l' k M a} (T : ApproximateTestSequence h E lim k M a) {ψ : I' → I} (late : Tendsto ψ l' l) : ApproximateTestSequence h E (lim.comp late) k M a :=
  ⟨(T.T <| ψ ·), (T.plain <| ψ ·), fun i => T.near (ψ i), fun _ k => T.steady _ (late.comp k)⟩

variable (N) in
structure Covers (o : ℕ) (δ ε : ℝ) (m η size : ℝ≥0) where
  r : ℕ → ℝ
  pos (i) : 0 < r i
  large (i) : 1 ≤ r i * X.vol (E.h i)
  rel (i : ℕ) : Deg (E.h i) → (Native.free (E.Y i) (pos i)).Sub
  lasts (i) : ∀ t ∈ Set.Icc 2 o, ∀ ⦃A a : Deg (E.h i)⦄, letI p := (convex P).polar (E.h i); Bears ε E i A → IsConvex a.1 → IsConvex ((N + 3 * d + 1 : ℝ) • p - a).1 →
    Double.Lasts (A := Native.free _ (pos i)) (fun D : Deg (E.h i) => Free.rows (E.Y i) (pos i) ↑(D + (t : ℝ) • p)) (fun D => rel i (D + (t : ℝ) • p)) A a η
  quotient (i) : ∀ t ∈ Set.Icc 2 o, ∀ {J : Type} {T : PartialClassEmbedding.Test _} {g : J → Deg (E.h i)}, letI p := (convex P).polar (E.h i); T.IsPlain ∧ T.γ = p → (∀ j, (4 ^ E.n i : ℝ) • W ≤ g j) →
    (Native.free _ (pos i)).Quotient T g N δ m η size (fun D => Free.rows (E.Y i) (pos i) ↑(D + (t : ℝ) • p)) (fun D => rel i (D + (t : ℝ) • p))
      (∑ a ∈ T.t.support, T.t a * (E.E i).obj.chi (a + (3 * d + t + 1 : ℝ) • p))

variable (R) in
theorem nonempty_approximateTestSequence {k : List (Scales.LinePolynomialData d β)} (base : R.Comes β.Z) (settles : ∀ x ∈ k, x.HasPolynomialApproximation (small turn)) : ∃ M ≥ (1 : ℝ), ∃ G : (convex P).Convex, ∀ a₀ > 0, ∃ a ∈ Set.Ioc 0 a₀, ∃ j,
    ∀ {I J : Type} {H : (convex P).Convex} {Z W K N l} {g : J → _} {φ : I → ℕ} (h : IsApt R H.1 Z W ∅ N β g) (E : Sequence X H.1 Z W ∅ K) (lim : Tendsto φ l atTop), G.1 ∈ Deg H →
      (∀ i, j ≤ φ i) → Nonempty (ApproximateTestSequence h E lim k M a) := by
  obtain ⟨M, one, steady⟩ := exists_steady R base settles
  refine ⟨M, one, steady.exists.imp fun G steady a₀ pos => ?_⟩
  obtain ⟨a, mem, π, B, B1, steady⟩ := steady a₀ pos
  obtain ⟨j, far⟩ := exists_nat_ge (2 * B)
  refine ⟨a, mem, j, fun {I J H Z W K N l g φ} h E lim dom after => ?_⟩
  have late (i) : 2 * B ≤ 4 ^ E.n (φ i) := far.trans ((Nat.cast_le.2 (after i)).trans (E.le_pow _))
  have twice (i) : IsConvex ((E.h i).1 - (2 : ℝ) • β.U) := (h.above.1.add (h.convex_base E i)).congr fun _ => by simp [E.eq]; ring
  have above (i) : IsConvex ((E.h i).1 - (4 ^ E.n i : ℝ) • β.Z) := (h.nef.add (h.above.2.const_mul (c := 4 ^ E.n i) (by positivity))).congr fun _ => by simp [E.eq]; ring
  obtain ⟨T, plain, good, steady⟩ := steady (l := l) (E.eq <| φ ·) ((h.deep E).comp lim) (fun _ => smul_nonneg (by positivity) h.nonneg) (h.killer E <| φ ·) h.nef h.large.nonneg
    (E.tendsto.comp lim) fun i => ⟨h.isLarge E _, Fibres.deg_le (h.mem_deg E _) dom, by dsimp; linarith [late i], twice _, above _⟩
  refine ⟨T, plain, fun i _ _ _ _ _ F thick => ?_, steady⟩
  rw [(good i).1.eq, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (by linarith), Function.comp_apply, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  exact (good i).2.le B1 .polar (((twice _).add β.convex.1).congr fun q => by change _ = (E.h (φ i)).1 q - _; dsimp; ring) (late i) (above _) thick

variable (X N) in
theorem exists_covers (o) : ∃ size > (0 : ℝ≥0), ∀ᶠ K : ℝ in atTop, ∀ {H Z W} (E : Sequence X H Z W ∅ K),
    (∀ i, IsLarge (E.h i).1 ∧ Transport.AreSmall X.self (insert ((4 ^ E.n i : ℝ) • W) ∅) ((convex P).polar (E.h i))) →
      ∀ η > 0, ∃ m, ∃ δ ∈ Set.Ioc 0 1, ∃ ε > 0, Nonempty (Covers N E o δ ε m η size) := by
  have := Divisors.nonempty P
  refine (exists_steady_covered X N o).imp fun size ⟨pos, all⟩ => ⟨pos, all.mono fun K cover H Z W E h η η0 => ?_⟩
  obtain ⟨m, δ, narrow, cover⟩ := cover E.lim 1 η η0
  refine ⟨m, δ, narrow, η / 2 / size, by positivity, ?_⟩
  choose r p rel large each using fun i => cover (E.E i) (E.big _) (h i).1 (E.fine _) (E.modulus _) (h i).2
  refine ⟨r, p, large, rel, fun i t o A a k u v => ((each i t ⟨t, o, rfl⟩).1 k.1 k.2 k.3 u v).trans (le_trans (add_le_add (ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).1 k.4)) le_rfl) ?_),
    fun i t o _ _ _ plain le => mul_one size ▸ (each i t ⟨t, o, rfl⟩).2 plain fun j => ((h i).2 _ (.inl rfl)).2.imp fun z e => ⟨.inl e.1, e.1.trans_le (le j)⟩⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by push_cast; linarith [η.coe_nonneg])

end FormsAsCovers.Summit.Far.Long
