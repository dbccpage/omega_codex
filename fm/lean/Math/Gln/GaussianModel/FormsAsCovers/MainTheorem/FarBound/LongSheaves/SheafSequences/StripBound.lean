import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.GrowthRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.ComparisonHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.TwoSidedWordBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Main Fibres Joint
open Short (Rig Pick Sequence IsApt cone_congr polarisationWithoutLines)
open Transport (cost cost_twist_constant_pos)
open Grand.Limit (Divisors IsConvex)
open scoped NNReal

variable {G : Given} {C : Choices G} {P P₀ α ι J : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {H : (convex P).Convex} {Z V : P → ℝ} {K : ℝ}

abbrev tail (E : Sequence X H.1 Z V ∅ K) (k : ℕ) : Sequence X H.1 Z V ∅ K := ⟨fun i => E.n (i + k), fun i => E.h (i + k), fun i => E.Y (i + k), fun i => E.E (i + k), E.ω,
  fun i => le_self_add.trans (E.late (i + k)), fun _ => E.eq _, fun _ => E.big _, E.lim, fun _ => E.fine _, fun _ => E.modulus _⟩

theorem frequently_rational (pos : 0 < K) : ∃ᶠ y in 𝓝[>] 0, ∃ q : ℚ, q = K * y ∧ q ≤ 1 :=
  (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop pos)).frequently <| .of_forall fun n =>
    ⟨(n : ℚ)⁻¹, by rw [Function.comp_apply, mul_inv, mul_inv_cancel_left₀ pos.ne']; simp, Nat.cast_inv_le_one n⟩

set_option maxHeartbeats 800000 in
theorem hasCornerTestBound_mono {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {U k H₀ n l} {L : Line.Levels R.along.lines H₀ H} {N : J → Diagonal.Native X} {M : ∀ i, (N i).Limit}
    {Y₀ Z₀ K L₀ v a A} (h : Slow.HasCornerTestBound R U k L n l M Y₀ Z₀ K L₀ v a A) : Slow.HasCornerTestBound R U k L n l M Y₀ Z₀ K L₀ v a |A| := by
  intro _ T t p β _ _ list deg μ μ0 ε ε0
  filter_upwards [h T p list deg μ μ0 ε ε0] with θ h s O high bounds fits tied
  obtain ⟨row, Y, Z', W, index, deep, h⟩ := h s high bounds fits tied
  refine ⟨row, Y, Z', W, index, deep, h.mono fun i => .imp_right fun h m e one two => ?_⟩
  intro _ _ _ _ _ _ S₀ S₁ finds narrow ranks fair low same _ F _ _ _ round small
  exact (h one two S₀ S₁ finds narrow ranks fair low same F round small).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self A) e.2))

structure IsControlledOn {det} {R' : Seeded C.o ι C.𝓖 X X₀ turn det} {h : P → ℝ} {E : Sequence X h Z V ∅ K} {s : StepParameters E} {l : Filter J} {ψ γ} {F : Feet R' s l ψ γ} (z : F.Rungs) (u : J → P → ℝ)
    (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) (U : Line.Widths ι d₀ d) (k n : ℕ) {H₀} (L : Line.Levels R.along.lines H₀ H) (L₀ : J → Line.Levels R.along.lines H₀ H)
    (v : J → (Deg H → ℝ) → ℝ) (a A : ℝ) : Prop where
  cornerTestBound : Slow.HasCornerTestBound R U k L n l z.M (fun i => F.rung i (F.Φ i 0)) (z.sub · 0) (fun i => z.kernel (u i) i) L₀ v a A

theorem Cuts.off_middle {s : ℚ} {ρ : Rig w s} {mid φ guides} (x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides) (l p) :
    (ρ.b.z + Cuts.off x l) (Global.middle x.R.along.toProduct p) = (ρ.b.z + Cuts.off x l) p := by
  simp only [Pi.add_apply, congrFun x.leads.cuts.fast, Cuts.off, Cuts.cut, Finset.sum_apply, Pi.negPart_apply, Pi.posPart_apply, Pi.neg_apply, Cuts.ord_middle x]

set_option maxHeartbeats 1600000 in
theorem Cuts.exists_angles {s : ℚ} {ρ : Rig w s} {mid φ guides pick} {x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides} {W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)} {H₀ D b Ω t}
    {l j r γ n c k N N' least : ℕ} {m : ℕ → ℕ} {g : J → P → ℝ} (walls : AreTrue x.R W) (card : w.spare.length + w.l.length = Fintype.card ι)
    (chosen : Chosen x.R W (Cuts.B x l) (Cuts.D₀ x l j) Ω r (4 ^ γ) t H Z D b) (one : 1 ≤ t) (h : IsApt x.R.toFooted H.1 Z V ∅ N' ρ.b g) (E : Sequence X H.1 Z V ∅ K) (T plain)
    (q : ∀ i, x.R.along.lines.Fits H₀ (E.h i)) (A : ℕ → Deg H₀) (top : Deg H₀) (late : least ≤ N + 1) (scale : ∀ i, (4 ^ (n + d + 1) * 2 ^ m i : ℚ) = 4 ^ (γ + E.n i))
    (room : 1 ≤ c ∧ ∀ i, k * (2 ^ m i * c) ≤ 4 ^ E.n i) (eq : top.1 ∘ x.R.along.fst = ρ.b.z + Cuts.off x l)
    (ray : ∀ i, (A i).1 ∘ x.R.along.fst = (2 ^ m i : ℝ) • ((8 * t)⁻¹ • W.Z + D) ∘ Global.middle x.R.along.toProduct)
    (tame : ∀ p, ((8 * t)⁻¹ • W.Z + D) (Global.middle x.R.along.toProduct p) ∈ Set.Icc 0 (c * (ρ.b.z p + (x.T.core x.S.blank.ord l)⁻ p))) :
    ∃ a : Slow.Angles (scalesAt h E tendsto_id T plain) x.R.along.toLined H₀ (Fin (d + 1) × (ι → Bool)) least k (2 * N + d + 7), a.A = A ∧
      (∀ g i, a.off g i = Global.offset (q i) ((convex P).polar _) N (4 ^ (n + d + 1) * 2 ^ m i) g.1 g.2) ∧ (∀ i, (4 ^ E.n i : ℝ) • (ρ.b.z + Cuts.off x l) ≤ (a.b i).1 ∘ x.R.along.fst) ∧
      ∀ i, ∀ v ∈ insert ((a.b i).1 ∘ x.R.along.fst) {u | ∃ j ≤ k, u = (j : ℝ) • (a.A i).1 ∘ x.R.along.fst ∨ u = (a.b i).1 ∘ x.R.along.fst - (j : ℝ) • (a.A i).1 ∘ x.R.along.fst},
        Cuts.IsAdmissibleTwist x l b (2 * 4 ^ E.n i) v := by
  have S0 (i) : (0 : ℝ) ≤ 4 ^ E.n i := by positivity
  have γ0 : (0 : ℝ) ≤ 4 ^ γ := by positivity
  have low (i) {y : ℝ} (y0 : 0 ≤ y) (le : y ≤ k) : Cuts.IsAdmissibleTwist x l b (4 ^ E.n i) (y • (A i).1 ∘ x.R.along.fst) := by
    rw [ray, smul_smul]
    exact (Cuts.isAdmissibleTwist_low walls chosen card one (by positivity) (Nat.one_le_cast.2 room.1) tame).mono chosen (by grw [le, mul_assoc]; exact_mod_cast room.2 i)
  obtain ⟨B, val⟩ : ∃ B : ℕ → Deg H₀, ∀ i, (B i).1 ∘ x.R.along.fst = (4 ^ E.n i : ℝ) • (ρ.b.z + Cuts.off x l) + (k : ℝ) • (A i).1 ∘ x.R.along.fst :=
    ⟨fun i => (4 ^ E.n i : ℝ) • top + (k : ℝ) • A i, fun _ => eq ▸ rfl⟩
  have rest (i) {j : ℕ} (le : j ≤ k) : Cuts.IsAdmissibleTwist x l b (2 * 4 ^ E.n i) ((B i).1 ∘ x.R.along.fst - (j : ℝ) • (A i).1 ∘ x.R.along.fst) := by
    rw [val, add_sub_assoc, ← sub_smul, two_mul]; exact (Cuts.isAdmissibleTwist_top chosen (S0 i)).add (low i (sub_nonneg.2 (Nat.cast_le.2 le)) (sub_le_self _ j.cast_nonneg))
  have part (i) {j : ℕ} (le : j ≤ k) := (low i j.cast_nonneg (Nat.cast_le.2 le)).mono chosen (le_mul_of_one_le_left (S0 i) one_le_two)
  have whole (i) : Cuts.IsAdmissibleTwist x l b (2 * 4 ^ E.n i) ((B i).1 ∘ x.R.along.fst) := by simpa using rest i k.zero_le
  obtain ⟨ends, above⟩ := Cuts.above_long chosen γ0
  refine ⟨⟨(N + 1 + ·.1), fun g i => (4 ^ E.n i : ℝ) • Short.cornerDeg x.R Z (4 ^ γ) N g.1 g.2, A, B, fun g i => Global.offset (q i) ((convex P).polar _) N (4 ^ (n + d + 1) * 2 ^ m i) g.1 g.2,
    fun g => ⟨le_add_right late, by have := g.1.2; omega⟩, fun g i => ?_, fun i j le p => ?_, fun g i v mem => ?_⟩, rfl, fun _ _ => rfl,
    fun i => (le_add_of_nonneg_right (x.R.mem_cone.1 (part i le_rfl).1).2).trans (val i).ge, ?_⟩
  · have := Short.coe_corner x.R (q i) (E.eq i) (pow_add (4 : ℝ) γ (E.n i)) 0 N g.1 g.2
    rw [map_zero, zero_add] at this; rw [scale, Global.offset, Rat.cast_pow, Rat.cast_ofNat]; exact this.trans (congrArg (· + _) (zero_add _))
  · simpa [x.R.along.fst_pair] using (x.R.mem_cone.1 (rest i le).1).2 (x.R.along.pair p 0)
  · have k : Cuts.IsAdmissibleTwist x l b (2 * 4 ^ E.n i) v := by obtain rfl | ⟨j, le, rfl⟩ := mem; exacts [whole i, part i le]
    obtain ⟨u, v⟩ := Short.cornerDeg_mem x.R γ0 (Z := Z) (cone_congr (add_mem ends (Cuts.long_mem chosen))) (N := N) (j := g.1) (K := 2 * N + d + 1) (by have := g.1.2; omega) g.2
    exact ⟨add_mem (x.R.map.base.cone.smul_mem (S0 i) u) k.1, cone_congr (add_mem (x.R.map.base.cone.smul_mem (S0 i) (add_mem v (nsmul_mem above 6))) k.3)
      (show _ = _ • (4 ^ E.n i : ℝ) • Z - _ by module)⟩
  rintro i v (rfl | ⟨j, le, rfl | rfl⟩); exacts [whole i, part i le, rest i le]

set_option maxHeartbeats 1600000 in
theorem hasLows (f : Line.Product ι X₀ X) [f.IsPerfect] (ways : Far.Steady.HasWays turn w f) (card : w.spare.length + w.l.length = Fintype.card ι) (sound : IsSound w)
    (whole : Short.IsWhole w (Short.middle f)) (raws : Short.HasUnnormalisedClasses C) (small : (C.T.innerBase C.target.square.full).size ∘ w.σ ∈ X.lows (pencils w)) (two : 2 ≤ d) : ExistsSmallCornerTests turn w f := by
  obtain ⟨U, k₁, k₂, N', C₁, C₂, G', counts, wide, -⟩ := End.exists_counts ι d₀ d 0
  obtain ⟨N₀, o, c₀, c0, twice⟩ := Slow.exists_twice X₀ turn w U (k₂ := k₂) ⟨counts.long.1, (counts.range k₂ (by simp)).2⟩
  obtain ⟨V, cV, p, cheap⟩ := whole.exists_goodPrime_bound raws (Short.goodPrime_spec C.classes).1 ((16 : ℝ) • ·) fun _ _ => IsConvex.zero.congr fun _ => (sub_self _).symm
  refine ⟨U.z, N₀, o, p, U.N + d₀, ⟨V, cV⟩, c₀, c0, fun N late c pc => (twice (2 * N + d + 7)).mono ?_⟩
  clear twice; rintro K ⟨N₁, shift, C₀, size, ⟨pN, C1, size0⟩, twice⟩
  obtain ⟨K₀, twice, broad⟩ := (twice.and ((tendsto_id.const_mul_atTop (Layers.slight_pos d)).eventually_ge_atTop 1)).exists
  obtain ⟨κ, eκ⟩ : ∃ κ : ℝ, Lift.huge d ^ 2 * cost d 1 * (d + 1) = κ := ⟨_, rfl⟩
  have κ0 : 0 < κ := by have := Lift.huge_pos (r := d); have := cost_twist_constant_pos d 1; rw [← eκ]; positivity
  have C0 := one_pos.trans_le C1
  refine ⟨shift, K₀, size, size0, ?_⟩
  filter_upwards [(cheap (κ * (C₀ * size))⁻¹ (by positivity)).2, eventually_ge_atTop 0] with s cheap s0 ρ pick φ mem _
  have len := (ρ.length_lineTestList pick).trans card
  have a0 : 0 ≤ (s : ℝ) ^ p * Short.primeClassSize w s := by unfold Short.primeClassSize; positivity
  generalize (s : ℝ) ^ p * Short.primeClassSize w s = a at a0 cheap ⊢
  obtain ⟨mid, ways⟩ : ∃ mid, ∀ guides, ∃ x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides, x.R.along.toProduct = f := ⟨_, ways s ρ φ mem⟩
  obtain ⟨guides, paid⟩ := End.exists_hasFamilyTestBound₂ (X₀ := X₀) (turn := turn) (mid := mid) (φ := φ) counts wide len (by positivity) (cheap ρ pick)
  obtain ⟨x, rfl⟩ := ways guides
  refine ⟨x.R, x.serves, rfl, fun W walls => ⟨_, inferInstance, inferInstance, Cuts.Ω x, Cuts.B x, Cuts.D₀ x, (Cuts.isLevel x · small),
    .of_forall fun l => (Cuts.areCuts x l W).mono fun j k => ⟨Cuts.areGiven x card l j, k⟩, ?_⟩⟩
  have comes := (x.R.mem_cone.1 (ρ.mem_cone x.serves)).1
  obtain ⟨⟨M, M1, G₀, tested⟩, c₂, c1, tame⟩ := And.intro (nonempty_approximateTestSequence x.R.toFooted comes (ρ.settles sound x.serves comes pick)) (Cuts.exists_tame walls)
  have dom {u} (c : IsConvex u) : ∀ᶠ H in polars P, u ∈ Deg H := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  filter_upwards [paid x W walls.low, eventually_all.2 fun e => dom (x.R.map.base.convex (Short.pole_mem x.R e)), dom G₀.2,
    eventually_countable_forall.2 fun l => (dom (Divisors.sup_mem (x.T.concave x.S.blank.unit l) IsConvex.zero)).and (dom (x.R.map.base.convex (add_mem (Cuts.fast_mem x) (Cuts.off_mem x l).1))),
    x.T.eventually_inner x.S.blank.unit W x.leads.cuts (Cuts.ord_middle x)] with H paid poles ring inside inner first t γ norm g weighs eg
  obtain ⟨L, empty, eL, eighth, big⟩ : ∃ L : Line.Levels x.R.along.lines (polarisationWithoutLines x.R H) H, L.kill = ∅ ∧ L.h.1 = (8⁻¹ : ℝ) • H.1 ∧
    Slow.IsEighthOfPolarisation x.R.map.base H x.R.along.toLined (L.fits.mid L.h) ∧ Diagonal.IsLarge (L.fits.mid L.h).1 := ⟨first.eighth poles, rfl, rfl, first.isEighth poles, first.isLarge poles⟩
  have above := first.slow.choose_spec.above.add (Global.convex_middle x.R.along.toProduct Divisors.majorant_mem)
  obtain ⟨B, more, A, paid⟩ := paid L empty (Boxes.isConvex_congr H.2 (by rw [eL]; module))
    ((above.add (cV.add (ρ.b.convex.1.const_mul (c := 8) (by simp)))).congr fun _ => by dsimp; ring)
    (((above.add (cV.add cV)).const_mul (c := 8⁻¹) (by simp)).congr fun _ => by rw [eL]; dsimp; ring)
    ⟨8 * t, (weighs.round.add (((ρ.b.convex.1.add W.nef.1).const_mul zero_le_two).add W.U.2)).congr fun _ => by rw [eL]; dsimp; ring⟩ norm
  refine ⟨M, one_pos.trans_le M1, |A| * (2 + U.z.L * (c * size)), fun ε ε0 => ?_⟩
  have grows := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  filter_upwards [eventually_ne_atTop 0, eventually_all.2 fun e => grows.eventually_ge_atTop (x.R.along.lines.slope L.h e), (grows.const_div_atTop (C₀ * size : ℝ)).eventually_le_const ε0,
    eventually_ge_atTop (4 ^ γ * (4 * U.N * c₂))] with n n0 slopes fine room
  refine .of_forall fun l => ?_
  filter_upwards [eventually_ge_atTop (4 * (l + x.T.K)), ((tendsto_natCast_atTop_atTop.atTop_mul_const (Real.exp_pos s)).atTop_div_const two_pos).eventually inner] with j deep inner r Z D b chosen
  refine (frequently_rational (show (0 : ℝ) < 4 ^ γ by positivity)).mp ?_
  filter_upwards [chosen.eventually_isApt first cV (ρ.mem_cone x.serves) (Cuts.fast_mem x) (Cuts.size x l) (one_le_pow₀ (by simp)) (Cuts.B_mem x l) (Cuts.dom x l j) (inv_pos.2 two_pos)
    (Cuts.le x card deep) pN, eventually_mem_nhdsWithin] with y apt (y0 : 0 < y) dyadic L₀ low normed
  refine ⟨4 ^ γ * y * 2⁻¹, by positivity, fun E long e e0 => ?_⟩
  obtain ⟨_, -, i₀, some⟩ := tested 1 one_pos
  obtain ⟨k, k₀, k₁⟩ := exists_ge_ge i₀ (n + d + 1)
  obtain ⟨T₀⟩ := some apt E (tendsto_add_atTop_nat k) ring fun _ => le_add_left k₀
  choose m eq using fun i => Nat.exists_eq_add_of_le (le_add_left ((le_add_left k₁).trans (E.late (i + k))) : n + d + 1 ≤ γ + E.n (i + k))
  have scale (i) : 4 ^ (n + d + 1) * 2 ^ (2 * m i) = 4 ^ (γ + E.n (i + k)) := by rw [eq, pow_mul, pow_add _ _ (m i)]; rfl
  have real (i) : (4 ^ (n + d + 1) * 2 ^ (2 * m i) : ℝ) = 4 ^ γ * 4 ^ E.n (i + k) := mod_cast (scale i).trans (pow_add ..)
  replace room (i) : 4 * U.N * (2 ^ (2 * m i) * c₂) ≤ 4 ^ E.n (i + k) := Nat.le_of_mul_le_mul_left (c := 4 ^ γ) (by
    grw [← pow_add, ← scale, ← room.trans ((n.le_add_right (d + 1)).trans (Nat.lt_pow_self (a := 4) (n := n + d + 1) (by simp)).le)]; exact le_of_eq (by ring)) (by positivity)
  have q (i) : x.R.along.lines.Fits (polarisationWithoutLines x.R H) (E.h (i + k)) :=
    have le : H.1 ∈ Deg (E.h (i + k)) := Global.mem_deg H.2 ((convex P).polar _).2 ((x.R.map.base.convex (T₀.scales.E i).2).congr (congrFun (eq_sub_of_add_eq' (T₀.scales.eq i).symm)))
    ⟨(L.fits.mid ⟨(E.h (i + k)).1, Set.mem_of_eq_of_mem (E.eq _) (add_mem ((convex P).polar H).2
      (Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (by positivity)).1 (chosen.affords g eg).mem.1)))⟩).2, deg_le le L.fits.fst, fun e => deg_le le (L.fits.mem e)⟩
  have fixed : L.h.1 = g.h.1 + (8 * t : ℝ)⁻¹ • W.S := eL.trans (eq_sub_iff_add_eq.1 eg).symm
  have ray (i p) : (L₀ i).h.1 (Global.middle x.R.along.toProduct p) - L.h.1 (Global.middle x.R.along.toProduct p) = 2 ^ i * ((8 * t : ℝ)⁻¹ • W.Z + D) (Global.middle x.R.along.toProduct p) :=
    (congrArg₂ (· - ·) ((congrFun (low i).ray p).trans (add_assoc ..).symm) (congrFun fixed _)).trans (add_sub_cancel_left ..)
  specialize tame chosen weighs.one
  have rational (i) : (4 ^ (n + d + 1) * 2 ^ (2 * m i) : ℚ) = 4 ^ (γ + E.n (i + k)) := mod_cast scale i
  have rays (i) : (L.fits.mid (L₀ i).h - L.fits.mid L.h).1 ∘ x.R.along.fst = (2 ^ i : ℝ) • ((8 * t : ℝ)⁻¹ • W.Z + D) ∘ Global.middle x.R.along.toProduct := funext (ray i)
  have angles := Cuts.exists_angles (k := U.N) (N := N) (n := n) (c := c₂) (least := U.N + d₀ + 1) (m := (2 * m ·)) walls card chosen weighs.one apt (tail E k) T₀.T T₀.plain q
  obtain ⟨angles, eA, offsets, large, borne⟩ := angles (fun i => L.fits.mid (L₀ (2 * m i)).h - L.fits.mid L.h) (L.fits.mid ⟨ρ.b.z + Cuts.off x l, (inside l).2⟩) (Nat.succ_le_succ late) rational
    ⟨c1, fun i => (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left U.N four_pos)).trans (room i)⟩ (funext (Cuts.off_middle x l)) (fun i => rays (2 * m i)) tame
  have stepSystem := Cuts.exists_stepSystem U L (E := tail E k) two card deep chosen y0 dyadic ρ.b.convex.2 apt
    (fun T ε pos => (tendsto_add_atTop_nat k).eventually (long T ε pos)) broad real ⟨c1, room⟩
    (fun i => low (2 * m i)) borne large
  obtain ⟨z, z0, ze, zε⟩ : ∃ z : ℝ≥0, 0 < z ∧ z ≤ e ∧ z ≤ ε := ⟨⟨_, (lt_min e0 ε0).le⟩, lt_min e0 ε0, min_le_left .., min_le_right ..⟩
  have lower (i) : End.IsLower U.z L W x.T x.S.blank.ord n B (L₀ i) l (2 ^ i) (2 ^ i * c₂) := End.isLower (U := U) (Ω := Cuts.Ω x l j none) (low i)
    (congrArg (· ∘ Global.middle x.R.along.toProduct) fixed) (inside l).1 tame ⟨none, 4 ^ (n + d + 1) * 2 ^ i * y, by positivity, smul_smul ..⟩ inner fun _ _ dead =>
      (normed i dead).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right more (by positivity)) (Transport.size_nonneg ..))
  replace twice := twice (R := x.R) (L := L) (k := ρ.lineTestList pick) (M := M) (h := apt) (E := tail E k) angles q (L₀ := fun i => L₀ (2 * m i)) (n := n)
    (v := fun i χ => (4 ^ n) ^ Fintype.card ι * |W.test (2 ^ (2 * m i)) H χ|) (a := κ * (Real.exp s ^ (ρ.lineTestList pick).length * ((κ * (C₀ * size))⁻¹ * a))) eighth big
    first.least (apt.areSmall (tail E k)) M1 (by positivity) (abs_nonneg A)
  replace twice := twice (fun a pos => (tested a pos).imp fun _ => .imp_right (.imp fun _ h _ _ _ lim => h apt (tail E k) lim ring)) (fun i => by rw [eA, add_sub_cancel]) fun i p => by
    have := (mul_nonneg (by positivity) (tame (x.R.along.pair p 0)).1).trans (ray (2 * m i) _).ge
    rw [Global.middle, x.R.along.fst_pair] at this; rw [eA]; exact this
  unfold End.HasFamilyTestBound at paid; rw [eκ] at paid
  replace paid := @paid n ⟨n0, slopes, fun _ m => (empty.le m).elim⟩
  replace twice := twice fun θ range c => (stepSystem θ range c).imp fun _ => .imp_right fun h _ I _ 𝓵 ψ F z one two => by
    have key := @h _ I _ 𝓵 ψ F z one two
    replace key := (fun low => paid low @key) (.of_forall fun i => lower (2 * m (ψ i).2))
    replace key := IsControlledOn.mk (hasCornerTestBound_mono key)
    apply IsControlledOn.cornerTestBound; exact key
  obtain ⟨i, T, 𝒱, F, _, v, μ, μ0, near, ripe, scores, score, pays⟩ := (twice z z0).exists
  have error : ((μ * z : ℝ≥0) : ℝ) ≤ μ * e := mul_le_mul_of_nonneg_left ze μ.2
  refine ⟨i + k, m i, (eq i).symm, T, q i, 𝒱, F, apt.killer E (i + k), _, v, μ, μ0, ⟨near.1, fun thick => (near.2 thick).trans (mul_le_mul_of_nonneg_right ze (Transport.size_nonneg ..))⟩,
    fun _ => le_of_eq (by change (4 ^ E.n (i + k) : ℝ) • _ = _; rw [real]; module), ripe.mono error, fun _ _ a b thick y l => scores a b thick y (error.trans l), score.trans error,
    fun j le σ _ J Q ν range round => ?_⟩
  refine (pays (⟨j, Nat.lt_succ_of_le le⟩, σ) J (z := ⟨ε * ν, mul_nonneg ε0.le range.1⟩) (by rw [offsets]; exact round)).trans ?_
  change _ * (C₀ * (μ * size) : ℝ) + |A| * (μ * z + C₀ * (μ * size) / 2 ^ n + U.z.L * (ε * ν) : ℝ) ≤ _
  grw [mul_left_comm (C₀ : ℝ), mul_div_assoc, fine, zε, show ν ≤ c * (μ * size) from range.2, len]; exact le_of_eq (by field_simp; ring)

variable (G) in
theorem strips : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasStrips w := (ready G).mono fun C h _ =>
  have key {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} : IsReady w → HasStrips w := by
    rintro ⟨f, ways, card, lines, sound, whole, raws, inscribes, low, two⟩
    exact (hasLows f ways card sound whole raws low two).hasStrips f sound whole.toIsMiddle inscribes card lines
  ⟨(key <| h.1 ·), (key <| h.2 ·)⟩

end FormsAsCovers.Summit.Far.Long
