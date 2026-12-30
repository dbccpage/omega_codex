import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.GlobalParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.ClassAndTest

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter _root_.FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors IsConvex)
open _root_.FormsAsCovers.Summit.Far.Scales (Band LinePolynomialData)
open _root_.FormsAsCovers.Summit.Far.Global (middle tips convex_tips tips_nonneg)
open _root_.FormsAsCovers.Summit.Far.Steady (Strip)
open FormsAsCovers.Bound.Flat (Values)
open scoped Grand.GradedComplexes

variable {P P' ι K Φ E V : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' N n i w : ℕ} [NeZero d'] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Line.Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {Λ Λ' : Degrees K Φ} [AddCommGroup E] [Module ℚ E] [Countable E] {b : Band P'} {k : List (LinePolynomialData d' b)} {t : ℚ} {a c R B : ℝ} {z : Sizes d d' (Fintype.card ι)}

local notation "𝐀" => X'.self.all.rich H'

section
variable (f) {Ω : Submodule ℚ E} (T : Strip Ω) (ord : E →+ P' → ℝ) (j : ℕ) (l : ℝ)

def lowAnnihilatorOrders : Option (Bool ⊕ T.J) → P' → ℝ := Option.elim' (ord T.y - l • tips f) (ord <| T.cut j ·)

def poles : P' → ℝ := ∑ i, (lowAnnihilatorOrders f T ord j l i)⁻ + l • tips f

theorem tips_middle (p) : tips f (middle f p) = 0 := by simp [tips, f.υ_pair]

variable {f T ord j l} (unit : ∀ φ, ord φ ∈ Grand.Limit.units P') (old : ∀ φ p, ord φ (middle f p) = ord φ p) (l0 : 0 ≤ l)

theorem core_mono {j'} (le : j ≤ j') : (T.core ord j)⁻ ≤ (T.core ord j')⁻ := negPart_anti fun p => Strip.le_core.2 <| (Strip.le_core.1 (le_refl (T.core ord j' p))).imp_left
  (·.trans (by have : 0 ≤ (-ord T.ξ)⁺ p := le_max_right ..; gcongr))

include l0

theorem poles_nonneg : 0 ≤ poles f T ord j l := add_nonneg (sum_nonneg fun _ _ => negPart_nonneg _) (smul_nonneg l0 (tips_nonneg f))

include unit in
theorem convex_lowAnnihilatorOrders : ∀ i, IsConvex (-lowAnnihilatorOrders f T ord j l i) ∧ IsConvex (lowAnnihilatorOrders f T ord j l i + l • tips f)
  | none => ⟨(((convex_tips f).const_mul l0).add (.of_unit (neg_mem (unit T.y)))).congr fun _ => (neg_sub ..).symm, (IsConvex.of_unit (unit T.y)).congr fun _ => (sub_add_cancel ..).symm⟩
  | some _ => ⟨.of_unit (neg_mem (unit _)), (IsConvex.of_unit (unit _)).add ((convex_tips f).const_mul l0)⟩

include unit in
theorem dominates_poles (i) : (Summit.convex P').Dominates (poles f T ord j l) (lowAnnihilatorOrders f T ord j l i)⁺ := by
  classical
  have each := convex_lowAnnihilatorOrders (f := f) (T := T) (j := j) unit l0
  have sum (s : Finset _) : ∑ i ∈ s, (lowAnnihilatorOrders f T ord j l i)⁻ ∈ (Summit.convex P').Convex := sum_mem fun i _ => (each i).1.max .zero
  rw [eq_add_of_sub_eq (posPart_sub_negPart _), poles]
  refine ⟨Set.mem_of_eq_of_mem ?_ (add_mem (add_mem (sum univ) (sum {i})) (each i).2),
    Set.mem_of_eq_of_mem ?_ (add_mem (add_mem (sum (univ.erase i)) (each i).1) ((Summit.convex P').Convex.smul_mem l0 (convex_tips f)))⟩
  · rw [sum_singleton]; abel
  rw [sum_erase_eq_sub (mem_univ i)]; abel

include old in
theorem lowAnnihilatorOrders_le : ∀ i, lowAnnihilatorOrders f T ord j l i ≤ lowAnnihilatorOrders f T ord j l i ∘ middle f
  | none, p => by simpa [lowAnnihilatorOrders, old, tips_middle] using mul_nonneg l0 (tips_nonneg f p)
  | some _, p => (old _ p).ge

omit l0

theorem poles_middle (p) : poles f T ord j l (middle f p) ≤ Fintype.card (Option (Bool ⊕ T.J)) * (T.core ord j)⁻ (middle f p) := by
  simp only [poles, Pi.add_apply, Pi.smul_apply, tips_middle, smul_zero, add_zero, Finset.sum_apply]
  refine (sum_le_card_nsmul _ _ _ fun i _ => negPart_anti (a := T.core ord j _) ?_).trans_eq (nsmul_eq_mul ..)
  obtain _ | i := i
  exacts [(Strip.core_le (.inl false) _).trans_eq (by simp [lowAnnihilatorOrders, tips_middle, Strip.cut]), Strip.core_le i _]

include unit in
theorem eventually_under (W : Global.Walls f k) (cuts : T.Cuts ord b.V b.z) : ∀ᶠ l in atTop, ∀ j, b.Under j 2⁻¹ (univ.inf' univ_nonempty (lowAnnihilatorOrders f T ord j l)) (Far.Scales.lines k) := by
  obtain ⟨r, r0, each, -⟩ := W.lines
  filter_upwards [eventually_ge_atTop (4 * r)] with l large j
  refine ⟨(Lift.eventually_lies (d := d') (convex_lowAnnihilatorOrders unit (by linarith) · |>.1) _).1, fun p pos => ?_⟩
  have le (i) := inf'_le (lowAnnihilatorOrders f T ord j l) (mem_univ i)
  have core : univ.inf' univ_nonempty (lowAnnihilatorOrders f T ord j l) ≤ T.core ord j := le_inf' _ _ fun i _ => le (some i)
  obtain ⟨x, -, -, y⟩ := cuts.inside (pos.trans_le (core p))
  refine ⟨(core p).trans x, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨i, e⟩ := each x m
  have wall : 0 < ord T.y p - l * tips f p := pos.trans_le (le none p)
  have : f.υ i p ≤ tips f p := (le_abs_self _).trans (single_le_sum (f := (|f.υ · p|)) (fun _ _ => abs_nonneg _) (mem_univ i))
  rw [← e, Pi.smul_apply, smul_eq_mul]; linarith only [wall, y, mul_le_mul_of_nonneg_left this r0.le, mul_le_mul_of_nonneg_right large (tips_nonneg f p)]

end

variable {L₀ L : Levels f.lines H H'}

abbrev lowClass (late : L₀.Late z i) (big : Lift.huge d' ≤ z.N) : Lift.Support 𝐀 where
  h := L₀.pol i
  U := ∅
  charts := ∅
  kill := L₀.kill
  nil := ∅
  ample := L₀.ample_pol i
  moves := Frame.moves X'.self H'
  small y m := ((late.small y (by simpa using m)).of_le L₀.ample.nef (inv_anti₀ Lift.huge_pos (big.trans (by simp)))).mono <| by
    rw [Levels.pol, smul_add, add_sub_cancel_left]; exact (𝐀).nef.smul_mem (inv_pos.2 Lift.huge_pos).le ((𝐀).nef.smul_mem (by simp) L₀.fits.convex_ends)
  concave _ := False.elim

variable {late : L₀.Late z i} {big : Lift.huge d' ≤ z.N} {𝒱 : Values} {Q : (X'.self.all.axes H').Mod 𝒱.R}

theorem has_low (dead : Wide.IsKilled L₀ Q) : (lowClass late big).Has Q :=
  ⟨tendsto_const_nhds.congr fun _ => (@Real.iSup_of_isEmpty _ ⟨(·.2.1)⟩ _).symm, fun _ => False.elim, dead, fun _ => False.elim⟩

theorem rounded_low {M m η} {j : ℕ} (r : L₀.IsRounded z i M m η Q) (le : j ≤ 2 * z.N) : Subquotient₃.Rounded (lowClass late big) j (z.L * η) M Q :=
  ⟨has_low r.has.kill, r.exists_span late (L₀.ample_pol i).nef (by rw [sub_self]; exact zero_mem _) (fun x => by linarith [(late.breadth x).1, pow_pos (four_pos (α := ℝ)) i]) le⟩

variable {W : Global.Walls f k} {deg deg' : V → Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {G : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} {σ : Scalars f E F.act}
  {T : Strip σ.Ω} {𝓒 𝓓 : Set Φ} {θ : σ.Ω}

theorem actsByAnnihilator_form (q : f.lines.Fits H H') (same : G.act = F.act) {g : Deg H'} (pos : 0 ≤ g.1) (le : σ.ord θ ∘ f.lines.zero ≤ g.1 ∘ f.lines.zero) (mem : (σ.χ θ).1 ∈ 𝓒 ∩ 𝓓) :
    Wide.ActsByAnnihilator q G 𝓒 𝓓 ((X'.self.all.cox H').form g) := by
  refine ⟨_, mem, _, Diagonal.sections_mono₂ (le_of_eq_of_le (by simp) le) (f.lower_mem (σ.monomial (-θ)).mem), fun _ _ _ _ => ?_⟩
  rw [same, σ.ratio, ← mul_assoc, ← Submonoid.coe_mul, ← AddChar.map_add_eq_mul, form_x pos, Product.low, RingHom.comp_apply, RingHom.comp_apply, Tests.Filtration.value_of (X'.self.all.one pos)]
  simp

theorem actsByAnnihilator_pow (q : f.lines.Fits H H') (same : G.act = F.act) {x : Lift.Frac 𝐀} (is : x.RepresentsFunction (σ.x θ)) {m : ℕ} (mem : (σ.χ θ).1 ^ m ∈ 𝓒 ∩ 𝓓) : Wide.ActsByAnnihilator q G 𝓒 𝓓 (x.1.s x.2 ^ m) := by
  obtain ⟨pos, -, sec, e⟩ := is
  refine ⟨σ.χ θ ^ m, mem, 1, Diagonal.one_mem_secs_of_nonneg ?_, fun v w t t' => ?_⟩
  · rw [show (x.1.s x.2 ^ m).g = m • x.1.u.g by simp [x.1.deg], map_nsmul]; exact nsmul_nonneg (a := (q.mid x.1.u.g).1) (fun p => pos (f.lines.zero p)) m
  rw [same, show (x.1.s x.2 ^ m).x = (x.1.s x.2).x ^ m from rfl, map_pow, e, Product.low, RingHom.comp_apply, RingHom.comp_apply, Tests.Filtration.value_of sec]
  clear mem
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, σ.ratio, ih, pow_succ', Submonoid.coe_mul, mul_assoc (σ.χ θ).1]

variable (x : Far.Steady.Top N n w t a R B W σ T L)

variable (late big) in
structure IsWide (M : ℕ) (e : ℝ) (S S' : Levels f.lines H H') (C : Deg H) : Prop where
  early : S.Late z i ∧ S'.Late z n
  kill : S.kill = L₀.kill ∪ (.range fun j => (x.cls.frac j).1.s (x.cls.frac j).2 ^ M) ∧ S'.kill = S.kill ∪ .range x.killer
  same : L.fits.mid S'.h = L.fits.mid S.h
  nef : 2 • S'.h - S.h ∈ (𝐀).nef ∧ 2 • S.h - (L.h + x.g - N • ∑ i, (x.wall i).1.u.g) ∈ (𝐀).nef
  ray : L.fits.mid S.h = L.fits.mid L.h + C
  above : (L.fits.mid x.g).1 ≤ C.1
  le : ∃ m : ℕ, C.1 ≤ (e • b.z + m • (T.core σ.ord (W.depth n))⁻) ∘ f.lines.zero
  low : Wide.Suits S C i (lowClass late big)
  top : Wide.Suits S' C n x.support

theorem dom_term {J : Type} [Fintype J] {g : J → Deg H'} {h : Deg H'} {K : ℝ} (K0 : 0 < K) (nef : ∀ j, g j ∈ (𝐀).nef) (le : h - K • ∑ j, g j ∈ (𝐀).nef) (j) : Dom 𝐀 (K⁻¹ • h) (g j) := by
  classical
  refine .of_nef (nef j) (Set.mem_of_eq_of_mem ?_ (add_mem ((𝐀).nef.smul_mem (inv_pos.2 K0).le le) (sum_mem (t := univ.erase j) fun j _ => nef j)))
  rw [sum_erase_eq_sub (mem_univ j), smul_sub, inv_smul_smul₀ K0.ne', sub_add_sub_cancel]

variable (late big) in
set_option maxHeartbeats 1600000 in
theorem exists_wide (old : ∀ φ p, σ.ord φ (middle f p) = σ.ord φ p) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (narrow : ∀ y ∈ L₀.kill, Dom 𝐀 (((2 * (z.N + z.L) : ℕ) : ℝ)⁻¹ • L₀.h) y.g)
    (ray : ∀ p, L₀.h.1 (middle f p) - L.h.1 (middle f p) ∈ Set.Icc 0 (c * (b.z p + (T.core σ.ord (W.depth n))⁻ p))) (slope : ∀ e, f.slope L.h e ≤ 2 ^ i)
    (long : i ≤ n ∧ 2 * (z.N + z.L) ≤ N) (M : ℕ) : ∃ S S' C, IsWide late big x M (2 * (c + a)) S S' C := by
  obtain ⟨m, top⟩ := x.le
  obtain ⟨K, K0, eK⟩ : ∃ K > (0 : ℝ), ((z.N + z.L : ℕ) : ℝ) = K := ⟨_, Nat.cast_pos.2 (le_add_right z.pos.1), rfl⟩
  obtain ⟨u, eu⟩ : ∃ u, ∑ i, (x.wall i).1.u.g = u := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, ∑ j, (x.cls.frac j).1.u.g = v := ⟨_, rfl⟩
  have cu : u ∈ (𝐀).nef := eu ▸ sum_mem fun i _ => (x.wall i).1.nef; have cv : v ∈ (𝐀).nef := ev ▸ sum_mem fun j _ => (x.cls.frac j).1.nef
  have walls : u.1 ∈ Set.Icc 0 ((x.m : ℝ) • tips f + (Fintype.card ι * t : ℝ) • (T.core σ.ord (W.depth n))⁻) := by
    simp only [← eu, Submodule.coe_sum, fun i => (x.pencil i).poles]; exact ⟨sum_nonneg fun _ _ => le_sup_right, T.walls_le f x.pos.1 _ _⟩
  have charts : v.1 ∈ Set.Icc 0 (Fintype.card (Bool ⊕ T.J) • (T.core σ.ord (W.depth n))⁻) := by
    simp only [← ev, Submodule.coe_sum, fun j => (x.cls.pencil j).poles]
    refine ⟨sum_nonneg fun _ _ => le_sup_right, sum_le_card_nsmul _ _ _ fun j _ => sup_le ?_ (negPart_nonneg _)⟩
    rw [← smul_neg]; exact (smul_le_smul_of_nonneg_left ((neg_le_neg (Strip.core_le j)).trans (neg_le_negPart _)) (by simp)).trans (smul_le_of_le_one_left (negPart_nonneg _) (Nat.cast_inv_le_one _))
  rw [← Submodule.coe_sum, eu] at top
  obtain ⟨⟨ζ, eζ⟩, π, eπ⟩ : (∃ ζ : Deg H', ζ.1 = b.z) ∧ ∃ π : Deg H', π.1 = (T.core σ.ord (W.depth n))⁻ := ⟨⟨⟨_, x.mem.1⟩, rfl⟩, ⟨_, x.mem.2⟩, rfl⟩
  obtain ⟨u', cu', eu'⟩ : ∃ u' ∈ (𝐀).nef, ∀ p, u'.1 p = u.1 (middle f p) := ⟨L.fits.up (L.fits.mid u), f.hom.isPull.convex (f.convex cu), fun _ => rfl⟩
  have base : (c + a) • ζ + (c + m) • π ∈ (𝐀).nef := add_mem ((𝐀).nef.smul_mem (by positivity) (b.convex_z.congr (congrFun eζ.symm)))
    ((𝐀).nef.smul_mem (by positivity) (((T.concave σ.unit _).max .zero).congr (congrFun eπ.symm)))
  have one := nsmul_mem cu' N; have two := (𝐀).nef.smul_mem (r := K * M) (by positivity) cv
  have half {h} (m : h ∈ (𝐀).nef) := (𝐀).nef.smul_mem (r := 2⁻¹) (by simp) m
  have signs p : 0 ≤ ζ.1 p ∧ 0 ≤ π.1 p ∧ 0 ≤ u.1 p ∧ 0 ≤ v.1 p := ⟨eζ ▸ (le_sup_right.trans b.eq.le) p, eπ ▸ le_max_right .., walls.1 p, charts.1 p⟩
  have flat p : ζ.1 (middle f p) = ζ.1 p ∧ π.1 (middle f p) = π.1 p := ⟨by simpa [eζ, Product.stretch] using! (W.old 0 p).2, by simp [eπ, negPart_def, Strip.core, old]⟩
  simp only [← eζ, ← eπ, ← Nat.cast_smul_eq_nsmul ℝ] at top ray walls charts
  obtain ⟨A, eA⟩ : ∃ A, (c + a) • ζ + (c + m) • π + N • u' + (K * M) • v = A := ⟨_, rfl⟩
  obtain ⟨m', large⟩ := exists_nat_ge (c + m + N * (Fintype.card ι * t) + K * M * Fintype.card (Bool ⊕ T.J))
  have value p : A.1 p = (c + a) * ζ.1 p + (c + m) * π.1 p + N * u'.1 p + K * M * v.1 p := by simp [← eA]
  have range p : c * (ζ.1 p + π.1 p) + (x.g.1 p - N * u.1 p + N * u'.1 p) ≤ A.1 p ∧ A.1 p ≤ (c + a) * ζ.1 p + m' * π.1 p := by
    have := (signs p).2.1
    have first : x.g.1 p ≤ a * ζ.1 p + m * π.1 p + N * u.1 p := top p
    have second : u.1 (middle f p) ≤ x.m * tips f (middle f p) + Fintype.card ι * t * π.1 (middle f p) := walls.2 _
    have third : v.1 p ≤ _ * π.1 p := charts.2 p
    rw [← eu', tips_middle, (flat p).2] at second; rw [value]
    exact ⟨by linear_combination first + K * M * (signs p).2.2.2, by linear_combination (N : ℝ) * second + K * M * third + π.1 p * large⟩
  have less p : (0 ≤ x.g.1 p ∧ 0 ≤ c * (ζ.1 p + π.1 p)) ∧ N * u.1 p ≤ x.g.1 p ∧ 0 ≤ N * u'.1 p :=
    ⟨⟨x.pos.2 p, mul_nonneg c0 (add_nonneg (signs p).1 (signs p).2.1)⟩, by simpa [← eu] using x.walls_le p, mul_nonneg N.cast_nonneg (eu' p ▸ walls.1 _)⟩
  have cA : A ∈ (𝐀).nef := eA ▸ add_mem (add_mem base one) two
  have A0 : 0 ≤ A.1 := fun p => show (0 : ℝ) ≤ _ by linarith only [range p, less p]
  have lean := eu ▸ x.nef
  have more : L.h.1 ≤ (L.h + x.g - N • u + N • u').1 := fun p => by simp; linarith only [less p]
  let L₁ : Levels f.lines H H' := ⟨L.fits, L.h + x.g - N • u + N • u', ∅, by convert (L.ample.smul (inv_pos.2 two_pos)).add (add_mem lean one) using 1; module, L.nonneg.trans more,
    fun A => let ⟨c, l⟩ := L.large A; ⟨|c|, l.trans (smul_le_smul' (le_abs_self c) more (abs_nonneg c) L.nonneg)⟩⟩
  obtain ⟨S, kill, eS⟩ : ∃ S : Levels f.lines H H', S.kill = L₀.kill ∪ (.range fun j => (x.cls.frac j).1.s (x.cls.frac j).2 ^ M) ∧
      S.h = (2⁻¹ : ℝ) • L₀.h + ((2⁻¹ : ℝ) • (L.h + x.g - N • u + N • u') + A) := ⟨Global.mean L₀ L₁ cA A0 _, rfl, rfl⟩
  obtain ⟨S', kill', eS'⟩ : ∃ S' : Levels f.lines H H', S'.kill = S.kill ∪ .range x.killer ∧ S'.h = (2⁻¹ : ℝ) • L₀.h + ((2⁻¹ : ℝ) • (L.h + x.g) + A) :=
    ⟨Global.mean L₀ x.levels cA A0 _, rfl, rfl⟩
  have eq p : S.h.1 p = 2⁻¹ * L₀.h.1 p + (2⁻¹ * (L.h.1 p + x.g.1 p - N * u.1 p + N * u'.1 p) + A.1 p) ∧ S'.h.1 p = 2⁻¹ * L₀.h.1 p + (2⁻¹ * (L.h.1 p + x.g.1 p) + A.1 p) := by
    rw [eS, eS', ← nsmul_eq_mul, ← nsmul_eq_mul]; exact ⟨rfl, rfl⟩
  have key q : letI p := f.lines.zero q
      (L.h.1 p ≤ L₀.h.1 p ∧ L₀.h.1 p ≤ S.h.1 p) ∧ (L.h.1 p + x.g.1 p ≤ S.h.1 p ∧ S'.h.1 p = S.h.1 p) ∧ S.h.1 p - L.h.1 p ≤ 2 * (c + a) * ζ.1 p + 2 * m' * π.1 p := by
    have fix : middle f (f.lines.zero q) = f.lines.zero q := congrArg (f.pair · 0) (f.fst_pair ..)
    have same := congrArg ((N : ℝ) * ·) ((eu' (f.lines.zero q)).trans (congrArg _ fix)); have ray := fix ▸ ray (f.lines.zero q)
    generalize f.lines.zero q = p at same ray
    and_intros <;> linarith only [ray.1, ray.2, eq p, range p, less p, same]
  have same : L.fits.mid S'.h = L.fits.mid S.h := Subtype.ext (funext (key · |>.2.1.2))
  have slopes {G : Levels f.lines H H'} {k : ℝ} (le : ∀ p, G.h.1 p ≤ S.h.1 p + k * tips f p + N * (Fintype.card ι * t) * π.1 p) (e) : f.slope G.h e ≤ (2 ^ i + f.slope L.h e) / 2 + k := by
    refine (Global.slope_le_add L.fits (K := k) (h := (2⁻¹ : ℝ) • (L₀.h + L.h)) (L.fits.mid ((2 : ℝ) • ((c + a) • ζ + (m' : ℝ) • π) + (N * (Fintype.card ι * t) : ℝ) • π))
      G.ample.nef (fun p => ?_) e).trans ?_
    · change _ ≤ 2⁻¹ * (L₀.h.1 p + L.h.1 p) + (2 * ((c + a) * ζ.1 (middle f p) + m' * π.1 (middle f p)) + N * (Fintype.card ι * t) * π.1 (middle f p)) + _
      rw [(flat p).1, (flat p).2]; linarith only [le p, (eq p).1, range p, less p]
    simp only [Submodule.coe_smul, Submodule.coe_add, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith only [show f.slope L₀.h e ≤ _ from late.slope e]
  have extra p : 0 ≤ N * (Fintype.card ι * t) * π.1 p := by have := x.pos.1; have := (signs p).2.1; positivity
  have small {G : Levels f.lines H H'} (nef : G.h - ((2⁻¹ : ℝ) • L₀.h + A) ∈ (𝐀).nef) : ∀ y ∈ S.kill, Dom 𝐀 (K⁻¹ • G.h) y.g := by
    rw [kill]; rintro y (m | ⟨j, rfl⟩)
    · refine (narrow y m).mono ?_
      convert (𝐀).nef.smul_mem (inv_pos.2 K0).le (add_mem nef cA) using 1
      rw [Nat.cast_mul, eK]; module
    exact (dom_term K0 (fun j => nsmul_mem (x.cls.frac j).1.nef M) (by convert add_mem (add_mem nef (half L₀.ample.nef)) (add_mem base one) using 1; rw [← smul_sum, ev, ← eA]; module) j).congr rfl
      (by simp [(x.cls.frac j).1.deg])
  refine ⟨S, S', L.fits.mid S.h - L.fits.mid L.h, ⟨⟨late.pos, fun e => ?_, eK ▸ small (by convert half L₁.ample.nef using 1; rw [eS]; dsimp only [L₁]; module)⟩, (late.mono long.1).pos, fun e => ?_, ?_⟩,
    ⟨kill, kill'⟩, same, ⟨?_, ?_⟩, (add_sub_cancel ..).symm, fun q => le_sub_iff_add_le'.2 (key q).2.1.1, ⟨2 * m', fun q => (key q).2.2.trans_eq (by simp [eζ, eπ])⟩,
    Global.suits_of (L := L₀) rfl Set.finite_empty (by convert add_mem L₁.ample.nef (nsmul_mem cA 2) using 1; rw [eS]; dsimp only [L₁]; module)
      ⟨fun q => sub_nonneg.2 (key q).1.2, fun q => sub_le_sub_left (key q).1.1 _⟩ fun dead => has_low fun y m => dead y (kill ▸ .inl m),
    Global.suits_of (L := x.levels) x.pol_eq ((Set.finite_range _).subset x.cls.charts.le) (by convert add_mem L₀.ample.nef (nsmul_mem cA 2) using 1; rw [eS']; module)
      ⟨fun q => sub_nonneg.2 ((key q).2.1.1.trans (key q).2.1.2.ge), fun q => sub_le_sub (key q).2.1.2.le (le_add_of_nonneg_right (less _).1.1)⟩ fun dead => x.has_iff.2
        ⟨x.cls.lies fun j _ => ⟨M, sec_eq_zero_iff.1 (dead _ (kill' ▸ .inl (kill ▸ .inr ⟨j, rfl⟩)))⟩, fun j => sec_eq_zero_iff.1 (dead _ (kill' ▸ .inr ⟨j, rfl⟩))⟩⟩
  · exact (slopes (G := S) (k := 0) (fun p => by linarith only [extra p]) e).trans (by linarith only [slope e])
  · refine (slopes (G := S') (k := N * x.m / 2) (fun p => ?_) e).trans (by linarith only [show f.slope L.h e + _ ≤ _ from x.late e, pow_le_pow_right₀ (one_le_two (α := ℝ)) long.1])
    have : u.1 p ≤ _ * tips f p + _ * π.1 p := walls.2 p
    linarith only [eq p, less p, extra p, mul_le_mul_of_nonneg_left this N.cast_nonneg]
  · rw [kill', eK]; rintro y (m | ⟨j, rfl⟩)
    · exact small (by convert half x.levels.ample.nef using 1; rw [eS']; module) y m
    have room : 0 ≤ N / 2 - K := by rw [← eK, sub_nonneg, le_div_iff₀' two_pos]; exact mod_cast long.2
    exact (dom_term K0 (x.wall · |>.1.nef) (by
      convert add_mem (add_mem (half (add_mem L₀.ample.nef (add_mem lean (half L.ample.nef)))) cA) ((𝐀).nef.smul_mem room cu) using 1; rw [eu, eS']; module) j).congr rfl ((x.wall j).1.deg _).symm
  · convert add_mem (half (add_mem (add_mem L₀.ample.nef x.levels.ample.nef) (add_mem (nsmul_mem cu N) one))) (add_mem base two) using 1; rw [eS, eS', ← eA]; module
  convert add_mem (add_mem L₀.ample.nef one) (nsmul_mem cA 2) using 1; rw [eS, eu]; module

theorem IsWide.normed {M e S S' C} (h : IsWide late big x M e S S' C) (high : S.Late z n) (inner : ∀ ⦃𝒱 : Values⦄ ⦃Q : (X'.self.all.axes H').Mod 𝒱.R⦄, Wide.IsKilled L₀ Q →
    Far.Scales.Lies (T.core σ.ord (W.depth n)) Q → Far.Scales.Lies (T.inner k σ.ord (W.depth n) w) Q) : W.Normed w (lowClass high big) (L.norm (B * cost d' 1 * cost d' 2) n) := fun _ Q has => by
  have dead : Wide.IsKilled S Q := has.3
  refine (x.lean_le (inner (fun y m => dead y (h.kill.1 ▸ .inl m)) (x.cls.lies fun j _ => ⟨M, sec_eq_zero_iff.1 (dead _ (h.kill.1 ▸ .inr ⟨j, rfl⟩))⟩))).trans <|
    (mul_le_mul_of_nonneg_left (size_le (K := 2) (S.ample_pol n).nef (.of_nef ?_ ?_) Q) (div_nonneg (mul_nonneg x.big.2.2 (cost_twist_constant_pos ..).le) (by simp))).trans_eq (by unfold Levels.norm; ring)
  all_goals have ends := (𝐀).nef.smul_mem (r := (4 ^ n : ℝ)) (by simp) L.fits.convex_ends
  · convert add_mem (add_mem x.nef ((𝐀).nef.smul_mem (r := 2⁻¹) (by simp) L.ample.nef)) ends using 1; unfold Levels.pol; module
  convert add_mem h.nef.2 ends using 1; unfold Levels.pol; module

theorem normed_top : W.Normed w x.support (L.norm (B * cost d' 1) n) := fun _ _ has =>
  let ⟨_, h, nef⟩ := x.bounded; (h.value_le (L := x.levels) x.big.2.1 nef x.big.2.2 (x.on has)).trans_eq (by rw [← x.pol_eq]; rfl)

end FormsAsCovers.Summit.Far.End
