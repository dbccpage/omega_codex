import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.LatticeLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.SimplicityRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.RegularBandCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.StandardLiftDomination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TransferFromGoodPrime

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Line.PrimeToPointPath

open RamanujanBound Transport Filter Topology NumberField
open Grand (HasField)
open Grand.Limit (Divisors IsConvex)
open Lift (numbers huge huge_pos lean)
open Lift.Worlds (ruleOf projections)
open Wild.Base (surface Fn ConstantUltraPower)
open scoped NNReal FormsAsCovers.Summit.Far.Cone

variable {P P' P₀ ι V E : Type} [Divisors P] [Divisors P'] [Graph.Meets 1 P₀] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' o N : ℕ} [NeZero d'] [AddCommGroup E] [Module ℚ E]
  {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {b : Far.Scales.Band P'} {val : E →+ P₀ → ℝ} {x : Bool → Far.Scales.Point b} [HasField o] [IsPrincipalIdealRing (𝓞 (Grand.Fld o))] [NeZero o]
  [NeZero N] [Graph.IsGauss (Grand.Fld o)] {G : Tests.Hecke.Good o N} {pr : P' → Graph.Pair o} {guides : Finset (Option ℝ)} [Countable E] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {W : Widths ι d d'} {L : Levels f.lines H H'} {Λ₀ : Degrees (ConstantUltraPower Y) (Fn Y)} {deg : V → Deg H}
  {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {σ : Scalars f E F.act} {r : PrimeToPointPath Y σ.Ω σ.ord val x} (c : r.Classes W L σ) (ρ : Ray W.N deg (L.fits.mid L.h) F)
  (ν : r.Node G pr guides) (lineTestList : List (Far.Scales.LinePolynomialData d' b))

structure _root_.FormsAsCovers.Summit.Far.Line.Widths.IsWide (W : Widths ι d d') : Prop where
  rounds : ∃ e ≥ 0, HasRounds ι d d' W.M W.N e
  big : huge d' ≤ W.N

variable (ι d d') in
theorem _root_.FormsAsCovers.Summit.Far.Line.Widths.exists_isWide (n : ℕ) : ∃ W : Widths ι d d', W.IsWide ∧ n ≤ W.N := by
  have := (numbers d').wide
  obtain ⟨⟨e, e0, rounds⟩, a, a1, lands⟩ := And.intro (eventually_rounds ι d d' (L := (numbers d').N + 1) (by rw [Finset.mem_Icc]; omega)) (eventually_lands ι d d')
  obtain ⟨N, rounds, lands, big⟩ := (rounds.and (lands.and (eventually_gt_atTop ((numbers d').N + ⌈huge d'⌉₊ + n)))).exists
  obtain ⟨z, le⟩ := exists_sizes d d' (Fintype.card ι) N
  exact ⟨⟨_, N, z, ⟨e, e0, rounds.pencils⟩, ⟨a, a1, lands⟩, Nat.lt_succ_self _, by omega, .inl le⟩, ⟨⟨e, e0, rounds⟩, Nat.ceil_le.1 (show _ ≤ N by omega)⟩, show _ ≤ N by omega⟩

variable {dim : ℕ} {D₀ : (surface Y ⊤).Excess} (T : ℕ → Cone.Stage (surface Y ⊤) dim D₀)

structure Node.Stages : Prop where
  units (n i) : (T n).ρ.cross.Divides 0 (val (r.φ false i))
  band (n i j) : (T n).ρ.cross.Divides (T n).ρ.cross.U (val (r.u i j))
  fibre (n : ℕ) : (T n).ρ.cross.Divides 0 (val (-r.t.1))
  holds (n : ℕ) : (ν.legs n).Holds (T n).ρ.cross
  slow : Cone.AreSlow T
  nil (n : ℕ) {k : ℕ} (dim D₀) : 0 < k → (T n).ρ.cross.Kills dim D₀ ((fun i => σ.χ ((k : ℚ)⁻¹ • r.φ false i : σ.Ω) |>.1) '' r.s false)

namespace Node.Stages
variable {ρ ν lineTestList T} {κ : ℝ≥0} {a s : ℝ} {J I S : Type} {Q : Set GaussianFoundations.Site} (k : ν.Stages T) (h : ν.Suits ρ lineTestList κ) (count : Q.Countable) (blocks : Words.Blocks Q)
  {low : ∀ n, Words.Letters (Lift.Sym (X'.self.all.rich H')) I S (T n).ρ.cross.degrees Q} {one : I}
  (eq : ∀ n, (low n).ring = F.ring ∧ (low n).arrow = ρ.arrows W.z n (σ.value (T n).ρ.cross.degrees) ∧ (low n).letter (.inl one) = 1)

set_option quotPrecheck false
local notation "𝐜" => ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d')
local notation "𝐃" n:max => (c false).D.raise (L.pol n) (c.le false n)

include k h

theorem regular (n) : c.Regular (T n).ρ.cross.degrees false := fun i => Side.isRegular h.sec (Side.root ((k.units n i).admits le_rfl) (inv_nonneg.2 (c false).k.cast_nonneg))

include eq

set_option maxHeartbeats 1600000 in
theorem joined [Algebra ℚ (Fn Y)] {t : ℕ → Fin 3 → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ} (test : ∀ n i V, (𝐃 n).IsTest (t n i V))
    (light : ∀ n i, ∃ α μ, huge d' * (|α| * (Far.Scales.localNorm lineTestList / (1 + κ * 4 ^ n) ^ lineTestList.length) + |μ| * huge d') ≤ 1 ∧
      ∀ V Q, Far.Scales.Lies (x false).core Q → t n i V Q = α * (x false).value lineTestList Q - μ * lean (L.pol n) Q) (part) (w : Fin 3 × Bool → Fin 3 × Bool → ℤ) :
    Cone.AreJoined J 𝐜 (bound d') blocks part low fun n => ruleOf (Lift.sixPartsOrZero (𝐃 n) (t n)) w := by
  obtain ⟨⟨A, A1, lands⟩, e, e0, pencils⟩ := And.intro W.lands W.pencils
  obtain ⟨θ, θ0, first, second⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (pencilLiftConstant (Fin 3 × Bool) d' W.M (Lift.coefficient d') * (4 * e + Fintype.card ι * W.N))).and
    (eventually_ge_atTop (bound d' * A * 9)))).exists
  have hp := Lift.Wider.one_le_huge (r := d')
  have big : 10 * (Fintype.card (Fin 3 × Bool) * huge d') * (Fintype.card (Fin 3 × Bool) * huge d' + 3) ≤ bound d' :=
    le_trans (le_of_eq (by rw [show Fintype.card (Fin 3 × Bool) = 6 from rfl]; ring)) (Real.le_coe_toNNReal _)
  have large : 3 * (Fintype.card (Fin 3 × Bool) * huge d') ≤ bound d' := by norm_num at big ⊢; nlinarith only [big, hp]
  refine ⟨8 * θ, fun j => h.late.mono fun n late => ?_⟩
  have M1 := (T n).one_le
  have tame : (T n).ρ.cross.degrees.IsTame F.ring := (eq n).1 ▸ (low n).isRing.tame
  have simple := c.areSimple ρ w h.late le_rfl false (fun _ => tame) (fun _ => k.regular c h n) t
  have ready : Boxes.Ready dim j D₀ (8 * θ / 2 ^ n * (T n).M) 4 𝐜 (bound d') ((low n).setup J blocks part) (ruleOf (Lift.sixPartsOrZero (𝐃 n) (t n)) w) := by
    obtain ⟨_, deep⟩ := (T n).ρ.cross.exists_deep dim D₀
    refine ⟨simple.bounded n, _, le_inf (deep 4 (𝓐 := {A | (T n).ρ.cross.degrees.IsTame A}) (k.nil n _ _ (c false).pos) fun _ => id)
      (le_principal_iff.2 (((T n).ρ.cross.means_short (T n).ρ.wide).mono fun _ l => l.trans (by linarith only [(T n).width, M1]))),
      Boxes.closed_inf (Words.Lat.closed_deep (fun _ => id) (simple.nil 0)) (Boxes.closed_short (8 * (T n).M)), eventually_inf_principal.2 ?_⟩
    refine pencils.simple_rate (𝒩 := c.nil false) ρ w e0 ⟨W.far.1, W.far.2.1⟩ late W.le.2 tame (Scalars.areLocal (F := F.chart tame) σ (c false) (by simpa only [(c false).eq] using c.le false n) (k.regular c h n))
      ((c false).sums (c.le false n) _ _ W.far.1 le_rfl) (Set.forall_mem_image.2 fun i m => ⟨(c false).charts.ge ⟨i, rfl⟩, i, m, ?_⟩) large _ (eq n).1 (eq n).2.1 (by positivity)
      (lt_of_lt_of_eq (b := θ / 2 ^ n * (8 * (T n).M)) (by gcongr) (by ring)) j _
    exact congrArg Subtype.val ((σ.represents_fraction_of_n_eq_two ((c false).pencil i).two ((c false).pencil i).is).value (k.regular c h n i)).symm
  refine ⟨by positivity, rfl, ⟨rfl, fun _ _ => rfl⟩, (T n).reached.reaches 0, 4, ⟨le_rfl, by norm_num [(T n).reached.one 0]⟩, ready, ready, ?_⟩
  have parts (i) : ∃ α μ, huge d' * (|α| * (Far.Scales.localNorm lineTestList / (1 + κ * 4 ^ n) ^ lineTestList.length) + |μ| * huge d') ≤ 1 ∧
      (Lift.sixPartsOrZero (𝐃 n) (t n) i).Matches lineTestList (𝐃 n) (x false) α μ := by
    obtain ⟨α, μ, l, h⟩ := light n i.1
    simp only [Lift.sixPartsOrZero_eq _ _ (test n)]
    obtain ⟨i, _ | _⟩ := i
    exacts [⟨-α, -μ, by rwa [abs_neg, abs_neg], rfl, fun V Q m => (congrArg Neg.neg (h V Q m)).trans (by ring)⟩, ⟨α, μ, l, rfl, h⟩]
  choose α μ light parts using parts
  obtain ⟨δ, δ0, close⟩ := exists_pos_mul_lt (show 0 < min (huge d')⁻¹ ((12 * 2 ^ n : ℝ) / (W.z.period n : ℕ)) by positivity) (∑ c, |α c|)
  obtain ⟨i, agrees⟩ := (h.fine.agrees n δ δ0).exists
  generalize ((low n).setup J blocks part).tame = u
  revert u; dsimp only [Words.Letters.setup]; rw [(eq n).1, (eq n).2.1]; intro _
  filter_upwards [lands.eventually_bonds (F := F) (x := fun _ => x false) (t := -r.t) (η := (T n).M / 2 ^ n) (core := fun _ => r.wide false) A1 W.le.1 (ρ.level F.isRing.tame n) (late.long W.le.2)
    (by positivity) (by positivity) (show (0 : ℝ) ≤ 4 * ((T n).M + 1) by positivity)
    (fun p => le_add_of_nonneg_of_le (L.nonneg p) (le_mul_of_one_le_left (L.ends_nonneg p) (one_le_pow₀ (by norm_num)))) h.top
    ⟨1, by rw [Nat.cast_one, one_smul, r.zeros]; simpa using! Grand.Limit.IsConvex.zero⟩ (h.broad n)
    (agrees.imp_right fun h c p => (h c p).imp fun _ => .imp fun _ => .imp_left <| .imp fun _ h _ _ _ _ _ _ _ _ _ broad lies => (h broad lies).imp_right fun h _ => h false)
    (by rw [Submodule.coe_neg, map_neg]; exact ⟨neg_mem h.fine.under.1, by simpa [sup_sub, sup_comm] using sub_mem h.fine.under.2 h.fine.under.1⟩)
    (fun _ _ _ p q => r.ends.1 ▸ p.both q h.fine.parts.1 h.fine.parts.2.1 (r.ends.1 ▸ h.fine.parts.2.2))
    fun _ => σ.cells dim D₀ h.sec r.j₀ (c false) (c.le false n) ⟨(T n).ρ.wide, (T n).width⟩ tame (k.units n) (k.band n i) (k.fibre n) (k.nil n _ _ (c false).pos)]
    with _ ⟨𝓐, bounded, same, bonds⟩
  refine ⟨𝓐, bounded, same, ?_⟩
  filter_upwards [Side.eventually_means.1 bonds.choose_spec.1] with _ p
  filter_upwards [Side.eventually_means.1 bonds.choose_spec.2] with _ q M₀ M
  have ties := Lift.Wider.global_rule_gauges_of_bonds w Lift.Wider.one_le_huge (f := (Lift.sixPartsOrZero (𝐃 n) (t n) · |>.family)) (f' := (Lift.sixPartsOrZero (𝐃 n) (t n) · |>.family)) (by positivity) fun i =>
    q M _ (p M₀) (fun _ => Lift.sixPartsOrZero (𝐃 n) (t n) i) (fun _ => parts i) (light i)
      ((mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := (|α ·|)) (by simp) (Finset.mem_univ i)) δ0.le).trans close.le)
  refine Words.Rule.PreserveApproximateGraphs.related_mono (C' := bound d') (η' := 8 * θ / 2 ^ n * (T n).M) ties big ?_
  simp only [NNReal.coe_mk]
  grw [big, show (12 : ℝ) ≤ 16 by norm_num, W.z.div_le, ← le_mul_of_one_le_left θ0.le (by simp : (1 : ℝ) ≤ 8), ← second, add_le_add (le_refl ((T n).M : ℝ)) M1]
  exact le_of_eq (by ring)

set_option maxHeartbeats 1600000 in
theorem dominated [Algebra ℚ (Fn Y)] [RamanujanBound.IsHard (GaussianFoundations.Laurent.lin (ConstantUltraPower Y))] {C : ℝ≥0} (big : bound d' ≤ C)
    {δ : ℕ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ}
    (far both : ℕ → Fin 3 × Bool → Lift.Worlds.Family (Lift.Sym (X'.self.all.rich H')) ⟨huge d', huge_pos.le⟩) : letI D n := (c false).D.raise (L.pol n) (c.le false n)
    letI T n := Wild.family (D n) 0 fun _ => (D n).isTest_zero; letI v n := Wild.Vanishes (X'.self.all.cox H') (D n) G pr guides (T n)
    letI k := ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d'); ∀ (up : ∀ n V, (D n).IsTest (δ n V)) (down : ∀ n V, (D n).IsTest ((-δ n) V)),
    (∀ n, v n (Wild.family (D n) (δ n) (up n))) → (∀ n, v n (Wild.family (D n) (-δ n) (down n))) → (∀ n k, (far n k).comap (Lift.Worlds.used (c false).D.charts) = far n k) →
    (∀ n, (∀ i ≠ 2, both n (Lift.first i) = far n (Lift.first i)) ∧ both n (Lift.first 1) = T n ∧ both n (Lift.first 2) = Wild.family (D n) (δ n) (up n) ∧
      (both n (Lift.first 0)).Below (both n (Lift.first 2))) →
    (∀ R ∈ ({far, both} : Set _), Boxes.AreSimple k C (ν.legs · |>.degrees) (c.nil false) F.ring (fun n j => ρ.arrows W.z n (σ.value (ν.legs j).degrees))
      fun n => Lift.Worlds.rule (R n) (projections (B := Fin 3 × Bool))) →
    Cone.AreDominated J k count blocks (some ∘ Lift.first) low (fun n => Lift.Worlds.rule (far n) projections) one := by
  intro up down plus minus charts parts given
  let D (e n) := (c e).D.raise (L.pol n) (c.le e n)
  have zero (n V) : (D false n).IsTest (R := FormsAsCovers.Bound.Flat.Values.R V) 0 := Lift.Support.isTest_zero _
  have stages := k
  choose _ le using fun j => show ∃ t, ∀ c, (ν.legs j).degrees.sec c ⊆ (T j).ρ.cross.degrees.sec ((t + 1) * c) from (k.holds j).chart.imp fun t l c =>
    Wild.Base.sec_mono (by rw [mul_nsmul]; exact nsmul_le_nsmul_right (l.trans (nsmul_le_nsmul_left (T j).ρ.cross.nonneg t.le_succ)) c)
  let mk (n) {v} (q : ∀ V : FormsAsCovers.Bound.Flat.Values, (D false n).IsTest (R := V.R) (v V)) := Lift.six (D false n) ![0, 0, v] fun | 0 | 1 => zero n | 2 => q
  have regular (j) : c.Regular (ν.legs j).degrees false := fun i => ν.isRegular h.sec j i (inv_nonneg.2 (c false).k.cast_nonneg)
  have simple {v : ℕ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ} (q : ∀ n V, (D false n).IsTest (v n V)) {R : ℕ → _} (e : ∀ n, mk n (q n) = R n) :
      Boxes.AreSimple (ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d')) C (ν.legs · |>.degrees) (c.nil false) F.ring (fun n j => ρ.arrows W.z n (σ.value (ν.legs j).degrees))
        fun n => ruleOf (R n) (projections (B := Fin 3 × Bool)) := by
    obtain rfl : (fun n => Lift.sixPartsOrZero (D false n) ![0, 0, v n]) = R := funext fun n => (Lift.sixPartsOrZero_eq ..).trans (e n)
    exact c.areSimple ρ projections h.late big false (h.tame · |>.1) regular _
  refine Wild.areDominated (J := J) (T := fun n => ⟨D false n, 0, zero n⟩) (C := C) (X := T) (arrow₀ := fun n j => ρ.arrows W.z n (σ.value (T j).ρ.cross.degrees))
    (arrow := fun n j => ρ.arrows W.z n (σ.value (ν.legs j).degrees))
    (fun n => ⟨far n, both n, mk n (up n), (parts n).1, fun | 1, _ => (parts n).2.1 | 2, _ => (parts n).2.2.1, (parts n).2.2.2⟩) (fun n => mk n (down n)) (h.tame · |>.1)
    (ρ.const_pos W.z _ h.ne) charts (fun n j y => ?_) (fun n j y => ?_) (fun _ => rfl) ?_ (fun b η p => (c.eventually_near ρ h.late b p).mono fun n k j _ t =>
      k (regular j) (h.tame j).1 (𝓐 := {A | (ν.legs j).degrees.IsTame A}) (fun _ => id) t t) (fun n k V => ?_) le (k.nil · _ _ (c false).pos)
    (fun n j β l Z lim k => ?_) (fun n _ => ρ.arrows_cases W.z σ W.le.1 _ _ n) count blocks eq
  · obtain _ | _ | q := y <;> try rfl
    rw [Lift.Worlds.used]
    split_ifs with m
    exacts [congrArg Subtype.val ((c.value_eq (regular j) m).trans (c.value_eq (fun i => let ⟨_, m⟩ := regular j i; ⟨_, le j _ m⟩) m).symm), rfl]
  · exact ρ.arrows_cases W.z σ W.le.1 _ _ n y
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [simple (v := 0) zero (R := fun n _ => ⟨D false n, 0, zero n⟩) fun n => funext fun ⟨i, e⟩ => by cases e <;> fin_cases i <;> simp [mk, Lift.six], given _ (.inl rfl), given _ (.inr rfl),
      simple up fun _ => rfl]
  · obtain ⟨i, _ | _⟩ := k
    exacts [Wild.length_mean (D := D false n) ((mk n (up n) (i, false)).test V) ((mk n (down n) (i, false)).test V) (by fin_cases i <;> intro <;> dsimp only [mk, Lift.six] <;> first | exact (mul_zero 2).trans (add_zero 0).symm | exact (mul_zero 2).trans (add_neg_cancel _).symm |
        (change (2 : ℝ) * 0 = -0 + -0; simp)),
      Wild.length_mean (D := D false n) ((mk n (up n) (i, true)).test V) ((mk n (down n) (i, true)).test V) (by fin_cases i <;> intro <;> dsimp only [mk, Lift.six] <;> first | exact (mul_zero 2).trans (add_zero 0).symm | exact (mul_zero 2).trans (add_neg_cancel _).symm |
        (change (2 : ℝ) * 0 = -0 + -0; simp))]
  have dies {u} (p) (m : u = 0 ∨ u = δ n ∨ u = -δ n) : Wild.IsFaintLength l (fun a => (Z a).restrict (le j)) (ρ.arrows W.z n (σ.value (ν.legs j).degrees))
      (Wild.family (D false n) 0 (zero n)) (Wild.family (D false n) u p) := by
    have vanishes : Wild.Vanishes (X'.self.all.cox H') (D false n) G pr guides (Wild.family (D false n) 0 (zero n)) (Wild.family (D false n) u p) := by
      obtain rfl | rfl | rfl := m; exacts [fun _ _ _ _ _ _ _ => .refl, plus n, minus n]
    refine vanishes _ (fun φ => (σ.χ (r.φ false (ν.index φ))).1) (Wild.Slices l _) (fun q y => (Submonoid.mem_center_iff.1 (σ.value _ q).2 y).symm) fun g m =>
      ⟨fun φ i => c.names ρ (regular j) n (ν.names g m φ i).1, ?_, ν.cuts h.sec j m (stages.holds j) ((Boxes.Cross.tendsto_restrict (le j)).comp (Boxes.Cross.tendsto_squared fun n =>
        (lim.eventually ((T j).eventually_inside n)).mono fun _ ⟨B, a, h⟩ => ⟨B, 0, a, a, h⟩))⟩
    rintro _ (rfl | rfl | ⟨_, rfl⟩) <;>
      exact ⟨⟨∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central (σ.χ _).2 γ⟩, by simpa only [one_smul] using! ν.isRegular h.sec j _ zero_le_one⟩
  obtain ⟨i, _ | _⟩ := k <;> rintro _ (rfl | rfl)
  exacts [dies (mk n (up n) (i, false)).test (by fin_cases i <;> simp [mk, Lift.six]), dies (mk n (down n) (i, false)).test (by fin_cases i <;> simp [mk, Lift.six]),
    dies (mk n (up n) (i, true)).test (by fin_cases i <;> simp [mk, Lift.six]), dies (mk n (down n) (i, true)).test (by fin_cases i <;> simp [mk, Lift.six])]

set_option maxHeartbeats 800000 in
theorem compares [RamanujanBound.IsHard (GaussianFoundations.Laurent.lin (ConstantUltraPower Y))] (wide : W.IsWide) (scale : IsScale G pr guides L lineTestList (fun n => 𝐃 n) (x false) κ a s) {α : Type} {𝓘 : Ultrafilter α} {μ M}
    {Z : α → Cone.StableLatticeDatum (Lift.Sym (X'.self.all.rich H')) (Fin 3 × Bool) J I S Q T} (late : Tendsto (fun i => ((Z i).n, (Z i).w)) 𝓘 (atTop.curry atTop))
    (paired : ∀ᶠ i in 𝓘, letI n := (Z i).n; ∀ u : ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ, (∀ V, (𝐃 n).IsTest (u V)) →
      (∀ V Q, Far.Scales.Lies (x false).core Q → u V Q = tilted L lineTestList (x false) s a n V Q) → (Z i).IsPaired L.fits W.N W.M (Lift.coefficient d') 𝐜
        (relativeErrorConstant ι (Fin 3 × Bool) d' W.N W.M (Lift.coefficient d') / 2 ^ n) (low n) (Lift.sixPartsOrZero (𝐃 n) ![u, 0, 0]) (projections (B := Fin 3 × Bool)))
    (small : Tendsto (Z · |>.η) 𝓘 (𝓝 0)) (μ0 : 0 < μ) (size : ∀ᶠ i in 𝓘, (Z i).case.len ∈ Set.Icc μ M) {𝓕 : ∀ i, Filter (Words.Lat (Z i).case.Λ)} (closed : ∀ i, Words.Lat.Closed (𝓕 i))
    (mem : ∀ i, pure (Z i).Y ≤ 𝓕 i) (simple : ∀ n, ∀ η > 0, ∀ᶠ i in 𝓘, ∀ᶠ M in 𝓕 i, ((Z i).case.F.setup J blocks (some ∘ Lift.first)).Simple (Z i).R η 𝐜 (bound d') n M) :
    ∃ 𝒰 𝒱, Words.Case.IsLimit 𝐜 count blocks (some ∘ Lift.first) (.map (Z · |>.case) 𝓘) 𝒰 ∧ Orders.Compares (𝒰.map (.comap (.op <| .own ·))) 𝒱 one := by
  let _ : Algebra ℚ (Fn Y) := ((Grand.Variety.emb (ConstantUltraPower Y) (Fn Y)).toRingHom.comp (algebraMap ℚ _)).toAlgebra' (Wild.Base.commute_rat _)
  choose u δ test up down agree below plus minus using scale.2.2
  have zero (n V) : (𝐃 n).IsTest (R := FormsAsCovers.Bound.Flat.Values.R V) 0 := Lift.Support.isTest_zero _
  have same (n) {v} (q : ∀ V : FormsAsCovers.Bound.Flat.Values, (𝐃 n).IsTest (R := V.R) (v V)) := Lift.sixPartsOrZero_eq (𝐃 n) ![u n, 0, v] fun | 0 => test n | 1 => zero n | 2 => q
  have null := k.dominated (J := J) c h count blocks eq le_rfl (fun n k => (Lift.sixPartsOrZero (𝐃 n) ![u n, 0, 0] k).family) (fun n k => (Lift.sixPartsOrZero (𝐃 n) ![u n, 0, δ n] k).family) up down plus minus
    (fun n k => Lift.Worlds.Part.comap_used _ (by rw [Lift.sixPartsOrZero, Lift.six_D])) (fun n => by
      rw [same n (v := 0) (zero n), same n (up n)]
      exact ⟨fun | 0, _ | 1, _ => rfl | 2, h => (h rfl).elim, rfl, rfl,
        Lift.Worlds.Part.below ⟨𝐃 n, u n, test n⟩ ⟨𝐃 n, δ n, up n⟩ rfl (mul_nonneg (abs_nonneg s) scale.2.1) fun V Q m => below n V Q m nofun⟩)
    (by rintro _ (rfl | rfl) <;> exact c.areSimple ρ projections h.late le_rfl false (h.tame · |>.1) (fun j i => ν.isRegular h.sec j i (inv_nonneg.2 (c false).k.cast_nonneg)) _)
  obtain ⟨e, e0, rounds⟩ := wide.rounds
  have hp := Lift.Wider.one_le_huge (r := d'); have := one_le_pencilLiftConstant (K := Fin 3 × Bool) (r := d') (L := W.M) (Lift.coefficient d')
  exact Cone.compares count rounds e0 ⟨W.far.1, W.far.2.1⟩ (ρ.const_pos W.z _ h.ne) (by unfold relativeErrorConstant; positivity) k.slow late (near := fun n => Lift.sixPartsOrZero (𝐃 n) ![u n, 0, 0])
    (paired.mono fun _ h => h _ (test _) (agree _)) (k.joined c h blocks eq (fun | n, 0 => test n | _, 1 | _, 2 => fun _ => Lift.Support.isTest_zero _)
      (fun | n, 0 => ⟨_, _, scale.1 n, fun V Q l => by rw [mul_assoc s]; exact agree n V Q l⟩ | _, 1 | _, 2 => ⟨0, 0, by simp, fun _ _ _ => by rw [zero_mul, zero_mul, sub_zero]; rfl⟩) _ _)
    (c.areSimple ρ _ h.late le_rfl false (fun n => (eq n).1 ▸ (low n).isRing.tame) (k.regular c h) _) null (k.nil · _ _ (c false).pos)
    (fun _ _ => by unfold Lift.Worlds.weight; exact (ite_eq_or_eq ..).symm) eq
    (le_trans (by norm_num; nlinarith only [hp]) (Real.le_coe_toNNReal _)) small μ0 size closed mem simple

end Node.Stages
end FormsAsCovers.Summit.Far.Line.PrimeToPointPath
