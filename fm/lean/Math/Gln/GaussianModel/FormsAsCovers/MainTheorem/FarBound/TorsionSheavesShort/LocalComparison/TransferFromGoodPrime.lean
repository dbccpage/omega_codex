import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GoodPrimeNode
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardLiftDomination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SquareBoxes

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Line.PrimeToPointPath

open RamanujanBound Transport Filter Topology NumberField
open Grand (HasField)
open Grand.Limit (Divisors IsConvex)
open Lift (numbers huge huge_pos lean)
open Lift.Worlds (ruleOf projections)
open Wild.Base (surface Fn ConstantUltraPower)
open scoped NNReal

variable {P P' P₀ ι V E : Type} [Divisors P] [Divisors P'] [Graph.Meets 1 P₀] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype V] {d d' o N : ℕ} [NeZero d'] [AddCommGroup E] [Module ℚ E]
  {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {b : Far.Scales.Band P'} {val : E →+ P₀ → ℝ} {x : Bool → Far.Scales.Point b} [HasField o] [IsPrincipalIdealRing (𝓞 (Grand.Fld o))] [NeZero o]
  [NeZero N] [Graph.IsGauss (Grand.Fld o)] {G : Tests.Hecke.Good o N} {pr : P' → Graph.Pair o} {guides : Finset (Option ℝ)} [Countable E] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {W : Widths ι d d'} {L : Levels f.lines H H'} {Λ₀ : Degrees (ConstantUltraPower Y) (Fn Y)} {deg : V → Deg H}
  {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {σ : Scalars f E F.act} {r : PrimeToPointPath Y σ.Ω σ.ord val x} (c : r.Classes W L σ) (ρ : Ray W.N deg (L.fits.mid L.h) F)
  (ν : r.Node G pr guides) (lineTestList : List (Far.Scales.LinePolynomialData d' b))

structure Node.Suits (κ : ℝ≥0) : Prop where
  fine : r.Fine lineTestList κ H'
  sec : σ.HasOrders (S := surface Y ⊤) val
  late : ∀ᶠ n in atTop, L.Late W.z n
  broad (n : ℕ) : Far.Scales.IsBroad lineTestList X'.self.all (1 + κ * 4 ^ n) (L.pol n)
  top : ∃ a : ℕ, ∀ p, Far.Scales.top lineTestList p ≤ a * L.fits.ends.1 p
  ne : F.act (ρ.row 1) (ρ.row 1) 1 ≠ 0
  tame (j : ℕ) : (ν.legs j).degrees.IsTame F.ring ∧ (r.X j).degrees.IsTame F.ring

variable (L) in
def tilted (y : Far.Scales.Point b) (s a : ℝ) (n : ℕ) (V : FormsAsCovers.Bound.Flat.Values) (Q : (X'.self.all.axes H').Mod V.R) : ℝ :=
  s * ((4 ^ n) ^ lineTestList.length * y.value lineTestList Q) - huge d' * (|s| * a) * lean (L.pol n) Q

variable (G pr guides L) in
def IsScaleOn (𝒦 : Set (Axes.Form (X'.self.all.deg H'))) (D : ℕ → Lift.Support (X'.self.all.rich H')) (y : Far.Scales.Point b) (κ : ℝ≥0) (a s : ℝ) : Prop :=
  (∀ n : ℕ, huge d' * (|s * (4 ^ n) ^ lineTestList.length| * (Far.Scales.localNorm lineTestList / (1 + κ * 4 ^ n) ^ lineTestList.length) + |huge d' * (|s| * a)| * huge d') ≤ 1) ∧ 0 ≤ a ∧
  ∀ n, ∃ (u δ : ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ) (_ : ∀ V, (D n).IsTest (u V)) (up : _) (down : _),
    (∀ V Q, Far.Scales.Lies y.core Q → u V Q = tilted L lineTestList y s a n V Q) ∧
    (∀ V Q, (D n).Has Q → (∀ y ∈ 𝒦, Grand.GradedComplexes.Kills y (CategoryTheory.CategoryStruct.id Q.obj)) → u V Q + huge d' * (|s| * a) * lean (D n).h Q ≤ δ V Q + |s| * a * size (D n).h Q) ∧
    letI v := Wild.Vanishes (X'.self.all.cox H') (D n) G pr guides (Wild.family (D n) 0 fun _ => (D n).isTest_zero); v (Wild.family (D n) δ up) ∧ v (Wild.family (D n) (-δ) down)

variable (G pr guides L) in
abbrev IsScale := IsScaleOn G pr guides L lineTestList ∅

variable {ρ ν lineTestList} {κ : ℝ≥0} {a s : ℝ} {𝒦 : Set (Axes.Form (X'.self.all.deg H'))}

theorem eventually_scale {D : ℕ → Lift.Support (X'.self.all.rich H')} {y : Far.Scales.Point b} (eq : ∀ n, (D n).h = L.pol n) (pos : 0 < κ) (a0 : 0 ≤ a)
    (cheap : Wild.AreNearFaintTestsOn G pr guides D 𝒦 y.core (fun n _ Q => (4 ^ n) ^ lineTestList.length * y.value lineTestList Q) a) : ∀ᶠ s in 𝓝 0, IsScaleOn G pr guides L lineTestList 𝒦 D y κ a s := by
  classical
  obtain ⟨τ, B, ⟨δ, near, faint⟩, all⟩ := cheap
  have small (B) : ∀ᶠ s : ℝ in 𝓝 0, huge d' * (|s| * B + |huge d' * (|s| * a)| * huge d') ≤ 1 := (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos
  have := huge_pos (r := d'); have := Far.Scales.localNorm_pos lineTestList
  filter_upwards [small (Far.Scales.localNorm lineTestList / κ ^ lineTestList.length), small B, faint, (continuous_neg.tendsto' 0 0 neg_zero).eventually faint] with s first second plus minus
  refine ⟨fun n => le_trans ?_ first, a0, fun n => ?_⟩
  · grw [← le_add_of_nonneg_left (a := (κ * 4 ^ n : ℝ)) zero_le_one, abs_mul s, abs_of_pos (a := ((4 : ℝ) ^ n) ^ lineTestList.length) (by positivity), mul_pow]
    exact le_of_eq (by field_simp)
  obtain ⟨⟨up, plus⟩, down, minus⟩ := And.intro (plus n) (neg_smul s (δ n) ▸ minus n)
  let t (V : FormsAsCovers.Bound.Flat.Values) (Q) := if Far.Scales.Lies y.core Q then (4 ^ n) ^ lineTestList.length * y.value lineTestList Q else τ n V Q
  have same {V Q} (m : (D n).Has Q) : t V Q = τ n V Q := ite_eq_right_iff.2 fun l => (((all n V).2 m).2 l).symm
  have test (V) := (D n).isTest_tilt (t := t V) (fun _ _ _ e p q r => by rw [same p, same q, same r, (all n V).1 e p q r]) (fun _ m => same m ▸ ((all n V).2 m).1) second
  refine ⟨_, _, test, up, down, fun V Q l => by simp only [t, l, ite_true, tilted, eq], fun V Q m kills => ?_, plus, minus⟩
  have := mul_le_mul_of_nonneg_left (near n V Q m kills) (abs_nonneg s)
  rw [← abs_mul, ← same m] at this
  change _ ≤ s * δ n V Q + _
  linarith [le_of_abs_le this]

theorem Classes.isTest (fine : r.Fine lineTestList κ H') (broad : ∀ n, Far.Scales.IsBroad lineTestList X'.self.all (1 + κ * 4 ^ n) (L.pol n)) {D y} (scale : IsScaleOn G pr guides L lineTestList 𝒦 D y κ a s) (n) :
    ∀ i V, ((c true).D.raise (L.pol n) (c.le true n)).IsTest (![tilted L lineTestList (x true) s a n, 0, 0] i V)
  | 0, V => by
    have cuts := (congrArg ((c true).D.raise (L.pol n) (c.le true n)).Cuts r.ends.2).mpr ((c true).cuts.raise (c.le true n))
    simpa only [mul_assoc s] using! cuts.isTest (fine.works true _ V) (broad n) (scale.1 n)
  | 1, _ | 2, _ => Lift.Support.isTest_zero _

omit [Countable E] in
theorem Node.exists_le (j) : ∃ t, ∀ c, (ν.legs j).degrees.sec c ⊆ (r.R j).degrees.sec ((t + 1) * c) := (ν.holds j).chart.imp fun t l c =>
  Wild.Base.sec_mono (by rw [mul_nsmul]; exact nsmul_le_nsmul_right (l.trans (nsmul_le_nsmul_left (r.R j).nonneg t.le_succ)) c)

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety

theorem Node.Suits.first (h : ν.Suits ρ lineTestList κ) (j) : (r.R j).degrees.IsTame F.ring := fun e p => let ⟨_, l⟩ := (h.tame j).1 e p
  ⟨_, fun _ _ _ _ _ G φ Z => (l G φ Z).trans (mul_le_mul_right (G.mono_left (times_mono ((ν.exists_le j).choose_spec _) le_rfl)) e)⟩

variable [RamanujanBound.IsHard (lin (ConstantUltraPower Y))]

set_option maxHeartbeats 1600000 in
theorem Classes.dominated (h : ν.Suits ρ lineTestList κ) {C : ℝ≥0} (big : bound d' ≤ C) {dim} (two : 2 ≤ dim) (D₀) {δ : ℕ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ}
    (far both : ℕ → Fin 3 × Bool → Lift.Worlds.Family (Lift.Sym (X'.self.all.rich H')) ⟨huge d', huge_pos.le⟩) : letI D n := (c false).D.raise (L.pol n) (c.le false n)
    letI T n := Wild.family (D n) 0 fun _ => (D n).isTest_zero; letI v n := Wild.Vanishes (X'.self.all.cox H') (D n) G pr guides (T n)
    letI k := ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d'); ∀ (up : ∀ n V, (D n).IsTest (δ n V)) (down : ∀ n V, (D n).IsTest ((-δ n) V)),
    (∀ n, v n (Wild.family (D n) (δ n) (up n))) → (∀ n, v n (Wild.family (D n) (-δ n) (down n))) → (∀ n k, (far n k).comap (Lift.Worlds.used (c false).D.charts) = far n k) →
    (∀ n, (∀ i ≠ 2, both n (Lift.first i) = far n (Lift.first i)) ∧ both n (Lift.first 1) = T n ∧ both n (Lift.first 2) = Wild.family (D n) (δ n) (up n) ∧
      (both n (Lift.first 0)).Below (both n (Lift.first 2))) →
    (∀ R ∈ ({far, both} : Set _), Boxes.AreSimple k C (ν.legs · |>.degrees) (c.nil false) F.ring (fun n j => ρ.arrows W.z n (σ.value (ν.legs j).degrees))
      fun n => Lift.Worlds.rule (R n) (projections (B := Fin 3 × Bool))) →
    Boxes.Dominated k (r.reference · |>.weaken D₀ two) F.ring (fun n j => ρ.arrows W.z n (σ.value (r.R j).degrees)) (fun n => Lift.Worlds.rule (far n) projections) Lift.first := by
  intro up down plus minus charts parts given
  let D (e n) := (c e).D.raise (L.pol n) (c.le e n)
  have zero (n V) : (D false n).IsTest (R := FormsAsCovers.Bound.Flat.Values.R V) 0 := Lift.Support.isTest_zero _
  choose k le using ν.exists_le
  let mk (n) {v} (q : ∀ V : FormsAsCovers.Bound.Flat.Values, (D false n).IsTest (R := V.R) (v V)) := Lift.six (D false n) ![0, 0, v] fun | 0 | 1 => zero n | 2 => q
  have regular (j) : c.Regular (ν.legs j).degrees false := fun i => ν.isRegular h.sec j i (inv_nonneg.2 (c false).k.cast_nonneg)
  have simple {v : ℕ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ} (q : ∀ n V, (D false n).IsTest (v n V)) {R : ℕ → _} (e : ∀ n, mk n (q n) = R n) :
      Boxes.AreSimple (ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d')) C (ν.legs · |>.degrees) (c.nil false) F.ring (fun n j => ρ.arrows W.z n (σ.value (ν.legs j).degrees))
        fun n => ruleOf (R n) (projections (B := Fin 3 × Bool)) := by
    obtain rfl : (fun n => Lift.sixPartsOrZero (D false n) ![0, 0, v n]) = R := funext fun n => (Lift.sixPartsOrZero_eq ..).trans (e n)
    exact c.areSimple ρ projections h.late big false (h.tame · |>.1) regular _
  refine Wild.dominated (T := fun n => ⟨D false n, 0, zero n⟩) (C := C) (ρ := (r.reference · |>.weaken D₀ two)) (arrow := fun n j => ρ.arrows W.z n (σ.value (ν.legs j).degrees))
    (fun n => ⟨far n, both n, mk n (up n), (parts n).1, fun | 1, _ => (parts n).2.1 | 2, _ => (parts n).2.2.1, (parts n).2.2.2⟩) (fun n => mk n (down n)) (h.tame · |>.1)
    (ρ.const_pos W.z _ h.ne) charts (fun n j y => ?_) (fun n j y => ?_) (fun _ => rfl) ?_ (fun b η p => (c.eventually_near ρ h.late b p).mono fun n k j _ t =>
      k (regular j) (h.tame j).1 (𝓐 := {A | (ν.legs j).degrees.IsTame A}) (fun _ => id) t t) (fun n k V => ?_) le (c.first.nil h.sec)
    ⟨fun _ => rfl, c.first.width.imp fun _ l j => (l j).2⟩ fun n j k => ?_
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
  have dies {u} (p) (m : u = 0 ∨ u = δ n ∨ u = -δ n) : Wild.IsFaintLength atTop (fun a => (((r.reference j).weaken D₀ two).lat a).restrict (le j)) (ρ.arrows W.z n (σ.value (ν.legs j).degrees))
      (Wild.family (D false n) 0 (zero n)) (Wild.family (D false n) u p) := by
    have vanishes : Wild.Vanishes (X'.self.all.cox H') (D false n) G pr guides (Wild.family (D false n) 0 (zero n)) (Wild.family (D false n) u p) := by
      obtain rfl | rfl | rfl := m; exacts [fun _ _ _ _ _ _ _ => .refl, plus n, minus n]
    refine vanishes _ (fun φ => (σ.χ (r.φ false (ν.index φ))).1) (Wild.Slices atTop _) (fun q y => (Submonoid.mem_center_iff.1 (σ.value _ q).2 y).symm) fun g m =>
      ⟨fun φ i => c.names ρ (regular j) n (ν.names g m φ i).1, ?_, ν.cuts h.sec j m (ν.holds j) ((Boxes.Cross.tendsto_restrict (le j)).comp ((r.reference j).weaken D₀ two).tendsto_squared)⟩
    rintro _ (rfl | rfl | ⟨_, rfl⟩) <;>
      exact ⟨⟨∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central (σ.χ _).2 γ⟩, by simpa only [one_smul] using! ν.isRegular h.sec j _ zero_le_one⟩
  obtain ⟨i, _ | _⟩ := k <;> rintro _ (rfl | rfl)
  exacts [dies (mk n (up n) (i, false)).test (by fin_cases i <;> simp [mk, Lift.six]), dies (mk n (down n) (i, false)).test (by fin_cases i <;> simp [mk, Lift.six]),
    dies (mk n (up n) (i, true)).test (by fin_cases i <;> simp [mk, Lift.six]), dies (mk n (down n) (i, true)).test (by fin_cases i <;> simp [mk, Lift.six])]

set_option maxHeartbeats 1600000 in
theorem Classes.decides (h : ν.Suits ρ lineTestList κ) (scale : IsScale G pr guides L lineTestList (fun n => (c false).D.raise (L.pol n) (c.le false n)) (x false) κ a s)
    {dim} (two : 2 ≤ dim) (D₀) : Boxes.Decides (ρ.const (Fin 3 × Bool) W.M W.z (Lift.coefficient d')) dim D₀ r.X (c.nil true) F.ring (fun n j => ρ.arrows W.z n (σ.value (r.X j).degrees))
      (fun n => ruleOf (Lift.sixPartsOrZero ((c true).D.raise (L.pol n) (c.le true n)) ![tilted L lineTestList (x true) s a n, 0, 0]) (projections (B := Fin 3 × Bool))) Lift.first := by
  choose u δ test up down agree below plus minus using scale.2.2
  let D (n) := (c false).D.raise (L.pol n) (c.le false n)
  have zero (n V) : (D n).IsTest (R := FormsAsCovers.Bound.Flat.Values.R V) 0 := Lift.Support.isTest_zero _
  have eq (n) {v} (q : ∀ V : FormsAsCovers.Bound.Flat.Values, (D n).IsTest (R := V.R) (v V)) := Lift.sixPartsOrZero_eq (D n) ![u n, 0, v] fun | 0 => test n | 1 => zero n | 2 => q
  refine PrimeToPointPath.decides lineTestList c ρ _ h.late D₀ two (t := fun e n => ![cond e (tilted L lineTestList (x true) s a n) (u n), 0, 0]) h.fine h.sec h.broad h.top h.ne (fun _ _ => (ite_eq_or_eq ..).symm)
    (fun j => ⟨h.first j, (h.tame j).2⟩) (fun | true, n, i => c.isTest h.fine h.broad scale n i | false, n, 0 => test n | false, n, 1 | false, n, 2 => zero n)
    (fun | n, 0 => ⟨_, _, scale.1 n, fun e V Q l => by rw [mul_assoc s]; cases e; exacts [agree n V Q l, rfl]⟩ | _, 1 | _, 2 => ⟨0, 0, by simp, fun _ _ _ _ => by rw [zero_mul, zero_mul, sub_zero]; rfl⟩) <|
    c.dominated h le_rfl two D₀ (fun n k => (Lift.sixPartsOrZero (D n) ![u n, 0, 0] k).family) (fun n k => (Lift.sixPartsOrZero (D n) ![u n, 0, δ n] k).family) up down plus minus
      (fun n k => Lift.Worlds.Part.comap_used _ (by rw [Lift.sixPartsOrZero, Lift.six_D])) (fun n => ?_) ?_
  · rw [eq n (v := 0) (zero n), eq n (up n)]
    exact ⟨fun | 0, _ | 1, _ => rfl | 2, h => (h rfl).elim, rfl, rfl, Lift.Worlds.Part.below ⟨D n, u n, test n⟩ ⟨D n, δ n, up n⟩ rfl (mul_nonneg (abs_nonneg s) scale.2.1) fun V Q m => below n V Q m nofun⟩
  rintro _ (rfl | rfl) <;> exact c.areSimple ρ projections h.late le_rfl false (h.tame · |>.1) (fun j i => ν.isRegular h.sec j i (inv_nonneg.2 (c false).k.cast_nonneg)) _

end FormsAsCovers.Summit.Far.Line.PrimeToPointPath
