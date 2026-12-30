import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.TiltedAveraging
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.PointCharts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Joint GaussianFoundations GaussianFoundations.Laurent
open scoped CategoryTheory
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open FormsAsCovers.Bound.Flat (Values)
open scoped NNReal

variable {G : Given} {C : Choices G} {P P₀ α ι I : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ N' : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : Fibres.FactorWithLines C.pr C.total X}

theorem room_of_eq {a b κ z A : P → ℝ} (h : Boxes.Room a κ A) (x : a = b) (y : κ = z) : Boxes.Room b z A := x ▸ y ▸ h

theorem room_of_le {a κ A B : P → ℝ} {k : ℕ} {ν : ℝ} (h : Boxes.Room a κ A) (cv : IsConvex B) (le : B ∈ Set.Icc 0 (k • A)) (pos : 0 < ν)
    (x : IsConvex (a - ν • B)) (y : IsConvex (a - κ - ν • B)) : Boxes.Room a κ B := by
  obtain ⟨θ, θ0, u, v⟩ := h.ample
  obtain ⟨t, t0, l⟩ := exists_between (lt_min θ0 pos)
  have key {b} (p : IsConvex (b - θ • (a + A))) (q : IsConvex (b - ν • B)) : IsConvex (b - (t / 2) • (a + B)) := isConvex_congr (isConvex_smul (isConvex_add₂ (isConvex_add₂ (isConvex_add₂ p q)
    (isConvex_smul h.convex.2 θ)) (isConvex_add₂ (isConvex_smul h.convex.1 _ (sub_nonneg.2 (lt_min_iff.1 l).1.le)) (isConvex_smul cv _ (sub_nonneg.2 (lt_min_iff.1 l).2.le)))) 2⁻¹)
  refine ⟨⟨h.convex.1, cv⟩, funext fun p => ?_, _, half_pos t0, key u x, key v y⟩
  obtain ⟨e, l⟩ | ⟨e, -⟩ := min_eq_iff.1 (congrFun h.apart p)
  · have z : B p = 0 := le_antisymm (by simpa [e] using le.2 p) (le.1 p)
    exact (min_eq_left (z.trans_le (e.ge.trans l))).trans z
  exact (min_eq_right (e.trans_le (le.1 p))).trans e

section
open Grand.Variety (Consts)
variable {K Ψ : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Grand.Variety.Serves K Ψ] [DecidableEq α] {Λ₀ Λ Λ' : Degrees K Ψ} {S : Diagonal.Pairing X} {f : Lined ι X₀ X} {δ : f.link.Lowering S Λ₀}
  {list : Option α → Subquotient₃.Terms X₀ X} {H : (convex P₀).Convex} {g : Deg H} {n : ℕ} {t : ℝ} {U : P → ℝ} (s : Subquotient₃.Script list δ n (t • g) U)

theorem le_norm_frame (k) (fl : Subquotient₃.Flow X₀ Λ t) (k' v) : ‖s.b.act (0, v) (0, v) 1‖ ≤ ‖(s.frame (Λ' := Λ') k fl k').act v v 1‖ := by
  have eq : (s.frame (Λ' := Λ') k fl k').act v v 1 = fl.back (∑ k, s.b.frame.act (k, v) (k, v) (fl.φ 1)) := congrArg fl.back (Line.sumFrame_act ..)
  rw [eq, fl.back.rank_map, map_one fl.φ]
  refine le_trans (congrArg (‖·‖) (Eq.symm (?_ : _ = s.b.frame.act (0, v) (0, v) 1))).le (rank_mul_le_right (s.b.frame.act (0, v) (0, v) 1) _)
  rw [Finset.mul_sum, Fintype.sum_eq_single 0 fun k ne => s.b.frame.orth _ _ _ _ (by simpa using ne.symm), s.b.frame.mul _ _ (Diagonal.one_mem_secs_of_nonneg (by simp)), mul_one]

theorem lies_centre (x : Submonoid.center Ψ) : Lies ∅ x.1 := .of_fixed (Diagonal.smul_center (show x.1 ∈ Subring.center Ψ from x.2))

theorem isTied_mono {κ θ θ'} (h : s.IsTied κ θ) (le : θ ≤ θ') : s.IsTied κ θ' := fun _ m _ _ _ _ _ _ generic a b =>
  (h m generic a b).imp fun _ => .imp_right <| .imp_right fun k => k.mp <| generic.pos.mono fun _ p k =>
    have l := mul_le_mul_of_nonneg_right le p.le; { k with small := k.small.trans l, large := k.large.trans l }

end

theorem tendsto_period (u : Counts ι d d₀) : Tendsto (fun m : ℕ => (12 * 2 ^ m / (u.z.period m : ℕ) : ℝ)) atTop (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (12 / (16 * (u.z.M : ℕ)) : ℝ)).congr fun m => by
    rw [u.z.cast_period, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; field_simp

variable {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {A : C.chained.counted.Atlas} {small : C.target.square.full.source.Small} (S : R.Stands A small)
  {H : (convex P).Convex} (L : Line.Levels R.along.lines (polarisationWithoutLines R H) H) (u : Counts ι d d₀) {M n : ℕ}

theorem exists_const (M) {μ : ℝ} (pos : 0 < μ) : ∃ a > 0, ∃ b, ∀ {V : Type} [Fintype V] {deg : V → _} {F : R.enlargedDegrees.Frame _} (ρ : Line.Ray n deg (L.fits.mid L.h) (X := X₀) F),
    μ ≤ ‖F.act (ρ.row 1) (ρ.row 1) 1‖ → ρ.const (Fin 3 × Bool) M u.z (Lift.coefficient d) ∈ Set.Icc a b := by
  have : 0 < (Lift.numbers d).C := lt_of_lt_of_le (by simp) (Lift.numbers d).big.1
  refine ⟨(Fintype.card (Fin 3 × Bool) * (((1 : ℕ) / (8 * (u.z.M : ℕ)) : ℝ) ^ Fintype.card ι * μ) / (100 * (Lift.numbers d).C)).toNNReal, Real.toNNReal_pos.2 (by positivity),
    (max (∑ j ∈ .Ico 1 M, |Lift.coefficient d j| * ((j / (8 * (u.z.M : ℕ)) : ℝ) ^ Fintype.card ι * 1))
      (Fintype.card (Fin 3 × Bool) * (((1 : ℕ) / (8 * (u.z.M : ℕ)) : ℝ) ^ Fintype.card ι * 1) / (100 * (Lift.numbers d).C))).toNNReal,
    fun ρ le => ⟨Real.toNNReal_mono (le_max_of_le_right ?_), Real.toNNReal_mono ?_⟩⟩ <;> unfold Line.Ray.limit <;> gcongr
  all_goals first | exact le | exact le_abs_self _ | exact rank_le_one _

variable {b : Scales.Band P} (k : List (Scales.LinePolynomialData d b)) {y : Scales.Point b} (𝒦 : Set (Deg H)) {φ : I → S.blank.Ω} {s : Finset I}
  (c : Lift.PointClass X.self.all y.core L.h (S.blank.ord <| φ ·) (fun i k => S.blank.x ((k : ℚ)⁻¹ • φ i)) s (n : ℝ)⁻¹) {f : C.chained.Place → ℝ} (Y : ℕ → Boxes.Cross (Wild.Base.surface S.upon.base ⊤) f)

def HasRatios {V : Type} (act : V → V → X₀.self.Fn →+ Wild.Base.Fn S.upon.base) : Prop :=
  ∀ (φ : S.blank.Ω) v w t t', act v w (t * R.along.toProduct.lower (X.self.fn (S.blank.x φ)) * t') = S.blank.χ φ * act v w (t * t')

variable {S L}

abbrev nilpotents : Set (Wild.Base.Fn S.upon.base) := (fun i => S.blank.χ ((c.k : ℚ)⁻¹ • φ i : S.blank.Ω) |>.1) '' s

variable (M) in
def IsDecided (a x : ℝ) : Prop := ∃ (τ : ℕ → Fin 3 × Bool → ∀ V : Values, (X.self.all.axes H).Mod V.R → ℝ) (test : ∀ m j V, (c.D.raise (L.pol m) (raise_le c m)).IsTest (τ m j V))
    (w : Fin 3 × Bool → Fin 3 × Bool → ℤ), letI q m j : Lift.Worlds.Part _ := ⟨_, τ m j, test m j⟩
  (∀ i j, w i j = 0 ∨ w i j = 1) ∧ (∀ᶠ m in atTop, ∀ (V : Values) (Q : (X.self.all.axes H).Mod V.R), Scales.Lies y.core Q → (∀ g ∈ 𝒦, Grand.GradedComplexes.Kills ((X.self.all.cox H).form g) (𝟙 Q.obj)) →
    x * ((4 ^ m) ^ k.length * lastValue k y V Q) - |x| * (a * Transport.size (L.pol m) Q) ≤ ∑ j, w j (Lift.first 0) * (q m j).expectedLength Q - ∑ j, w j (Lift.first 1) * (q m j).expectedLength Q) ∧
  ∀ {V : Type} [Fintype V] {deg : V → _} {F : R.enlargedDegrees.Frame _} (ρ : Line.Ray n deg (L.fits.mid L.h) (X := X₀) F),
    HasRatios S F.act → F.act (ρ.row 1) (ρ.row 1) 1 ≠ 0 → ∀ D₀,
      Boxes.Decides (ρ.const (Fin 3 × Bool) M u.z (Lift.coefficient d)) d D₀ Y (nilpotents c) F.ring (fun m j => ρ.arrows u.z m (S.blank.value (Y j).degrees))
        (fun m => Lift.Worlds.ruleOf (q m) w) Lift.first

variable {Z V F : P → ℝ} {D : Set (P → ℝ)} {g : Bool → P → ℝ} (h : IsApt R.toFooted H.1 Z V D N' b g)

def IsDesigned (F : P → ℝ) : Prop := ∀ ⦃W⦄ ⦃E : Sequence X _ _ _ _ W⦄ ⦃B b β m η size ω⦄ (T : h.TestCoverData E k B b β m η size ω) ⦃U⦄, IsConvex U ∧ 0 ≤ U →
  ∃ st : Subquotient₃.Stage Bool R.map.base H.1 atTop T.L (T.lattices U) fun i => (u.o : ℝ) • (T.scales.E i).1 + (4 ^ E.n i : ℝ) • F, (IsConvex (st.β - Z) ∧ IsConvex (st.β - st.κ - Z)) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α], ∀ t > 0, ∀ a ≥ 0, ∃ (D₀ : _) (c area : ℝ) (D : ∀ j, Boxes.Design (Subquotient₃.Block α) D₀ (S.link ⊤) (Y j)), ∀ j, st.Suits t a c area (D j)

variable [Fintype I]

set_option maxHeartbeats 6400000 in
variable {u k 𝒦 c Y h} in
theorem isWorthy {N C₁ C₂ a x} (excess : Subquotient₃.HasExcess d N C₁) (rounds : Line.HasRounds ι d₀ d (N + 1) n C₂) (signs : 0 ≤ C₁ ∧ 0 ≤ C₂)
    (le : N ≤ n ∧ u.W = N + 1) (far : (d + 1 ≤ n ∧ (Lift.numbers d).b ≤ n) ∧ 3 * (n + 2) ≤ 16 * (u.z.M : ℕ)) (eq : L.h = (convex P).polar H) (late : ∀ᶠ m in atTop, L.Late u.z m)
    (takes : ∀ j i, (Y j).Divides 0 ((torusOf A).ord (φ i))) 
    (kills : ∀ {V : Type} [Fintype V] {deg : V → Deg (polarisationWithoutLines R H)} (F : (Y 0).degrees.Frame fun v w => Line.sectionsOfDegree X₀ _ (deg w - deg v)), HasRatios S F.act →
      ∀ j D₀, (Y j).Kills d D₀ (nilpotents c))
    (chart : ∀ j c, ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ R.enlargedDegrees.sec c, s.1 * x ∈ (Y j).degrees.sec d) (ample : ∀ i, ∃ ν > (0 : ℝ), IsConvex (Z - ν • (c.frac i).1.u.g.1))
    (designs : IsDesigned u k Y h F) (pos : 0 < x) (core : ∀ e : Bool, IsDecided u M k 𝒦 c Y a (cond e x (-x))) :
    IsWorthy R.lowering (UltraPower.diag _) n u h L k y 𝒦 a (24 * C₁ / x) (extras c) F := by
  intro W E B b' β m η size ω T U slow rows cell K t t0 J N₁ ϑ spot up v v' α _ _ list deg μ μ0 ε ε0
  refine (lt_or_ge deg 0).elim (fun neg => .of_forall fun _ s _ _ e fits => (neg.not_ge (fits.nonneg.trans_eq e.1)).elim) fun deg0 => ?_
  refine (isEmpty_or_nonempty (Subquotient₃.Script list R.lowering n ((t : ℝ) • (convex P₀).polar (polarisationWithoutLines R H)) H.1)).elim
    (fun none => .of_forall fun _ s => none.elim s) (·.elim fun σ₀ => ?_)
  have := S.isHard
  have t1 : (0 : ℝ) < t := Rat.cast_pos.2 t0
  obtain ⟨st, room, designs⟩ := designs T slow
  obtain ⟨⟨D₀, _, _, design, suits⟩, c₀, c0, c₁, const⟩ := And.intro (designs α t t1 deg deg0) (exists_const (n := n) L u M μ0)
  choose τ test w bits tilt decides using core
  let root i : S.blank.Ω := (c.k : ℚ)⁻¹ • φ i
  have admits j i : (Y j).Admits ((torusOf A).ord (root i)) :=
    (congrArg (Y j).Admits (map_root (torusOf A).ord (φ i) c.k)).mpr (((takes j i).admits le_rfl).smul (inv_nonneg.2 c.k.cast_nonneg))
  have regular j i : S.blank.IsRegular (Y j).degrees (root i) := (admits j i).imp fun _ l => (Wild.Base.surface S.upon.base ⊤).mono l (S.blank_orders _).2
  have value {q : Lift.Frac (X.self.all.rich H)} {φ} {Λ : Degrees (Wild.Base.ConstantUltraPower S.upon.base) (Wild.Base.Fn S.upon.base)} (two : q.1.n = 2) (is : q.RepresentsFunction (S.blank.x φ)) (m : S.blank.IsRegular Λ φ) : S.blank.value Λ q = S.blank.χ φ :=
    ((S.scripted t0 σ₀ (chart 0)).represents_fraction_of_n_eq_two two is).value m
  have pencil i : (c.frac i).IsPencil (S.blank.ord (root i)) (S.blank.x (root i)) := 
    (congrArg ((c.frac i).IsPencil · (S.blank.x (root i))) (ord_root S (φ i) c.k)).mpr (c.pencil i)
  have middle : L.fits.mid L.h = (convex P₀).polar (polarisationWithoutLines R H) := eq ▸ rfl
  have pulled j (q : Lift.Frac (X.self.all.rich H)) (m : q.1 ∈ c.D.charts) :
      Subquotient₃.IsPulled (π := R.along.toLined) st (K.flowed t0) (S.link ⊤) L.fits (Y j) q (S.blank.value (Y j).degrees q) := by
    obtain ⟨i, same⟩ := c.charts.le m
    obtain ⟨⟨k, poles⟩, ν, ν0, ample⟩ := And.intro (admits j i) (ample i)
    have old := room_of_eq (design j).room (suits j).eq.2.1 (suits j).eq.2.2.1
    have above : (c.frac i).1.u.g.1 ≤ k • (S.link ⊤).pull (Y j).A := (pencil i).poles.trans_le <| sup_le
      ((map_neg (S.link ⊤).pull _).ge.trans (((S.link ⊤).mono poles).trans_eq (map_nsmul ..))) (nsmul_nonneg (old.apart.ge.trans inf_le_left) _)
    refine isPulled (L := L) S K t0 (pencil i) same (fun ψ m is => value (same ▸ (pencil i).two) is ?_) ⟨room_of_le old
      ((congrArg IsConvex (pencil i).poles).mpr (Divisors.sup_mem (Divisors.unit_mem (neg_mem (S.blank.unit _))) IsConvex.zero)) ⟨(pencil i).is.1, above⟩ ν0
      (isConvex_congr (isConvex_add₂ room.1 ample) (sub_add_sub_cancel ..)) (isConvex_congr (isConvex_add₂ room.2 ample) (sub_add_sub_cancel ..)), k, above⟩
    obtain rfl | rfl := List.mem_pair.1 m
    exacts [regular j i, ⟨0, Set.mem_of_eq_of_mem ((congrArg Subtype.val (AddChar.map_zero_eq_one S.blank.χ)).trans (map_one _).symm) ((Y j).degrees.const 0 1)⟩]
  have nil j : ∀ q ∈ c.frac '' s, q.1 ∈ c.D.charts ∧ (S.blank.value (Y j).degrees q).1 ∈ nilpotents c := by
    rintro _ ⟨i, m, rfl⟩; exact ⟨c.charts.ge ⟨i, rfl⟩, i, m, congrArg Subtype.val (value (pencil i).two (pencil i).is (regular j i)).symm⟩
  have central : ∀ x ∈ nilpotents c, Lies ∅ x := by rintro _ ⟨i, -, rfl⟩; exact lies_centre _
  replace rows j := (K.flowed t0).isRows (𝓓 := T.scales.limit T.L) (Z := T.lattices U j) t1 h.nef h.large (fun i _ _ _ m => (T.L i).lattice_raise m) (rows j)
  have full i D : (T.L i).host.Full (T.lattices U false i D) := fun a => (T.L i).lattice_keeps (by rw [sub_self]; exact Diagonal.wild_const a)
  have levels := late.mono fun m l => And.intro (show (c.D.raise (L.pol m) (raise_le c m)).charts = c.D.charts from rfl) (isLevel c l far.2 middle)
  have worth e := Subquotient₃.exists_corner_bound (S := T.scales) (o := u.o) (c := fun i => (4 ^ E.n i : ℝ) • F) (st := st) (π := R.along.toLined) (list := list) (x := spot) (up := up)
    (u := v) (v := v') (const := UltraPower.diag _) (k := R.le_enlargedDegrees) (S.agrees t0 K ⊤) rows full excess rounds signs le.1 far.1 (w := w e) (part := Lift.first) (fun _ _ => bits e _ _)
    deg0 suits (kills (σ₀.frame R.le_enlargedDegrees (R.largeFlow t0) (chart 0)) (S.scripted t0 σ₀ (chart 0)).ratio · D₀) central levels (tendsto_period u)
    (ξ := (S.blank.value <| Y · |>.degrees)) (fun _ => S.blank.value_mem) pulled nil (test e) c0 c₁ (mul_pos μ0 (mul_pos pos ε0))
  choose θ θ0 worth using worth
  filter_upwards [eventually_all.2 fun e => nhdsWithin_le_nhds (eventually_le_nhds (θ0 e))] with ϑ fine σ O high ⟨degree, share, thick⟩ fits tied spots
  have self c : ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ R.enlargedDegrees.sec c, s.1 * x ∈ R.enlargedDegrees.sec d := ⟨c, 1, fun x m => (one_mul x).symm ▸ m⟩
  have g0 : 0 ≤ (polarisationWithoutLines R H).1 := fun _ => h.large.nonneg _
  have more : (0 : ℝ) ≤ O - (d₀ + 1) := sub_nonneg.2 (mod_cast high)
  obtain ⟨ρ, row⟩ := R.exists_ray_of_fits t0 σ self fits ⟨(polarisationWithoutLines R H).2, g0⟩
    ⟨isConvex_congr (isConvex_smul (polarisationWithoutLines R H).2 _ more) (by change _ = _ - _ • (polarisationWithoutLines R H).1; module), sub_nonneg.1 ((smul_nonneg more g0).trans_eq (by change _ = _ - _ • (polarisationWithoutLines R H).1; module))⟩
  have large := (thick (0, ρ.row 1)).trans (le_norm_frame σ R.le_enlargedDegrees (R.largeFlow t0) self (ρ.row 1))
  have each e := worth e σ degree (μ0.trans_le share) fits (isTied_mono σ tied (fine e)) (R.isTrue_ultraPower_diag σ)
    ⟨fun j m => spots j ((Finset.mem_Icc.1 m).2.trans le.1) 0 (Finset.mem_insert_self ..),
      c.charts ▸ Set.forall_mem_range.2 fun i => spots _ far.1.1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩ (k' := chart)
    (fun m j => (ρ.cast middle.symm).level (σ.frame R.le_enlargedDegrees (R.largeFlow t0) (chart j)).isRing.tame m) (fun _ _ r l => mod_cast row r (by simpa))
    (fun m j => (S.scripted t0 σ (chart j)).areLocal c (pol_sub L m) (regular j)) _ (const (ρ.cast middle.symm) large)
    (decides e (ρ.cast middle.symm) (S.scripted t0 σ self).ratio (norm_pos_iff.1 (μ0.trans_le large)) D₀)
  filter_upwards [eventually_all.2 each, eventually_all.2 tilt] with m each tilt
  filter_upwards [eventually_all.2 each] with i each r Q e e' η on spotted finds 𝒲 Φ _ F ranks lies killed Z p q iso near
  have key (o : Bool) := (tilt o 𝒲 F lies killed).trans <| sub_le_iff_le_add.1 <| le_of_mul_le_mul_left ((each o on spotted finds 𝒲 Φ ranks
    ⟨(c.cuts.raise _).has.2 lies, Z, p, q, le.2 ▸ iso, le.2 ▸ near⟩).trans (mul_le_mul_of_nonneg_right share (by positivity))) (μ0.trans_le share)
  have plus := key true; have minus := key false
  simp only [Bool.cond_true, Bool.cond_false, abs_neg, abs_of_pos pos, show Fintype.card (Fin 3 × Bool) = 6 from rfl] at plus minus
  refine le_of_mul_le_mul_left ?_ pos
  rw [mul_add, mul_add, ← mul_assoc x (_ / _), mul_div_cancel₀ _ pos.ne']
  push_cast at plus minus
  obtain e | e := abs_choice (lastValue k y 𝒲 F) <;> rw [e] <;> linarith

end FormsAsCovers.Summit.Far.Short
