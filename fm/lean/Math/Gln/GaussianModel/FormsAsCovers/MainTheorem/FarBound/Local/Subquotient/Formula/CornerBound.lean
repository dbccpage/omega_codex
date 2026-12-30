import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.CornerLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.ExcessBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing
open FormsAsCovers.Summit.Far.Line (twists centred IsLong HasRounds)
open Boxes (Faithful isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr Room BoxBlockData Design)
open Words (Lat length)
open Lift.Worlds (weight)
open GenericFibreTheory.Rational (Spaces)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped NNReal
open scoped Grand.GradedComplexes

variable {P P₀ P₁ I J J' α ι K Ψ σ G : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype σ] [OpField K] [OpField Ψ]
  [Consts K Ψ] [Serves K Ψ] {d d₀ n N N' o : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Diagonal.Base X} {H : P → ℝ} {l : Filter I} {t ϑ : ℝ}
  {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {π : Lined ι X₀ X} {Λ₀ Λ : Degrees K Ψ}
  {V : Boxes.Surface K Ψ P₁} {D₀ : V.Offset} {y : P₁ → ℝ} {H₀ : (Summit.convex P₀).Convex} {H' : (Summit.convex P).Convex} {g : Deg H₀} {list : Option α → Terms X₀ X}
  {S : Diagonal.Scales J B H l} {A : I → Native X} {L : ∀ i, (A i).Limit} [∀ i, Faithful (L i)] {W : Bool → ∀ i, (P → ℝ) → (L i).host.Sub} {c : I → P → ℝ}
  (st : Stage J B H l L W fun i => (o : ℝ) • (S.E i).1 + c i) (f : ScaledKernel κ t) (fl : Flow X₀ Λ t) (δ : π.link.Lowering κ.S Λ₀) (link : Boxes.Link V X) (fits : π.lines.Fits H₀ H')
  (x : J' → Spot (S.limit L) N' o ϑ) (up : ∀ i, π.lines.Fits H₀ (S.h i)) (u v : ∀ i, Deg (S.h i))

theorem gauge_ext {R : Type} [Ring R] : ∀ {G G' : Gauge R}, (∀ {N : Type} [AddCommGroup N] [Module R N] (U Y : Submodule R N), G U Y = G' U Y) → G = G' := by
  rintro ⟨⟩ ⟨⟩ h; congr; funext _ _ _ U Y; exact h U Y

theorem sum_errors {x x' y y' k n C e η ε : ℝ} (core : x - x' ≤ ε / 2) (a : |x - k * y| ≤ n * (C * (2 * (k * e) + 6 * η))) (b : |x' - k * y'| ≤ n * (C * (2 * (k * e) + 6 * η)))
    (small : 12 * n * C * η < ε / 2) : k * (y - y' - 4 * n * C * e) ≤ ε := by linarith [neg_le_of_abs_le a, le_of_abs_le b]

theorem len_le {U : Type} {𝒱} [AddCommGroup U] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) U] {T : Boxes.Total U X 𝒱} {link} {C : Boxes.Cross V y} {p : BoxBlockData (Block α) D₀ T link C} {M}
    (h : p.Bounded M) : p.blocks.lat.base.space.len ≤ Fintype.card (Block α) * |M| := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (show length 𝒱 p.blocks.lat.hi p.blocks.lat.lo ≤ _ from ?_)
  rw [p.hi_lat, ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
  refine ((length 𝒱).sup_le_add ..).trans (add_le_of_le_of_nonpos ?_ ((length 𝒱).eq_zero le_rfl).le)
  exact ((length 𝒱).anti_right (Submodule.pi_univ_bot.trans_le bot_le)).trans (((length 𝒱).pi p.top fun _ => ⊥).trans_le (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    ((length 𝒱).mono_left (p.top_le j)).trans ((T.size (p.room j).1.1).trans_le (ENNReal.ofReal_le_ofReal ((h.size j).trans (le_abs_self M))))))

theorem nil_word {Arr E : Type} {Q} (Y : Words.Case K Ψ Arr G J I E Q) (z : Submonoid.center Ψ) (h : Y.P.hi ≤ Y.P.lo.comap (Y.P.φ z)) :
    (wordOf Y).hi ≤ (wordOf Y).lo.comap (Y.P.φ.comp (moveHom Y.F.J) z) := by
  rw [RingHom.comp_apply, moveHom_apply, move_eq_self _ (.of_fixed (FormsAsCovers.Near.Lift.fixed_of_central z.2) : Lies ∅ _) nofun]
  exact word_map _ _ (fun x => Commute.map (Submonoid.mem_center_iff.1 z.2 x) Y.P.φ) h

theorem sends_scalar {Arr E : Type} {Q c} (Y : Words.Case K Ψ Arr G J I E Q) (z : Submonoid.center Ψ) (h : z.1 ∈ Y.Λ.sec c) :
    Line.Sends (wordOf Y) (wordOf Y) (Y.P.φ.comp (moveHom Y.F.J) z) := by
  rw [RingHom.comp_apply, moveHom_apply, move_eq_self _ (.of_fixed (FormsAsCovers.Near.Lift.fixed_of_central z.2) : Lies ∅ _) nofun]
  have comm x := Commute.map (Submonoid.mem_center_iff.1 z.2 x) Y.P.φ
  exact ⟨word_map _ _ comm (mem_base Y.P h).1, word_map _ _ comm (mem_base Y.P h).2⟩

structure Agrees : Prop where
  comm (s : X₀.self.Fn) : f.φ (π.link.fn s) = π.link.fn (fl.φ s)
  acts (x : Ψ) : link.j (fl.back x) = Diagonal.wild X (f.ψ (δ.j x))
  wide : IsWide δ f

structure IsPulled (C : Boxes.Cross V y) (q : Lift.Frac (X.self.all.rich H')) (ξ : Ψ) : Prop where
  one : π.low H' q.1.u.x = 1
  value : letI a := π.low H' (q.1.s q.2).x; letI b := π.link.fn a
    a ∈ Subring.center _ ∧ b ∈ Subring.center _ ∧ b ∈ secs X q.1.u.g ∧ link.j ξ = termwise X b ∧ κ.S.x (f.φ b) = κ.S.y (f.φ b)
  old : (fits.mid q.1.u.g).1 ∘ π.fst = q.1.u.g
  room : Room st.β st.κ q.1.u.g ∧ ∃ k : ℕ, q.1.u.g.1 ≤ k • link.pull C.A

variable {δ} in
variable (c) in
def Spotted (s : Script list δ n (t • g) H) (j : ℕ) (e : Deg H₀) : Prop := ∃ k, (∀ i, (x k).c i = c i + e.1 ∘ π.fst ∧ ((up i).up (j • g + e) + u i + v i).1 = (x k).s + (x k).c i) ∧
  ∀ r : Fin (4 * n + 1), r.1 = j + n → π.up (twists n s.D (t • g) (0, r) + 0) 1 ∈ (x k).degrees t

variable {δ} in
variable (W c N) in
def HoldsOnThickenings (s : Script list δ n (t • g) H) (D : Lift.Support (X.self.all.rich H')) (T : ℕ+) (i : I)
    (p : ∀ 𝒲 : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H').Mod 𝒲.R → ℝ → Prop) : Prop := letI F := (o : ℝ) • (S.E i).1 + c i
  ∀ ⦃r : κ.S.Rule⦄ ⦃M⦄ ⦃e e' η : ℝ≥0⦄, r.RuleLiesOnSites (.range odd) → ContainsRowsAtPoints f r x i (W · i) M e → s.Finds (f.scene (L i).host) r (W true i F) (W true i (F + (s.a / t) • H)) e' →
    ∀ (𝒲 : FormsAsCovers.Bound.Flat.Values) (Φ : Spaces (L i).R ⥤ Spaces 𝒲.R) [Φ.Additive] ⦃Q : (X.self.all.axes H').Mod 𝒲.R⦄, (∀ {U V} (a : U ⟶ V), RamanujanBound.rank (Φ.map a) = RamanujanBound.rank a) →
      Rounded D (N + 1) η (((M.onCorner (up i) (u i) (v i)).mod.free fits T).map Φ) Q → p 𝒲 Q (e + e' + η)

variable {st f fl δ link fits x up u v} {const : X₀.k →ₒ K} {k : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} (agrees : Agrees f fl δ link)
include agrees

variable (st) in
theorem Agrees.plain (i x) : (st.total f i).w.comp link.j (fl.back x) = Module.toModuleEnd (f.scene (L i).host).R (S := κ.S.Φ) (f.scene (L i).host).N (δ.j x) :=
  congrArg (L i).w (agrees.acts x)

variable (rows : ∀ j, IsRows (𝓢 := fun i => f.scene (L i).host) H l fun a i => W j i ((o : ℝ) • (S.E i).1 + c i + (a / t) • H)) (full : ∀ i D, (L i).host.Full (W false i D))

set_option maxHeartbeats 800000 in
include full in
theorem IsPulled.divides {C q} {ξ : _ → Submonoid.center Ψ} (h : IsPulled (H' := H') (y := y) st f link fits C q (ξ q)) (s : Script list δ n (t • g) H) {M area ε}
    {p : ∀ i, BoxBlockData (Block α) D₀ (st.total f i) link C} (plans : st.AreLatticeWordData f s.a M area ε p) (i) {R pol}
    (dead : ∀ r : Fin (4 * n + 1), r.1 = d + 1 + n → closedRow (f.scene (L i).host) ((twists n s.D (t • g) (0, r) + 0) ∘ π.fst) (W false i ((o : ℝ) • (S.E i).1 + c i + q.1.u.g)) ≤
      (Sheet.row (𝒱 := valuesOf (f.scene (L i).host)) (X := X₀) R (fits.mid ((d + 1) • pol + q.1.u.g))).lo) : ∃ Y, s.Divides (𝓢 := f.scene (L i).host) fl (p i).blocks fits pol R ξ ((p i).top .main) Y q := by
  obtain ⟨⟨a, b, mem, value, same⟩, room, m, le⟩ := And.intro h.value h.room
  have deg : (p i).a .main = st.u + st.N i • st.β := by rw [plans.rows]; simp [Block.level]
  have still {z} (c : z ∈ Subring.center X₀.self.Fn) : π.link.fn (ev (fl.φ z)) = f.φ (π.link.fn z) :=
    (congrArg _ (move_eq_self even (lies_hom fl.φ (.of_fixed (FormsAsCovers.Near.Lift.fixed_of_central c)) : Lies ∅ _) nofun)).trans (agrees.comm z).symm
  have first : s.b.wild (f.scene (L i).host) (π.link.fn (ev (fl.φ (π.low H' q.1.u.x)))) = (st.total f i).w 1 := by
    rw [h.one, still (one_mem _)]; exact (s.wild_central f (L i) (by rw [map_one]; exact one_mem _)).trans (congrArg (L i).w (by simp only [map_one]))
  have second : s.b.wild (f.scene (L i).host) (π.link.fn (ev (fl.φ (π.low H' (q.1.s q.2).x)))) = (st.total f i).w (1 * link.j (ξ q)) := by
    rw [still a, one_mul, value]; exact s.wild_central f (L i) b
  refine ⟨(st.total f i).row ((p i).a .main - (p i).κ + q.1.u.g), ?_, ?_, _, st.word_bot _ _ room.1.2 (by rw [deg, plans.killer]), f.full (full i _),
    agrees.wide.finite s (st.free i) (L i) (st.high i) (st.convex i room.1.2) (st.le_hull ..), dead⟩
  · rintro _ (rfl | rfl)
    · simp only [h.one, map_one]; exact ⟨.one_left, trivial⟩
    exact ⟨(Subring.mem_center_iff.1 a · |>.symm), by rwa [still a]⟩
  simp only [first, second, Stage.top_eq (p i) (plans.whole i .main nofun)]
  exact ⟨isUnit_one.map _, ((st.total f i).w.map_mul ..).symm, exists_remove (p i) .main (u := 1) (by rw [deg, plans.killer]; exact room.scale st.slow.1 (st.one i)) le
    (value ▸ mem_sections_iff_termwise.1 mem) (X.self.wide.one (sub_self _).ge)⟩

variable {C₁ C₂ : ℝ} (excess : HasExcess d N C₁) (rounds : HasRounds ι d₀ d (N + 1) n C₂) (signs : 0 ≤ C₁ ∧ 0 ≤ C₂) (le : N ≤ n) (far : d + 1 ≤ n ∧ (Lift.numbers d).b ≤ n)
  {w : σ → G → ℤ} {part : Fin 3 ↪ G} (bits : ∀ j a, weight w (some ∘ part) j a = 0 ∨ weight w (some ∘ part) j a = 1) {𝒬 : Set (Lift.Frac (X.self.all.rich H'))} {𝒩 : Set Ψ}

variable (n fits g 𝒬) in
structure IsLevel (D : Lift.Support (X.self.all.rich H')) (T : ℕ+) (γ : ℝ) : Prop where
  mid : fits.mid D.h = g
  long : IsLong n fits D.h T γ
  finite : D.charts.Finite
  small : ∀ c ∈ D.charts, Transport.Dom (X.self.all.rich H') ((n : ℝ)⁻¹ • D.h) c.u.g
  has (𝒲 : FormsAsCovers.Bound.Flat.Values) (Q : (X.self.all.axes H').Mod 𝒲.R) : (∀ q ∈ 𝒬, ∃ j : ℕ, Grand.GradedComplexes.Kills (q.1.s q.2 ^ j) (𝟙 Q.obj)) → D.Has Q

include rows full excess rounds signs le bits

set_option maxHeartbeats 1600000 in
theorem eventually_near (s : Script list δ n (t • g) H) (share : 0 < s.b.n * ‖s.b.e‖) {O} (fit : s.Fits O) (real : s.IsTrue const) {C : Boxes.Cross V y} {M area} {ε : ℝ≥0} (pos : 0 < ε)
    {p : ∀ i, BoxBlockData (Block α) D₀ (st.total f i) link C} (plans : st.AreLatticeWordData f s.a M area ε p) (passes : ∀ i, s.Passes (𝓢 := f.scene (L i).host) (p i).blocks) {D T γ} (level : IsLevel n g fits 𝒬 D T γ)
    {k'} (ρ : Line.Ray n (centred n g) (fits.mid D.h) (s.frame (Λ' := C.degrees) k fl k')) (row : ∀ j : ℕ, j ≤ n → (ρ.row j).1 = j + n) {ξ : _ → Submonoid.center Ψ}
    (mem : ∀ q, ∃ c, (ξ q).1 ∈ C.degrees.sec c) (pulled : ∀ q, q.1 ∈ D.charts → IsPulled st f link fits C q (ξ q))
    (ratio : Line.AreLocal n π.toProduct D.h (s.frame k fl k') D.charts ξ) (nil : ∀ q ∈ 𝒬, q.1 ∈ D.charts ∧ (ξ q).1 ∈ 𝒩) (kills : ∀ i, (p i).blocks.lat.Nil 𝒩)
    (spots : (∀ j ∈ Finset.Icc 1 N, Spotted c x up u v s j 0) ∧ ∀ q ∈ D.charts, Spotted c x up u v s (d + 1) (fits.mid q.u.g))
    {τ : σ → ∀ 𝒲 : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H').Mod 𝒲.R → ℝ} (test : ∀ j 𝒲, D.IsTest (τ j 𝒲)) {m} (fine : C₂ * (γ / (T : ℕ) * m) < (ε + ε : ℝ≥0)) :
    ∀ᶠ i in l, letI q a : Lift.Worlds.Part _ := ⟨D, τ a, test a⟩; letI Z := s.case (𝓢 := f.scene (L i).host) const (agrees.plain st i) (passes i) (s.letters ρ real T far mem) (Lift.Worlds.ruleOf q w)
      Z.len ≤ m → HoldsOnThickenings N W c f fits x up u v s D T i fun _ Q e => ∀ a, |Z.excess (some ∘ part) none ((Orders.Formula.map ⊤ (polyOf list false)).comap (polyOf list true)) a -
        s.b.n * ‖s.b.e‖ * ∑ j, weight w (some ∘ part) j a * (q j).expectedLength Q| ≤ Fintype.card σ * (C₁ * (2 * (s.b.n * ‖s.b.e‖ * e) + 6 * ε)) := by
  have gauge i : (f.scene (L i).host).G = length (valuesOf (f.scene (L i).host)) := gauge_ext fun U Y => (Boxes.length_eq (V := ⟨(L i).R⟩) U Y).symm
  have a0 := fit.nonneg; have t0 := fl.pos; have cv := (rows true).convex
  have first : IsConvex (st.b + st.u) ∧ IsLarge (st.b + st.u) := ⟨isConvex_add₂ st.first.1 st.slow.1, large_add st.first.2 st.slow.2⟩
  obtain ⟨⟨_, _, axial⟩, big⟩ := st.axial
  let Y i := s.blocks (α := α) t (W · i) ((o : ℝ) • (S.E i).1 + c i)
  let R i (j : Block α) (E : P → ℝ) := (L i).hull (st.Γ i (st.b + st.u)) ((j.level * s.a / t) • H + st.N i • E)
  have hull i j {E E'} (c : IsConvex E) (e : st.u + (j.level * s.a / t) • H + st.N i • E = E') : s.plain (f.scene (L i).host) (R i j E) = s.plain _ ((st.total f i).row E') :=
    have cv := isConvex_add₂ (isConvex_smul cv (j.level * s.a / t)) (isConvex_nsmul c (st.N i))
    (word_hull (st.free i) (L i) _ _ first st.first cv (isConvex_congr (isConvex_add₂ st.slow.1 cv))).trans (congrArg (s.plain (f.scene (L i).host) <| (st.total f i).row ·) (by rw [← e]; module))
  have top i j : s.plain _ ((p i).top j) = s.plain (f.scene (L i).host) (Y i j) := plans.words ..
  have bot i j : s.plain (f.scene (L i).host) (R i j (st.β - st.κ)) = s.plain _ ((p i).bot j) := hull i j axial.convex.1 (by rw [plans.rows, plans.killer]; module)
  have zero j i : W j i ((o : ℝ) • (S.E i).1 + c i + (((0 : ℕ) : ℝ) * s.a / t) • H) = W j i ((o : ℝ) • (S.E i).1 + c i) := by simp
  have lifts r := s.tendsto_scaled f axial big agrees.wide t0 a0 cv (rows true).large.nonneg st.free first (st.killer.imp_right (.imp_left (isConvex_congr ·))) st.deep (M := L) (m := M)
    (Y := Y) (Z := (Y · .sub)) r <| plans.bounded.mono fun i h => ⟨le_trans (mul_le_mul_of_nonneg_left (Free.vol_mono X
      (isConvex_add₂ first.1 (isConvex_add₂ (isConvex_smul cv _) (isConvex_nsmul axial.convex.1 _))) (isConvex_add₂ st.first.1 ((p i).room .top).1.1)
      ((le_add_of_nonneg_right (nsmul_nonneg st.killer.1 (st.N i))).trans_eq (by rw [plans.rows, Block.level]; module))) (st.free i).pos.le) (h.size .top),
    fun j ne => (top i j).symm.trans (.trans (congrArg _ (Stage.top_eq _ (plans.whole i j ne)))
      (hull i j (isConvex_congr (isConvex_smul (isConvex_add₂ axial.convex.1 st.killer.2.1) 2⁻¹)) (by rw [plans.rows]; module)).symm),
    (hull i .sub axial.convex.1 rfl).trans_le (st.word_bot _ _ (isConvex_smul cv _) (by module))⟩
  filter_upwards [s.eventually_spelt (𝓓 := S.limit L) (Z := W) (c := c) (Y' := (R · · (st.β - st.κ))) fit (fun _ => f.contracts _) x (μ := (moveHom even).comp fl.φ.toRingHom)
      (fun z => (map_move even _ (map_smul π.link.fn) _).trans (congrArg ev (agrees.comm z).symm)) pos st.le_true rows lifts
      (.of_forall fun i j => agrees.wide.finite s (st.free i) (L i) (st.high i) (st.convex i (isConvex_smul cv _)) (st.le_hull ..)),
    s.eventually_localises (𝓢 := fun i => f.scene (L i).host) (agrees.plain st) passes gauge plans.deep ρ real T far mem (Lift.Worlds.ruleOf (fun a => ⟨D, τ a, test a⟩) w) plans.bounded plans.narrow pos
      (plans.kernel.mono fun _ h => h.trans_eq ENNReal.ofReal_coe_nnreal),
    s.eventually_excess (𝓢 := fun i => f.scene (L i).host) (agrees.plain st) passes gauge plans.deep ρ real T far mem excess rounds signs.2 share le level.long (row _ far.1) level.finite level.small test bits
      (fun _ => f.contracts _) fine] with i ⟨whole, into, spelt⟩ near last short r Sh e e' η on has finds 𝒲 Φ _ Q keeps rounded a
  obtain ⟨Sh', θ, blur, undo, stable, ranks, dead, each⟩ := spelt (e' := e' + η) on has (by
    erw [Script.blocks, zero]
    exact fun r θ undo => (finds r θ undo).imp_right (·.trans (mul_le_mul' le_rfl (ENNReal.coe_le_coe.2 le_self_add)))) (up i) (u i) (v i)
  have spells := s.spells ρ real (s.regroup_back (𝓢 := f.scene (L i).host) (agrees.plain st i)) (Y := Y i) (Y' := (R i · (st.β - st.κ))) (e := (s.b.n * ‖s.b.e‖).toNNReal * (e + (e' + η)) + ε)
    blur undo (gauge i) stable le whole (st.le_true ..) into fun j m => by
      obtain ⟨z, eq, deg⟩ := spots.1 j m
      have same : (x z).c = c := funext fun i => (eq i).1.trans (add_zero _)
      exact each z _ _ same (by rw [map_nsmul, level.mid, ← same, ← (eq i).2, add_zero]) (deg _ (row j ((Finset.mem_Icc.1 m).2.trans le)))
  simp only [← top, bot] at spells
  have still (z : Submonoid.center Ψ) J : move J z.1 = z := move_eq_self J (.of_fixed (FormsAsCovers.Near.Lift.fixed_of_central z.2) : Lies ∅ _) nofun
  let Z := s.case (𝓢 := f.scene (L i).host) const (agrees.plain st i) (passes i) (s.letters ρ real T far mem) (Lift.Worlds.ruleOf (fun a => ⟨D, τ a, test a⟩) w)
  replace last := last short ⟨fun {q} _ => sends_scalar Z (ξ q) (mem q).choose_spec, ratio.ratio⟩
  replace last := last fun _ Q h => level.has Z.P.V Q fun q m => (kills i _ (nil q m).2).imp fun j z => h.nil (nil q m).1 (nil_word Z (ξ q ^ j)
    (by rw [← SubmonoidClass.coe_pow, ← still _ (s.b.g⁻¹ : Site ≃ Site).toEmbedding] at z; exact z))
  replace last := last near (by rw [top]; exact (whole _).2)
  replace last := last blur undo spells
  refine (last (fun q m => (pulled q m).divides agrees full s plans i fun r val => ?_) (M' := Sh.onCorner (up i) (u i) (v i)) Φ ranks keeps rounded ?_ a).trans_eq ?_
  · obtain ⟨z, eq, deg⟩ := spots.2 _ m
    have := dead z _ r (eq i).2 (deg r val)
    rw [(eq i).1, (pulled q m).old, ← add_assoc] at this
    rw [map_add, map_nsmul, level.mid]; exact this
  · refine le_trans ?_ (NNReal.coe_le_coe.2 le_self_add)
    change _ ≤ ((s.b.n * ‖s.b.e‖).toNNReal * (e + (e' + η)) + ε : ℝ)
    rw [Real.coe_toNNReal _ share.le]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by linarith only [e.coe_nonneg, e'.coe_nonneg]) share.le) ε.2
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ share.le]
  generalize s.b.n * ‖s.b.e‖ = z; ring

variable (list x up u v const k) in
set_option maxHeartbeats 1600000 in
include far in
theorem exists_corner_bound [RamanujanBound.IsHard (lin K)] {a b area} (a0 : 0 ≤ a) {C : ℕ → Boxes.Cross V y} {E : ∀ j, Design (Block α) D₀ link (C j)} (suits : ∀ j, st.Suits t a b area (E j))
    (kills : ∀ j, (C j).Kills d D₀ 𝒩) (central : ∀ x ∈ 𝒩, Lies ∅ x) {D : ℕ → Lift.Support (X.self.all.rich H')} {T : ℕ → ℕ+} {γ : ℕ → ℝ} {𝒰}
    (levels : ∀ᶠ m in atTop, (D m).charts = 𝒰 ∧ IsLevel n g fits 𝒬 (D m) (T m) (γ m)) (lim : Tendsto (fun m => γ m / (T m : ℕ)) atTop (𝓝 0))
    {ξ : ℕ → _ → Submonoid.center Ψ} (mem : ∀ j q, ∃ c, (ξ j q).1 ∈ (C j).degrees.sec c) (pulled : ∀ j q, q.1 ∈ 𝒰 → IsPulled st f link fits (C j) q (ξ j q))
    (nil : ∀ j, ∀ q ∈ 𝒬, q.1 ∈ 𝒰 ∧ (ξ j q).1 ∈ 𝒩) {τ : ℕ → σ → ∀ 𝒲 : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H').Mod 𝒲.R → ℝ} (test : ∀ m j 𝒲, (D m).IsTest (τ m j 𝒲))
    {c₀ : ℝ≥0} (c0 : 0 < c₀) (c₁ : ℝ≥0) {ε : ℝ} (pos : 0 < ε) : letI q m a : Lift.Worlds.Part _ := ⟨D m, τ m a, test m a⟩
    ∃ θ > 0, ∀ (s : Script list δ n (t • g) H) ⦃O⦄, s.a = a → 0 < s.b.n * ‖s.b.e‖ → s.Fits O → s.IsTied const θ → s.IsTrue const →
      (∀ j ∈ Finset.Icc 1 N, Spotted c x up u v s j 0) ∧ (∀ q ∈ 𝒰, Spotted c x up u v s (d + 1) (fits.mid q.u.g)) →
      ∀ ⦃k' : ∀ j, ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ (C j).degrees.sec d⦄ (ρ : ∀ m j, Line.Ray n (centred n g) (fits.mid (D m).h) (s.frame k fl (k' j))),
      (∀ m j, ∀ r : ℕ, r ≤ n → ((ρ m j).row r).1 = r + n) → (∀ m j, Line.AreLocal n π.toProduct (D m).h (s.frame k fl (k' j)) 𝒰 (ξ j)) → ∀ z ∈ Set.Icc c₀ c₁,
      Boxes.Decides z d D₀ C 𝒩 (s.b.frame.ring.map fl.back.toRingHom) (fun m j => (ρ m j).arrow (T m) (ξ j)) (fun m => Lift.Worlds.ruleOf (q m) w) part →
      ∀ᶠ m in atTop, ∀ᶠ i in l, HoldsOnThickenings N W c f fits x up u v s (D m) (T m) i fun _ Q e =>
        s.b.n * ‖s.b.e‖ * (∑ j, weight w (some ∘ part) j 0 * (q m j).expectedLength Q - ∑ j, weight w (some ∘ part) j 1 * (q m j).expectedLength Q - 4 * Fintype.card σ * C₁ * e) ≤ ε := by
  obtain ⟨M, all⟩ := st.exists_areLatticeWordData α D₀ link (y := y) f a fl.pos a0 (rows true).convex b area
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt (half_pos pos) (12 * Fintype.card σ * C₁)
  lift e to ℝ≥0 using e0.le
  obtain ⟨size, all⟩ := all e e0
  choose p plans using fun j => all (suits j)
  refine (exists_accuracy (𝓢 := fun i => f.scene (L i).host) V y n list g H δ l const (agrees.plain st) (fun m a => Lift.Worlds.Part.family ⟨D m, τ m a, test m a⟩) bits c0 c₁ (Fintype.card (Block α) * |M|)
    (half_pos pos)).imp fun θ => .imp_right fun main s O eq share fit tied real spots k' ρ row ratio z bounds decides => ?_
  subst eq
  have passes j i : s.Passes (𝓢 := f.scene (L i).host) (p j i).blocks := s.passes f (L i) fl.pos (p j i) ((plans j).whole i .top nofun) fun k ne => ⟨by
    rw [(plans j).rows, (plans j).rows, add_right_comm, add_assoc st.u, ← add_smul, ← add_div, ← add_one_mul]
    exact add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by cases k <;> first | exact (ne rfl).elim | norm_num [Block.level]) a0) fl.pos.le) (rows true).large.nonneg)) le_rfl, (plans j).gap i k ne⟩
  have dead j i : (p j i).blocks.lat.Nil 𝒩 := fun x m => (kills j x m (p j i).m (p j i).m).imp fun _ h _ k =>
    (p j i).blocks.boxed.1 (h (Boxes.Cross.sheet (p j i).blocks.sum) _ (p j i).flat ((p j i).blocks.boxed.2 k))
  choose first bounded using fun j => (plans j).deep.bounded
  filter_upwards [main s tied z bounds (m := first) (fun m j => s.letters (ρ m j) real (T m) far (mem j)) passes decides (fun _ _ => ⟨rfl, fun _ => rfl⟩) central
    fun j => tendsto_inf.2 ⟨(Lat.tendsto_deep fun _ => id).2 ⟨(plans j).deep, (bounded j).mono fun i h => ⟨h, dead j i⟩⟩, (plans j).boxed⟩, levels,
    ((lim.mul_const (Fintype.card (Block α) * |M|)).const_mul C₂).eventually_lt_const (lt_of_eq_of_lt (by rw [zero_mul, mul_zero]) (add_pos e0 e0))] with m core ⟨same, level⟩ fine
  obtain ⟨j, core⟩ := core.exists
  subst same
  filter_upwards [core, (plans j).bounded, eventually_near agrees rows full excess rounds signs le far bits s share fit real (ε := e) e0 (plans j) (passes j) level (ρ m j) (row m j) (mem j)
    (pulled j) (ratio m j) (nil j) (dead j) spots (test m) fine] with i core short near r Sh _ _ _ on has finds 𝒲 Φ _ Q keeps rounded
  replace near := near (len_le short) on has finds 𝒲 Φ keeps rounded
  exact sum_errors (core (len_le short)) (near 0) (near 1) small

end FormsAsCovers.Summit.Far.Subquotient₃
