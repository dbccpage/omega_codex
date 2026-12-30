import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.RegularTowers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.TowerSlices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SecondEstimates

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Diagonal.LatticeTranslates
open GaussianFoundations.TestsBoundedBy (even)
open _root_.FormsAsCovers.Summit.Far.Line (evenMap)
open Subquotient₃ (Script Block valuesOf)
open Wild.Base (surface Fn ConstantUltraPower)
open Second (TendsToZero)
open Double (Settled fades_trans)
open Cone (steps)
open Grand.Limit (Divisors IsConvex)
open Words (length)
open scoped NNReal ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P₀ P P' Ω₀ I α ι : Type} [Graph.Meets 1 P₀] [AddCommGroup Ω₀] [Module ℚ Ω₀] {Ω : Submodule ℚ Ω₀} {X₀ : Summit.Model P₀ 2} {σ : Far.Steady.Strip Ω} {τ : Far.Torus Ω₀ X₀} {Y₀ : X₀.Over}
  [Algebra ℚ (Fn Y₀)] {d r N : ℕ} [NeZero r] (st : End.Stairs σ τ Y₀ r) [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {X : Summit.Model P d}
  {X' : Summit.Model P' r} {H₀ : (Summit.convex P).Convex} {g : Deg H₀} {list : Option α → Subquotient₃.Terms X X'} {H : P' → ℝ} {t : ℝ} {ℓ : Lined ι X X'} {Λ₀ Λ : Degrees (ConstantUltraPower Y₀) (Fn Y₀)}
  {E : Diagonal.Base X'} {wide β F₀} {κ : Diagonal.Kernel E wide β F₀} {δ₀ : ℓ.link.Lowering κ.S Λ₀} (s : Script list δ₀ N (t • g) H) (f : Subquotient₃.ScaledKernel κ t)
  (π : Boxes.Link (surface Y₀ ⊤) X') (D₀ : (surface Y₀ ⊤).Excess) (l : Filter I) {A : I → Diagonal.Native X'} (L : ∀ i, (A i).Limit)

abbrev Stock.depth {π : Boxes.Link (surface Y₀ ⊤) X'} {D₀ Z} {lv : ι → ℝ≥0} {A : Diagonal.Native X'} {L : A.Limit} {B R v} (x : Stock π D₀ H Z lv L B R v) : ℕ := x.g + x.k + r + x.k₁ + r

structure Supply where
  Z : P' → ℝ
  lv : Block α → ℝ≥0
  (n w : I → ℕ)
  stock (i : I) : Stock π D₀ H Z lv (L i) (st.cross (n i)).A (st.foot.R (st.j (n i))) (-τ.ord σ.ξ)
  Y (i : I) : Block α → (L i).host.Sub
  (O Y' Z' M : ∀ i, (L i).host.Sub)
  numbers (i : I) : letI k := (stock i).depth; letI G := st.G (n i); letI a := steps (n i) ^ 6 * (w i + 1)
    (stock i).Reaches (G * k * st.Λ (n i)) (4 * (G * k) + 3 * (polesPerDepth r + 8) * k) ∧ G * k ∈ Set.Icc (4 * a) (5 * a)
  size (i : I) : (steps (n i) ^ 6 * (w i + 1)) ^ 2 * ∑ j, ((stock i).B j).u ≤ st.M (n i)
  late : Tendsto (fun i => (n i, w i)) l (atTop.curry atTop) ∧ Tendsto (stock · |>.c) l atTop
  big : ∀ D ∈ E.cone, ∃ a : ℕ, D ≤ a • Z
  levels : 0 < t ∧ ∀ k ≠ .top, s.a / t ∈ Set.Icc 0 (lv .top - lv k : ℝ) ∧ ∀ i, (stock i).gen k ≤ (stock i).gen .top
  le (i : I) : Y i .sub = Y i .main ∧ (L i).host.Full (O i) ∧ O i ≤ Y i .main ⊓ Z' i ∧
    ∀ k, 𝔤 (Function.update (Y i) .sub (O i) k) ((L i).hull ((stock i).gen k 0) ((stock i).a + (lv k : ℝ) • H)) = 0
  settled : (∀ k, Settled E l L (Y · k)) ∧ Settled E l L M
  near (k : Block α) (e : ℕ) : TendsToZero l fun i => 𝔤 ((L i).hull (stock i).top ((stock i).a + (lv k : ℝ) • H + e • Z)) (Y i k)
  wild (i : I) : ∀ k ≠ .top, ∀ x ∈ X'.self.wideSec ((s.a / t) • H), Y i k ≤ (Y i .top).comap ((L i).w x)
  lifts (j) : TendsToZero l fun i => s.unlifted (f.scene (L i).host) (Y i) (Y' i) (Z' i) j
  under : ∀ᶠ i in l, letI x := stock i; letI last (V : ℕ → _) (k) := (L i).hull (V (x.c ^ 2 * (x.m + x.m))) (x.a + x.c • Z + (lv k : ℝ) • H)
    Y i .top ⊓ last x.rel .top ≤ Y' i ∧ last (x.gen .sub) .sub ⊓ Y i .main ≤ Z' i
  dead : TendsToZero l fun i => letI x := stock i; 𝔤 (M i ⊓ (L i).hull (x.rel (x.c ^ 2 * (x.m + x.m))) (x.a + x.c • Z + (lv .main : ℝ) • H)) (Z' i)
  outer : ∀ᶠ i in l, letI x := stock i; (L i).host.Full (Z' i) ∧ Z' i ≤ M i ∧
    𝔤 (M i) ((L i).hull (x.gen .main 0) (x.a + (lv .main : ℝ) • H + π.pull ((st.G (n i) * x.depth) • (st.cross (n i)).A))) = 0

variable {st s f π D₀ l L} (x : Supply st s f π D₀ l L)

namespace Supply

structure Rest where
  (k e : I → ℕ)
  le (i : I) : letI y := x.stock i; k i + (y.m + y.m) ≤ y.c ^ 2 * (y.m + y.m) ∧ e i ≤ y.c
  δ : I → ℝ≥0
  small : Tendsto δ l (𝓝 0)
  pieceCondition (i : I) : letI y := x.stock i; letI G := st.G (x.n i)
    (y.tower _ _ (le i)).HasSmallDefect y.k₁ (G * y.depth * st.Λ (x.n i)) (4 * (G * y.depth) + 3 * (polesPerDepth r + 8) * y.depth) (δ i)
  flat : Wide.IsPlateau l L (fun j i => (x.stock i).gen j) (x.stock · |>.rel) x.Z (fun j i => (x.stock i).a + (x.lv j : ℝ) • H + e i • x.Z) k (fun i => (x.stock i).m + (x.stock i).m) 1
  near (j) : TendsToZero l fun i => 𝔤 ((L i).hull (x.stock i).top ((x.stock i).a + (x.lv j : ℝ) • H + e i • x.Z)) (x.Y i j)

instance : Nonempty x.Rest :=
  let ⟨k, e, le, δ, a, b, c, d⟩ := exists_towers x.stock x.late.2 (x.numbers · |>.1) (x.settled.1 · |>.bounded) x.near; ⟨k, e, le, δ, a, b, c, d⟩

namespace Rest
variable {x} (p : x.Rest)

abbrev tower (i) := (x.stock i).tower _ _ (p.le i)

abbrev rung (a : I → ℕ) (j : Block α) (i) : (L i).host.Sub := (p.tower i).hull j ((p.tower i).gen j (a i)) 0

theorem plateauHull_eq (a j) : p.rung a j = fun i => (L i).hull ((x.stock i).gen j (p.k i + a i)) ((x.stock i).a + (x.lv j : ℝ) • H + p.e i • x.Z) :=
  funext fun i => congrArg ((L i).hull _) (by rw [map_zero, add_zero]; exact add_right_comm ..)

theorem first_le (i j D) : (L i).hull ((x.stock i).gen j 0) ((x.stock i).a + (x.lv j : ℝ) • H + π.pull D) ≤ (p.tower i).hull j ((p.tower i).gen j 0) D :=
  ((L i).hull_mono (((x.stock i).ladder j).1.mono (Nat.zero_le _))).trans
    (spanned_mono (add_le_add_left (add_le_add_left (le_add_of_nonneg_right (nsmul_nonneg (x.stock i).pos.2.2 _)) _) _))

theorem le_last {i j a} {V : ℕ → (A i).Sub} (mono : Monotone V) (le : a ≤ (x.stock i).m + (x.stock i).m) : letI y := x.stock i
    (p.tower i).hull j ((L i).lim (V (p.k i + a))) 0 ≤ (L i).hull (V (y.c ^ 2 * (y.m + y.m))) (y.a + y.c • x.Z + (x.lv j : ℝ) • H) :=
  ((L i).hull_mono (mono ((Nat.add_le_add_left le _).trans (p.le i).1))).trans
    (spanned_mono (by rw [map_zero, add_zero]; exact add_le_add_left (add_le_add_right (nsmul_le_nsmul_left (x.stock i).pos.2.2 (p.le i).2) _) _))

variable {a : I → ℕ} (le : ∀ i, a i ≤ (x.stock i).m + (x.stock i).m)

include le in
theorem fades (j) : (TendsToZero l fun i => 𝔤 (p.rung a j i) (x.Y i j)) ∧ TendsToZero l fun i => 𝔤 (p.rung a j i) (p.rung 0 j i) := by
  have mono (i) := ((x.stock i).ladder j).1.mono
  have top (i) := (congrFun (p.plateauHull_eq a j) i).trans_le ((L i).hull_mono (mono i (Nat.add_le_add_left (le i) (p.k i))))
  exact ⟨tendsto_nhds_bot_mono' (p.near j) fun i => (𝔤).mono_left ((top i).trans ((L i).hull_mono ((mono i (p.le i).1).trans ((x.stock i).ladder j).2))),
    tendsto_nhds_bot_mono' (p.flat.fades j) fun i => (𝔤).mono (top i) (congrFun (p.plateauHull_eq 0 j) i).ge⟩

include le in
theorem plateauHull_settled (j) : Settled E l L (p.rung a j) := by
  obtain ⟨m, size⟩ := (x.settled.1 j).bounded
  replace size := ((Tendsto.eventually_le_const one_pos (p.fades le j).1).and size).mono fun _ h => Wide.via (e := 1) h.1 h.2
  rw [plateauHull_eq] at size ⊢
  exact p.flat.hullStep_settled_of_isPlateau x.big j (fun i => ⟨((x.stock i).ladder j).1.mono le_self_add, ((x.stock i).ladder j).1.mono (Nat.add_le_add_left (le i) _)⟩) ⟨_, size⟩

def blocks (i) : Block α → (L i).host.Sub
  | .sub => p.rung 0 .sub i ⊓ x.Y i .main ⊔ x.O i
  | k => x.Y i k

theorem null (i k) : 𝔤 (Function.update (x.Y i) .sub (x.O i) k) (p.rung 0 k i) = 0 :=
  nonpos_iff_eq_zero.1 ((Gauge.anti_right _ (le_trans (spanned_mono (by rw [map_zero, add_zero])) (p.first_le i k 0))).trans ((x.le i).2.2.2 k).le)

theorem null_sub (i) : 𝔤 (p.blocks i .sub) (p.rung 0 .sub i ⊓ x.Y i .main) = 0 := by
  rw [blocks, sup_comm, Gauge.sup_self]
  exact nonpos_iff_eq_zero.1 ((Gauge.inf_le_add ..).trans (add_nonpos (by simpa using p.null i .sub) (Gauge.eq_zero _ ((x.le i).2.2.1.trans inf_le_left)).le))

theorem settled_sub : Settled E l L (p.blocks · .sub) := have k := Wide.settled_inf (p.plateauHull_settled (a := 0) (fun _ => Nat.zero_le _) .sub) (x.settled.1 .main)
  Wide.settled_null k (fun i c => sup_le ((k.full i c).trans (Submodule.comap_mono le_sup_left)) (((x.le i).2.1 c).trans (Submodule.comap_mono le_sup_right)))
    fun i => ⟨p.null_sub i, Gauge.eq_zero _ le_sup_left⟩

variable (based : Subquotient₃.IsWide δ₀ f) {ε m : ℝ≥0}

include based in
set_option maxHeartbeats 400000 in
theorem eventually_plain [E.deep.NeBot] {𝔅 O} (spans : E.Spans 𝔅 wide) (fits : s.Fits O) (pos : 0 < ε) : ∀ᶠ i in l, Wide.ArePlain ε (f.scene (L i).host) s (p.blocks i) (x.Y' i) (x.Z' i) := by
  have each k : Settled E l L (p.blocks · k) := by
    cases k; case sub => exact p.settled_sub
    all_goals exact x.settled.1 _
  refine Wide.eventually_plain s (𝓢 := fun i => f.scene (L i).host) fits (fun _ => f.contracts _) (fun k => (each k).block_isDeepInProduct spans f) (fun k => Wide.settled_finite s based (each k)) ?_
    (fun i k ne => f.times_le (A := (L i).host) fun y m => le_trans ?_ (x.wild i k ne _ (Diagonal.mem_sections_iff_termwise.1 (f.flows.secs.1 (by rwa [smul_smul, mul_div_cancel₀ _ x.levels.1.ne']))))
      |>.trans_eq (congrArg (Submodule.comap · _) ((L i).y_raise y).symm)) x.lifts pos
  · filter_upwards [x.under, x.outer, Wide.settled_finite s based x.settled.2] with i under outer fin
    exact ⟨⟨f.full outer.1, ne_top_of_le_ne_top fin (Gauge.mono_left _ (Gauge.closure_mono (f.scene (L i).host).G (iSup₂_mono fun _ _ => Submodule.map_mono outer.2.1)))⟩,
      sup_le (le_inf inf_le_right ((inf_le_inf_right _ (p.le_last ((x.stock i).ladder _).1.mono (Nat.zero_le _))).trans under.2)) (x.le i).2.2.1⟩
  cases k; case sub => exact (sup_le inf_le_right ((x.le i).2.2.1.trans inf_le_left)).trans (x.le i).1.ge
  all_goals exact le_rfl

set_option quotPrecheck false in
local notation "𝛄" => Equiv.toEmbedding ((Script.b s).g⁻¹ : Site ≃ Site)

variable {fl : Subquotient₃.Flow X Λ t} (j : Fn Y₀ →ₒ X'.self.flat.Fn) (eq : ∀ x, j x = π.j x) (const : X.k →ₒ ConstantUltraPower Y₀)
  (acts : ∀ i y, (L i).w (π.j (move (s.b.g⁻¹ : Site ≃ Site).toEmbedding (fl.back y))) = s.b.base (f.scene (L i).host) y)

include eq acts in
theorem isWild (i e) : (p.tower i).IsWild (x.stock i).k₁ 𝛄 (even '' s.Q) (s.wild (f.scene (L i).host) const e) :=
  Tower.isWild_block_tower s (𝓢 := f.scene (L i).host) (st.cross 0).toChart (p.tower i) _ _ j eq (acts i) (fun k ne => ⟨(x.levels.2 k ne).1, (L i).mono ((x.levels.2 k ne).2 i _)⟩)
    (fun _ => s.exists_lying f (L i) x.levels.1) const e

abbrev stableTowerFamily (i) : st.StableSubquotientData (Subquotient₃.WildSymbols X X' α) (x.n i) (x.w i) D₀ (even '' s.Q) := (p.tower i).blockTower j eq (p.pieceCondition i) (p.isWild j eq const acts i) (x.numbers i).2 (x.size i)

theorem length_pi {i} (U V : Block α → (L i).host.Sub) : length ⟨(L i).R⟩ (.pi .univ U) (.pi .univ V) = ∑ k, 𝔤 (U k) (V k) :=
  (Gauge.pi ..).trans (Finset.sum_congr rfl fun _ _ => Boxes.length_eq ..)

theorem fades_pi {U V : Block α → ∀ i, (L i).host.Sub} (h : ∀ k, TendsToZero l fun i => 𝔤 (U k i) (V k i)) : Tendsto (fun i => length ⟨(L i).R⟩ (.pi .univ (U · i)) (.pi .univ (V · i))) l (𝓝 0) := by
  refine Tendsto.congr (fun _ => (length_pi ..).symm) ?_
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum .univ fun k _ => h k

theorem areSteady (slow : Cone.AreSlow (st.stage D₀)) (long : Tendsto st.Λ atTop atTop ∧ Tendsto st.G atTop atTop) (size : ∀ᶠ i in l, ∑ k, 𝔤 (x.Y i k) ⊥ ≤ m) :
    End.Stairs.IsScaleLevelFamily l (p.stableTowerFamily j eq const acts) (1 + m) :=
  ⟨x.late.1, slow, long, (((fades_pi fun k => (p.fades (a := (x.stock · |>.m)) (fun _ => le_self_add) k).1).eventually_le_const one_pos).and size).mono fun i h =>
    Wide.via (e := 1) h.1 (((Gauge.anti_right _ Submodule.pi_univ_bot.le).trans (length_pi (x.Y i) fun _ => ⊥).le).trans h.2), p.small⟩

theorem consts (i a) (lies : Lies s.Q a) : ((p.stableTowerFamily j eq const acts i).wild (.inr a)).1 = (p.stableTowerFamily j eq const acts i).B.φ (fl.back (ev (emb _ _ (const a)))) :=
  (ite_eq_left lies).trans (congrArg (LinearMap.compLeft · (Block α)) (acts i _).symm)

variable {u : ∀ c, ∃ (d : ℕ) (s : (Fn Y₀)ˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} (u' : ∀ n c, ∃ (d : ℕ) (s : (Fn Y₀)ˣ), ∀ x ∈ Λ.sec c, s * x ∈ (st.stage D₀ n).ρ.cross.degrees.sec d)

include based in
set_option maxHeartbeats 1600000 in
theorem eventually_piece (steady : End.Stairs.IsScaleLevelFamily l (p.stableTowerFamily j eq const acts) m) (apart : Disjoint (s.frame u fl (u' 0)).S (even '' s.Q)) (pos : 0 < ε) : ∀ᶠ i in l,
    letI y := p.stableTowerFamily j eq const acts i; letI F := s.frame u fl (u' (x.n i)); letI φ := ((L i).w.comp π.j).comp (moveHom 𝛄)
    (∀ ⦃R⦄, (st.stage D₀ (x.n i)).ρ.cross.degrees.IsRing F.S R → ∀ x ∈ R, move (evenMap even) x ∈ R) → ∀ ⦃V V₁ V₂ e e' G⦄ ⦃ρ : Line.Ray N (Line.centred N g) g F⦄, Wide.Widens G V ρ →
    V₁.of ≤ V.of ∧ V₂.of ≤ V.of → st.IsFast (x.n i) e V → st.IsFast (x.n i) e' V₂ → 2 * (4 * N * max e e') ≤ st.G (x.n i) * y.k * st.Λ (x.n i) → times φ (V₁.of (4 * N)) (x.Y i .main) ≤ x.M i →
    ∀ a < steps (x.n i) ^ 6, ∃ z : Wide.Piece (𝓢 := f.scene (L i).host) ε s fl u (u' (x.n i)) φ y.B.φ V V₁ V₂ (p.blocks i) (x.Y' i) (x.Z' i),
      z.b = y.b ∧ z.hi = y.hi a ∧ .pi .univ z.lo = y.lo a := by
  have words {a} (le : ∀ i, a i ≤ (x.stock i).m + (x.stock i).m) {V : Block α → ∀ i, (L i).host.Sub} (h : ∀ k, TendsToZero l fun i => 𝔤 (p.rung a k i) (V k i)) :
      Tendsto (fun i => length ⟨(L i).R⟩ (word (length ⟨(L i).R⟩) (p.stableTowerFamily j eq const acts i).B.φ (s.frame u fl (u' 0)).ring (.pi .univ (p.rung a · i))) (.pi .univ (V · i))) l (𝓝 0) := by
    refine (fades_pi fun k => fades_trans ((p.plateauHull_settled le k).word s based) (h k)).congr fun i => congrArg (length _ · _) ?_
    refine (congrArg (Submodule.pi .univ) (funext fun k => ?_)).trans (Subquotient₃.word_pi (𝒱 := ⟨(L i).R⟩) (φ := ((L i).w.comp π.j).comp (moveHom 𝛄)) (fun _ => rfl) _).symm
    exact Wide.plain_eq (𝓢 := f.scene (L i).host) s fl u (u' 0) (((L i).w.comp π.j).comp (moveHom 𝛄)) (acts i) (Slow.same_gauge f _) _
  have first := words (a := 0) (fun _ => Nat.zero_le _) (V := fun k i => p.blocks i k) fun k => by
    have := (p.fades (a := 0) (fun _ => Nat.zero_le _) k).1
    cases k; case sub => exact tendsto_nhds_bot_mono' this fun i => (Gauge.anti_right _ le_sup_left).trans_eq (by dsimp only; rw [Gauge.self_inf, (x.le i).1])
    all_goals exact this
  have last := words (a := (x.stock · |>.m)) (fun _ => le_self_add) fun k => (p.fades (fun _ => le_self_add) k).2
  have tame n : (st.stage D₀ n).ρ.cross.degrees.IsTame (s.frame u fl (u' 0)).ring := (s.frame u fl (u' n)).isRing.tame
  obtain ⟨_, size⟩ := x.settled.2.bounded
  filter_upwards [steady.words (ht := Fin.val) Fin.is_le tame (tendsto_nhds_bot_mono' last fun _ => Gauge.mono_left _ (Gauge.le_closure ..)) pos, steady.dead (ht := Fin.val) Fin.is_le tame (half_pos pos),
    first.eventually_le_const (ENNReal.coe_pos.2 pos), Tendsto.eventually_le_const (ENNReal.coe_pos.2 pos) (x.settled.2.word s based), size, x.under, x.outer,
    Tendsto.eventually_le_const (ENNReal.coe_pos.2 (half_pos pos)) x.dead]
    with i words dead plain twist size under outer new moves V V₁ V₂ e e' G ρ wide widths fast slow short low a lt
  exact Tower.HasSmallDefect.exists_piece (𝓢 := f.scene (L i).host) (C := (st.stage D₀ (x.n i)).ρ.cross.toChart) (T := p.tower i) (p.pieceCondition i) ((x.stock i).room _) j eq (acts i) (f.contracts _)
    (p.isWild j eq const acts i) apart moves wide widths (fun k => by
      refine (Boxes.length_eq ..).trans ?_; have := p.null i k
      cases k; case sub => exact nonpos_iff_eq_zero.1 ((Gauge.anti_right _ inf_le_left).trans (p.null_sub i).le)
      all_goals rwa [Function.update_of_ne (by simp)] at this)
    (words fast slow widths.2 short a lt) ((add_le_add (dead fast (le_trans (by gcongr; exact le_max_left ..) short) a lt) ((Boxes.length_eq ..).trans_le
      ((Gauge.mono_left _ (inf_le_inf_left _ (p.le_last ((x.stock i).raises.1.mono (x.stock i).raises.2) le_rfl))).trans new))).trans_eq (congrArg ENNReal.ofNNReal (add_halves ε)))
    ⟨plain, ne_top_of_le_ne_top (p.stableTowerFamily j eq const acts i).finite (Gauge.mono_left _ (Submodule.pi_mono fun k _ => (p.tower i).hull_mono k (((p.tower i).mono k).1 (Nat.zero_le _)) le_rfl))⟩
    ⟨low, (Boxes.length_eq ..).trans_le twist, ne_top_of_le_ne_top ENNReal.coe_ne_top ((Boxes.length_eq ..).trans_le size)⟩ 
    ((Boxes.length_eq ..).trans (nonpos_iff_eq_zero.1 ((Gauge.anti_right _ (p.first_le ..)).trans outer.2.2.le)))
    ((inf_le_inf_left _ (p.le_last ((x.stock i).raises.1.mono (x.stock i).raises.2) le_rfl)).trans under.1)

end Rest
end Supply
end FormsAsCovers.Summit.Far.Long
