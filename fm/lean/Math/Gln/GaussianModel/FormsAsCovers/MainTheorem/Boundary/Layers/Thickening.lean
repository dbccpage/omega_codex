import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.FreeTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Transport Transport.Frame Transport.Seeds
open Summit.Model (dim reach)
open Summit.Model.Over hiding IsOver loss thin ground
open RamanujanBound (elen)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {π : (P → ℝ) → P' → ℝ} {Y : X'.Over} {A : P → ℝ}
  {H : (convex P').Convex} {M : Y.Mod H} {a b v V : Deg H} {m r c : ℝ}

abbrev below (c : Change X.k X.F X'.k X'.F) (Y : X'.Over) : X.Over := ⟨Y.K, Y.F, c.trans Y.change⟩

variable (X X' π) in
structure Under where
  change : Change X.k X.F X'.k X'.F
  isPull : IsPull π
  mem {Y : X'.Over} {A} {s : Y.Ring} : s ∈ (below change Y).all.sec A → s ∈ Y.all.sec (π A)

abbrev Under.under (f : Under X X' π) (Y : X'.Over) := below f.change Y

variable (X) in
abbrev Under.refl : Under X X id := ⟨.id .., (Model.Hom.refl X).isPull, id⟩

abbrev Under.forget {π} (f : Under X.line X' π) : Under X X' fun A => π (A ∘ Prod.fst) :=
  ⟨X.toLine.change.trans f.change, ⟨fun p => (f.isPull.apply p).imp (fun ⟨q, e⟩ => ⟨q.1, fun _ => e _⟩) fun e _ => e _, fun c => f.isPull.convex (Line.isConvex_fst c)⟩,
    fun {Y A s} m => f.mem <| by
      obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
      have := (X.toLine.same (f.under Y)).mem_sec m
      exact Set.mem_of_eq_of_mem (funext fun n => (UltraPower.map_mk (OpHom.id Y.F) (s n)).symm) this⟩

theorem wide_under (f : Under X X' π) (c : IsConvex A) {s : Y.flat.Fn} (m : s ∈ (f.under Y).wideSec A) : s ∈ Y.wideSec (π A) := by
  have pos : 0 ≤ π X.first := f.isPull.linear.map_zero.ge.trans (f.isPull.monotone X.first_nonneg)
  have sum := Divisors.add_mem (f.isPull.convex X.isConvex_first) X'.isConvex_first
  have big : X'.IsBig (π X.first + X'.first) := ⟨sum, add_nonneg pos X'.first_nonneg,
    X'.isBig_first.pos.trans_le (Free.vol_mono X' X'.isConvex_first sum (le_add_of_nonneg_left pos))⟩
  have fat {D b} (h : (f.under Y).NearSection₂ X.first D b) : Y.NearSection₂ (π X.first + X'.first) (f.isPull.linear D) b := Eventually.mono h fun δ h q =>
    Y.sec_le (show f.isPull.linear _ ≤ _ by
      rw [map_add, map_smul]; exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right X'.first_nonneg) (δ.2.1 q).le)) (f.mem (h q))
  obtain ⟨τ, den, b, h, e : s * Y.seq τ = Y.seq b⟩ := exists_den X.isBig_first m
  obtain ⟨u, m, inv⟩ := IsDen.exists_inv (Y := Y) (τ := τ) big ⟨f.isPull.linear.map_zero ▸ fat den.1, den.2⟩
  have := mul_mem_wideSec ((fat h).mem big (f.isPull.convex c)) m
  rwa [← e, mul_assoc, inv, mul_one, add_zero] at this

theorem le_rank (L : Flat fun _ => M) {c : Change X.k X.F X'.k X'.F} (big : X.IsBig A) (o : Model.Over.IsOver M a)
    (sec : ∀ s : Y.Ring, s ∈ (below c Y).all.sec (A + A + A) → s ∈ Y.all.sec ↑(b - a)) (zero : ∀ s : Y.flat.Fn, s ∈ (below c Y).wideSec 0 → s ∈ Y.wide.sec ↑(a - a))
    (k : ∀ s ∈ (below c Y).all.sec (A + A + A), IsUnit s → dim M a ≤ reach M a b s + r) {y : Y.flat.Fn} (m : y ∈ (below c Y).wideSec (A + A))
    (wide : y ∈ Y.wide.sec ↑(b - a)) : dim M a * ‖y‖ ≤ Mx.rk (L.limit.act a b y) + r := by
  obtain ⟨τ, den, t, f, e : y * Y.seq τ = Y.seq t⟩ := exists_den big m
  obtain ⟨θ, f⟩ := Eventually.exists f
  obtain ⟨t', mem, eq⟩ : ∃ t' : _ → Y.Ring, (∀ q, t' q ∈ (below c Y).all.sec (A + A + A)) ∧ Y.seq t' = Y.seq t :=
    ⟨fun q => if θ.1 q ≤ 1 then t q else 0, fun q => by
      dsimp only; split; exacts [(below c Y).sec_le (add_le_add le_rfl (smul_le_of_le_one_left big.nonneg ‹_›)) (f q), zero_mem _],
      mk₃_eq_iff.2 (tendsto_const_nhds.congr' ((θ.2.2.eventually_le_const one_pos).mono fun q l => by simp [l]))⟩
  have := le_of_tendsto_of_tendsto' ((tendsto_mk₃ (Y.fn <| t' ·)).const_mul (dim M a)) ((L.tendsto_reach (sec _ <| mem ·)).add_const r) fun q => by
    obtain ⟨z, n, x, l, u⟩ := exists_completion (Divisors.add_mem (Divisors.add_mem big.1 big.1) big.1) (mem q)
    have more : z * Y.const x ∈ (below c Y).all.sec (A + A + A) := add_zero (A + A + A) ▸ (below c Y).all.mul n ((below c Y).const_mem_sec x)
    have := k _ (add_mem (mem q) more) u
    grw [Model.reach_add_le o.finite (sec _ (mem q)) (sec _ more), Model.reach_mul_le o.finite (const_mem_sub (Y := Y) x a) (sec _ n), o.reach_const] at this
    linarith [mul_le_mul_of_nonneg_right (show ‖UltraPower.mk late x‖ ≤ 1 - ‖Y.fn (t' q)‖ from l) (Model.dim_nonneg (M := M) (a := a))]
  change _ * ‖Y.seq t'‖ ≤ _ at this
  rw [eq, ← e, rank_mul_unit (show IsUnit (Y.seq τ) from den.2), ← L.limit.mul (zero (Y.seq τ) (den.1.mem big convex_zero)) wide] at this
  grw [this, Mx.rk_mul_le_left]

theorem Weighted.exists_conjugate {π exp} (T : Weighted Y exp) (g : Under X.line X' π) (weight : ∀ w f, T.HasWeight T.shifts (g.change.hom (term X w f)) w) (big : X.IsBig A)
    {γ : ℚ} (γ0 : 0 < γ) (n0 : 0 < n) {s : T.base.Ring} (m : s ∈ (g.under T.base).all.sec (box A γ)) (unit : IsUnit s) :
    ∃ Δ : Y.flat.Fn, Δ ∈ (g.under Y).wideSec (box 0 (n * (3 * γ))) ∧ ∃ Δ' : Y.flat.Fn, Δ' ∈ (g.under Y).wideSec (box 0 (n * (3 * γ))) ∧
      ∃ σ : Y.flat.Fn, σ ∈ (g.under Y).wideSec (box A γ) ∧ ∃ e : Y.flat.Fn, e ∈ (g.under Y).wideSec 0 ∧
        ∃ y : Y.flat.Fn, y ∈ (g.forget.under Y).wideSec (A + A) ∧ Δ' * Δ = 1 ∧ 1 - 2 / (n : ℝ) ≤ ‖y‖ ∧ Δ * (σ * T.ring s * e) = y * Δ :=
  letI : Consts (g.under Y).flat.K T.F := T.consts
  Layers.exists_conjugate (Y := g.under Y) (Z := T.shifts) (T := @Summit.Transport.Twist.mk _ _ _ _ _ T.F T.field T.consts T.points (g.change.trans T.change) T.ψ T.rank T.J T.const fun n =>
    .of_forall fun i D => by
      rintro _ ⟨_, ⟨φ, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
      have := weight φ.2 ((X.chart n).x φ.1 * b)
      rw [term, map_mul (emb X.F _), ← mul_assoc] at this
      rw [T.even]; exact ⟨_, this.trans (congrArg _ (map_oddEmbedding ..).symm)⟩) T.even weight big γ0 n0 m unit

def Loses (M : Y.Mod H) (S : Set Y.Ring) (a V : Deg H) (m r : ℝ) : Prop := ∀ x ∈ Set.Icc (0 : ℝ) 1, letI b := a + x • V
  Model.Over.IsOver M b ∧ dim M b ≤ m ∧ ∀ s ∈ S, IsUnit s → dim M b ≤ reach M b (b + V) s + r

set_option maxHeartbeats 800000 in
theorem Coaction.exists_module {π} (g : Under X.line X' π) (S : Coaction X') (gives : ∀ w f, S.Gives (g.change.hom (term X w f)) w) (large : X'.IsBig H)
    (fin : ∀ a, elen (M.obj a) ≠ ⊤) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M) : ∃ (Y' : X'.Over) (M' : Y'.Mod H), Keeps 676 M M' ∧
    ∀ ⦃A c a V m r⦄ ⦃n : ℕ⦄, X.IsBig A → 0 < c → 0 < n → π (box A c) ≤ V.1 → Loses M ((g.forget.under Y).all.sec A) a V m r →
      Loses M' ((g.under Y').all.sec ((10 * n : ℝ)⁻¹ • box A c)) a ((3 : ℝ)⁻¹ • V) m (2 * r + 2 * m / n) := by
  obtain ⟨T, weight⟩ := S.exists_weighted Y
  obtain ⟨L⟩ := nonempty_flat (M := fun _ => M) large (fun a => (ENNReal.exists_nat_gt (fin a)).imp fun _ h _ => h.le) thick
  have equation {a b : Deg H} (p : 0 ≤ (b - a).1) : Mx.rk (L.limit.act a b 1) = reach M a b 1 :=
    map_one Y.seq ▸ tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one p) tendsto_const_nhds
  refine ⟨_, T.mod L, ⟨T.inherits L large thick (by norm_num) flatIsExact fun near le => T.mapRank_le L near le large thick, fun l => ?_⟩,
    fun A c a₀ V m r n big c0 n0 le loses x ⟨x0, x1⟩ => ?_⟩
  · rw [T.reach_mod L (T.base.all.one (sub_nonneg.2 l)), map_one, equation (sub_nonneg.2 l)]
  obtain ⟨o, -, first⟩ := loses (x / 3) ⟨by positivity, by linarith⟩
  obtain ⟨o', size, second⟩ := loses ((x + 1) / 3) ⟨by positivity, by linarith⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = (3 : ℝ) • v := ⟨(3 : ℝ)⁻¹ • V, by module⟩
  rw [show a₀ + (x / 3) • (3 : ℝ) • v = a₀ + x • v by module] at o first
  rw [show a₀ + ((x + 1) / 3) • (3 : ℝ) • v = a₀ + x • v + v by module] at o' size second
  rw [inv_smul_smul₀ three_ne_zero, T.dim_mod]
  refine ⟨T.isOver L o, by convert (loses (x / 3) ⟨by positivity, by linarith⟩).2.1 using 2; module, fun s mem unit => ?_⟩
  generalize a₀ + x • v = a at *
  have n1 : (1 : ℝ) ≤ n := mod_cast n0
  obtain ⟨γ, low, high⟩ := exists_rat_btwn (show c / (10 * n) < c / (9 * n) by gcongr; norm_num)
  have γ0 := lt_trans (by positivity : (0 : ℝ) < _) low
  rw [lt_div_iff₀ (by positivity)] at high
  have third := big.smul (c := 3⁻¹) (by simp)
  have bound {p q y : ℝ} {w : Deg H} (e : w = y • v) (i : 3 * p ≤ y) (j : 3 * q ≤ y * c) (y0 : 0 ≤ y) : π (box (p • A) q) ≤ w.1 := by
    refine (g.isPull.monotone (b := (y / 3) • box A c) fun z => ?_).trans
      ((g.isPull.linear.map_smul ..).trans_le ((smul_le_smul_of_nonneg_left le (by positivity)).trans_eq (by rw [e]; push_cast; module)))
    have : 0 ≤ A z.1 := big.nonneg _
    dsimp [box]; nlinarith [abs_nonneg z.2]
  have flat (B : P → ℝ) : B ∘ Prod.fst = box B 0 := by ext; simp [box]
  obtain ⟨Δ, mΔ, Δ', mΔ', σ, mσ, e, me, y, my, inv, rank, eq⟩ := T.exists_conjugate g (fun w f => weight (gives w f))
    third (Rat.cast_pos.1 γ0) n0 (s := s) (sec_le _ (fun z => by
      have : 0 ≤ A z.1 := big.nonneg _
      dsimp [box]; rw [mul_add, ← mul_assoc, inv_mul_eq_div _ c]; gcongr; linarith) mem) unit
  have edge {a s} (m : s ∈ (g.under Y).wideSec (box 0 (n * (3 * γ)))) : s ∈ Y.wide.sec ↑(a + v - a) :=
    wideSec_mono (zero_smul ℝ A ▸ bound (y := 1) (by simp) (by simp) (by linarith) zero_le_one) (wide_under g (convex_box convex_zero (by positivity)) m)
  have zero {a : Deg H} {s} (m : s ∈ (g.under Y).wideSec 0) : s ∈ Y.wide.sec ↑(a - a) :=
    wideSec_mono (g.isPull.linear.map_zero.trans_le (by simp)) (wide_under g convex_zero m)
  have wσ : σ ∈ Y.wide.sec ↑(a + (3 : ℝ) • v - (a + v)) := wideSec_mono (bound (y := 2) (by module) (by norm_num) (by nlinarith) two_pos.le) (wide_under g (convex_box third.1 γ0.le) mσ)
  have wy : y ∈ Y.wide.sec ↑(a + v + (3 : ℝ) • v - (a + v)) := have k := Divisors.add_mem third.1 third.1
    wideSec_mono (by beta_reduce; rw [flat, ← add_smul]; exact bound (y := 3) (by simp) (by norm_num) (by linarith) three_pos.le)
      (wide_under g.forget k my)
  have sec : s ∈ T.base.all.sec ↑(a + v - a) := by
    have : 3 * (10 * n : ℝ)⁻¹ ≤ 1 := by grw [← n1]; norm_num
    exact sec_le _ (.trans (le_of_eq (congrArg π (by ext; dsimp [box]; ring))) (bound (y := 1) (q := (10 * n : ℝ)⁻¹ * c) (by simp) this (by grw [← mul_assoc, this]) zero_le_one))
      (g.mem mem)
  have most := le_rank L (c := g.forget.change) third o' (fun s m => sec_le _ (by
    beta_reduce; rw [flat, ← add_smul, ← add_smul]; exact bound (y := 3) (by simp) (by norm_num) (by linarith) three_pos.le) (g.forget.mem m))
    (fun s m => wideSec_mono (g.forget.isPull.linear.map_zero.trans_le (by simp)) (wide_under g.forget convex_zero m)) (fun s m => second s (sec_le _ (le_of_eq (by module)) m)) my wy
  have v0 : 0 ≤ v.1 := .trans (by rw [zero_smul, ← flat]; exact g.isPull.linear.map_zero.ge) (bound (p := 0) (q := 0) (y := 1) (one_smul ..).symm (by simp) (by linarith) zero_le_one)
  have ends : reach M a (a + (3 : ℝ) • v) 1 ≤ Mx.rk (L.limit.act a (a + v) Δ) := by
    have two : 0 ≤ (a + v + v - a).1 := (add_nonneg v0 v0).trans_eq (by push_cast; abel)
    grw [← one_mul (1 : Y.Ring), Model.reach_mul_le o.finite (Y.all.one two) (Y.all.one (v0.trans_eq (by push_cast; module))), ← equation two, ← inv,
      ← L.limit.mul (edge mΔ) (edge mΔ'), Mx.rk_mul_le_right]
  have product := Model.rk_frobenius (L.limit.act _ (a + v + (3 : ℝ) • v) y) (L.limit.act (a + v) (a + v) 1) (L.limit.act a _ Δ)
  rw [L.limit.mul (Y.wide.one_mem_sub _) wy, L.limit.mul (edge mΔ) (Y.wide.one_mem_sub _), mul_one, one_mul, L.limit.mul (edge mΔ) wy, rk_act_one, ← eq] at product
  have last : Mx.rk (L.limit.act a (a + v + (3 : ℝ) • v) (Δ * (σ * T.ring s * e))) ≤ reach (T.mod L) a (a + v) s := by
    have k := Y.wide.mul_mem_sub (T.ring_mem sec) wσ
    rw [add_right_comm, T.reach_mod L sec]
    grw [← L.limit.mul (Y.wide.mul_mem_sub (zero me) k) (edge mΔ), Mx.rk_mul_le_right, ← L.limit.mul (zero me) k, Mx.rk_mul_le_left,
      ← L.limit.mul (T.ring_mem sec) wσ, Mx.rk_mul_le_right]
  linarith only [last, product, ends, most, first 1 ((g.forget.under Y).all.one big.nonneg) isUnit_one,
    mul_le_mul_of_nonneg_left rank (Model.dim_nonneg (M := M) (a := a + v)), show dim M (a + v) * (2 / n) ≤ 2 * m / n by grw [size]; exact le_of_eq (by ring)]

structure Spreads (f : Under X X' π) (k : ℕ) (A : P → ℝ) (B : P' → ℝ) : Prop where
  le : π A ∈ Set.Icc 0 B
  out ⦃Y : X'.Over⦄ ⦃H⦄ ⦃M : Y.Mod H⦄ : X'.IsBig H → (∀ a, IsLat Y.C (M.obj a)) → AreUniformlyThick tripleUltrafilter.toFilter (fun _ => M) → ∃ (Y' : X'.Over) (M' : Y'.Mod H),
    Keeps (676 ^ 2 ^ k) M M' ∧ ∀ ⦃θ a V m r⦄ ⦃n : ℕ⦄, 0 < θ → 0 < n → θ • B ≤ V.1 → Loses M ((f.under Y).all.sec (θ • A)) a V m r →
      Loses M' (Y'.all.sec ((θ / (10 * n) ^ k : ℝ) • B)) a ((3 ^ k : ℝ)⁻¹ • V) m (2 ^ k * (r + 2 * m / n) - 2 * m / n)

omit [Divisors P] in
theorem smul_box (x : ℝ) : x • box A c = box (x • A) (x * c) := by ext; dsimp [box]; ring

theorem big_box (big : X.IsBig A) (c0 : 0 < c) : X.line.IsBig (box A c) := by
  refine ⟨convex_box big.1 c0.le, fun _ => add_nonneg (big.2 _) (by positivity), ?_⟩
  have := X.vol_line_max big.convex big.convex (neg_le_self c0.le)
  simp only [← add_smul, sub_add_cancel, one_smul, intervalIntegral.integral_const, sub_zero, sub_neg_eq_add, max_add_add_left] at this
  exact (mul_pos (by positivity) big.pos).trans_eq (this.symm.trans (congrArg _ (funext fun x => by
    rw [box, abs_eq_max_neg, mul_max_of_nonneg _ _ c0.le, max_comm, neg_mul, mul_neg])))

theorem keeps_mono {Y' : X'.Over} {M' : Y'.Mod H} {C C'} (k : Keeps C M M') (l : C ≤ C') : Keeps C' M M' :=
  { k with exact {h} am o e := k.exact am (fun a i => o a (i.of_le am.nef l)) (e.mono (sub_smul C' C h ▸ (Y.all.rich H).nef.smul_mem (sub_nonneg.2 l) am.nef)) }

theorem Spreads.refl (p : 0 ≤ A) : Spreads (.refl X) 0 A A := ⟨⟨p, le_rfl⟩, fun Y _ M big lat thick => ⟨Y, M,
  keeps_mono (C := 1) ⟨⟨lat, fun _ => rfl, id, thick, fun o p _ k => k.anti o.finite (by simpa using! (big.smul p).1), fun _ _ e => by simpa using e, fun _ => id⟩, fun _ => rfl⟩ (by simp),
  fun _ _ _ _ _ _ _ _ _ k => by simp only [pow_zero, div_one, inv_one, one_smul, one_mul, add_sub_cancel_right]; exact k⟩⟩

theorem Spreads.forget {π k B} {g : Under X.line X' π} (h : Spreads g k (box A c) B) (S : Coaction X') (gives : ∀ w f, S.Gives (g.change.hom (term X w f)) w)
    (big : X.IsBig A) (c0 : 0 < c) : Spreads g.forget (k + 1) A B := by
  refine ⟨⟨g.forget.isPull.linear.map_zero.ge.trans (g.forget.isPull.monotone big.nonneg),
    (g.isPull.monotone fun _ => le_add_of_nonneg_right (by positivity)).trans h.le.2⟩, fun Y H M large lat thick => ?_⟩
  obtain ⟨Y₁, M₁, k₁, first⟩ := S.exists_module g gives large (fun _ => Rk_ne_top Module.Finite.fg_top _) thick
  obtain ⟨Y₂, M₂, k₂, second⟩ := h.out large k₁.space k₁.thick
  refine ⟨Y₂, M₂, ⟨?_, fun l => (k₂.2 l).trans (k₁.2 l)⟩, fun θ a V m r n θ0 n0 le loses => ?_⟩
  · rw [pow_succ, pow_mul, sq]; exact (keeps_mono k₁ (le_self_pow₀ (by simp) (by simp))).1.trans k₂.1 (one_le_pow₀ (by simp))
  have n1 : (1 : ℝ) ≤ n := mod_cast n0
  replace first := first (big.smul θ0) (mul_pos θ0 c0) n0 (smul_box (A := A) θ ▸ (g.isPull.linear.map_smul ..).trans_le ((smul_le_smul_of_nonneg_left h.le.2 θ0.le).trans le)) loses
  rw [← smul_box, smul_smul] at first
  replace second := second (by positivity) n0 (by rw [mul_smul]; exact smul_le_smul' (by gcongr; linarith) le (by simp) (smul_nonneg θ0.le (h.le.1.trans h.le.2))) first
  rwa [show θ / (10 * n) ^ (k + 1) = (10 * n : ℝ)⁻¹ * θ / (10 * n) ^ k by ring, pow_succ, mul_inv (3 ^ k), mul_smul,
    show 2 ^ (k + 1) * (r + 2 * m / n) = 2 ^ k * (2 * r + 2 * m / n + 2 * m / n) by ring]

theorem spreads_three (big : X.IsBig A) {a b c : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) :
    Spreads (Under.refl X.line.line.line).forget.forget.forget 3 A (box (box (box A a) b) c) := by
  have two := big_box (big_box big a0) b0
  obtain ⟨⟨S₁, g₁⟩, ⟨S₂, g₂⟩, S₃, g₃⟩ := And.intro (exists_coaction X) (And.intro (exists_coaction X.line) (exists_coaction X.line.line))
  obtain ⟨⟨T₁, l₁⟩, T₂, l₂⟩ := And.intro S₁.exists_line S₂.exists_line
  obtain ⟨U, l⟩ := T₁.exists_line
  exact (((Spreads.refl (big_box two c0).nonneg).forget S₃ g₃ two c0).forget T₂ (fun w f => l₂ (g₂ w f)) (big_box big a0) b0).forget U (fun w f => l (l₁ (g₁ w f))) big a0

theorem exists_spread (d' l : ℕ) [NeZero d'] [NeZero l] : ∃ K ≥ (1 : ℝ), ∀ ⦃P P' : Type⦄ [Divisors P] [Divisors P'] ⦃d⦄ ⦃X : Summit.Model P d⦄ ⦃X' : Summit.Model P' d'⦄ ⦃π A B⦄
    ⦃f : Under X X' π⦄, Spreads f l A B →
    ∀ ⦃Y : X'.Over⦄ ⦃H⦄ ⦃h : Deg H⦄ ⦃D⦄ ⦃E : Y.Cx H⦄, X'.IsBig H → IsAmple (Y.all.rich H) h → (∀ Z ∈ D, 0 ≤ Z) → IsFine D (K • h) E → B ≤ h.1 →
    ∃ (Y' : X'.Over) (F : Y'.Cx H), IsFine D h F ∧ F.obj.chi = E.obj.chi ∧ size h F = size h E ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ r ≥ 0,
      (∀ s ∈ (f.under Y).all.sec (x • A), IsUnit s → loss h (x • h) (Y.all.of (x • h) s) E ≤ r) → ∀ R ≥ (1 : ℝ), h.1 ≤ R • B → ∀ n > (0 : ℕ), ∀ y ≥ 0,
        y * R * (10 * n) ^ l ≤ x → thinAt h y F ≤ K * (r + size h E / n) := by
  have d0 := d'.cast_nonneg (α := ℝ); have := cost_twist_constant_pos d' (d' + 1); have := slope_pos d'
  obtain ⟨C, C1, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧ 676 ^ 2 ^ l = C := ⟨_, one_le_pow₀ (by simp), rfl⟩
  have more := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 * (d' + 1)) C1
  obtain ⟨K, range, steep⟩ := exists_ge_ge (13 * (C * (2 * (d' + 1))) : ℝ) ((d' + 1) * (4 * 2 ^ l * cost d' (d' + 1) + slope d'))
  refine ⟨K, by linarith, fun P P' _ _ d X X' π A B f spreads Y H h D E big am pos fine low => ?_⟩
  have B0 := spreads.le.1.trans spreads.le.2
  obtain ⟨M, scales, lat, o, thick, -⟩ := IsFine.exists_module (h := (K / 13) • h) (D := D) (E := E) (by convert fine using 1; module) (am.smul (by linarith))
  replace o a (i : Dom (Y.all.rich H) (K • h) a) := o a i.congr
  obtain ⟨Y', M', keeps, main⟩ := spreads.out big lat (thick _)
  rw [hC] at keeps
  have wide := (am.smul (x := d' + 1) (by positivity)).smul two_pos
  have up {a} (i : Dom (Y.all.rich H) ((13 : ℝ) • C • (2 : ℝ) • (d' + 1 : ℝ) • h) a) : Dom (Y.all.rich H) (K • h) a :=
    .of_le (x := 13 * (C * (2 * (d' + 1)))) am.nef i.congr range
  obtain ⟨L⟩ := (keeps.exact wide (fun a i => o a (.of_le (x := C * (2 * (d' + 1))) am.nef i.congr (by linarith)))
    (ready scales (wide.smul (x := C) (by linarith)) (fine.of_subset @up) fun a i => o a (up i)).2).rounding (am.smul (by positivity))
      fun a _ => have := keeps.space a; Rk_ne_top Module.Finite.fg_top _
  obtain ⟨good, chi, same, -⟩ := keeps.fine scales am fine pos o L le_rfl (by linarith)
  refine ⟨Y', L.cx, good, funext chi, same, fun x ⟨x0, x1⟩ r r0 units R R1 high n n0 y y0 small => ?_⟩
  have n1 : (1 : ℝ) ≤ n := mod_cast n0
  have E0 := size_nonneg h E
  have tiny {z : ℝ} (i : z ≤ (10 * n) ^ l) : y * z ≤ x := small.trans' (by grw [i]; gcongr; exact le_mul_of_one_le_right y0 R1)
  have yn := tiny (z := n) (.trans (by linarith) (le_self_pow₀ (by linarith) (NeZero.ne l)))
  have y3 : 0 ≤ (3 ^ l)⁻¹ * x - y := sub_nonneg.2 ((le_inv_mul_iff₀' (by positivity)).2 (tiny (by gcongr; linarith)))
  refine (L.thinAt_le (r := 2 ^ l * (cost d' (d' + 1) * r + 2 * (cost d' (d' + 1) * size h E) / n)) am le_rfl y0 (by nlinarith only [yn, x1, n1, y0]) (by positivity) fun k i s mem unit => ?_).trans ?_
  · have k1 : (k : ℝ) ≤ d' := mod_cast Finset.mem_range_succ_iff.1 i
    have loses := main (a := k • h) (V := x • h) (r := cost d' (d' + 1) * r) (m := cost d' (d' + 1) * size h E) x0 n0 (smul_le_smul_of_nonneg_left low x0.le)
      fun t ⟨t0, t1⟩ => by
        have dom : Dom (Y.all.rich H) ((d' + 1 : ℝ) • h) (k • h + t • x • h) :=
          (Dom.of_abs (x := k + t * x) (y := d' + 1) am.nef (by rw [abs_of_nonneg (by positivity)]; nlinarith)).congr
        exact ⟨o _ (dom.of_le am.nef (by linarith)), dim_le_size scales am dom, fun s m u => (le_reach (by grw [loss_le_loss scales am dom, units s m u])).1⟩
    obtain ⟨o, -, loses⟩ := loses 0 (by simp)
    rw [zero_smul, add_zero] at o loses
    grw [loses s (Y'.sec_le (by grw [Submodule.coe_smul, high, smul_smul]; exact smul_le_smul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 small) B0) mem) unit,
      ← Model.reach_mul_le (b := k • h + y • h) (c := k • h + (3 ^ l : ℝ)⁻¹ • x • h) o.finite (by rwa [add_sub_cancel_left])
        (Y'.all.one ((smul_nonneg y3 (B0.trans low)).trans_eq (by push_cast; module))), one_mul, sub_le_self _ (by positivity)]
  grw [same, ← steep, show y ≤ 1 / n from (le_div_iff₀ (by positivity)).2 (yn.trans x1), mul_assoc _ (_ + _)]
  gcongr _ * ?_
  simp only [div_eq_mul_inv]; linarith only [show 0 ≤ (2 * 2 ^ l * cost d' (d' + 1) + slope d') * r by positivity]

end FormsAsCovers.Summit.Layers
