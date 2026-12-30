import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.KernelExchange
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.DeepPartSieve
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.LargeCuts

noncomputable section

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Thickness (Kept ext_of Thick isTriClass_thick)
open Filter Topology
open scoped ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (σ : Stability (𝔸.Mod R)) (Q : 𝔸.Mod R → Prop)
  (y w : Form 𝒜) (n : ℕ) (T : ℝ) (v : G) {κ θ c m : ℝ} {L X : 𝔸.Mod R}

structure Good (p q : G) (ψ : 𝔸.Mod R → ℝ) (β δ : ℝ) : Prop where
  faint : Faint σ Q ((K.form p ^ 2) ^ 6) ((K.form q ^ 2) ^ 6) (y ^ 2) (w ^ 2) ψ (5 * n) T δ
  nonneg : 0 ≤ β
  le (N : 𝔸.Mod R) : Q N → IsKilledByForm ((K.form p ^ 2) ^ 6) N ∧ IsKilledByForm ((K.form q ^ 2) ^ 6) N ∧ IsKilledByForm (w ^ 2) N → |ψ N| ≤ β * σ.mass N

structure Share (u : G) : Prop where
  nonneg : 0 ≤ K.ord u
  le : K.ord u ≤ K.ord v
  small : Small K.toAmple 12⁻¹ u

structure Flat (D : G → 𝔸.Mod R) (m c : ℝ) (X : 𝔸.Mod R) : Prop where
  self : Q X
  mem (u : G) : Q (D u)
  piece {u : G} : Share K v u → IsKilledByForm (K.form u) (D u) ∧ IsKilledByForm w (D u) ∧ σ.mass (D u) ≤ m
  split {p q : G} {ψ β δ} : Share K v p → Share K v q → p + q = v → Good K σ Q y w n T v v ψ β δ →
    |ψ (D v) - (ψ (D p) + ψ ((tw p).obj (D q)))| ≤ β * c + δ * (T * m)
  swap {p q : G} {ψ β δ} : Share K v p → Share K v q → K.ord (p + q) ≤ K.ord v → Good K σ Q y w n T p q ψ β δ →
    |ψ ((tw q).obj (D p)) - ψ (D p) - (ψ ((tw p).obj (D q)) - ψ (D q))| ≤ β * c + δ * (T * m)
  test {ψ a} : Adds Q ψ → 0 ≤ a → (∀ N, Q N → IsKilledByForm y N → |ψ N| ≤ a * σ.mass N) → |ψ X - ψ (D v)| ≤ a * m

variable {K σ Q y w n T v}

theorem isSum_flat (kept : Kept σ Q) {Λ : ℝ} (pos : 0 ≤ Λ) : IsSum fun m c X => ∃ D, Flat K σ Q y w n T v D (Λ * m) (Λ * c) X where
  zero {m c X} z pm pc := by
    refine ⟨fun _ => X, kept.zero z, fun _ => kept.zero z, fun _ => ⟨.zero z, .zero z, by rw [σ.mass_zero z]; positivity⟩, fun _ _ _ g => ?_, fun _ _ _ g => ?_,
      fun _ _ _ => by rw [sub_self, abs_zero]; positivity⟩
    all_goals
      have := g.nonneg; have := g.faint.nonneg; have := g.faint.one_le
      simp only [g.faint.add.zero kept z, g.faint.add.zero kept ((tw _).map_isZero z), add_zero, sub_zero, abs_zero]; positivity
  ext {a a' c c' m d X Y Z} t := fun ⟨D, x⟩ ⟨E, z⟩ lm lc => by
    have sum {ψ} (add : Adds Q ψ) (u) := add (.biprod ..) (x.mem u) (z.mem u)
    have sum' {ψ} (add : Adds Q ψ) (g u) := add ((IsExt.biprod ..).map (tw g)) (kept.twist _ (x.mem u)) (kept.twist _ (z.mem u))
    refine ⟨fun u => D u ⊞ E u, kept.ext₂ t x.self z.self, fun u => kept.ext₂ (.biprod ..) (x.mem u) (z.mem u),
      fun s => ⟨(x.piece s).1.biprod (z.piece s).1, (x.piece s).2.1.biprod (z.piece s).2.1, by grw [σ.mass_biprod, (x.piece s).2.2, (z.piece s).2.2, ← mul_add, lm]⟩,
      fun p q e g => ?_, fun p q e g => ?_, fun add pa le => ?_⟩
    · have := g.nonneg; have := g.faint.nonneg; have := g.faint.one_le
      simp only [sum g.faint.add, sum' g.faint.add]; grw [← lm, ← lc]
      convert (abs_add_le ..).trans (add_le_add (x.split p q e g) (z.split p q e g)) using 1 <;> ring_nf
    · have := g.nonneg; have := g.faint.nonneg; have := g.faint.one_le
      simp only [sum g.faint.add, sum' g.faint.add]; grw [← lm, ← lc]
      convert (abs_add_le ..).trans (add_le_add (x.swap p q e g) (z.swap p q e g)) using 1 <;> ring_nf
    · grw [add t x.self z.self, sum add, add_sub_add_comm, abs_add_le, x.test add pa le, z.test add pa le, ← mul_add, ← mul_add, lm]

def layerCostConst (κ : ℝ) : ℝ := 3 * (16 * κ ^ 2 + 2 * (2 * κ + 1) ^ 2 * (nearCostConst₂ κ + 2 * liftSwapCostConst κ))

theorem cost_liftKernel_liftSwap_layer_consts_pos (p : 0 < κ) : 0 < nearCostConst₂ κ ∧ 0 < liftSwapCostConst κ ∧ 0 < layerCostConst κ := by
  have := margin_pos; unfold layerCostConst liftSwapCostConst nearCostConst₂; refine ⟨?_, ?_, ?_⟩ <;> positivity

theorem Share.dvd {u} (h : Share K v u) : K.form u ∣ K.form v := ⟨_, (K.form_sub h.nonneg h.le).symm⟩

theorem Usual.flat (U : Usual K.toAmple σ κ) (kept : Kept σ Q) (cuts : Sieves K.toAmple σ Q ((K.form v ^ 2) ^ 6) y w n) (whole : Share K v v)
    (l : Lifts σ (K.form v) (θ + π / 4) c L) (narrow : σ.Between θ (θ + π / 4) L) (dead : IsKilledByForm (K.form v) L) (mem : Q L) :
    ∃ D, Flat K σ Q y w n T v D (layerCostConst κ * σ.mass L) (layerCostConst κ * c) L := by
  have one := U.one_le; have pL := σ.mass_nonneg L
  obtain ⟨p₁, p₂, p₃⟩ := cost_liftKernel_liftSwap_layer_consts_pos (one_pos.trans_le one)
  wlog lc : c ≤ σ.mass L generalizing c
  · exact (isSum_flat kept p₃.le).mono (this (lifts_self dead) le_rfl) le_rfl (le_of_not_ge lc)
  have pc : 0 ≤ c := by obtain ⟨_, _, _, _, _, _, _, -, -, -, -, l⟩ := l; exact (σ.mass_nonneg _).trans l
  have sq : κ * σ.mass L ≤ κ * (κ * σ.mass L) := le_mul_of_one_le_left (by positivity) one
  have two (x : Form 𝒜) : x ∣ x ^ 2 := dvd_pow_self _ (by simp)
  have six (x : Form 𝒜) : x ∣ x ^ 6 := dvd_pow_self _ (by simp)
  have (u : G) : ∃ D, Q D ∧ (Share K v u → ∃ k : Kernel σ θ (θ + π / 2) (K.form u) L, σ.mass k.A ≤ 2 * κ * σ.mass L ∧
      Sifted σ Q (K.form u) (K.form u) y w n (2 * σ.mass k.A) D k.A ∧ IsKilledByForm (K.form u) D ∧ IsKilledByForm w D) := by
    by_cases s : Share K v u
    · obtain ⟨k⟩ := Kernel.nonempty (y := K.form u) (a := θ + π / 2) narrow (U.gentle s.small.mono).lowers
      obtain ⟨D, h, -, d⟩ := cuts (p := K.form u) (q := K.form u) (θ := θ) s.small.mono s.small.mono (s.dvd.trans ((two _).trans (six _)))
        ⟨k.kept kept mem, k.dead, k.dead, k.sub.mono⟩
      exact ⟨D, (h.mem kept).1, fun _ => ⟨k, k.mass.trans (U.mass_res (p := K.form u) s.small.mono L), h, d⟩⟩
    · exact ⟨L, mem, (s.elim ·)⟩
  choose D qD all using this
  obtain ⟨kv, mv, sv, -⟩ := all v whole
  obtain ⟨iso⟩ := kv.tj.isExt.nonempty_iso₁₂ (kv.rest (z := 1) (fun _ N a => a.mono.of_iso (twZero N rfl).symm) (dead.mono (by simp))).isZero
  have core {p q ψ β δ X Y X' Y' e i j a a'} (g : Good K σ Q y w n T p q ψ β δ) (sp : Share K v p) (sq : Share K v q) (h : Close X Y σ (e * c) Q)
      (s : Sifted σ Q ((K.form p ^ 2) ^ 6) ((K.form q ^ 2) ^ 6) (y ^ 2) (w ^ 2) i a X' X) (s' : Sifted σ Q ((K.form p ^ 2) ^ 6) ((K.form q ^ 2) ^ 6) (y ^ 2) (w ^ 2) j a' Y' Y)
      (hx : IsKilledByForm (K.form p ^ 2) X ∧ IsKilledByForm (K.form q ^ 2) X ∧ σ.Between (θ - π) (θ + π) X) (hy : IsKilledByForm (K.form p ^ 2) Y ∧ IsKilledByForm (K.form q ^ 2) Y ∧ σ.Between (θ - π) (θ + π) Y)
      (le : e ≤ nearCostConst₂ κ + 2 * liftSwapCostConst κ) (ln : i + j ≤ 3 * n) (la : a + a' ≤ 16 * κ ^ 2 * σ.mass L) :
      |ψ X' - ψ Y'| ≤ β * (layerCostConst κ * c) + δ * (T * (layerCostConst κ * σ.mass L)) := by
    have := g.nonneg; have := g.faint.nonneg; have := g.faint.one_le
    refine (h.sieve U kept (fun _ _ _ _ a b c d => (cuts a b c d).imp fun _ ⟨s, a, b, d⟩ => ⟨s.mono dvd_rfl dvd_rfl (two _) (two _), a, b, d.pow 2⟩)
      (sp.small.pow (p := K.form p) 2) (sq.small.pow (p := K.form q) 2) (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd sp.dvd _) _)
      hx hy s s' ln g.faint g.nonneg g.le).trans (add_le_add ?_ ?_)
    · grw [le, layerCostConst]; gcongr β * ?_
      linarith [show 0 ≤ κ ^ 2 * c by positivity, show 0 ≤ (2 * κ + 1) ^ 2 * (nearCostConst₂ κ + 2 * liftSwapCostConst κ) * c by positivity]
    · grw [le, la, lc, layerCostConst]; apply le_of_eq; ring
  have big : 2 * (2 * κ * σ.mass L) ≤ layerCostConst κ * σ.mass L := by
    rw [layerCostConst]; linarith [show 0 ≤ κ ^ 2 * σ.mass L by positivity, show 0 ≤ (2 * κ + 1) ^ 2 * (nearCostConst₂ κ + 2 * liftSwapCostConst κ) * σ.mass L by positivity]
  refine ⟨D, mem, qD, fun s => ?_, fun {p q ψ β δ} sp sq e g => ?_, fun {p q ψ β δ} sp sq e g => ?_, fun add pa le => ?_⟩
  · obtain ⟨k, m, s, d, d'⟩ := all _ s
    exact ⟨d, d', by grw [s.mass_le, m, big]⟩
  · obtain ⟨kp, mp, hp, -⟩ := all _ sp
    obtain ⟨kq, mq, hq, -⟩ := all _ sq
    have mul : K.form v = K.form q * K.form p := by rw [← K.form_add sq.nonneg sp.nonneg, add_comm, e]
    have s := U.gentle sp.small.mono
    have up {u i a X Y} (s : Share K v u) (h : Sifted σ Q (K.form u) (K.form u) y w i a X Y) :=
      h.mono (s.dvd.trans ((two _).trans (six _))) (s.dvd.trans ((two _).trans (six _))) (two _) (two _)
    obtain ⟨E, t, m⟩ := kq.split U narrow kp (mul ▸ l) (mul ▸ dead) sq.small.mono sp.small.mono
    obtain ⟨I, t', h⟩ := (up sp hp).ext₃ kept (kp.tj.isExt.iso₂ iso.symm) (up whole sv)
    have d := (kp.rest (z := K.form q) (U.gentle sq.small.mono).lowers (by rwa [mul_comm, ← mul])).mono (sq.dvd.trans (two _))
    have d' := (kq.dead.twist p).mono (sq.dvd.trans (two _))
    rw [g.faint.add t' (qD p) (h.mem kept).1, add_sub_add_left_eq_sub]
    exact core g whole whole (.of kept t (kept.ext₃ t (h.mem kept).2 (kept.twist _ (hq.mem kept).2)) m) h
      (up sq (hq.map (tw p).obj (·.map _) s.nonneg s.mass fun _ x a b => ⟨kept.twist _ x, a.twist _, b.twist _, (·.twist _), (·.twist _)⟩))
      ⟨d, d, kp.image.mono⟩ ⟨d', d', (s.lowers kq.sub.above).mono, (s.raises kq.sub.below).mono⟩ (by linarith) (by omega) (by grw [mq]; linarith [show 0 ≤ κ * σ.mass L by positivity])
  · obtain ⟨kp, mp, hp, -⟩ := all _ sp
    obtain ⟨kq, mq, hq, -⟩ := all _ sq
    have mul := (K.form_sub (by rw [map_add]; exact add_nonneg sp.nonneg sq.nonneg) e).symm
    have cone (p q) : ψ ((tw q).obj (D p)) - ψ (D p) = ψ (res (K.form q) (D p)) :=
      sub_eq_of_eq_add' (g.faint.add (ext_res (K.form q) _) (qD p) (kept_res kept (qD p) _))
    have wide {u N} (s : Share K v u) (b : σ.Between θ (θ + π / 2) N) : σ.Between (θ - π) (θ + π) (res (K.form u) N) :=
      have s := U.gentle s.small.mono
      ⟨(ext_res ..).rot.above₂ (s.lowers b.above).mono (b.above.shift 1), (ext_res ..).below₃ b.below (s.raises b.below).mono⟩
    rw [cone, cone]
    exact core g sp sq (Kernel.swap U narrow kept mem (mul ▸ l) (mul ▸ dead) (whole.small.sub (sp.small.add sq.small le_rfl)) (K.form_add sp.nonneg sq.nonneg) sp.small.mono sq.small.mono kp kq)
      (hp.map (res (K.form q)) (ext_of _) (by positivity) (U.mass_res (p := K.form q) sq.small.mono)
        fun _ x a _ => ⟨kept_res kept x _, (a.cone _).pow 6, (IsKilledByForm.self ..).pow 6, (·.cone _), (·.cone _)⟩)
      (hq.map (res (K.form p)) (ext_of _) (by positivity) (U.mass_res (p := K.form p) sp.small.mono)
        fun _ x a _ => ⟨kept_res kept x _, (IsKilledByForm.self ..).pow 6, (a.cone _).pow 6, (·.cone _), (·.cone _)⟩)
      ⟨kp.dead.cone _, .self .., wide sq kp.sub⟩ ⟨.self .., kq.dead.cone _, wide sp kq.sub⟩ (by linarith) (by omega) (by grw [mp, mq]; linarith)
  · grw [add.iso kept iso (sv.mem kept).2, sv.abs_sub_le kept add pa le, mv, big]

theorem eventually_layers (r n₀ : ℕ) [NeZero r] (pκ : 0 ≤ κ) {ε : ℝ} (pε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B]
    [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} {K : Cox 𝔸 P} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
    {σ : Stability (𝔸.Mod R)} {Q F v}, RegularFrom 𝔸 n₀ → Usual K.toAmple σ κ → Kept σ Q → IsSum F → Small K.toAmple (j : ℝ)⁻¹ v → Concave K.toAmple (K.form v) →
    (∀ X, Q X → Nil (K.form v) X.obj) → (∀ θ c L, Lifts σ (K.form v) (θ + π / 4) c L → σ.Between θ (θ + π / 4) L → IsKilledByForm (K.form v) L → Q L → F (σ.mass L) c L) →
    ∀ X, Q X → F (4 * σ.mass X) (ε * σ.mass X + j * σ.mass (res (K.form v) X)) X := by
  obtain ⟨A, pA, lip⟩ := Near.exists_proj_res_le r n₀ pκ
  obtain ⟨k, lk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop (π / 4)).eventually_le_const (u := ε / 48) (by positivity)).exists
  have lim := tendsto_const_div_atTop_nhds_zero_nat A
  have := Near.imageCostMassFactor_pos
  filter_upwards [eventually_gt_atTop 0, lim.eventually_le_const (u := π / 4 / 2 ^ k) (by positivity),
    (lim.const_mul (400 * (2 * Near.imageCostMassFactor + 1) ^ k)).eventually_le_const (u := ε / 2) (by simpa),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (400 * (2 * Near.imageCostMassFactor + 1) ^ k)] with j pj l₁ l₂ l₃
  intro G B S _ _ _ _ _ 𝒜 _ 𝔸 _ P K R _ _ _ σ Q F v reg U kept f small concave nil layer X x
  have one := small.mono (Nat.cast_inv_le_one j)
  have tiny : Tiny (K.form v) σ (A / j) := ⟨by positivity, (U.gentle one).raises, (U.gentle one).lowers, by
    have s := (small.smul (c := j) (b := j) (by simp)).mono mul_inv_le_one
    have := lip (K := K) (reg := reg) (g := (j : ℝ) • v) U.comp ⟨⟨_, s.1, by simp [Cox.sheaves]⟩, _, s.2, by simp [Cox.sheaves]⟩ pj
    rwa [inv_smul_smul₀ (by positivity)] at this⟩
  have on : OnSlices (K.form v) σ (A / j) (24 * (π / 4 / 2 ^ k)) (π / 4 / 2 ^ k) 5 F Q := fun θ X b x =>
    f.mono (f.layers kept (concave.lowers U.mild) ⟨by positivity, tiny.raises, tiny.lowers, fun φ N => (tiny.proj φ N).trans (mul_le_mul_of_nonneg_right l₁ (by simp))⟩
      (div_le_self (by positivity) (one_le_pow₀ one_le_two)) (layer θ) b (nil_iff.1 (nil X x)).choose_spec x) le_rfl (by linarith [mul_nonneg tiny.nonneg (σ.mass_nonneg X)])
  refine f.mono ((on.double K.toAmple k f tiny kept U.mild ⟨one.nef, one.neg.nef⟩ (by simp) (by positivity) le_rfl).all f tiny kept (by positivity) x) le_rfl ?_
  linarith [mul_le_mul_of_nonneg_right lk (σ.mass_nonneg X), mul_le_mul_of_nonneg_right l₂ (σ.mass_nonneg X), mul_le_mul_of_nonneg_right l₃ (σ.mass_nonneg (res (K.form v) X))]

end FormsAsCovers.Infinity.True.Layers
