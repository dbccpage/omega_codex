import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FixedAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RayRows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Seeds PartialClassEmbedding Pairing
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal NNReal

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H : P → ℝ} {l : Filter I} {t : ℝ}
local notation "𝔤" => ParametrisedFamilies.gauge _

structure Spot (𝓓 : Deep B H l) (K o : ℕ) (δ : ℝ) where
  (s S : P → ℝ)
  c : I → P → ℝ
  slow : IsConvex s ∧ IsConvex ((K : ℝ) • H - s)
  base (i) : c i ∈ B.cone ∧ (K : ℝ) • (𝓓.E i).1 - c i ∈ B.cone ∧ c i ≤ (K : ℝ) • (𝓓.E i).1
  convex : IsConvex S
  slack : B.cone
  le : (o - δ) • H + s ≤ S + slack ∧ S ≤ (o + K + 1 : ℝ) • H ∧ s ≤ (K : ℝ) • H

def Spot.degrees {𝓓 : Deep B H l} {K o δ} (x : Spot 𝓓 K o δ) (t : ℝ) : Set (P → ℝ) := .Icc (t • x.S + X.first) (t • ((o + δ) • H + x.s + x.slack))

theorem Spot.dom {𝓓 : Deep B H l} {K o δ i} (x : Spot 𝓓 K o δ) {c : Deg (𝓓.h i)} (eq : c.1 = x.s + x.c i) :
    Ahead (X.self.all.rich (𝓓.h i)) K c :=
  ⟨(IsConvex.add x.slow.1 (B.convex (x.base i).1)).congr fun p => (congrFun eq p).symm,
    (IsConvex.add x.slow.2 (B.convex (x.base i).2.1)).congr fun p => by change _ = K • (𝓓.h i).1 p - c.1 p; simp [eq, 𝓓.eq]; ring⟩

structure IsThickenedLattice {h : (convex P).Convex} {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] (ρ : X.self.all.Alg h →+* Module.End R V)
    (T : PartialClassEmbedding.Test (X.self.all.axes h))
    (b K o : ℕ) (M : Deg h → Submodule R V) (e : ℝ≥0) (ℓ : ℕ → ℝ≥0) (a : ℝ) : Prop where
  has : ∃ (E : (X.self.all.axes h).Mod R) (f : _), Rounds (ρ := ρ) b M e E f ∧ Infinity.Thickness.Thick T.ξ E ∧ |PartialClassEmbedding.value T.t E - a| ≤ e ∧
    ∀ ⦃c⦄, Ahead (X.self.all.rich h) K c → ∃ x ≤ e, IsInner ρ M x f ((o + K + 1) • (convex P).polar h) (o • (convex P).polar h + c)
  size : ∀ n ≤ b, 𝔤 (M (n • (convex P).polar h)) ⊥ ≤ ↑(ℓ n + e) ∧ ℓ n ≤ 𝔤 (M (n • (convex P).polar h)) ⊥ + e

theorem row_finite {h : (convex P).Convex} {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {ρ : _ →+* Module.End R V} {M e a}
    {E : (X.self.all.axes h).Mod R} {f} (i : IsAmbient (X.self.all.axes h) ρ) (k : LatticeTranslates.Row (ρ := ρ) (E := E) M e f a) : 𝔤 (M a) ⊥ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, Axes.Large.cohomologyLength_ne_top₂ E.2 a 0⟩) <| (i.gauge_bot _).ge.trans
    ((Gauge.triangle ..).trans (add_le_add k.ge ((gauge_rng f).trans_le (Axes.Large.hrank_le_src ..))))

theorem gauge_swap {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {U M : Submodule R V} {y z : ℝ≥0} (l : 𝔤 U M ≤ y) (fin : 𝔤 M ⊥ ≠ ∞)
    (k : 𝔤 M ⊥ ≤ 𝔤 U ⊥ + z) : 𝔤 M U ≤ ↑(y + z) :=
  ENNReal.le_of_add_le_add_right (a := 𝔤 U ⊥) (ne_top_of_le_ne_top (by finiteness) ((Gauge.triangle _ U M ⊥).trans (add_le_add l le_rfl))) <| by
    grw [Gauge.swap _ bot_le bot_le, l, k]; push_cast; exact le_of_eq (by ring)

abbrev family (𝓓 : Deep B H l) (Z : ∀ i, (P → ℝ) → (𝓓.A i).Sub) (F : I → P → ℝ) (a : ℝ × ℝ) (i) := Z i (F i + (a.1 • H + a.2 • (𝓓.E i).1))

def IsPreservedAnnihilator (𝓓 : Deep B H l) (Z : Bool → ∀ i, (P → ℝ) → (𝓓.A i).Sub) (u : P → ℝ) (z : I → P → ℝ) : Prop :=
  (∀ i, (𝓓.E i).1 - z i ∈ B.cone ∧ z i ≤ 𝓓.E i ∧ ∀ j D, Z true i (D - z i) ≤ Z j i D) ∨
    ∃ F : B.cone, 0 ≤ F.1 ∧ ∀ i, u ≤ z i + F ∧ ∀ j D, IsConvex (D - (2 * d : ℝ) • H) → Z true i (D - u) ≤ Z j i D

set_option maxHeartbeats 1600000 in
variable (d) in
theorem eventually_spots [NeZero d] : ∀ᶠ o : ℕ in atTop, ∀ K b : ℕ, ∃ C : ℕ, b ≤ C ∧ ∀ {P I : Type} [Divisors P] [Countable I] {X : Summit.Model P d} {B : Diagonal.Base X} {H ω}
    {m : ℝ} {δ η : ℝ≥0}, IsConvex H → IsLarge H → 0 ≤ m → Tendsto ω (𝓝 0) (𝓝 0) → 0 < δ → 6 * d * δ ≤ 1 → 0 < η →
    ∀ u, IsConvex (H - u) → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {wide β F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ₀ > (0 : ℝ≥0), ∃ e ≥ (0 : ℝ), ∀ ζ > 0, ∃ ν > 0, ∀ᶠ t in atTop,
    ∀ (f : ScaledKernel κ t) {l : Filter I} (𝓓 : Deep B H l) {J ι : Type} [Fintype J] [Fintype ι] (Z : Bool → ∀ i, (P → ℝ) → (𝓓.A i).Sub) (x : ι → Spot 𝓓 K o δ) (z : J → I → P → ℝ),
    (∀ i, 0 ≤ (𝓓.E i).1) → (∀ k, IsPreservedAnnihilator 𝓓 Z u (z k)) →
    (∀ j i ⦃D D'⦄, ∀ s ∈ secs X (D' - D), Z j i D ≤ (Z j i D').comap ((𝓓.A i).y (raise s))) →
    (∀ j, ∀ F ∈ insert 0 (Set.range fun k i => (o : ℝ) • (𝓓.E i).1 + (x k).c i), 𝓓.Rows wide C m ω (family 𝓓 (Z j) F)) →
    ∃ (O : Set Site) (r : I → κ.S.Rule), O.Countable ∧ O ⊆ .range odd ∧ (∀ i, (r i).RuleLiesOnSites O ∧ κ.C.Slight ζ (r i).B) ∧ ∀ᶠ i in l, ∀ ⦃q : κ.S.Rule⦄, q.RuleLiesOnSites (.range odd \ O) →
      κ.C.Slight ν q.B → ∀ (on : (q * r i).RuleLiesOnSites (.range odd)) (T : PartialClassEmbedding.Test (X.self.all.axes (𝓓.h i))), T.IsPlain → ∀ m', ∃ (n : ℕ) (ρ : ℕ → ℝ≥0) (g : ℕ → β),
      letI μ := ∑ k ∈ .range n, ρ k
      μ ∈ Set.Icc μ₀ μ₀⁻¹ ∧ ∀ j ⦃ℓ a⦄, (𝓓.A i).TranslatesApproximateTest T H β C δ m' η (Z j i 0) ℓ a → (∀ n ≤ C, 𝔤 (Z j i ((n + δ : ℝ) • (𝓓.h i).1)) ⊥ ≤ ℓ n + η ∧ δ * ℓ n ≤ η) →
        letI M := f.rows (𝓓.A i) (q * r i) (𝓓.h i) (e • H + (t * δ) • (𝓓.h i).1) (Z j i 0)
        IsThickenedLattice ((f.action on).exact _ 1).hom T b K o M (C * (μ * η)) (μ * ℓ ·) (∑ k ∈ .range n, ρ k * a (g k)) ∧
        (∀ (k : Option ι) (y : Option J), letI top := (o + K + 1) • (convex P).polar (𝓓.h i); letI F := k.elim 0 fun k => (o : ℝ) • (𝓓.E i).1 + (x k).c i
          𝔤 (f.rows (𝓓.A i) (q * r i) (𝓓.h i) (e • H + (t * δ) • (𝓓.h i).1 - t • (F + y.elim 0 (z · i))) (Z (y.isSome || j) i F) top) (M top) ≤ ↑(C * (μ * η))) ∧
        ∀ k (c : Deg (𝓓.h i)), c.1 = (x k).s + (x k).c i → ∀ D ∈ (x k).degrees t, letI U := f.row (𝓓.A i) (q * r i) D (Z j i ((o : ℝ) • (𝓓.E i).1 + (x k).c i))
          𝔤 U (M (o • (convex P).polar _ + c)) ≤ ↑(C * (μ * η)) ∧ 𝔤 (M (o • (convex P).polar _ + c)) U ≤ ↑(C * (μ * η)) := by
  classical
  filter_upwards [eventually_inner d, eventually_ge_atTop 1, eventually_ge_atTop (2 * d)] with o inner late later K b
  obtain ⟨A, far, inner⟩ := inner K
  obtain ⟨N, long, fixed⟩ := exists_fixed d (A + b)
  obtain ⟨C, l₁, l₂⟩ := ((eventually_ge_atTop (N + 2)).and (eventually_ge_atTop ((d + 1 + A) * N + (N + (1 + N) * (6 * d) + A * N)))).exists
  refine ⟨C, by omega, fun {P I _ _ X B H ω m δ η} cv large zm lim pδ small pos killer drop => ?_⟩
  have δ0 := NNReal.coe_pos.2 pδ; have H0 := large.nonneg
  have δ1 : δ ≤ 1 := (le_mul_of_one_le_left' (mod_cast by have := NeZero.pos d; omega)).trans small
  have δ1' : (δ : ℝ) ≤ 1 := δ1
  obtain ⟨𝓣, valid, fixed⟩ := fixed (I := I) (B := B) (τ := C) cv large zm lim δ0 (by rify at l₁; linarith) pos killer drop
  refine ⟨𝓣, valid, fun {wide β F₀} κ cell trades => ?_⟩
  obtain ⟨μ₀, pμ, e, e0, fixed⟩ := fixed κ cell trades
  refine ⟨μ₀, pμ, e, e0, fun ζ pζ => (fixed ζ pζ).imp fun ν => .imp_right fun fixed => ?_⟩
  filter_upwards [fixed, eventually_ge_atTop 0, (tendsto_id.atTop_mul_const δ0).eventually_ge_atTop e] with t fixed t0 (narrow : e ≤ t * δ) f l 𝓓 J ι _ _ Z x z E0 kills keeps rows
  let F (k : Option ι) : I → P → ℝ := k.elim 0 fun k i => (o : ℝ) • (𝓓.E i).1 + (x k).c i
  let 𝓩 := Finset.univ.image fun p : Bool × Option ι => family 𝓓 (Z p.1) (F p.2)
  let row (p : Bool × Option ι) : 𝓩 := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  let c (p : Bool × ι) : Corner 𝓓 𝓩 ((o + K + 1 : ℕ) + δ) :=
    { Z := row (p.1, .none), Y := row (p.1, some p.2), S := (x p.2).S, convex := (x p.2).convex
      F i := ⟨_, add_mem (B.cone.smul_mem (show (0 : ℝ) ≤ o - δ by linarith [show (1 : ℝ) ≤ o from mod_cast late]) (𝓓.E i).2) ((x p.2).base i).1⟩
      G i := ⟨_, add_mem (B.cone.smul_mem (show (0 : ℝ) ≤ 1 + δ by positivity) (𝓓.E i).2) ((x p.2).base i).2.1⟩
      low := ⟨(x p.2).le.2.1.trans (smul_le_smul_of_nonneg_right (by simp) H0), fun i => add_nonneg (smul_nonneg (by positivity) (E0 i)) (sub_nonneg.2 ((x p.2).base i).2.2)⟩
      feeds a m := .of_forall fun i s k => keeps p.1 i s (sections_mono₂ (fun q => by simp [F]; linarith [mul_nonneg m.1.le (E0 i q)]) (B.le _ k)) }
  have takes p : (c p).Takes := fun E => (𝓓.deep.eventually (B.eventually_le E δ0)).mono fun i le s k =>
    keeps p.1 i s (sections_mono₂ (fun q => by have := le q; simp [c, F] at this ⊢; linarith) (B.le _ k))
  let Based y := ∀ i, (𝓓.E i).1 - z y i ∈ B.cone ∧ z y i ≤ 𝓓.E i ∧ ∀ j D, Z true i (D - z y i) ≤ Z j i D
  choose extra nonneg slow using fun y : {y // ¬Based y} => (kills y).resolve_left y.2
  let G (k : Option ι) (y : Option (Subtype Based)) i := (δ : ℝ) • (𝓓.E i).1 + ((o + K : ℝ) • (𝓓.E i).1 - F k i) + ((𝓓.E i).1 - y.elim 0 (z ·.1 i))
  have good k y i : G k y i ∈ B.cone ⊓ .positive ℝ (P → ℝ) := by
    have base : (𝓓.E i).1 ∈ B.cone ⊓ .positive ℝ (P → ℝ) := ⟨(𝓓.E i).2, E0 i⟩
    refine add_mem (add_mem (PointedCone.smul_mem _ δ0.le base) ?_) (y.rec (by simpa using base) fun y => ⟨(y.2 i).1, sub_nonneg.2 (y.2 i).2.1⟩)
    obtain _ | k := k
    · simpa [F] using PointedCone.smul_mem _ (show (0 : ℝ) ≤ o + K by positivity) base
    rw [show (o + K : ℝ) • (𝓓.E i).1 - F (some k) i = (K : ℝ) • (𝓓.E i).1 - (x k).c i by dsimp [F]; module]
    exact ⟨((x k).base i).2.1, sub_nonneg.2 ((x k).base i).2.2⟩
  let c₀ (p : Bool × Option ι × Option (Subtype Based)) : Corner 𝓓 𝓩 ((o + K + 1 : ℕ) + δ) :=
    { Z := row (p.1, .none), Y := row (p.2.2.isSome || p.1, p.2.1), S := 0, convex := convex_zero, F := 0, G i := ⟨_, (good p.2.1 p.2.2 i).1⟩
      low := ⟨smul_nonneg (by positivity) H0, fun i => (good _ _ i).2⟩
      feeds a m := .of_forall fun i s k v mem => by
        have last : ∀ D, Z (p.2.2.isSome || p.1) i (D - p.2.2.elim 0 (z ·.1 i)) ≤ Z p.1 i D := p.2.2.rec (by simp) fun y => (y.2 i).2.2 p.1
        exact last _ (keeps _ i s (sections_mono₂ (fun q => by simp [G, show F .none = 0 from rfl]; linarith [mul_nonneg m.1.le (E0 i q)]) (B.le _ k)) mem) }
  let c₁ (p : Option ι × {y // ¬Based y}) : Corner 𝓓 𝓩 ((o + K + 1 : ℕ) + δ) :=
    { Z := row (true, .none), Y := row (true, p.1), S := 0, convex := convex_zero, F := 0, G i := ⟨_, add_mem (good p.1 .none i).1 (extra p.2).2⟩
      low := ⟨smul_nonneg (by positivity) H0, fun i => add_nonneg (good _ _ i).2 (nonneg _)⟩
      feeds a m := (𝓓.deep.eventually (B.eventually_le (extra p.2) m.1)).mono fun i le s k =>
        keeps true i s (sections_mono₂ (fun q => by have := le q; simp [G, show F .none = 0 from rfl] at this ⊢; linarith) (B.le _ k)) }
  refine (fixed f 𝓓 (k := fun _ => o + K + 1) (Sum.elim c (Sum.elim c₀ c₁)) (fun _ => by omega)
    (Finset.forall_mem_image.2 fun p _ => rows _ _ (p.2.rec (.inl rfl) (.inr ⟨·, rfl⟩)))).imp fun O => .imp fun r => .imp_right <| .imp_right <| .imp_right fun fixed => ?_
  filter_upwards [fixed, eventually_all.2 fun k => 𝓓.deep.eventually (B.eventually_le (x k).slack δ0)] with i fixed slack q aside slight on T plain m'
  refine (fixed aside slight on T plain m').imp fun n => .imp fun ρ => .imp fun g => .imp_right fun fixed j ℓ a calm size => ?_
  generalize ∑ k ∈ .range n, ρ k = μ at fixed
  have first : (row (j, .none)).1 0 i = Z j i 0 := by simp [row, F, family]
  obtain ⟨⟨E, v, rounds, thick, test⟩, len, sunk, corners⟩ := fixed (row (j, .none)) (by rw [first]; exact calm_mono_constants calm (by omega)) fun n l => by
    simpa [row, F, family, 𝓓.eq] using (size n (by omega)).1
  rw [first] at rounds len sunk corners
  replace inner {c} := inner ⟨X.self.all.rich (𝓓.h i), ⟨(𝓓.A i).R⟩⟩ (c := c) (rounds.mono (Nat.le_add_right ..) le_rfl)
    ((IsAction.keeps _).2 fun _ _ _ m => f.lattice on _ _ _ _ (fn_mem m))
  have more : N * (μ * η) ≤ C * (μ * η) := by gcongr; omega
  refine ⟨⟨⟨E, v, rounds.mono (Nat.le_add_left ..) more, thick, test.trans more, fun c dom => ⟨_, by rw [← mul_assoc]; gcongr; norm_cast; omega, inner dom⟩⟩,
    fun n l => (len n (by omega)).imp (·.trans (ENNReal.coe_le_coe.2 (add_le_add le_rfl more))) (·.trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 more)))⟩, ?_, fun k c' eq D mem => ?_⟩
  · intro k y
    have eq : F k i = k.elim 0 fun k => (o : ℝ) • (𝓓.E i).1 + (x k).c i := by cases k <;> rfl
    rw [← eq]
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ : (∃ v : {y // ¬Based y}, y = some v.1) ∨ ∃ v : Option (Subtype Based), y = v.map Subtype.val :=
      y.rec (.inr ⟨.none, rfl⟩) fun y => (em (Based y)).symm.imp (fun h => ⟨⟨y, h⟩, rfl⟩) fun h => ⟨some ⟨y, h⟩, rfl⟩
    · refine (Gauge.mono_left _ (f.row_mono (fun p => ?_) (by simp [c₁, row, family]))).trans ((sunk (.inr (.inr (k, y))) le_add_self (fun i a b e zb le s m => ?_)
        fun i a b e _ _ s m => keeps j i s (sections_mono₂ (le_of_eq (by module)) m)).trans
          (ENNReal.coe_le_coe.2 more))
      swap
      · have far : (0 : ℝ) ≤ e - 2 * d := sub_nonneg.2 ((le_add_of_le_of_nonneg (mod_cast by omega) δ0.le).trans le)
        exact (keeps true i s (sections_mono₂ (le_of_eq (by module)) m)).trans (Submodule.comap_mono ((slow y i).2 j (F .none i + (e • H + b • (𝓓.E i).1))
          (((cv.const_mul far).add ((B.convex (𝓓.E i).2).const_mul zb)).congr fun _ => by dsimp [F]; ring)))
      have u := mul_le_mul_of_nonneg_left ((slow y i).1 p) t0
      change _ + t * ((o + K + 1) • (𝓓.h i).1 p) ≤ _
      simp only [c₁, G, 𝓓.eq, Sum.elim_inr, Option.elim, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at u ⊢; push_cast; linarith
    rw [show (y.map Subtype.val).isSome = y.isSome by cases y <;> rfl, show (y.map Subtype.val).elim 0 (z · i) = y.elim 0 (z ·.1 i) by cases y <;> rfl]
    refine (Gauge.mono_left _ (f.row_mono (le_of_eq ?_) (by simp [c₀, row, family]))).trans ((corners (.inr (.inl (j, k, y))) rfl).1.trans (ENNReal.coe_le_coe.2 more))
    change _ + t • (o + K + 1) • (𝓓.h i).1 = _
    simp only [c₀, G, 𝓓.eq, Sum.elim_inr, Sum.elim_inl]; module
  obtain ⟨top, trade⟩ := corners (.inl (j, k)) rfl
  replace trade := trade (takes (j, k))
  dsimp only [Sum.elim_inl] at top trade
  rw [show (c (j, k)).Y.1 0 i = Z j i ((o : ℝ) • (𝓓.E i).1 + (x k).c i) by simp [c, row, F, family]] at top trade
  replace inner := inner ((x k).dom eq)
  have into : gen (X.self.all.deg (𝓓.h i)) ((f.action on).exact _ 1).hom (f.row (𝓓.A i) (q * r i) D (Z j i ((o : ℝ) • (𝓓.E i).1 + (x k).c i))) (o • (convex P).polar _ + c')
      ((o + K + 1) • (convex P).polar _) ≤ f.row _ _ (e • H + (t * ((o + K + 1 : ℕ) + δ)) • H + t • ((c (j, k)).G i).1) (Z j i ((o : ℝ) • (𝓓.E i).1 + (x k).c i)) := gen_le fun s m => by
    rw [IsAction.hom_eq _ m]
    refine f.map_row on (fn_mem (Tests.Filtration.value_mem m)) (fun p => ?_) _
    have u := mem.2 p; have v := mul_le_mul_of_nonneg_left (slack k p) t0; have y := mul_nonneg e0 (H0 p)
    change t * ((o + K + 1) • (𝓓.h i).1 p - (o • (𝓓.h i).1 p + c'.1 p)) + D p ≤ _
    simp only [c, eq, 𝓓.eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at u v y ⊢; push_cast; linarith
  have upper := ((inner.saturated _).trans (add_le_add (mul_le_mul' le_rfl ((Gauge.mono_left _ into).trans top)) le_rfl)).trans_eq (c := ↑((d + 1 + A) * N * (μ * η))) (by push_cast; ring)
  refine ⟨upper.trans (by norm_cast; gcongr; omega), ?_⟩
  have grows := inner.growth (θ := 3 * δ) (by positivity) (by linarith [show (6 * d * δ : ℝ) ≤ 1 from mod_cast small])
  rw [show ENNReal.ofReal (1 + 2 * d * (3 * δ)) = 1 + ↑(6 * d * δ) by rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; ring, add_mul, one_mul] at grows
  replace grows := grows.trans (add_le_add (add_le_add
    (((Gauge.mono_left _ (f.row_mono (fun p => by
      have u := mul_le_mul_of_nonneg_left ((x k).le.1 p) t0; have v := mul_le_mul_of_nonneg_left (slack k p) t0; have y := mul_le_mul_of_nonneg_right narrow (H0 p)
      change _ + t * (o • (𝓓.h i).1 p + c'.1 p - 3 * δ * (𝓓.h i).1 p) ≤ _
      simp only [c, eq, 𝓓.eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at u v y ⊢; linarith) le_rfl)).trans trade).trans
        (add_le_add (Gauge.mono_left _ (f.row_mono mem.1 le_rfl)) le_rfl))
    (mul_le_mul' le_rfl ((Gauge.mono_left _ (f.row_mono (add_le_add le_rfl (smul_le_smul_of_nonneg_left (fun p => by
      have u := (x k).le.2.2 p; have v := ((x k).base i).2.2 p; have y := mul_nonneg (show (0 : ℝ) ≤ 1 + 3 * δ by positivity) (add_nonneg (H0 p) (E0 i p))
      change o • (𝓓.h i).1 p + c'.1 p - 3 * δ * (𝓓.h i).1 p ≤ (o + K + 1) • (𝓓.h i).1 p
      simp only [eq, 𝓓.eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at u v y ⊢; push_cast; linarith) t0)) le_rfl)).trans (len (o + K + 1) (by omega)).1))) le_rfl)
  refine (gauge_swap (z := (N * (μ * η) + 6 * d * δ * (μ * ℓ (o + K + 1) + N * (μ * η)) + A * (N * (μ * η)))) upper
    (row_finite rounds.1 inner.row) (grows.trans_eq (by push_cast; ring))).trans ?_
  norm_cast
  have := (size (o + K + 1) (by omega)).2
  grw [← l₂, show ((6 * d : ℕ) : ℝ≥0) * δ * (μ * ℓ (o + K + 1) + N * (μ * η)) = 6 * d * (μ * (δ * ℓ (o + K + 1)) + δ * (N * (μ * η))) by push_cast; ring, this, δ1]
  push_cast; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Subquotient₃
