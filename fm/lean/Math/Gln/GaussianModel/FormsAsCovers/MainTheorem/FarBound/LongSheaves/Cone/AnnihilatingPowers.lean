import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.TwoFiltrations

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Supply
open Filter _root_.FormsAsCovers.Summit.Main
open Grand.Limit (Divisors IsConvex)

theorem power_smul {P : Type} (n : ℕ) (u : P → ℝ) : (4 ^ n : ℕ) • u = (4 ^ n : ℝ) • u := by module

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ depth N : ℕ} [NeZero d] [NeZero d₀] {X : Summit.Model P d}
  {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {Λ b Z V : P → ℝ} {K : ℝ} {H : (convex P).Convex} {E : Short.Sequence X H.1 Z V ∅ K}

section
variable {Q Ξ I : Type} [Graph.Meets 1 Q] [AddCommGroup Ξ] [Module ℚ Ξ] [Countable Ξ] {Ω : Submodule ℚ Ξ} {X₁ : Summit.Model Q 2} {T : Steady.Strip Ω} {τ : Torus Ξ X₁} {B : Steady.Foot T τ} {Y : X₁.Over}
  {π : Boxes.Link (Wild.Base.surface Y ⊤) X} {μ : Torus Ξ X} {det} {R : Seeded C.o ι C.𝓖 X X₀ turn det} {tips c₁ θ j} {p : LevelParameters₂ B π μ R.map.base H Z tips c₁ 1 (θ / 3) j} {ord : Ξ →+ P → ℝ}
  {band fast : P → ℝ} (cuts : T.Cuts ord band fast) (same : ∀ φ, ord φ = π.pull (τ.ord φ))
include cuts same

theorem IsAdmissibleTwistStep.lower {𝓑 high} (k : IsAdmissibleTwistStep 𝓑 Λ b E (fast + (T.core ord depth)⁻) high) : IsAdmissibleTwistStep 𝓑 Λ b E (π.pull ((-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻)) high := by
  refine { k with ge := le_trans ?_ k.ge }
  rw [map_add, cuts.fast, pull_core, same]; refine add_le_add (pull_neg _ _).le ?_
  simp only [← same]; exact negPart_anti (T.core_anti _)

theorem exists_firstCornerCovers {k l γ} {ψ : I → ℕ × ℕ} (F : Long.Feet R (p.stepSystem (E := E) (Λ := Λ) (b := b) k) l ψ γ) (z : F.Rungs) {v : ℕ → P → ℝ} (eq : F.θ = θ)
    (short : ∀ i, IsCarried R.map.base Λ b (2 * 4 ^ E.n i) (v i)) (thin : V ≤ (ord T.y)⁺) (early : ∀ i, (F.foot i).1 + (F.u + 1 : ℝ) • (E.h (ψ i).2).1 ≤ (c₁ : ℝ) • (E.h (ψ i).2).1)
    (agrees : ∀ i, ∀ φ ∈ Ω, Double.Agrees (F.L i) (F.T.flowed F.pos) (Double.monomial μ φ)) (deep : fast + (T.core ord depth)⁻ ≤ Λ) (large : ∀ i, (4 ^ E.n i : ℝ) • Λ ≤ v i) :
    ∃ u : FirstCornerCoverData p l fun i => Double.power (Fin 4) (F.c.native (ψ i).2), u.Ladders (F.T.flowed F.pos) F.L F.a F.Φ z.sub ∧ (∀ i, u.S i = 4 ^ E.n (ψ i).2) ∧
      (∀ i, ∀ n ≤ 4 ^ E.n (ψ i).2, n • fast + n • (T.core ord depth)⁻ ≤ (u.W i).1) ∧ (fun i => u.rung (F.T.flowed F.pos) F.L F.a i (F.Φ i 0)) = (fun i => F.rung i (F.Φ i 0)) ∧
      (∀ i, u.dead (F.T.flowed F.pos) F.L F.a F.Φ z.sub z.M z.δ i ≤ z.kernel (v (ψ i).2) i) ∧ ∀ i a (q : ℚ), depth ≤ j (ψ i).1 → (q : ℝ) ∈ Set.Icc 0 1 → V ≤ (q : ℝ) • (ord (T.cut depth a))⁺ →
        ∃ φ : Ω, (∀ x, ord φ x = q * 4 ^ E.n (ψ i).2 * ord (T.cut depth a) x) ∧ u.MapsBaseIntoRelations i φ.1 := by
  have e (φ : Ω) : ord φ = μ.ord φ := (same _).trans (p.ground.same φ)
  rw [e] at thin
  exact ⟨firstCornerCovers F short thin early, ladders F short thin early z agrees, fun _ => rfl,
    fun i n l => (smul_add ..).ge.trans ((nsmul_le_nsmul deep (p.ground.nonneg k.mem) l).trans ((power_smul _ Λ).trans_le (large _))), rfl, firstCornerCovers_le_kernel F short thin early z eq,
    fun i a q late mem kills => ⟨(q * 4 ^ E.n (ψ i).2) • T.cut depth a, congrFun (map_power ord ..),
      slays F short thin early late (by simpa only [Steady.Strip.core, e] using (le_add_of_nonneg_left cuts.nonneg).trans deep) mem (e _ ▸ kills)⟩⟩

end

variable {w : Fibres.FactorWithLines C.pr C.total X} {mid : P → P} {s : ℚ} {ρ pick φ guides} (x : Far.Steady.FlatGeometry (w := w) (s := s) ι X₀ turn mid ρ φ guides)
  (W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)) (U : Line.Widths ι d₀ d) {H₀ : (convex P₀).Convex} (L : Line.Levels x.R.along.lines H₀ H) {L₀ : ℕ → Line.Levels x.R.along.lines H₀ H}

set_option maxHeartbeats 1000000 in
variable (E) in
include E in
theorem exists_true {J : Type} {g : J → _} (h : Short.IsApt x.R.toFooted H.1 Z V ∅ N ρ.b g) (c) {θ : ℝ} (narrow : θ / 3 ∈ Set.Ioc 0 1) :
    ∃ (tips : _) (p : LevelParameters₂ x.foot (x.S.link ⊤) (torus x.S) x.R.map.base H Z tips c 1 (θ / 3) (x.foot.K ⊔ W.depth ·)),
      ∀ {V} (K : x.R.Thin V) {t : ℚ} (pos : 0 < t), HasBundles (x.S.link ⊤) H Z (K.flowed pos) p.a p.b :=
  ⟨_, exists_hasBundles x.S x.leads.flat x.mul ⟨h.nef, h.large⟩ h.mem
    (fun D m => ((h.deep E).eventually_ge_atTop ⟨D, m⟩).exists.elim fun i (le : D ≤ (4 ^ E.n i : ℝ) • Z) => ⟨4 ^ E.n i, le.trans (power_smul ..).ge⟩)
    (h.cofinal.elim fun _ k => ⟨_, (le_inv_smul_iff_of_pos k.1).2 k.2⟩) c 1 narrow fun _ => le_sup_left⟩

theorem mem_small {c atlas small} {R : Seeded C.o ι C.𝓖 X X₀ turn c} (S : R.Stands atlas small) : ∀ φ ∈ linearExponents atlas small, Double.monomial (torus S) φ ∈ Double.smallRing R.ready.B.toFibration :=
  fun φ m => (S.upon.small φ m).elim fun a e => Subring.subset_closure ⟨_, ⟨(torus S).fixed φ, _, (R.along.emb_low a).trans (congrArg _ e)⟩, rfl⟩

theorem third_mem {θ : ℝ} (h : θ ∈ Set.Ioc 0 1) : θ / 3 ∈ Set.Ioc 0 1 := ⟨by linarith only [h.1], by linarith only [h.2]⟩

set_option maxHeartbeats 1000000 in
theorem exists_stepSystem {J : Type} {g : J → _} {𝒜 : ℕ → Set _} {v : ℕ → P → ℝ} {wall width : ℕ → ℕ} (two : 2 ≤ d) (h : Short.IsApt x.R.toFooted H.1 Z V ∅ N ρ.b g)
    (k : IsAdmissibleTwistStep x.R.map.base Λ b E (ρ.b.z + (x.T.core x.S.blank.ord depth)⁻) ((x.S.link ⊤).pull ((x.foot.crosses x.S.upon.base).cross 1).A)) (thin : V ≤ (x.S.blank.ord x.T.y)⁺)
    (borne : ∀ i, ∀ u ∈ insert (v i) (𝒜 i), IsCarried x.R.map.base Λ b (2 * 4 ^ E.n i) u) (large : ∀ i, (4 ^ E.n i : ℝ) • Λ ≤ v i) (room : ∀ i, 4 * U.N * width i ≤ 4 ^ E.n i)
    (scale : ∃ c : ℕ, ∀ i, wall i ≤ 4 ^ E.n i ∧ 4 ^ E.n i ≤ c * wall i ∧ width i ≤ c * 4 ^ E.n i)
    (low : ∀ i, ∀ y ∈ (L₀ i).kill, ∃ (g : Deg H) (q : ℚ) (a : _), letI u := x.S.blank.ord (x.T.cut depth a); (X.self.all.cox H).form g = y ∧ 0 ≤ g.1 ∧ (q : ℝ) ∈ Set.Icc 0 1 ∧
      (∀ p, q * 4 ^ E.n i * u (x.R.along.lines.zero p) ≤ g.1 (x.R.along.lines.zero p)) ∧ V ≤ (q : ℝ) • u⁺) {θ : ℝ} (narrow : θ ∈ Set.Ioc 0 1) (c : ℕ) :
    ∃ stepSystem : Long.StepParameters E, stepSystem.AdmitLadders x.R 𝒜 ∧ ∀ {base} {I : Type} {l} {ψ : I → ℕ × ℕ} (F : Long.Feet x.R stepSystem l ψ base) (z : F.Rungs), F.θ = θ →
      (∀ i, (F.foot i).1 + (F.u + 1 : ℝ) • (E.h (ψ i).2).1 ≤ (c : ℝ) • (E.h (ψ i).2).1) → End.IsSupplied x W U L l z.M (fun i => F.rung i (F.Φ i 0)) (z.sub · 0)
        (fun i => z.kernel (v (ψ i).2) i) (fun i => L₀ (ψ i).2) depth (fun i => wall (ψ i).2) fun i => width (ψ i).2 := by
  refine (exists_true E x W h c (third_mem narrow)).elim fun _ e => e.elim fun p bundles => ?_
  have stride := k.lower (π := x.S.link ⊤) (τ := torusOf x.A) x.leads.cuts (x.S.blank_ord ⊤)
  refine ⟨p.stepSystem stride, p.areBorne stride (mem_small x.S) (borne · · <| .inr ·), fun {_ _ l ψ} F z eq early => ?_⟩
  have := F.faithful; have := z.faithful; have := z.los
  obtain ⟨u, e⟩ := exists_firstCornerCovers x.leads.cuts (x.S.blank_ord ⊤) F z eq (fun i => borne i _ (.inl rfl)) thin early (fun i => agrees x.S F.T F.pos (F.L i)) k.ge large
  rw [← e.2.2.2.1]
  intro _
  exact e.1.isSupplied x W U L z.M two (bundles F.T F.pos) z.pos (scale.imp fun _ h i => by rw [e.2.1]; exact h (ψ i).2) (.of_forall fun i => e.2.2.1 i _ (room _))
    (((W.tendsto_depth.comp (tendsto_fst.comp (F.late.mono_right curry_le_prod))).eventually_ge_atTop depth).mono fun i late y mem => (low _ y mem).imp fun g h => h.elim fun q h => h.elim fun a h =>
      (e.2.2.2.2.2 i a q (le_sup_of_le_right late) h.2.2.1 h.2.2.2.2).imp fun φ k => ⟨h.1, h.2.1, fun p => (k.1 _).trans_le (h.2.2.2.1 p), k.2⟩) e.2.2.2.2.1

end FormsAsCovers.Summit.Far.Supply
