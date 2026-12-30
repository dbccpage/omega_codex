import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ShortMonomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.Bundles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.FiltrationSteps

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Supply
open Filter _root_.FormsAsCovers.Summit.Main
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

section
variable {Q E : Type} [Graph.Meets 1 Q] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {X₀ : Summit.Model Q 2} {T : Steady.Strip Ω} {τ : Torus E X₀} (F : Steady.Foot T τ) {Y : X₀.Over}
  (π : Boxes.Link (Wild.Base.surface Y ⊤) X)

theorem cut_le {l k} (le : l ≤ k) (i) : (τ.ord (T.cut l i))⁻ ≤ (F.R k)⁺ :=
  posPart_mono ((F.le_R i).trans (sup_le_sup_right (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg _) (Nat.mul_le_mul_left 2 le))) _))

theorem pull_neg (D : Q → ℝ) : π.pull D⁻ = (π.pull D)⁻ := by rw [negPart_def, π.sup, map_neg, map_zero, negPart_def]

theorem pull_core (l) : π.pull (T.core τ.ord l)⁻ = (Finset.univ.inf' Finset.univ_nonempty fun i => π.pull (τ.ord (T.cut l i)))⁻ := by
  rw [pull_neg, Steady.Strip.core, Finset.apply_inf'_eq_inf'_comp _ π.pull fun a b => neg_injective (by rw [← map_neg, neg_inf, π.sup, map_neg, map_neg, neg_inf])]; rfl

omit [Divisors P] in
theorem twist_le {S q : ℝ} {u V Λ a : P → ℝ} (pos : 0 ≤ S) (mem : q ∈ Set.Icc 0 1) (kills : V ≤ q • u⁺) (poles : u⁻ ≤ Λ) : -((q * S) • u) + a + S • V ≤ a + (2 * S) • Λ := by
  have Λ0 := (negPart_nonneg u).trans poles
  have key : q • u⁻ ≤ Λ + Λ := (smul_le_of_le_one_left (negPart_nonneg u) mem.2).trans (le_add_of_nonneg_of_le Λ0 poles)
  grw [kills, eq_add_of_sub_eq (posPart_sub_negPart u)]
  exact le_of_eq_of_le (by module) ((add_le_add (le_refl a) (smul_le_smul_of_nonneg_left key pos)).trans_eq (by module))

theorem exists_poles (l) : ∃ c : ℕ, (π.pull (τ.ord T.ξ))⁻ + ∑ i, (π.pull (τ.ord (T.cut l i)))⁻ ≤ c • π.pull ((F.crosses Y).cross 1).A := by
  refine ⟨1 + Fintype.card (Bool ⊕ T.J) * (2 * l + 1), ?_⟩
  simp only [← pull_neg, ← map_sum, ← map_add, ← map_nsmul]; refine π.mono ?_
  have pos := add_nonneg (posPart_nonneg F.q) (posPart_nonneg (F.q⁺ + -τ.ord T.y))
  rw [add_smul, one_smul, mul_smul]
  exact add_le_add (le_add_of_nonneg_of_le pos (one_smul ..).ge) (Finset.sum_le_card_nsmul _ _ _ fun i _ => (cut_le F le_rfl i).trans ((bounds F Y (lt_add_one (2 * l))).flat.trans
    ((add_le_add_left (le_self_nsmul (n := 2 * l + 1) pos (by simp)) _).trans_eq (by change _ = _ • (_ + 1 • _); module))))

end

structure IsCarried (𝓑 : Diagonal.Base X) (Λ b : P → ℝ) (S : ℝ) (u : P → ℝ) : Prop where
  mem : u ∈ 𝓑.cone
  le : u ≤ S • Λ
  less : (3 * S) • b - u ∈ 𝓑.cone

variable {𝓑 : Diagonal.Base X} {Λ b Z V u u' : P → ℝ} {S S' K : ℝ}

theorem IsCarried.add (h : IsCarried 𝓑 Λ b S u) (k : IsCarried 𝓑 Λ b S' u') : IsCarried 𝓑 Λ b (S + S') (u + u') :=
  ⟨add_mem h.mem k.mem, (add_le_add h.le k.le).trans (add_smul ..).ge, by convert add_mem h.less k.less using 1; module⟩

variable [NeZero d] {H : (convex P).Convex} (E : Short.Sequence X H.1 Z V ∅ K)

variable (𝓑 Λ b) in
structure IsAdmissibleTwistStep (low high : P → ℝ) : Prop where
  mem : Λ ∈ 𝓑.cone
  less : b - Λ ∈ 𝓑.cone
  above : IsConvex (Z - b)
  ge : low ≤ Λ
  le : ∃ c : ℕ, Λ ≤ c • high
  bears (T : ℕ) : ∀ ε > 0, ∀ᶠ i in atTop, ∀ A : Deg (E.h i), IsCarried 𝓑 Λ b (T * 4 ^ E.n i) A → Long.Bears ε E i A

namespace IsAdmissibleTwistStep
variable {E} {low high : P → ℝ} (k : IsAdmissibleTwistStep 𝓑 Λ b E low high)
include k

theorem carried (pos : 0 ≤ S) : IsCarried 𝓑 Λ b S (S • Λ) :=
  ⟨𝓑.cone.smul_mem pos k.mem, le_rfl, by convert 𝓑.cone.smul_mem pos (add_mem (nsmul_mem k.less 3) (nsmul_mem k.mem 2)) using 1; module⟩

theorem mono (up : 0 ≤ Λ) (h : IsCarried 𝓑 Λ b S u) (le : S ≤ S') : IsCarried 𝓑 Λ b S' u :=
  ⟨h.mem, h.le.trans (smul_le_smul_of_nonneg_right le up), by convert add_mem h.less (𝓑.cone.smul_mem (sub_nonneg.2 le) (nsmul_mem (add_mem k.less k.mem) 3)) using 1; module⟩

theorem mem_deg {i} (pos : 0 ≤ S) (h : IsCarried 𝓑 Λ b (S * 4 ^ E.n i) u) : u ∈ Deg (E.h i) :=
  have key := isConvex_add₂ (𝓑.convex h.less) (isConvex_smul (isConvex_add₂ H.2 (isConvex_smul k.above (4 ^ E.n i))) (3 * S))
  ⟨3 * S, isConvex_congr (isConvex_add₂ key (isConvex_nsmul (𝓑.convex h.mem) 2)) (by rw [E.eq]; module), isConvex_congr key (by rw [E.eq]; module)⟩

end IsAdmissibleTwistStep

variable {E} {G : Given} {C : Choices G} {P₀ α ι : Type} [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d₀ depth N : ℕ} [NeZero d₀]
  {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P}

section
variable {Q Ξ I : Type} [Graph.Meets 1 Q] [AddCommGroup Ξ] [Module ℚ Ξ] {Ω : Submodule ℚ Ξ} {X₁ : Summit.Model Q 2} {T : Steady.Strip Ω} {τ : Torus Ξ X₁} {B : Steady.Foot T τ} {Y : X₁.Over}
  {π : Boxes.Link (Wild.Base.surface Y ⊤) X} {μ : Torus Ξ X} {det} {R : Seeded C.o ι C.𝓖 X X₀ turn det} {tips c₁ θ j} (p : LevelParameters₂ B π μ R.map.base H Z tips c₁ 1 (θ / 3) j)
  (k : IsAdmissibleTwistStep R.map.base Λ b E (π.pull ((-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻)) (π.pull ((B.crosses Y).cross 1).A))

abbrev LevelParameters₂.step (i : ℕ × ℕ) : Deg (E.h i.2) := ⟨((p.T₀ i.1 + 2) * 4 ^ E.n i.2 : ℝ) • Λ, k.mem_deg (by positivity) (k.carried (by positivity))⟩

open Classical in
abbrev LevelParameters₂.stepSystem : Long.StepParameters E := ⟨fun i => if l : p.least i.1 ≤ 4 ^ E.n i.2 then (p.rung _ _ l).scalars else ∅, p.step k, (3 • p.step k ·), (p.length ·.1), p.least⟩

variable (E) in
theorem le_scale (i) : i ≤ 4 ^ E.n i := (E.late i).trans (Nat.lt_pow_self (by simp)).le

theorem LevelParameters₂.le_step (i : ℕ × ℕ) : (p.T₀ i.1 * 4 ^ E.n i.2) • π.pull ((-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻) ≤ (p.step k i).1 ∧ (2 * 4 ^ E.n i.2 : ℝ) • Λ ≤ (p.step k i).1 :=
  ⟨(nsmul_le_nsmul_right k.ge _).trans ((Nat.cast_smul_eq_nsmul ℝ ..).ge.trans (smul_le_smul_of_nonneg_right (by simp) (p.ground.nonneg k.mem))),
    smul_le_smul_of_nonneg_right (by simp) (p.ground.nonneg k.mem)⟩

theorem LevelParameters₂.areBorne {𝒜 : ℕ → Set _} (small : ∀ φ ∈ Ω, Double.monomial μ φ ∈ Double.smallRing R.ready.B.toFibration) (h : ∀ i, ∀ v ∈ 𝒜 i, IsCarried R.map.base Λ b (2 * 4 ^ E.n i) v) :
    (p.stepSystem k).AdmitLadders R 𝒜 := .of_forall fun n m => by
  obtain ⟨a, le⟩ := p.big _ k.mem; have Λ0 := p.ground.nonneg k.mem
  refine ⟨(m * p.length n + 3) * (p.T₀ n + 2) * a, fun ε pos => ?_⟩
  filter_upwards [eventually_ge_atTop (p.least n), k.bears ((3 + m * p.length n) * (p.T₀ n + 2)) ε pos] with i late bears
  replace late := late.trans (le_scale E i)
  have times (c : ℕ) : IsCarried R.map.base Λ b (c * ((p.T₀ n + 2) * 4 ^ E.n i)) (c • p.step k (n, i)).1 := by
    convert k.carried (by positivity : (0 : ℝ) ≤ c * ((p.T₀ n + 2) * 4 ^ E.n i)) using 1; change c • (_ : ℝ) • Λ = _; module
  simp only [late, ↓reduceDIte]
  refine ⟨⟨MonomialFiltrationStep.finite _, MonomialFiltrationStep.one _, fun _ m => (p.scalars _ _ late m).2.imp_right (X.self.all.sec_mono (p.le_step k (n, i)).1 ·), smul_nonneg (by positivity) Λ0⟩,
    fun _ m => let ⟨φ, i, e⟩ := (p.scalars _ _ late m).1; e ▸ small φ i, ⟨p.ground.nonneg (times 3).mem, le_sub_iff_add_le.2 (((times 3).add (times _)).le.trans ?_)⟩, fun u mem => bears _ ?_⟩
  · grw [le, E.eq, ← p.ground.slow.2.nonneg]; generalize p.length n = r; exact le_of_eq (by push_cast; module)
  refine k.mono Λ0 (IsCarried.add (S := (3 : ℕ) * ((p.T₀ n + 2) * 4 ^ E.n i)) ?_ (times _)) (le_of_eq (by push_cast; ring))
  obtain e | e | e := mem
  exacts [e ▸ k.mono Λ0 (S := 0) (by simpa using k.carried le_rfl) (by positivity), e ▸ times 3, k.mono Λ0 (h i _ e) (by rw [← mul_assoc]; gcongr; norm_cast; omega)]

variable {p k} {l : Filter I} {ψ : I → ℕ × ℕ} {γ} (F : Long.Feet R (p.stepSystem k) l ψ γ) {v : ℕ → P → ℝ} (short : ∀ i, IsCarried R.map.base Λ b (2 * 4 ^ E.n i) (v i)) (thin : V ≤ (μ.ord T.y)⁺)
  (early : ∀ i, (F.foot i).1 + (F.u + 1 : ℝ) • (E.h (ψ i).2).1 ≤ (c₁ : ℝ) • (E.h (ψ i).2).1)

theorem foot_add_smul_le (i) : (F.foot i).1 + (2 * 4 ^ E.n (ψ i).2 : ℝ) • Λ ≤ (F.foot i + (F.A i + F.A i + p.step k (ψ i))).1 :=
  have : 0 ≤ (F.A i).1 := (F.twist i).1 ▸ nsmul_nonneg (F.scalars i).nonneg _
  add_le_add (le_refl (F.foot i).1) (le_add_of_nonneg_of_le (add_nonneg this this) (p.le_step k _).2)

set_option maxHeartbeats 800000 in
abbrev firstCornerCovers : FirstCornerCoverData p l fun i => Double.power (Fin 4) (F.c.native (ψ i).2) :=
  have Z0 := p.ground.nonneg p.ground.mem.1; have cZ := R.map.base.convex p.ground.mem.1
  have slow i : H.1 ≤ E.h i := (le_add_of_nonneg_right (smul_nonneg (by positivity) Z0)).trans (E.eq i).ge
  have up i := p.ground.slow.2.nonneg.trans (slow i)
  have free i := Double.isFree_along (J := ({0, 1} : Finset (Fin 4))) (Boxes.isFree (E.Y i) (F.c.pos i)) (by simp)
  have step i : IsConvex (p.step k i).1 := isConvex_smul (R.map.base.convex k.mem) _
  have foot i : IsConvex ((F.foot i).1 + (F.u : ℝ) • (E.h (ψ i).2).1) ∧ (E.h (ψ i).2).1 ≤ (F.foot i).1 + (F.u : ℝ) • (E.h (ψ i).2).1 := by
    have base := add_mem (R.map.base.cone.smul_mem F.b.cast_nonneg (R.map.base.cone.smul_mem (pow_pos four_pos (E.n (ψ i).2)).le p.ground.mem.1)) (F.base (ψ i).2)
    have one : 1 ≤ 3 * d - F.θ + F.u := by linarith [(Nat.one_le_cast (α := ℝ)).2 (NeZero.one_le (n := d)), F.narrow.2, F.u.cast_nonneg (α := ℝ)]
    rw [F.val, add_assoc, ← add_smul]
    exact ⟨isConvex_add₂ (R.map.base.convex base) (isConvex_smul (E.h _).2 _ (zero_le_one.trans one)), le_add_of_nonneg_of_le (p.ground.nonneg base) (le_smul_of_one_le_left (up _) one)⟩
  { n i := (ψ i).1, S i := 4 ^ E.n (ψ i).2, h i := E.h (ψ i).2, Γ := _, ρ := _, free i := free (ψ i).2, θ := F.θ, narrow := F.narrow, x := F.foot
    rel i := F.c.repeated {0, 1} ![1, F.x i, 0, F.x i * 0] (F.A i) F.u
    o i := (F.u : ℝ) • (convex P).polar _
    x₁ i := F.foot i + (F.A i + F.A i + p.step k (ψ i))
    W i := ⟨v (ψ i).2, k.mem_deg zero_le_two (short _)⟩
    G i := p.step k (ψ i)
    grows := (show Tendsto (fun i : ℕ × ℕ => (i.1, 4 ^ E.n i.2)) (atTop.curry atTop) (atTop.curry atTop) from fun _ m =>
      eventually_curry_iff.2 ((eventually_curry_iff.1 m).mono fun _ => (tendsto_atTop_mono (le_scale E) tendsto_id).eventually)).comp F.late
    late i := (F.least i).trans (le_scale E _)
    polar i := by rw [E.eq]; module
    size := (F.bounded 0).elim fun m h => ⟨m, fun i => by
      have := h i; rw [zero_smul] at this
      exact (mul_le_mul_of_nonneg_left (Free.vol_mono (X := X) (E.h _).2 (foot i).1 (foot i).2) (free _).pos.le).trans (ENNReal.ofReal_le_coe.1
        ((letI := F.faithful i; (free _).size_hull (F.L i) (foot i).1 (large_mono p.ground.slow.2 ((slow _).trans (foot i).2)) .zero |>.trans (congrArg (ENNReal.ofReal <| _ * X.vol ·) (add_zero _))).ge.trans this))⟩
    lattice i := ⟨(F.relations i).1, (F.relations i).2.1⟩
    kills i := (F.relations i).2.2.imp fun g => .imp_left fun e => by grw [e, thin]; exact le_of_eq (by module)
    foot i := ⟨(foot i).1, (slow _).trans (foot i).2, le_trans (add_le_add le_rfl (smul_le_of_le_one_left (up _) F.narrow.2))
      (le_of_eq_of_le (by change _ + (F.u : ℝ) • (E.h _).1 + _ = _; module) ((early i).trans_eq (Nat.cast_smul_eq_nsmul ..)))⟩
    old i := have a : IsConvex (F.A i).1 := (F.twist i).1 ▸ isConvex_nsmul (step _) _
      ⟨isConvex_congr (isConvex_add₂ (foot i).1 (isConvex_add₂ (isConvex_add₂ a a) (step (ψ i)))) (add_right_comm ..), (add_le_add (le_refl (F.foot i).1) (short _).le).trans (foot_add_smul_le F i)⟩
    low := ⟨fun _ => (short _).mem, k.le.elim fun c le => ⟨2 * c, fun i => (short _).le.trans (by grw [le]; exact le_of_eq (by module))⟩⟩
    long i := ⟨step _, (p.le_step k _).1⟩
    bounded n := (p.big _ k.mem).elim fun a le => ⟨c₁ + (2 * ((n + 1) * p.length n : ℕ) + 3) * ((p.T₀ n + 2) * a), by
      rintro i rfl
      have one : (p.step k (ψ i)).1 ≤ ((p.T₀ (ψ i).1 + 2) * a : ℝ) • (E.h (ψ i).2).1 := by change (_ : ℝ) • Λ ≤ _; grw [le, E.eq, ← p.ground.slow.2.nonneg]; exact le_of_eq (by module)
      grw [add_smul, mul_smul, ← one, ← early i, (F.twist i).1]
      exact (le_add_of_nonneg_right (up (ψ i).2)).trans_eq (by
        change (F.foot i).1 + ((_ : ℕ) • (p.step k _).1 + (_ : ℕ) • (p.step k _).1 + (p.step k _).1) + (p.step k _).1 + (p.step k _).1 + (F.u : ℝ) • (E.h _).1 + _ = _; module)⟩ }

theorem ladders (z : F.Rungs) (agrees : ∀ i, ∀ φ ∈ Ω, Double.Agrees (F.L i) (F.T.flowed F.pos) (Double.monomial μ φ)) :
    (firstCornerCovers F short thin early).Ladders (F.T.flowed F.pos) F.L F.a F.Φ z.sub := by
  refine ⟨exchange_hypotheses F.T F.pos, agrees, lt_of_lt_of_le (by positivity) F.high, fun i => ⟨F.mono i, (F.inside i · |>.2)⟩, F.flat, z.le, fun i Y mem => ?_⟩
  have h := z.ladder i Y mem; simp only [(F.least i).trans (le_scale E _), ↓reduceDIte] at h
  refine ladder_mono h fun a le => Wide.cover_le _ ((F.L i).hull_mono ((F.relations i).1.mono ((add_assoc (F.foot i).1 ..).trans_le (add_le_add (le_refl (F.foot i).1)
    (le_add_of_le_of_nonneg (add_le_add (le_refl (F.A i).1) ?_) (F.scalars i).nonneg)))))
  rw [(F.twist i).1]; exact nsmul_le_nsmul_left (F.scalars i).nonneg ((add_le_add (F.twist i).2.2 le).trans (Nat.succ_mul ..).ge)

theorem firstCornerCovers_le_kernel (z : F.Rungs) (eq : F.θ = θ) (i) : (firstCornerCovers F short thin early).dead (F.T.flowed F.pos) F.L F.a F.Φ z.sub z.M z.δ i ≤ z.kernel (v (ψ i).2) i :=
  have same : letI u := firstCornerCovers F short thin early; u.rel i (u.last i) = F.last i := congrArg ((firstCornerCovers F short thin early).rel i) (by simp only [FirstCornerCoverData.last, eq]; module)
  inf_le_right.trans (sup_le_sup_left (inf_le_inf_left _ ((z.M i).hull_mono (Wide.cover_le _ ((F.L i).hull_mono same.le)))) _)

omit [Divisors P] in
theorem map_power (f : Ξ →+ P → ℝ) (q : ℚ) (n : ℕ) (φ : Ω) : f ((q * 4 ^ n) • φ).1 = (q * 4 ^ n : ℝ) • f φ := by
  rw [Submodule.coe_smul, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]; push_cast; rfl

theorem slays {i a} {q : ℚ} (late : depth ≤ j (ψ i).1) (deep : (T.core μ.ord depth)⁻ ≤ Λ) (mem : (q : ℝ) ∈ Set.Icc 0 1) (kills : V ≤ (q : ℝ) • (μ.ord (T.cut depth a))⁺) :
    (firstCornerCovers F short thin early).MapsBaseIntoRelations i ((q * 4 ^ E.n (ψ i).2) • T.cut depth a).1 := by
  have q0 := mem.1; constructor
  · grw [map_power, ← smul_neg, (neg_le_negPart _).trans (cut_le B late a), mul_smul]
    exact (smul_le_of_le_one_left (smul_nonneg (by positivity) (posPart_nonneg _)) mem.2).trans_eq (by module)
  obtain ⟨e, val, dead⟩ := (F.relations i).2.2
  refine (Submodule.map_le_iff_le_comap.2 (((firstCornerCovers F short thin early).free i).maps (Double.monomial_spec μ _).2.1)).trans
    ((((firstCornerCovers F short thin early).free i).mono ((add_assoc ..).ge.trans (add_le_add (le_sub_iff_add_le.2 (le_trans ?_ (foot_add_smul_le F i))) le_rfl))).trans (dead _))
  rw [val, map_power]
  exact twist_le (pow_pos four_pos _).le mem kills ((negPart_anti (Finset.inf'_le _ (Finset.mem_univ a))).trans deep)

end

end FormsAsCovers.Summit.Far.Supply
