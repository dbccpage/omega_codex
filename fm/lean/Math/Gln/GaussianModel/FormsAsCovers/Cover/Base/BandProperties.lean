import Gln.GaussianModel.FormsAsCovers.Cover.Base.ThetaApproximation
import Gln.GaussianModel.FormsAsCovers.Cover.Base.GraphMeasures
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.Main

noncomputable section

namespace FormsAsCovers.Cover.GraphMeasures
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close Link Real Filter Topology MeasureTheory NumberField


theorem eventually_pairs {V P : Type*} [AddCommGroup V] [Module ℝ V] {l : Filter P} [CountableInterFilter l] {s A B : Set V} (count : s.Countable)
    (a : A ⊆ Submodule.span ℝ s) (b : B ⊆ Submodule.span ℝ s) (w : P → V →ₗ[ℝ] ℝ) {Q : P → ℝ → ℝ → Prop} (closed : ∀ p, IsClosed {x : ℝ × ℝ | Q p x.1 x.2})
    (h : ∀ u ∈ A, ∀ v ∈ B, ∀ᶠ p in l, Q p (w p u) (w p v)) : ∀ᶠ p in l, ∀ u ∈ A, ∀ v ∈ B, Q p (w p u) (w p v) := by
  have := count.to_subtype
  filter_upwards [eventually_countable_forall.2 fun g : Σ k, Fin k → s => eventually_countable_forall.2 fun g' : Σ k, Fin k → s =>
    eventually_separable (l := l) (p := fun p (f : (Fin g.1 → ℝ) × (Fin g'.1 → ℝ)) => Q p (w p (∑ i, f.1 i • (g.2 i).1)) (w p (∑ i, f.2 i • (g'.2 i).1)))
      (S := {f | ∑ i, f.1 i • (g.2 i).1 ∈ A ∧ ∑ i, f.2 i • (g'.2 i).1 ∈ B}) (.of_separableSpace _)
      (.of_forall fun p => (closed p).preimage (f := fun f : (Fin g.1 → ℝ) × (Fin g'.1 → ℝ) => (w p (∑ i, f.1 i • (g.2 i).1), w p (∑ i, f.2 i • (g'.2 i).1)))
        (by simp only [map_sum, map_smul]; fun_prop)) fun _ m => h _ m.1 _ m.2] with p k u m v m'
  obtain ⟨⟨_, f, g, rfl⟩, _, f', g', rfl⟩ := And.intro (Submodule.mem_span_set'.1 (a m)) (Submodule.mem_span_set'.1 (b m'))
  exact k ⟨_, g⟩ ⟨_, g'⟩ (f, f') ⟨m, m'⟩

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {𝓔 : Submodule ℝ (Z → ℝ)} {𝓕 : Set (flow Γ → ℝ)} {Θ : ℝ → ℝ} {θ φ ψ : flow Γ → ℝ} {ε : ℝ}

theorem exists_le_slow (m : θ ∈ weightDominated _ 2) : ∃ M ≥ 0, ∀ u, profileDivisor Γ θ u ≤ M * slow Z (3 / 4) u := by
  obtain ⟨W, w, l⟩ := m
  obtain ⟨M, p, k⟩ := w.turn_le (n := n)
  refine ⟨M, p, fun u => (profileDivisor_mono (ψ := W ∘ (flow Γ).pos) (le_of_abs_le <| l ·) u).trans ?_⟩
  rw [profileDivisor_plain, lift_apply, slow]; split; swap; positivity
  exact (k _).2.trans (by rw [abs_neg]; gcongr _ * exp (_ - ?_ * _); norm_num)

variable (R 𝓔 𝓕 Θ) in
structure Ready : Prop extends Approximates 𝓕 where
  signed {θ : flow Γ → ℝ} : θ ∈ 𝓕 → Signed R.curve.square 𝓔 (profileDivisor Γ θ) ∧ θ ∈ weightDominated _ 2
  fast : Graph.Base.Fast Θ
  pos (σ) : 0 < Θ σ
  bump (j : ℤ) : lift Γ.group (Θ <| · - j) ∈ 𝓔 ∧ IsTheta R.curve.square (lift Γ.group (Θ <| · - j))
  wide : ∃ Ω ∈ 𝓔, IsTheta R.curve.square Ω ∧ slow Z (3 / 4) ≤ Ω

theorem Signed.mem {f} : Signed R.curve.square 𝓔 f → f ∈ 𝓔 := fun ⟨_, b, a, _⟩ => by simpa using 𝓔.sub_mem a b

variable (R 𝓔 𝓕 Θ) in
structure Covers : Prop extends Approximates 𝓕 where
  mem {θ : flow Γ → ℝ} : θ ∈ 𝓕 → profileDivisor Γ θ ∈ 𝓔 ∧ θ ∈ weightDominated _ 2
  fast : Graph.Base.Fast Θ
  pos (σ) : 0 < Θ σ
  bump (j : ℤ) : lift Γ.group (Θ <| · - j) ∈ 𝓔 ∧ IsTheta R.curve.square (lift Γ.group (Θ <| · - j))
  wide : ∃ Ω ∈ 𝓔, IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u

theorem Ready.covers (h : Ready R 𝓔 𝓕 Θ) : Covers R 𝓔 𝓕 Θ := ⟨h.1, fun m => (h.signed m).imp_left Signed.mem, h.fast, h.pos, h.bump,
  let ⟨Ω, m, t, l⟩ := h.wide; ⟨Ω, m, t, fun u _ => (exp_le_exp.2 (by linarith [abs_nonneg (Z.pos u)])).trans (l u)⟩⟩

theorem Covers.exists_above (h : Covers R 𝓔 𝓕 Θ) (ℓ : (Z → ℝ) →ₗ[ℝ] ℝ) {C} (le : ∀ j : ℤ, ℓ (lift Γ.group (Θ <| · - j)) ≤ C * exp (|(j : ℝ)| / 16 - j)) (e : 0 < ε) :
    ∃ δ > 0, ∀ W, Late 2 W → (∀ t, W t ≤ δ * exp (-|t| / 8)) → ∃ E ∈ 𝓔, IsTheta R.curve.square E ∧ profileDivisor Γ (W ∘ (flow Γ).pos) ≤ E ∧ ℓ E ≤ ε := by
  obtain ⟨Ω, mem, theta, big⟩ := h.wide
  obtain ⟨b, b0, low⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le' h.fast.1.continuousOn fun σ _ => h.pos σ
  have geo : Summable fun j : ℤ => exp (|(j : ℝ)| * -(1 / 16)) := by
    refine .of_nat_of_neg ?_ ?_ <;> simpa using summable_exp_nat_mul_iff.2 (show -(1 / 16 : ℝ) < 0 by simp)
  have d := Link.field_degree_pos (n := n)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos e) ((∑' j : ℤ, exp (|(j : ℝ)| * -(1 / 16))) * (|C| * (fdeg n * exp 2 / b)))
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (half_pos e) (ℓ Ω)
  refine ⟨δ, δ0, fun W w l => ?_⟩
  obtain ⟨M, M0, decay⟩ := w.turn_le (n := n)
  obtain ⟨r, tail⟩ := ((tendsto_tail (b := 1 / 2) (by simp) M).eventually_le_const η0).exists
  let a (j : ℤ) := fdeg n * exp 2 / b * δ * exp (j - |(j : ℝ)| / 8)
  have t (j) := (h.bump j).2.smul (t := a j) (by positivity)
  have sum : IsTheta _ (∑ j ∈ .Icc (-r : ℤ) r, _) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun j _ => t j
  refine ⟨_, add_mem (sum_mem fun j _ => 𝓔.smul_mem _ (h.bump j).1) (𝓔.smul_mem η mem), sum.add (theta.smul η0.le), fun u => ?_, ?_⟩
  · rw [profileDivisor_plain, lift_apply]; split_ifs with m; swap; exact (sum.add (theta.smul η0.le)).nonneg u
    obtain k | k := le_total (r : ℝ) |Z.pos u|
    · refine le_add_of_nonneg_of_le (sum.nonneg u) ((decay _).2.trans (le_trans ?_ (mul_le_mul tail (big u m) (exp_pos _).le η0.le)))
      rw [slow, mul_assoc, ← exp_add, abs_neg]; gcongr _ * exp ?_; linarith
    have lo := Int.floor_le (-Z.pos u); have hi := Int.lt_floor_add_one (-Z.pos u)
    refine le_add_of_le_of_nonneg (le_trans ?_ (Finset.single_le_sum (fun j _ => (t j).nonneg) (a := ⌊-Z.pos u⌋) (Finset.mem_Icc.2
      ⟨Int.le_floor.2 (by simpa using le_of_abs_le k), by rify; linarith [abs_le.1 k]⟩) u)) ((theta.smul η0.le).nonneg u)
    generalize ⌊-Z.pos u⌋ = j at lo hi
    simp only [Pi.smul_apply, lift_apply, ite_eq_left m, smul_eq_mul, turn, a]
    grw [l, ← low _ ⟨by linarith, by linarith⟩]
    calc _ = fdeg n * δ * exp (-Z.pos u + -|Z.pos u| / 8) := by rw [exp_add, neg_neg]; ring
      _ ≤ fdeg n * δ * exp (2 + (j - |(j : ℝ)| / 8)) := by gcongr _ * exp ?_; clear * - lo hi; grind only [abs, max_def]
      _ = _ := by rw [exp_add]; field_simp
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  grw [Finset.sum_le_sum (g := fun j : ℤ => exp (|(j : ℝ)| * -(1 / 16)) * (|C| * (fdeg n * exp 2 / b) * δ)) fun j _ => ?_, ← Finset.sum_mul,
    geo.sum_le_tsum _ fun _ _ => (exp_pos _).le]
  · linarith
  refine (mul_le_mul_of_nonneg_left ((le j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le)) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add]; ring_nf

variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n]

section
variable {c : Chain n} {τ : (Z → ℝ) →ₗ[ℝ] ℝ} (s : Spreads Γ.group 𝓔 (graph c) τ)
include s

theorem _root_.FormsAsCovers.Cover.Link.Spreads.le (m : θ ∈ weightDominated _ 2) {E} (e : E ∈ 𝓔) (l : profileDivisor Γ θ ≤ E) : τ (profileDivisor Γ θ) ≤ τ E := by
  obtain ⟨⟨Ω, o, big⟩, M, p, k⟩ := And.intro s.slow (exists_le_slow (neg_mem m))
  simpa using s.nonneg (add_mem e (𝓔.smul_mem M o)) (sub_nonneg.2 l) fun u => by
    have := (k u).trans (mul_le_mul_of_nonneg_left (big u) p); simp at this ⊢; linarith

theorem _root_.FormsAsCovers.Cover.Link.Spreads.lift_eq_band_of_abs_le_exp {W : ℝ → ℝ} {M} (c' : Continuous W) (l : ∀ σ, |W σ| ≤ M * exp (σ / 2 - |σ|)) : τ (lift Γ.group W) = band c W :=
  s.plain ⟨by fun_prop, M, fun σ => by grw [abs_mul, abs_exp, l, mul_left_comm, ← exp_add]; ring_nf; rfl⟩

theorem _root_.FormsAsCovers.Cover.Link.Spreads.lifts : Lifts c (τ ∘ₗ profileDivisor Γ) :=
  ⟨fun m p => by simpa using s.le (neg_mem m) (zero_mem _) (by simpa using profileDivisor_mono p), fun {W} w => by
    obtain ⟨M, _, l⟩ := w.turn_le (n := n)
    have := w.1
    rw [LinearMap.comp_apply, profileDivisor_plain]
    exact s.lift_eq_band_of_abs_le_exp (M := M) (by unfold turn; fun_prop) fun σ => (abs_of_nonneg (l σ).1).trans_le ((l σ).2.trans (by gcongr; linarith [abs_nonneg σ]))⟩

theorem Ready.exists_between (h : Ready R 𝓔 𝓕 Θ) (fixed : c.IsFixed) (a : Profile ψ) (e : 0 < ε) : (∃ f ∈ 𝓔, f ≤ profileDivisor Γ ψ ∧ τ (profileDivisor Γ ψ) ≤ τ f + ε) ∧
    ∃ f, Signed R.curve.square 𝓔 f ∧ profileDivisor Γ ψ ≤ f ∧ τ f ≤ τ (profileDivisor Γ ψ) + ε := by
  obtain ⟨⟨C, le⟩, cont⟩ := And.intro (h.fast.2 (15 / 16)) h.fast.1
  have sum := (summable_exp fixed (a := 15 / 16) (by simp) (by norm_num)).hasSum
  generalize ∑' σ, graph c σ * exp (15 / 16 * σ) = A at sum
  obtain ⟨δ, d, above⟩ := h.covers.exists_above τ (C := |A * C|) (fun j => by
    obtain ⟨M, k⟩ := (h.fast.move j).exists_le 1 (1 / 2)
    rw [s.lift_eq_band_of_abs_le_exp (M := M) (by fun_prop) fun σ => (k σ).trans_eq (by ring_nf)]
    refine (le_of_abs_le (tsum_of_norm_bounded (E := ℝ) (sum.mul_right (C * exp (-(15 / 16) * j))) fun σ => ?_)).trans ?_
    · have := graph_nonneg c σ
      grw [norm_mul, norm_of_nonneg this, norm_eq_abs, le, mul_mul_mul_comm, ← exp_add]; ring_nf; rfl
    · rw [← mul_assoc]; gcongr ?_ * exp ?_; exacts [le_abs_self _, by linarith [le_abs_self (j : ℝ)]]) (half_pos e)
  obtain ⟨θ, m, W, w, small, near, -⟩ := h.exists_wedge le_rfl a d
  obtain ⟨E, mem, theta, big, tiny⟩ := above W (w.late zero_le_two) small
  have signed := (h.signed m).1
  have lo : profileDivisor Γ θ - E ≤ profileDivisor Γ ψ := sub_le_comm.1 ((map_sub ..).ge.trans ((profileDivisor_mono (le_of_abs_le <| near ·)).trans big))
  have hi : profileDivisor Γ ψ ≤ profileDivisor Γ θ + E := sub_le_iff_le_add'.1 ((map_sub ..).ge.trans ((profileDivisor_mono fun y => (abs_sub_le_iff.1 (near y)).2).trans big))
  have x := s.le (mem_weightDominated a) (add_mem signed.mem mem) hi
  have y := s.le (neg_mem (mem_weightDominated a)) (neg_mem (sub_mem signed.mem mem)) (by rw [map_neg]; exact neg_le_neg lo)
  simp only [map_add, map_neg, map_sub] at x y
  refine ⟨⟨_, sub_mem signed.mem mem, lo, by rw [map_sub]; linarith⟩, _, signed.imp fun b k => ?_, hi, by rw [map_add]; linarith⟩
  rw [add_right_comm]; exact ⟨k.1, 𝓔.add_mem k.2.1 mem, k.2.2.1.add theta, k.2.2.2⟩

end

variable {P : Type} {l : Filter P} [CountableInterFilter l] {o : Triple L' Z →ₗ[ℝ] P → ℝ} {c : P → Chain n} {𝔼 : Submodule ℝ (Triple L' Z)}
  {le : legField L n ≤ N.field}

theorem within_profileDivisor (a : Profile ψ) : Zeros.Within (Fast.incl Γ '' tsupport ψ) (profileDivisor Γ ψ) :=
  have k := a.3.image (Fast.isOpenEmbedding_incl Γ).continuous
  have sub := closure_minimal (s := (profileDivisor Γ ψ).support) (t := Fast.incl Γ '' tsupport ψ) (forall_incl Γ (fun y z => ⟨y, subset_closure fun e => z (by simp [profileDivisor_incl, e]), rfl⟩)
    fun _ m z => (z (profileDivisor_out m)).elim) k.isClosed
  ⟨Rules.continuous_adj (Fast.within_band_of_profile a).1, k.of_isClosed_subset isClosed_closure sub, by simpa using profileDivisor_mono (φ := 0) a.1, sub⟩

theorem isOpenProfile_of {f : Z → ℝ} (c : Continuous f) (k : HasCompactSupport f) (p : 0 ≤ f) : Rules.IsOpenProfile f :=
  ⟨p, c.lowerSemicontinuous, c.bddAbove_range_of_hasCompactSupport k, k⟩

theorem _root_.FormsAsCovers.Cover.Link.Anchored.divides (h : Anchored R o c le l 𝔼) (r : Ready R (trueEquationBands R n 𝔼) 𝓕 Θ) {J} (j : Stable R J) (m : (0, J, 0) ∈ named R n 𝔼)
    (a : Profile φ) (b : Profile ψ) {t : ℝ} (t0 : 0 < t) (d : ∀ k, Graphs.excMod (t • J) (R.curve.K k (Fast.extendedProfile Γ ψ)) (R.curve.K k (Fast.extendedProfile Γ φ)) = 0) :
    ∀ f ∈ {f ∈ trueEquationBands R n 𝔼 | f ≤ profileDivisor Γ φ}, ∀ g ∈ {g | Signed R.curve.square (trueEquationBands R n 𝔼) g ∧ profileDivisor Γ ψ ≤ g}, ∀ᶠ p in l, IsFinite (c p) →
      min (t * orderAt R o c p (0, J, 0)) ((orderAt R o c p ∘ₗ .inl ..) f) ≤ (orderAt R o c p ∘ₗ .inl ..) g := by
  obtain ⟨𝔭⟩ : Nonempty (Ideles.Place (Fld n)) := inferInstance
  replace a := within_profileDivisor a; replace b := within_profileDivisor b
  have rule := (h.obeys 𝔭).divides j (isOpenProfile_of a.1 a.2 a.3) (isOpenProfile_of b.1 b.2 b.3) t0 (by simpa [profileDivisor_eq]) ⟨m.1, m.2⟩
  obtain ⟨Ω, mem, theta, big⟩ := r.wide
  intro f ⟨mf, lo⟩ g ⟨⟨B, mB, mg, x, y, M, decay⟩, hi⟩
  have names {f} (m : f ∈ trueEquationBands R n 𝔼) : (pencil R le 𝔭).HasEquationOf 𝔼 (f, 0, 0) := ⟨m.1, m.2⟩
  suffices ∀ ε > (0 : ℝ), ∀ᶠ p in l, IsFinite (c p) →
      min (t * orderAt R o c p (0, J, 0)) ((orderAt R o c p ∘ₗ .inl ..) f) ≤ (orderAt R o c p ∘ₗ .inl ..) g + 2 * (ε * (orderAt R o c p ∘ₗ .inl ..) Ω) from
    (eventually_countable_forall.2 fun k : ℕ => this _ (Nat.one_div_pos_of_nat (n := k))).mono fun p k fin => by
      simpa only [zero_mul, mul_zero, add_zero] using ge_of_tendsto' (((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _).const_mul 2).const_add _) (k · fin)
  intro ε e
  obtain ⟨s, tail⟩ := ((tendsto_tail (b := 1 / 4) (by simp) |M|).eventually_le_const e).exists
  have cont := y.continuous
  have compact : HasCompactSupport (profileDivisor Γ φ + fun u => B u * Graph.Base.cut s (Z.pos u)) :=
    a.2.add (.intro (isCompact_abs_pos_sub_le (s + 1) 0) fun u n => by rw [cut_eq_zero (le_of_lt (by simpa using n)), mul_zero])
  obtain ⟨ρ, lt⟩ := (eventually_pos_lt compact).exists
  obtain ⟨T, test, sub, near⟩ := Zeros.flowTestFunctions.dense (a.1.add (by fun_prop)) compact (U := {t | |t| < ρ}) (isOpen_lt (by fun_prop) continuous_const) lt
    (ε := ε * exp (-2 * ρ)) (by positivity)
  simp only [Pi.add_apply] at near
  have pos : 0 ≤ T - profileDivisor Γ φ := fun u => by dsimp; linarith [near u, mul_nonneg (y.nonneg u) (cut_nonneg s (Z.pos u))]
  have over' : T - profileDivisor Γ φ ≤ B + ε • Ω := fun u => by
    have := mul_le_mul_of_nonneg_left (big u) e.le
    dsimp; by_cases k : u ∈ tsupport T
    · have l : |Z.pos u| < ρ := sub k
      linarith [near u, mul_le_of_le_one_right (y.nonneg u) (cut_le s (Z.pos u)),
        show ε * exp (-2 * ρ) ≤ ε * slow Z (3 / 4) u by rw [slow]; gcongr; linarith [le_abs_self (Z.pos u), abs_nonneg (Z.pos u)]]
    · linarith [image_eq_zero_of_notMem_tsupport k, show 0 ≤ profileDivisor Γ φ u from a.3 u, show 0 ≤ B u from y.nonneg u, mul_nonneg e.le (theta.nonneg u)]
  have under : B - ε • Ω ≤ T - profileDivisor Γ φ := fun u => by
    have k := le_of_abs_le (tail_le (σ := Z.pos u) (M := M * exp (-Z.pos u / 2)) (a := 3 / 4) (b := 1 / 4)
      ((decay u).trans_eq (by rw [slow, mul_assoc, ← exp_add]; ring_nf)) (by simp) s)
    grw [abs_mul, abs_exp, mul_right_comm |M|, tail, mul_assoc, ← exp_add, neg_mul, ← sub_eq_add_neg, ← slow, big u] at k
    dsimp; linarith [near u]
  have m₂ := sub_mem mB (Submodule.smul_mem _ ε mem); have m₁ := add_mem m₂ mf; have m₀ := add_mem mg (Submodule.smul_mem _ ε mem)
  filter_upwards [h.finite 𝔭, rule (isOpenProfile_of ((Zeros.flowTestFunctions.continuous test).sub a.1) ((Zeros.flowTestFunctions.compact test).sub a.2) pos) (x.add (theta.smul e.le))
    (names m₀) (names m₁) (names m₂) (by rw [sub_add_cancel]; exact ((Powers.Bands.exists_spectrum R).choose_spec.of_test test (a.3.trans (sub_nonneg.1 pos))).1)
    ((add_le_add over' hi).trans_eq (by abel)) (add_le_add under lo) under] with p finite k fin
  have eq {f} (m : f ∈ trueEquationBands R n 𝔼) : (pencil R le 𝔭).ord o (f, 0, 0) p = (orderAt R o c p ∘ₗ .inl ..) f := orderAt_finite m.1 fin
  replace k := k (finite fin)
  rw [eq m₀, eq m₁, eq m₂, show (pencil R le 𝔭).ord o (0, J, 0) p = _ from orderAt_finite m.1 fin] at k
  simp only [map_add, map_sub, map_smul, smul_eq_mul, min_le_iff] at k ⊢
  exact k.symm.imp (fun _ => by linarith) fun _ => by linarith

@[simps] def _root_.FormsAsCovers.Period.Boxes.only {F ι : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow} (B : Boxes F Y ι) (A : Set ι) : Boxes F Y A :=
  ⟨(B.prime ·), (B.Divides ·), (B.of_le ·)⟩

variable (R o c) in
def fibreAt (J : Fibre R n) (p : P) : ℝ := orderAt R o c p (0, J.div, 0) / (fdeg n * ∫ v, J.div v)

variable (𝔼) in
structure HasFibre (J : Fibre R n) : Prop where
  whole : (0, J.whole, 0) ∈ named R n 𝔼
  crossings : (0, crossings R, 0) ∈ named R n 𝔼
  inf : (0, J.whole ⊓ J.depth • Cover.crossings R, 0) ∈ named R n 𝔼

theorem HasFibre.div {J : Fibre R n} (h : HasFibre 𝔼 J) : (0, J.div, 0) ∈ named R n 𝔼 := by simpa using sub_mem h.1 h.3

theorem _root_.FormsAsCovers.Cover.Link.Anchored.rules (h : Anchored R o c le l 𝔼) (r : Ready R (trueEquationBands R n 𝔼) 𝓕 Θ) {A} (has : ∀ J ∈ A, HasFibre 𝔼 J) {𝒯} (supply : IsDenseProfileMonoid 𝒯)
    {τ : P → (Z → ℝ) →ₗ[ℝ] ℝ} (zero : ∀ p, (c p).z ≠ 0 → τ p = 0) (spreads : ∀ᶠ p in l, (c p).z = 0 →
      Spreads Γ.group (trueEquationBands R n 𝔼) (graph (c p)) (τ p) ∧ ∀ f ∈ trueEquationBands R n 𝔼, τ p f = (orderAt R o c p ∘ₗ .inl ..) f) :
    Obeys ((boxes R Γ).only A) 𝒯 c (τ · ∘ₗ profileDivisor Γ) (fibreAt R o c ·.1) l := by
  obtain ⟨s, count, sub⟩ := h.countable
  have span {f} (m : f ∈ trueEquationBands R n 𝔼) : f ∈ Submodule.span ℝ (LinearMap.fst ℝ _ _ '' s) := by
    simpa [balance] using Submodule.apply_mem_span_image_of_mem_span (.fst ℝ _ _) (sub m.2)
  have d := Link.field_degree_pos (n := n)
  have scale (J : Fibre R n) : 0 < fdeg n * ∫ v, J.div v := mul_pos d J.pos
  have lifts : ∀ᶠ p in l, Lifts (c p) (τ p ∘ₗ profileDivisor Γ) := spreads.mono fun p s => (em _).elim (s · |>.1.lifts) fun z =>
    ⟨by simp [zero p z], by simp [zero p z, band_eq_zero_of_not_isFinite (h.fixed p) (z ·.1)]⟩
  have none {p} (k : Lifts (c p) (τ p ∘ₗ profileDivisor Γ)) (no : ¬IsFinite (c p)) (φ : 𝒯) : (τ p ∘ₗ profileDivisor Γ) φ = 0 :=
    have a := supply.1 φ.2; let ⟨W, w, top, _⟩ := exists_shadow a 2
    ((k.mono (mem_weightDominated a) w.mem top).trans_eq ((k.plain w).trans (band_eq_zero_of_not_isFinite (h.fixed p) no _))).antisymm (k.1 (mem_weightDominated a) a.1)
  have split (J : Fibre R n) (p) : orderAt R o c p (0, J.div, 0) = orderAt R o c p (0, J.whole, 0) - orderAt R o c p (0, J.whole ⊓ J.depth • crossings R, 0) := by
    simp [← map_sub]
  have bounds (J : A) : ∀ᶠ p in l, 0 ≤ orderAt R o c p (0, J.1.div, 0) ∧ orderAt R o c p (0, J.1.div, 0) ≤ orderAt R o c p (0, J.1.whole, 0) ∧
      orderAt R o c p (0, J.1.whole, 0) ≤ (c p).zFin J.1.prime := by
    obtain ⟨J, m⟩ := J
    replace m := has J m
    have e : balance R n (0, spot R (some J.prime), 0) = (0, (pencil R le J.prime).div, 0) := by simp [balance, Triple.deg₁, Triple.deg₂, integral_spot, pencil]
    have prime : (0, spot R (some J.prime), 0) ∈ named R n 𝔼 := ⟨first_mem (pencil R le J.prime).3, e ▸ (h.obeys _).first⟩
    filter_upwards [h.nonneg, h.legs J.prime] with p k legs
    refine ⟨k _ m.div le_rfl (.of_forall fun _ => sub_nonneg.2 inf_le_left) .rfl, split J p ▸ sub_le_self _ (k _ m.inf le_rfl
      ((J.stable.inf ((exists_crossings R).choose_spec.1.smul J.depth_pos.le)).nonneg) .rfl), ?_⟩
    have := k _ (sub_mem prime (Submodule.smul_mem _ (fdeg n : ℝ) m.whole)) (by simp) (J.le.mono fun v l => sub_nonneg.2 (mul_le_mul_of_nonneg_left l d.le))
      (.of_forall (by simp))
    rw [map_sub, map_smul, orderAt_eq prime.1, e, legs.1] at this
    exact le_of_mul_le_mul_left (by simpa [Triple.deg₁, Triple.deg₂, integral_spot] using this) d
  refine ⟨lifts, fun J => ⟨_, inv_pos.2 (scale J), (bounds J).mono fun p k => ⟨div_nonneg k.1 (scale J).le, ?_⟩⟩, fun J φ ψ div => ?_, fun J φ ψ apart => ?_⟩
  · rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (k.2.1.trans k.2.2) (scale J).le
  · obtain ⟨t, t0, div⟩ := div
    have k := h.divides r J.1.stable (has J J.2).1 (supply.1 φ.2) (supply.1 ψ.2) t0 div
    refine ⟨_, mul_pos t0 (scale J), ?_⟩
    filter_upwards [lifts, spreads, bounds J, eventually_pairs (count.image _) (fun _ m => span m.1) (fun _ m => span m.1.mem) (orderAt R o c · ∘ₗ .inl ..)
      (Q := fun p x y => IsFinite (c p) → min (t * orderAt R o c p (0, J.1.whole, 0)) x ≤ y)
      (fun _ => isClosed_imp isOpen_const (isClosed_le (by fun_prop) (by fun_prop))) k] with p lifts s b k
    by_cases fin : IsFinite (c p)
    swap; rw [none lifts fin, none lifts fin]; exact min_le_right ..
    obtain ⟨s, eq⟩ := s fin.1
    rw [fibreAt, mul_assoc, mul_div_cancel₀ _ (scale J).ne']
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨f, m, lo, x⟩ := (r.exists_between s (h.fixed p) (supply.1 φ.2) (half_pos e)).1
    obtain ⟨g, m', hi, y⟩ := (r.exists_between s (h.fixed p) (supply.1 ψ.2) (half_pos e)).2
    replace k := k f ⟨m, lo⟩ g ⟨m', hi⟩ fin
    rw [← eq f m, ← eq g m'.mem, min_le_iff] at k
    exact min_le_iff.2 (k.imp (fun _ => by dsimp; linarith [mul_le_mul_of_nonneg_left b.2.1 t0.le]) fun _ => by dsimp; linarith)
  have m := has J J.2; have a := within_profileDivisor (supply.1 φ.2); have b := within_profileDivisor (supply.1 ψ.2)
  obtain ⟨C, C0, k⟩ := (h.obeys J.1.prime).apart (B := crossings R) (exists_crossings R).choose_spec ⟨m.2.1, m.2.2⟩ ⟨a.1, a.2, a.3, Set.subset_univ _⟩
    ⟨b.1, b.2, b.3, ((Set.disjoint_image_of_injective (Fast.isOpenEmbedding_incl Γ).injective apart).mono a.4 b.4).subset_compl_left⟩
  have depth := J.1.depth_pos
  have m' : (0, J.1.depth • crossings R, 0) ∈ named R n 𝔼 := by simpa using Submodule.smul_mem _ J.1.depth m.2
  refine ⟨C / J.1.depth + 1, by positivity, ?_⟩
  filter_upwards [lifts, spreads, bounds J, h.finite J.1.prime, (h.obeys J.1.prime).ord_inf ⟨m.1.1, m.1.2⟩ ⟨m'.1, m'.2⟩ ⟨m.3.1, m.3.2⟩,
    eventually_pairs (l := l) (A := {f ∈ trueEquationBands R n 𝔼 | f ≤ profileDivisor Γ φ}) (B := {f ∈ trueEquationBands R n 𝔼 | f ≤ profileDivisor Γ ψ}) (count.image _) (fun _ m => span m.1)
      (fun _ m => span m.1) (orderAt R o c · ∘ₗ .inl ..) (Q := fun p x y => IsFinite (c p) → min x y ≤ C * orderAt R o c p (0, crossings R, 0))
      (fun _ => isClosed_imp isOpen_const (isClosed_le (by fun_prop) (by fun_prop))) fun f x g y =>
        ((h.finite J.1.prime).and (k ⟨x.1.1, x.1.2⟩ ⟨y.1.1, y.1.2⟩ x.2 y.2)).mono fun p k fin => by
          simp only [LinearMap.comp_apply, ← orderAt_finite x.1.1 fin, ← orderAt_finite y.1.1 fin, ← orderAt_finite m.2.1 fin]; exact k.2 (k.1 fin)]
    with p lifts s b finite inf k pos
  have z0 := (c p).zFin_nonneg J.1.prime
  change _ ≤ _ * (c p).zFin J.1.prime
  by_cases fin : IsFinite (c p)
  swap; rw [none lifts fin]; exact min_le_of_left_le (by positivity)
  obtain ⟨s, eq⟩ := s fin.1
  replace inf : o (balance R n _) p = min (o (balance R n _) p) (o (balance R n _) p) := inf (finite fin).1
  rw [orderAt_finite m.3.1 fin, orderAt_finite m.1.1 fin, orderAt_finite m'.1 fin] at inf
  rw [fibreAt, div_pos_iff_of_pos_right (scale J), split, inf, sub_pos, min_lt_iff, or_iff_right (lt_irrefl _),
    show ((0, J.1.depth • crossings R, 0) : Triple L' Z) = J.1.depth • (0, crossings R, 0) by simp, map_smul, smul_eq_mul, ← lt_div_iff₀' depth] at pos
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨f, m, lo, x⟩ := (r.exists_between s (h.fixed p) (supply.1 φ.2) e).1
  obtain ⟨g, m', lo', y⟩ := (r.exists_between s (h.fixed p) (supply.1 ψ.2) e).1
  replace k := k f ⟨m, lo⟩ g ⟨m', lo'⟩ fin
  grw [← eq f m, ← eq g m', pos.le, b.2.2, min_le_iff, mul_div_assoc', mul_div_right_comm] at k
  exact min_le_iff.2 (k.imp (fun _ => by dsimp; linarith) fun _ => by dsimp; linarith)

end FormsAsCovers.Cover.GraphMeasures
