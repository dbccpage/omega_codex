import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.UniformTransport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Cones
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Set Transport Layers
open Grand.Limit (Divisors IsConvex majorant)

variable {P : Type} [Divisors P] {d r : ℕ} {X : Summit.Model P d}

section
variable {I : Type} {H : I → (convex P).Convex} {l : Filter I} {t t' : ∀ i, Test (H i)} {D} {h h' : ∀ i, Deg (H i)} {ω : ℝ → ℝ} {a a' b ε : ℝ}

theorem test_bound_add₂ (p : HasNormBoundUpToThinness X l t D h ω a ε) (q : HasNormBoundUpToThinness X l t' D h ω a' ε) (pos : 0 ≤ ε) (le : a + a' ≤ b + ε) : HasNormBoundUpToThinness X l (t + t') D h ω b (3 * ε) := by
  obtain ⟨⟨ι, _, x, θ, w, m, p⟩, κ, _, x', θ', w', m', q⟩ := And.intro p q
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim x x', Sum.elim θ θ', .mono ⟨Sum.rec w.1 w'.1, Sum.rec w.2 w'.2, Sum.rec w.3 w'.3⟩ (by linarith), by simp; linarith,
    (p.and q).mono fun i k _ E f => (abs_add_le (value (t i) E) (value (t' i) E)).trans ?_⟩
  have : gauges (h i) (Sum.elim x x') (Sum.elim θ θ') E = gauges (h i) x θ E + gauges (h i) x' θ' E := Fintype.sum_sum_type _
  have p := k.1 f; have q := k.2 f
  dsimp only at p q ⊢
  nlinarith only [this, p, q, le, size_nonneg (h i) E]

theorem deep_more (k : Deep X l t D h a) (a0 : 0 ≤ a) (n : ∀ᶠ i in l, IsConvex (h i).1 ∧ IsConvex (h' i - h i).1) : Deep X l t D h' (cost d 1 * a) := fun ω lim ε ε0 => by
  have one := cost_one_le_constant d 1; have le := cost_const_one_le_slip d
  have s0 : 0 < enlargementConstant d := by linarith
  obtain ⟨ι, _, b, θ, w, m, k⟩ := k lim (min (ε / enlargementConstant d) 1) (by positivity)
  have small := (le_div_iff₀' s0).1 (min_le_left (ε / enlargementConstant d) 1)
  have pos : 0 < min (ε / enlargementConstant d) 1 := by positivity
  refine ⟨ι, _, _, θ, (w.heavier s0.le).mono (by nlinarith), by simp only [mul_assoc, ← Finset.mul_sum]; grw [m, small], (k.and n).mono fun i ⟨k, x, y⟩ =>
    (k.more x y (by positivity) w le_rfl (by simp) le_rfl).mono fun _ E => ?_⟩
  simp only [one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) (size_nonneg ..)) le_rfl

end

abbrev _root_.FormsAsCovers.Summit.Layers.Family.ray (F : Family X) {u : P → ℝ} (p : 0 ≤ u) (m : u ∈ F.base) : Family X :=
  { F with
    base := ((smulAddHom ℝ (P → ℝ)).flip u).range
    posPart := by rintro _ ⟨c, rfl⟩; exact ⟨max c 0, funext fun q => by simp [posPart, max_mul_of_nonneg _ _ (p q)]⟩
    scaled := by
      rintro _ ⟨c, rfl⟩
      obtain ⟨x, x0, k : F.Dom x u⟩ := F.scaled m
      refine ⟨(|c| + 1) * x, by positivity, Family.Dom.mono (F := F) (x := |c| * x) ?_ (by linarith)⟩
      obtain e | e := abs_choice c
      exacts [by simpa [e] using k.smul (abs_nonneg c), by simpa [e] using (k.smul (abs_nonneg c)).neg] }

variable (X) in
structure Scale where
  {I : Type}
  l : Filter I
  N : I → ℝ
  pos (i) : 0 < N i
  lim : Tendsto N l atTop
  (H U B : (convex P).Convex)
  large : X.IsBig H
  big : X.IsBig U
  maj : majorant ∈ Deg U
  deg : U.1 ∈ Deg H
  ample : ∃ c > (0 : ℝ), U.1 - c • H.1 ∈ (convex P).Convex
  mem : B.1 ∈ Deg H
  nonneg : 0 ≤ B.1
  base : AddSubgroup (P → ℝ)
  posPart {u} : u ∈ base → u⁺ ∈ base
  sub {u} : u ∈ base → ∃ x > (0 : ℝ), (convex P).Dominates (x • B.1) u

namespace Scale
variable (S : Scale X) {b A f u : P → ℝ} {κ : ℝ}

structure Fits (b : P → ℝ) : Prop where
  le : S.B.1 - b ∈ (convex P).Convex
  ge : ∃ κ > (0 : ℝ), b - κ • S.B.1 ∈ (convex P).Convex

theorem fits : S.Fits S.B := ⟨sub_self S.B.1 ▸ zero_mem _, 1, one_pos, by rw [one_smul, sub_self]; exact zero_mem _⟩

variable {S}

theorem Fits.convex (k : S.Fits b) : b ∈ (convex P).Convex := let ⟨_, p, m⟩ := k.2; sub_add_cancel b _ ▸ add_mem m ((Summit.convex P).Convex.smul_mem p.le S.B.2)

theorem Fits.mem (k : S.Fits b) : b ∈ Deg S.H := Model.mem_deg_of_dominates S.mem ⟨add_mem S.B.2 k.convex, k.1⟩

abbrev Fits.family (k : S.Fits b) : Family X where
  l := S.l
  N := S.N
  pos := S.pos
  H _ := S.H
  h i := ⟨S.U + S.N i • b, add_mem S.deg (Submodule.smul_mem _ _ k.mem)⟩
  big _ := S.large
  ample i := S.ample.imp fun c => .imp_right fun m => show S.U.1 + S.N i • b - c • S.H.1 ∈ (Summit.convex P).Convex by
    rw [add_sub_right_comm]; exact add_mem m ((Summit.convex P).Convex.smul_mem (S.pos i).le k.convex)
  base := S.base
  posPart := S.posPart
  scaled m := by
    obtain ⟨⟨x, p, dom⟩, κ, q, m⟩ := And.intro (S.sub m) k.2
    refine ⟨x / κ, by positivity, fun i => ?_⟩
    have rest := (Summit.convex P).Convex.smul_mem (div_pos p q).le (add_mem S.U.2 ((Summit.convex P).Convex.smul_mem (S.pos i).le m))
    constructor
    · convert add_mem rest ((Summit.convex P).Convex.smul_mem (S.pos i).le dom.1) using 1; match_scalars <;> field_simp; simp
    · convert add_mem rest ((Summit.convex P).Convex.smul_mem (S.pos i).le dom.2) using 1; match_scalars <;> field_simp; simp

variable (S A f) in
structure IsSlow : Prop where
  shape : X.AreShapes fun _ : Unit => A
  grid : ∃ (r : ℕ) (s : Fin r → P → ℝ), X.IsGrid f s ∧ X.Covers (f + ∑ j, s j) S.B ∧ ∃ x > (0 : ℝ), ∃ c : ℕ, x • ∑ j, s j ≤ A ∧ A ≤ (c * x) • ∑ j, s j
  le : S.B.1 - (2 : ℝ) • A ∈ (convex P).Convex
  mem : f ∈ S.base

namespace IsSlow
variable (s : S.IsSlow A f)
include s

theorem convex : A ∈ (convex P).Convex := (s.shape.choose_spec ()).convex

theorem fits (m : κ ∈ Ioc 0 (1 / 2)) : S.Fits (A + κ • S.B.1) :=
  ⟨by convert add_mem ((Summit.convex P).Convex.smul_mem one_half_pos.le s.le) ((Summit.convex P).Convex.smul_mem (sub_nonneg.2 m.2) S.B.2) using 1; module,
    κ, m.1, (add_sub_cancel_right A _).symm ▸ s.convex⟩

theorem arePolar {J : Type} {l : Filter J} {N κ : J → ℝ} {c : ℝ} {h F : J → Deg S.H} (c0 : 0 < c) (dom : S.B.1 - c • f ∈ (Summit.convex P).Convex) (N0 : 0 ≤ N)
    (large : Tendsto (κ * N) l atTop) (small : Tendsto κ l (𝓝 0)) (eh : ∀ j, (h j).1 = S.U + N j • (A + κ j • S.B.1))
    (eF : ∀ j, (F j).1 = (⌊c * (κ j * N j)⌋₊ : ℝ) • f) : ArePolar X (H := fun _ => S.H) l h F := by
  obtain ⟨r, t, G, cover, x, x0, k₀, lo, hi⟩ := s.grid
  obtain ⟨C, cover⟩ := cover.scale G.nonneg S.nonneg
  obtain ⟨k, shape, lk⟩ := ((Model.AreShapes.smul (.of fun _ : J => s.shape.choose_spec ()) N0).eventually.and (eventually_ge_atTop k₀)).exists
  have t0 : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun j _ => (G.segment j).1
  have f0 := G.first.1
  have cf : f ∈ (Summit.convex P).Convex := by simpa using G.convex_box (t := 0) zero_le_one fun _ => le_rfl
  have cv {j} (p : 0 ≤ κ j * N j) := add_mem ((Summit.convex P).Convex.smul_mem (N0 j) s.convex) ((Summit.convex P).Convex.smul_mem p S.B.2)
  refine G.arePolar S.big S.maj (k := k) (g := fun j => ⌊c * (κ j * N j)⌋₊) (A := (N · • A)) (fun y => ?_)
    ((large.eventually_ge_atTop 0).mono fun j p => ⟨eF j, show _ ∈ (Summit.convex P).Convex by convert cv p using 1; rw [eh]; module⟩) fun w w0 => ?_
  · filter_upwards [(tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (large.const_mul_atTop c0))).eventually_ge_atTop y,
      (large.atTop_mul_const x0).eventually_ge_atTop y, small.eventually_le_const one_pos] with j p q one
    have n : 0 ≤ N j := N0 j
    refine ⟨shape j, p, fun _ => N j * x, fun _ => q.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left n one) x0.le), by rw [← Finset.smul_sum, mul_smul]; gcongr,
      .of_nonneg (sub_nonneg.2 (le_add_of_nonneg_of_le (fun p => (Grand.Limit.majorant_pos p).le) ?_))⟩
    rw [← Finset.smul_sum, smul_add, smul_smul _ (N j * x), mul_left_comm (k : ℝ), mul_smul (N j)]
    exact le_add_of_nonneg_of_le (by positivity) (smul_le_smul_of_nonneg_left (hi.trans (by gcongr)) n)
  obtain ⟨M, M0, hM⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const c0).eventually_ge_atTop (2 * C))).exists
  refine ⟨M, M0, ?_⟩
  filter_upwards [large.eventually_ge_atTop 1, (large.const_mul_atTop c0).eventually_ge_atTop 2,
    (small.const_mul (C : ℝ)).eventually_le_const (u := w * x) (by simp; positivity)] with j one two narrow
  rw [Pi.mul_apply] at one two
  have n : 0 ≤ N j := N0 j
  have A0 := (smul_nonneg x0.le t0).trans lo
  have B0 := smul_nonneg (zero_le_one.trans one) S.nonneg
  have H0 := S.big.nonneg
  have fast : C * (κ j * N j) ≤ M * ⌊c * (κ j * N j)⌋₊ := by nlinarith [Nat.lt_floor_add_one (c * (κ j * N j)), M.cast_nonneg (α := ℝ)]
  rw [eh, smul_add, smul_smul, mul_comm (N j), ← add_assoc]
  refine .of_add (by positivity) w0.le (by positivity) (add_mem ((Summit.convex P).Convex.smul_mem n s.convex) ((Summit.convex P).Convex.smul_mem (by positivity) cf))
    ((Summit.convex P).Convex.smul_mem (by positivity) S.B.2) B0 ((cover (S.big.smul w0) _ one).mono (sub_le_sub_right (fun p => ?_) _))
  generalize ∑ j, t j = T at *
  have a := mul_le_mul_of_nonneg_left (lo p) (mul_nonneg w0.le n)
  have b := mul_nonneg w0.le (B0 p)
  dsimp at a b ⊢
  linarith [mul_le_mul_of_nonneg_right fast (f0 p), mul_le_mul_of_nonneg_right narrow (mul_nonneg n (t0 p))]

end IsSlow

variable [NeZero d]

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_fibre : ∃ δ > (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → ∀ ⦃S : Scale X⦄ ⦃A f⦄ (s : S.IsSlow A f) ⦃t⦄ ⦃D D' : S.I → Set (P → ℝ)⦄ ⦃a c⦄, 0 ≤ c →
    (∀ i ⦃Y : X.Over⦄ ⦃E : Y.Cx S.H⦄, IsFine (D' i) (S.fits.family.h i) E → IsFine (D i) (S.fits.family.h i) E) →
    (∀ ⦃κ⦄ (m : κ ∈ Ioc 0 (1 / 2)) i, AreSmall X.self (D i) (δ • (s.fits m).family.h i)) →
    (∀ ε > 0, ∀ ⦃κ⦄ (m : κ ∈ Ioc 0 (1 / 2)), ∃ t', (s.fits m).family.Deep t' D c ∧ (s.fits m).family.HasDeepNormOnLayer t' D f ε ∧ S.fits.family.Deep (t - t') D' (a + ε)) →
    S.fits.family.Deep t D' a := by
  obtain ⟨C, C0, δ, δ0, moves⟩ := exists_uniformly d
  have s0 := slight_pos d; have := price_one_le_frameConstant d
  refine ⟨min δ (slight d / 2), by positivity, fun P _ X spare S A f s t D D' a c c0 sub small each ω lim ε ε0 => ?_⟩
  obtain ⟨η, η0, le⟩ := exists_pos_mul_lt (div_pos ε0 three_pos) (C * (2 * price d ^ 3) + 1)
  obtain ⟨x, x0, dom⟩ := S.sub s.mem
  have mf := Model.mem_deg_of_dominates (Submodule.smul_mem _ x S.mem) ⟨dom.1, dom.2⟩
  obtain ⟨_, _, G, -⟩ := s.grid
  have f0 := G.first.1
  have cf : f ∈ (convex P).Convex := by simpa using G.convex_box (t := 0) zero_le_one fun _ => le_rfl
  obtain ⟨e, he⟩ : ∃ e, e = min δ (slight d / 2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have room {y z : ℝ} (y0 : 0 ≤ y) (l : y * x ≤ z) : (convex P).Dominates (z • S.B.1) (y • f) := by
    have := (convex P).Convex.smul_mem (sub_nonneg.2 l) S.B.2
    exact ⟨by convert add_mem this ((convex P).Convex.smul_mem y0 dom.1) using 1; module, by convert add_mem this ((convex P).Convex.smul_mem y0 dom.2) using 1; module⟩
  have m (j : ℕ) : (1 / (j + 1) / 2 : ℝ) ∈ Ioc 0 (1 / 2) := ⟨by positivity, by grw [← j.cast_nonneg]; simp⟩
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  rw [zero_div] at zero
  obtain ⟨κ, m, zero⟩ : ∃ κ : ℕ → ℝ, (∀ j, κ j ∈ Ioc 0 (1 / 2)) ∧ Tendsto κ atTop (𝓝 0) := ⟨_, m, zero⟩
  let F (j : ℕ × S.I) : Deg S.H := (⌊e / x * (κ j.1 * S.N j.2)⌋₊ : ℝ) • ⟨f, mf⟩
  have floor (j i) := Nat.floor_le (mul_pos (div_pos e0 x0) (mul_pos (m j).1 (S.pos i))).le
  obtain ⟨p, T, mem, main⟩ := moves spare (s.arePolar (l := atTop.curry S.l) (N := (S.N ·.2)) (κ := (κ ·.1)) (h := fun j => (s.fits (m j.1)).family.h j.2) (F := F)
    (div_pos e0 x0) (one_smul ℝ S.B.1 ▸ (room (by positivity) (by grw [div_mul_cancel₀ _ x0.ne', he, min_le_right, slight_le_one]; norm_num)).2) (S.pos ·.2 |>.le)
    (tendsto_atTop.2 fun y => eventually_curry_iff.2 (.of_forall fun j => (S.lim.const_mul_atTop (m j).1).eventually_ge_atTop y))
    (fun _ k => eventually_curry_iff.2 ((zero.eventually k).mono fun _ k => .of_forall fun _ => k)) (fun _ => rfl) fun _ => rfl) c0
    (B := 2 * price d ^ 3 * η) (by positivity) lim (ε / 3) (by positivity)
  obtain ⟨j, mem, late⟩ := ((eventually_curry_iff (p := (· ∈ T)).1 mem).and ((zero.const_mul (1 + p * e)).eventually_le_const (u := 1 / 2) (by simp))).exists
  obtain ⟨t', all, fibre, near⟩ := each η η0 (m j)
  have κ0 := (m j).1
  have fits {y : ℝ} (i) (y0 : 0 ≤ y) (l : y ≤ e / x * (κ j * S.N i)) : (convex P).Dominates (e • ((s.fits (m j)).family.h i).1) (y • f) := by
    have k := room (z := e * (κ j * S.N i)) y0 (by grw [l]; field_simp; rfl)
    have := (convex P).Convex.smul_mem e0.le (add_mem S.U.2 ((convex P).Convex.smul_mem (S.pos i).le s.convex))
    exact ⟨by convert add_mem this k.1 using 1; module, by convert add_mem this k.2 using 1; module⟩
  replace small := he ▸ small (m j)
  have nef (i) := ((s.fits (m j)).family.ample i).nef
  have less {D i y} (l : e ≤ y) (k : AreSmall X.self D (e • (s.fits (m j)).family.h i)) := k.more (h' := (s.fits (m j)).family.h i) (nef i) (by simp) (e0.le.trans l) l
  have e1 : e ≤ slight d / 2 := he ▸ min_le_right ..
  have sm : (s.fits (m j)).family.Small D := fun i => less (by linarith) (small i)
  have more (i) := Layers.small_insert (Z := F (j, i)) (small i) (smul_nonneg (Nat.cast_nonneg _) f0) (let k := fits i (Nat.cast_nonneg _) (floor j i); ⟨k.1, k.2⟩)
  replace fibre := Family.Small.deep (F := (s.fits (m j)).family.ray f0 s.mem) sm (u := (e / x * κ j) • f) (c := e / x * κ j) fibre η0.le ⟨_, rfl⟩ (by positivity)
    (by rw [posPart_of_nonneg f0]) (.mono (fun i => (smul_smul (S.N i) (e / x * κ j) f).symm ▸ fits i (by have := S.pos i; positivity) (le_of_eq (by ring))) e1)
  replace fibre := Family.imp (F := (s.fits (m j)).family) (t' := t') (D' := fun i => insert (F (j, i)).1 (D i)) fibre le_rfl fun i Y E fine =>
    have p : 0 ≤ (F (j, i)).1 := smul_nonneg (Nat.cast_nonneg _) f0
    let ⟨_, r⟩ := (frames d).2 S.large ((s.fits (m j)).family.ample i) Y
    ⟨(fine.fewer (subset_insert ..)).on p ((Frame.killedByEquation_iff p).2 (r.kills (less (by linarith [slight_le d]) (more i)) fine (.inl rfl)))
      ((smul_le_smul_of_nonneg_right (floor j i) f0).trans_eq (by change _ = S.N i • _; module)), rfl⟩
  obtain ⟨ι, _, b, θ, w, sum, k⟩ := main (l := map (Prod.mk j) S.l) mem (t := (t' ·.2)) (D := (D ·.2))
    (Eventually.of_forall (f := S.l) fun i => ⟨S.large, (s.fits (m j)).family.ample i, less (he ▸ min_le_left ..) (more i)⟩) all fibre (h' := (S.fits.family.h ·.2))
    (Eventually.of_forall (f := S.l) fun i => by
      have := S.pos i
      have l : p * ⌊e / x * (κ j * S.N i)⌋₊ * x ≤ (1 / 2 - κ j) * S.N i := by grw [floor, ← late]; field_simp; linarith
      have k := (convex P).Convex.add_mem ((convex P).Convex.smul_mem (half_pos this).le s.le) (room (by positivity) l).2
      refine Eq.subst (motive := (· ∈ (convex P).Convex)) (Eq.symm ?_) k
      change S.U.1 + S.N i • S.B.1 - (S.U.1 + S.N i • (A + κ j • S.B.1) + p • (_ : ℝ) • f) = _
      module)
  have := test_bound_add₂ (near lim (ε / 3) (by positivity)) (t' := t') ⟨ι, _, b, θ, w, sum, Eventually.mono (f := S.l) k fun i k _ _ f => k (sub i f)⟩ (b := a) (by positivity) (by linarith)
  rwa [sub_add_cancel, mul_div_cancel₀ _ three_ne_zero] at this

end Scale
end FormsAsCovers.Summit.Boundary
