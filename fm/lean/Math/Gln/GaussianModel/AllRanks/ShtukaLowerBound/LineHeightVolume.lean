import Gln.GaussianModel.AllRanks.ShtukaLowerBound.TwoFarCycles
import Gln.GaussianModel.AllRanks.CountingFunctions.LegIncrement
import Gln.GaussianModel.AllRanks.Volume.VolumeGrowth
import Gln.GaussianModel.AllRanks.Heights.FarHeight.SmallDirections

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand.Count FarHeightComposite
open scoped Classical
variable {L : Lin} [World L] [Arith L] {n m : ℕ} [HasField n]

structure Legs [NeZero n] (S : Finset (FarHeightComposite L n)) (a : Fin 2 → FarHeightComposite L n) (M : Fin 2 → Sys (Sht (matrices L) n)) : Prop where
  leg (i) : (Sht.scaling _ n).Leg (a i).height (M i)
  finite (i) : IsFinite (M i)
  zero (i) : (heights S).Size (M i) 0
  apart (i j) : j ≠ i → Count.Sizes.Size {(a i).height} (M j) 0

theorem TameData.frequently [NeZero n] (D : TameData L n) {A : (Sht (matrices L) n).Sub Unit} : ∃ᶠ B in 𝓝 A, D.T B :=
  Metric.nhds_basis_ball.frequently_iff.2 fun ε e => (D.dense A ε e).imp fun _ => And.symm

theorem TameData.exists_isFinite [NeZero n] (D : TameData L n) {A : (Sht (matrices L) n).Sub Unit} {ε : ℝ} (ne : A ≠ ⊤) (e : 0 < ε) :
    ∃ B, dist B A < ε ∧ IsFinite (sys ⊤ B) :=
  let ⟨B, b, near, ne⟩ := (D.frequently.and_eventually (Eventually.and (Metric.ball_mem_nhds A e) (eventually_ne_nhds ne))).exists
  ⟨B, near, isFinite_sys (Sys.over_sys.2 ⟨Class.top _, trivial, by simpa [exc] using rk_strictMono ne.lt_top⟩) (D.bdl b)⟩

section
variable [NeZero n] {S : Finset (FarHeightComposite L n)} {E β : Type} [AddCommGroup E] [Module ℚ E] [Fintype β] {d : ℕ}

theorem Tracks.cauchy {l l' : Filter ℕ} {v w ψ} (a : Tracks S l v fun _ => ψ) (b : Tracks S l' w fun _ => ψ) :
    ∀ h ∈ heights S, h.matrixSizes.Agree (l.curry l') (fun p => v p.1) fun p => w p.2 := forall_heights.2 fun s m =>
  s.agree_of_gap (ψ := fun _ => ψ) ((a.gap m).comp (tendsto_fst.mono_left curry_le_prod)) ((b.gap m).comp (tendsto_snd.mono_left curry_le_prod))

theorem TameData.exists_gains (D : TameData L n) {u : E → _} (U : Volume.IsUnits (Sht.scaling _ n) (heights S) (hyperfilter ℕ) u)
    (𝓢 : Stable (Sht.scaling _ n) (heights S) (hyperfilter ℕ) d) {e : β → E} {ψ : β → Test (Fin n) ℝ} (h : ∀ j, Tracks S (hyperfilter ℕ) (u (e j)) fun _ => ψ j)
    (pos : 0 < Volume.vol (U.numbers 𝓢) (cube e)) : ∃ A, D.T A ∧ (sys ⊤ A).Over (Sht.consts _ n) ⊤ ∧ ∀ S', ∃ N : ℕ, ∀ t ≥ (1 : ℝ), ∃ (s : ℝ) (p : ℕ),
      (heights S').Size ((Sht.scaling _ n).flow s (sys ⊤ A) ^ p) (N * t) ∧ (heights S).Gains d N ((Sht.scaling _ n).flow s (sys ⊤ A) ^ p) t := by
  obtain ⟨A, C, g⟩ := U.exists_gains_box 𝓢 (ψ := e) pos fun j ε p =>
    let ⟨i, h⟩ := ((eventually_all_finset _).2 fun s m => eventually_curry_iff.1 ((h j).cauchy (h j) s m ε p)).exists; ⟨u (e j) i, h⟩
  obtain ⟨B, tame, o, g⟩ := (D.frequently.and_eventually g).exists
  refine ⟨B, tame, o, fun S' => ?_⟩
  obtain ⟨b, size⟩ := isFinite_sys o (D.bdl tame) S'
  have b0 := size.nonneg
  generalize (2 * Fintype.card β : ℝ) = c at g
  refine ⟨⌈c * b⌉₊ + C, fun t one => ?_⟩
  obtain ⟨s, s0, p, le, g⟩ := g t one
  have t0 := one_pos.trans_le one
  exact ⟨s, p, ((size.flow scales_heights s0).pow p).mono (by grw [← Nat.le_add_right _ C, ← Nat.le_ceil, ← mul_assoc, le, mul_right_comm]), g.mono le_rfl (C.le_add_left _)⟩

end

variable (n) in
def slowExponents : Submodule ℚ (ℕ → Exponent n) where
  carrier := {ψ | ∃ b, ∀ i, masses (ψ i) ≤ b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun i => (map_add_le_add ..).trans (add_le_add (a i) (b i))⟩
  smul_mem' q _ := fun ⟨_, a⟩ => ⟨_, fun i => (map_smul_eq_mul masses (q : ℝ) _).trans_le (mul_le_mul_of_nonneg_left (a i) (norm_nonneg _))⟩

theorem FarData.first_round [NeZero n] [HasFarUnits (matrices L) n] [NeZero m] (F : FarData L n m) (rank : frank n = m + 1) (μ) (D : TameData L n) {a M} (legs : Legs (F.lines μ) a M) :
    (∃ e : Fin m ⊕ Fin m → Exponent n, (∀ j, (e j).exponentFieldMirror.exponentFieldMirror = e j) ∧ ∀ v : _ → ℕ → _, (∀ j, Tracks (F.lines μ) (hyperfilter ℕ) (v j) fun _ => e j) →
      ∃ N, ∀ a : ℕ, ∀ᶠ i in hyperfilter ℕ, (FarHeightComposite.heights (F.lines μ)).Gains (m + m) N ((Sht.scaling _ _).box (cubeSys (Sht.consts _ _) v i) 0 a) (2 ^ a)) ∧
    ∀ S, ∃ N : ℕ, ∀ t ≥ 1, ∃ V, (FarHeightComposite.heights S).Size V (N * t) ∧ (FarHeightComposite.heights (F.lines μ)).Gains (m + m) N V t := by
  have r := Sht.rich_shtuka_constants (matrices L) n
  have m0 := NeZero.pos m
  obtain ⟨ψ, simplex, z⟩ := exists_simplex n rank
  obtain ⟨e, eq⟩ : ∃ e : Fin m → Exponent n, ∀ j, (e j).val = ψ j.succ - ψ 0 :=
    ⟨fun j => ⟨ψ j.succ - ψ 0, by simp [z], by simp [MeasureTheory.integral_sub, Test.integrable, simplex.integral]⟩, fun _ => rfl⟩
  have even (j) : (e j).exponentFieldMirror.exponentFieldMirror = e j := Exponent.ext (by simp [eq, z])
  obtain ⟨N, gains⟩ := F.gains_edges μ simplex eq even
  obtain ⟨b, size⟩ := masses_edges e
  replace size (i : ℕ) := size (2 ^ i) (one_le_pow₀ one_le_two)
  obtain ⟨u, tracks⟩ := exists_tracks (F.lines μ)
  choose f late good using fun i : ℕ => (Eventually.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop i)) <| (Set.finite_Iic i).eventually_all.2 fun a le =>
    gains a (2 ^ i) (pow_le_pow_right₀ one_le_two le) _ fun j => tracks (f := id) Nat.hyperfilter_le_atTop fun _ => edges e (2 ^ i) j).exists
  replace tracks := tracks (tendsto_atTop_mono late (tendsto_id.mono_left Nat.hyperfilter_le_atTop))
  have U := isUnits_of_tracks (E := slowExponents n) (π := fun i => .mk' (·.1 i |>.val) fun _ _ => rfl) (fun ψ => tracks ψ.1)
    fun s h ψ => ⟨_, fun i => F.size_le μ (ψ.2.choose_spec i) s h⟩
  let far (j) : slowExponents n := ⟨fun i => edges e (2 ^ i) j, b, fun i => size i j⟩
  let fixed (R : ℕ) (j) : slowExponents n := ⟨fun _ => edges e (2 ^ R) j, b, fun _ => size R j⟩
  obtain ⟨𝓢, one⟩ := exists_stable_vol (d := m + m) U far
    { rich := r, scales := scales_heights, bounded := bounded_cube U far
      size_le := .of_forall fun i => (size_cubeSys r _ i).trans_eq (by simp)
      gains := ⟨N, .of_forall fun a => Nat.hyperfilter_le_atTop ((eventually_ge_atTop a).mono fun i => good i a)⟩
      upLow := ⟨IsFinite, .mul, fun ne e => let ⟨B, near, x⟩ := D.exists_isFinite ne e; ⟨B, _, near, x, (x _).choose_spec⟩,
        Scaling.DimLe.up_hidden (𝒯 := IsFinite) (fun _ => ⟨_, .one⟩) .mul (fun _ p x => x.flow p) (by convert D.dim; simp [rank]; ring) r scales_heights legs.leg legs.finite
          legs.zero legs.apart fun N x _ i => by simpa [FarHeightComposite.heights] using x {a i}, (F.gains_tame μ rank D).imp fun _ h => ((eventually_ge_atTop 1).mono h).frequently⟩ }
  obtain ⟨R, pos⟩ := exists_vol_pos U 𝓢 far one fixed (b := F.c⁻¹ * b)
    (fun R j => forall_heights.2 fun s h => (tracks _).within h fun i => F.size_le μ (by cases j <;> exact size ..) s h)
    fun a => ⟨a, gains a _ le_rfl _ fun j => tracks _⟩
  have fix (j) := tracks fun _ => edges e (2 ^ R) j
  obtain ⟨A, -, -, h⟩ := D.exists_gains U 𝓢 (e := fixed R) fix pos
  refine ⟨⟨edges e (2 ^ R), Sum.rec (fun j => (mirror_mirror_stretch (by positivity) _).trans (by rw [even]; rfl)) fun j => Exponent.ext (mirror_cube _), fun v h =>
    gains_of_vol_pos U 𝓢 (fixed R) pos (by omega) fun j => .of_sum fun s mem => agree_of_sizes ((h j).cauchy (fix j) s mem)⟩,
    fun S => (h S).imp fun _ h t one => let ⟨_, _, h⟩ := h t one; ⟨_, h⟩⟩

end Grand.Lower
