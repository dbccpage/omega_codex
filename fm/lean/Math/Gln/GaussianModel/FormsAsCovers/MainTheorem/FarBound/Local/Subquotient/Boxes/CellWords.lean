import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HallInequality

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Submodule
open Filter (atTop eventually_ge_atTop eventually_gt_atTop)
open Words (Ops Pair length Acts)
open Tiles (Grid Free AreTied cone gauge_sup_le map_comm le_of_null null_mono null_sup lift_mem like_scaled)
open Tiles.Space (gc mul_mono mul_map mul_null)
open scoped ENNReal

variable {K F P G N : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r k n T : ℕ} {D₀ : S.Excess} {f : P → ℝ} {Γ Γ' : Grid K F} {𝓐 : Subring F} {δ ε σ u : ℝ}

variable (S r D₀) in
structure Reference : Type 1 where
  grid : Grid K F
  free : Free grid
  [algebra : Algebra ℚ free.R]
  [big : RamanujanBound.BigLength free.R]
  eq : length free.values = free.G
  rows : Rows S r D₀ free.toSpace
  {f : P → ℝ}
  cross : Cross S f
  wide : 0 ≤ cross.width
  𝓜 : Filter (free.N → F)
  models : free.HasModels 𝓜
  sec {D : P → ℝ} {v : free.N} : D ∈ S.cone → v ∈ rows.row D → ∀ᶠ σ : free.N → F in 𝓜, σ v ∈ S.sec D
  row (t n : ℕ) : ∃ c : ℕ, free.row t n ≤ rows.row (c • cross.A)
  fibre : cross.z ∈ S.cone
  mem : grid.ξ ∈ S.sec (f - cross.z)
  inv : ∃ η ∈ S.sec cross.z, grid.ξ * η = 1

attribute [instance] Reference.algebra Reference.big

structure Reference.Reaches (R : Reference S r D₀) (X : Cross S f) (Γ : Grid K F) (σ u : ℝ) : Prop where
  pos : 0 < u
  area : R.free.u = σ * u
  width : R.cross.width * R.rows.u = X.width * u
  le : ∃ c : ℕ, R.cross.A ⊔ (X.U - R.cross.U) ≤ c • (X.A + X.z)
  scalar : ∃ γ ∈ S.sec (X.A - X.z), IsUnit γ ∧ (∀ a, Commute γ a) ∧ ∀ n, ∀ᶠ p : ℕ in atTop, ∃ n', ∀ t, ∀ a ∈ R.grid.sec t n, γ ^ p * a ∈ Γ.sec t n'

theorem HasBoundedFibreZeros.mul {c γ μ n'} (h : HasBoundedFibreZeros Γ T n c μ) (unit : IsUnit γ) (le : ∀ t, ∀ a ∈ Γ.sec t n, γ * a ∈ Γ'.sec t n') : HasBoundedFibreZeros Γ' T n' (γ * c) μ := by
  obtain ⟨κ, ν, h, a, b⟩ := h
  obtain ⟨γ, rfl⟩ := unit
  refine ⟨κ, ν, ?_, a, le_trans (by gcongr; simpa using rank_mul_le_right (↑γ⁻¹ : F) (γ * c)) b⟩
  clear a b
  induction h with
  | zero => simpa using .zero
  | add e _ l m h => simpa only [mul_add, mul_assoc] using h.add e l (le _ _ m)

theorem keeps_word {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {φ : F →+* Module.End V.R N} {Λ : Degrees K F} {Z : Submodule V.R N}
    (z : ∀ ⦃c⦄, ∀ a ∈ Λ.sec c, Z.map (φ a) ≤ Z) {x} (h : Acts Λ 𝓐 x) : word (length V) φ 𝓐 Z ≤ (word (length V) φ 𝓐 Z).comap (φ x) := by
  obtain m | ⟨⟨c, m⟩, comm⟩ := h
  · exact fun _ => mem_word m
  refine closure_le_comap (Gauge.eq_zero _ (map_le_iff_le_comap.2 (times_le.2 fun a i v j => ?_)))
  rw [mem_comap, ← Module.End.mul_apply, ((comm a i).map φ).eq]; exact mem_times (φ := φ) (L := 𝓐) i (z x m ⟨v, j, rfl⟩)

theorem Cross.eventually_length_le_width_mul (X : Cross S f) (B : Bundle S r D₀) (tame : X.degrees.IsTame 𝓐) (pos : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    B.G (B.mul 𝓐 (B.row (X.poles r k + n • f))) (B.row (X.poles r k - k • X.U + n • f)) ≤ .ofReal ((X.width * B.u + ε) * k * n) := by
  have u0 := B.pos
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt pos (B.u * (r + 1) ^ 2 * S.dot X.A f)
  have root : 1 < √(1 + θ) := Real.lt_sqrt_of_sq_lt (by simpa)
  obtain ⟨⟨c, le⟩, O, above⟩ := And.intro (tame (.ofReal √(1 + θ)) (ENNReal.one_lt_ofReal.2 root)) (D₀.exists_offset root)
  filter_upwards [eventually_linear (add_lt_add_right small (X.width * B.u)) (B.u * (θ * (2 * (r + 1) ^ 2) * S.dot X.A f + (1 + θ) * (c * S.dot X.A f + O.lin f)) + 1)] with k slope
  have mem : X.poles r k - k • X.U ∈ S.cone := ((X.band.smul k).mono (n := (r + 1) ^ 2 * (k + 1 + 1)) (le_mul_of_one_le_of_le (Nat.one_le_pow' ..) (by omega))).2
  obtain ⟨D, eD⟩ : ∃ D, X.poles r k - k • X.U = D := ⟨_, rfl⟩
  obtain ⟨E, eE⟩ : ∃ E, X.poles r k + c • X.A = E := ⟨_, rfl⟩
  have lt : B.u * ((1 + θ) * (S.dot E f + O.lin f) - S.dot D f) < (X.width * B.u + ε) * k := by
    simp only [← eD, ← eE, map_add, map_sub, poles, map_nsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul _ (S.dot _ f), width] at slope ⊢
    push_cast; linarith
  filter_upwards [eventually_linear lt (B.u * ((1 + θ) * O.square E - S.dot D D) / 2)] with n near
  have m := add_mem mem (nsmul_mem X.fast.1 n)
  have top := add_mem (add_mem (X.poles_mem (r := r) (n := k)) (nsmul_mem X.fast.1 n)) (nsmul_mem X.mem c)
  have big : B.G (B.mul 𝓐 (B.row (X.poles r k + n • f))) ⊥ ≤ .ofReal (1 + θ) * .ofReal (B.u * O.square (X.poles r k + n • f + c • X.A) / 2) := by
    grw [le B.G B.φ _, B.G.mono_left (B.mul_row c), B.small top, above _ top, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_left_comm B.u,
      mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  rw [← B.G.add_of_le ((B.mono (add_le_add_left (sub_le_self _ (nsmul_nonneg X.U_nonneg k)) _)).trans (le_times 𝓐.one_mem)) bot_le, ← ENNReal.ofReal_mul (by positivity)] at big
  have square (D) : S.dot (D + n • f) (D + n • f) = S.dot D D + 2 * n * S.dot D f := by
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, X.null, S.comm f D]; ring
  have := S.nonneg m m
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add_right (B.large m) _).trans big)).trans ((ENNReal.ofReal_sub _ (by positivity)).ge.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [eD, show X.poles r k + n • f + c • X.A = E + n • f by rw [← eE]; abel, Surface.Offset.square, square, square, map_add, map_nsmul, nsmul_eq_mul]
  rw [Surface.Offset.square] at near; linarith

namespace Reference

variable (R : Reference S r D₀)

abbrev bundle : Bundle S r D₀ := ⟨R.free.toSpace, R.rows⟩

theorem reaches_self (area : R.free.u = σ * R.rows.u) : R.Reaches R.cross R.grid σ R.rows.u := by
  obtain ⟨η, -, inv⟩ := R.inv
  refine ⟨R.rows.pos, area, rfl, ⟨1, by simpa [R.cross.nonneg] using R.cross.z_nonneg⟩, _, S.mono (sub_le_sub_right R.cross.fast.2.2.2 _) R.mem,
    ⟨⟨_, η, inv, (R.grid.central η).2.symm.trans inv⟩, rfl⟩, (R.grid.central · |>.2), fun n => .of_forall fun p => ⟨n + p, fun t a m => ?_⟩⟩
  induction p with
  | zero => simpa
  | succ p h => simpa only [pow_succ', mul_assoc, (R.grid.central (_ * a)).2.eq] using! R.grid.mul h R.grid.mem.2

theorem eventually_short (tame : R.cross.degrees.IsTame 𝓐) (pos : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ ⦃L T⦄, R.free.mul L (R.free.row T 1) ≤ R.free.G.closure (R.free.mul 𝓐 (R.cross.hi R.bundle 0)) →
    R.free.G (R.free.mul L (R.free.row T 1)) ⊥ ≠ ∞ → ∀ᶠ n : ℕ in atTop, ∃ t ≥ k, R.free.G (R.free.mul L (R.free.row T n) ⊔ R.free.mul 𝓐 (R.rows.row (R.cross.poles r k + n • R.f)))
      (R.free.mul 𝓐 (R.rows.row (t • R.cross.A - k • R.cross.U))) ≤ .ofReal ((R.cross.width * R.rows.u + ε) * k * n) := by
  let X := R.cross; let B := R.bundle
  let W (D) := B.mul 𝓐 (B.row D)
  let γ (j : ℕ) := B.φ (R.grid.ξ ^ j)
  have central (j a) : Commute (γ j) (B.φ a) := ((R.grid.central a).2.pow_left j).map B.φ
  have next (j) (Z : B.Sub) : Z.map (γ (j + 1)) = (Z.map (γ 1)).map (γ j) := by simp only [γ, pow_add, map_mul, Module.End.mul_eq_comp, map_comp]
  have shift (j) : ∀ D, (W D).map (γ j) ≤ W (D + j • R.f) := by
    induction j with
    | zero => simp [γ, Module.End.one_eq_id]
    | succ j h =>
      intro D
      rw [next, ← mul_map (central 1), succ_nsmul', ← add_assoc]
      exact (map_mono (mul_mono (B.keeps D X.fast.1 (by simpa using S.mono (sub_le_self _ X.z_nonneg) R.mem)))).trans (h _)
  filter_upwards [X.eventually_length_le_width_mul B tame (half_pos pos), eventually_linear (half_lt_self pos) 2] with k band large L T sub fin
  obtain ⟨c, near⟩ : ∃ c : ℕ, B.G (B.mul L (R.free.row T 1)) (W (X.poles r k + c • X.A)) < 1 := by
    have mono : Monotone fun c : ℕ => W (X.poles r k + c • X.A) := fun _ _ l => mul_mono (B.mono (add_le_add_right (nsmul_le_nsmul_left X.nonneg l) _))
    rw [← iInf_lt_iff, ← B.G.iSup_right mono.directed_le (i := 0) (ne_top_of_le_ne_top fin (B.G.anti_right bot_le))]
    refine (null_mono (B.G.le_closure_iff.1 sub) ((gc _).l_iSup.trans_le (iSup_mono fun c => ?_))).trans_lt one_pos
    exact mul_mono (B.mono (add_le_add_left (nsmul_nonneg X.nonneg _) _))
  let Z := W (X.poles r k + c • X.A)
  have step : Z ≤ W (X.poles r k) ⊔ (W (X.poles r k + c • X.A - k • X.U) ⊔ Z.map (γ 1)) := by
    obtain ⟨η, mem, inv⟩ := R.inv
    have spans : X.Spans r k 1 (X.poles r k) := by simp [Cross.Spans, Cross.poles, -nsmul_eq_mul]
    rw [← mul_map (central 1), ← Tiles.Space.mul_sup, ← Tiles.Space.mul_sup]
    refine mul_mono ((spans.le B c).trans (sup_le_sup_left (sup_le_sup_left (fun v m => ⟨B.φ η v, B.congr (by module) (B.keeps _ R.fibre mem ⟨v, m, rfl⟩), ?_⟩) _) _))
    simpa [γ] using congr(B.φ $inv v)
  filter_upwards [band, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (B.G.real Z ⊥)] with n band n0 long
  have deep : k ≤ (r + 1) ^ 2 * (k + 1 + 1) := le_mul_of_one_le_of_le (Nat.one_le_pow' ..) (by omega)
  refine ⟨(r + 1) ^ 2 * (k + 1 + 1) + c + n, by omega, ?_⟩
  let Y := W (((r + 1) ^ 2 * (k + 1 + 1) + c + n) • X.A - k • X.U)
  let H := W (X.poles r k + n • R.f)
  have rel {j} (l : j ≤ n) : W (X.poles r k + c • X.A - k • X.U + j • R.f) ≤ Y := mul_mono <| B.mono <| by
    grw [nsmul_le_nsmul_right X.fast.2.2.2 j, nsmul_le_nsmul_left X.nonneg l, Cross.poles]; exact le_of_eq (by module)
  have all {j} (l : j ≤ n) : Z.map (γ j) ≤ Z.map (γ n) ⊔ (H ⊔ Y) := by
    induction l using Nat.decreasingInduction with
    | self => exact le_sup_left
    | of_succ j l h =>
      refine (map_mono step).trans ?_
      rw [Submodule.map_sup, Submodule.map_sup, ← next, ← sup_assoc]
      exact sup_le (le_sup_of_le_right (sup_le_sup ((shift ..).trans (mul_mono (B.mono (add_le_add_right (nsmul_le_nsmul_left X.fast.2.2.1 l.le) _)))) ((shift ..).trans (rel l.le)))) h
  have one {j} (l : j ≤ n) : B.G (B.mul L ((R.free.row T 1).map (γ j))) (Z.map (γ n) ⊔ (H ⊔ Y)) ≤ 1 := by
    rw [mul_map (central j)]; exact (B.G.anti_right (all l)).trans ((B.G.map_le ..).trans near.le)
  have rows (j) (l : j < n) : B.G (B.mul L (R.free.row T (j + 1))) (Z.map (γ n) ⊔ (H ⊔ Y)) ≤ (j + 1 : ℕ) := by
    induction j with
    | zero => simpa [γ, Module.End.one_eq_id] using one l.le
    | succ j h =>
      have lead : B.G (R.free.row T (j + 1 + 1)) ((R.free.row T 1).map (γ (j + 1)) ⊔ R.free.row T (j + 1)) = 0 := by simpa [γ] using (R.free.monic.pow (j + 1)).lead T 0
      grw [le_of_null (mul_null lead L), Tiles.Space.mul_sup, B.G.sup_le_add, one l.le, h (by omega), Nat.cast_succ (j + 1), add_comm]
  replace rows := rows (n - 1) (by omega)
  rw [Nat.sub_add_cancel n0] at rows
  replace band : B.G H Y ≤ _ := (B.G.anti_right ((le_times 𝓐.one_mem).trans ((mul_mono (B.mono (X.more c))).trans (rel le_rfl)))).trans band
  have tail : B.G (Z.map (γ n)) Y ≤ .ofReal n := (B.G.map_left ..).trans_le <| (B.G.anti_right bot_le).trans <|
    (ENNReal.le_ofReal_iff_toReal_le (B.word_ne tame (add_mem X.poles_mem (nsmul_mem X.mem c)) ⊥) n.cast_nonneg).2 long
  have := R.wide; have := R.rows.pos
  refine (B.G.triangle _ (Z.map (γ n) ⊔ (H ⊔ Y)) Y).trans <| (add_le_add ((gauge_sup_le (le_sup_of_le_right le_sup_left)).trans rows)
    ((B.G.sup_le_add ..).trans (add_le_add tail ((gauge_sup_le le_rfl).trans band)))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add n.cast_nonneg (by positivity), ← ENNReal.ofReal_add n.cast_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right large n.cast_nonneg])

end Reference

structure Cross.Cell (X : Cross S f) (𝓐 : Subring F) (k : ℕ) {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] (φ : F →+* Module.End V.R N) (Z Z' : Submodule V.R N)
    (Q : Pair N V) : Prop where
  hi : Q.hi = word (length V) φ 𝓐 Z
  lo : Q.lo = word (length V) φ 𝓐 Z'
  le : Z' ≤ Z
  stable ⦃c : ℕ⦄ : ∀ a ∈ X.degrees.sec c, Z.map (φ a) ≤ Z
  stable' ⦃c : ℕ⦄ : ∀ a ∈ X.degrees.sec c, Z'.map (φ a) ≤ Z'
  depth : ∀ t ≥ k, ∀ a ∈ S.sec (t • X.A - k • X.U), Z.map (φ a) ≤ Z'

theorem Cross.map_le_lo (X : Cross S f) (B : Bundle S r D₀) (m G) {t a} (l : k ≤ t) (mem : a ∈ S.sec (t • X.A - k • X.U)) : (X.hi B G).map (B.φ a) ≤ X.lo B k m G :=
  le_sup_of_le_left ((B.map_loc _ ((X.band.smul k).mono l).2 mem G).trans (B.loc_le _ t))

set_option maxHeartbeats 800000 in
theorem Reference.Reaches.eventually_tied [Serves K F] [Algebra ℚ F] {R : Reference S r D₀} {X : Cross S f} (h : R.Reaches X Γ σ u) (tame : R.cross.degrees.IsTame 𝓐) {x₀ x : G → F}
    (acts : ∀ g, Acts R.cross.degrees 𝓐 (x₀ g)) (acts' : ∀ g, Acts X.degrees 𝓐 (x g)) (pos : 0 < δ) (δ1 : δ ≤ 1) : ∀ᶠ k : ℕ in atTop, ∀ T ⦃L : Set (FreeRing G)⦄, 1 ∈ L →
    L.EqOn (FreeRing.lift x₀) (FreeRing.lift x) →
    (∀ c : ℕ, R.free.G (R.free.mul (FreeRing.lift x '' L) (R.rows.row (c • R.cross.A))) ⊥ ≠ ∞) → ∀ᶠ n : ℕ in atTop, ∃ n', ∀ ⦃Q₀ : Pair R.free.N R.free.values⦄,
      Q₀.hi = word (length R.free.values) R.free.φ 𝓐 (R.cross.hi R.bundle 0) → Q₀.lo = word (length R.free.values) R.free.φ 𝓐 (R.cross.lo R.bundle k n 0) →
      ∀ ⦃V : Bound.Flat.Values⦄ ⦃N ι : Type⦄ [AddCommGroup N] [Module V.R N] [Fintype ι] ⦃φ : F →+* Module.End V.R N⦄ ⦃Z Z' : ι → Submodule V.R N⦄ ⦃Q : ι → Pair N V⦄ ⦃a : ℝ⦄,
        0 < a → (∀ i, X.Cell 𝓐 k φ (Z i) (Z' i) (Q i)) →
        (∀ ⦃c μ⦄, HasBoundedFibreZeros Γ (T + 1) n' c μ → ∑ i, cone (length V) (φ c) (Z i) (Z' i) ≤ .ofReal (((1 + δ) * σ * μ + δ * k) * a)) →
        ∑ i, length V (Q i).hi (Z i ⊔ (Q i).lo) ≤ .ofReal (δ * k * a) → (X.width - δ) * k * a ≤ ∑ i, (Q i).space.len →
          AreTied L (8 * ((X.width + 4) * δ * k * (n * u))) (Q₀.ops (R.free.φ <| x₀ ·)) (n * u / a) (.pi fun i => (Q i).ops (φ <| x ·)) := by
  have u0 := h.pos; have u1 := R.free.pos
  have σ0 : 0 < σ := pos_of_mul_pos_left (h.area ▸ u1) u0.le
  have w0 : 0 ≤ X.width := nonneg_of_mul_nonneg_left (h.width ▸ mul_nonneg R.wide R.rows.pos.le) u0
  obtain ⟨⟨c, dom⟩, γ, mem, unit, central, grid⟩ := And.intro h.le h.scalar
  have clears (t k : ℕ) : ∀ᶠ p : ℕ in atTop, ∀ a ∈ S.sec (t • R.cross.A - k • R.cross.U), a * γ ^ p ∈ S.sec ((2 * p) • X.A - k • X.U) := by
    have power (p : ℕ) : γ ^ p ∈ S.sec (p • (X.A - X.z)) := by
      induction p with
      | zero => simpa using S.one
      | succ p h => rw [pow_succ, succ_nsmul]; exact S.mul h mem
    filter_upwards [eventually_ge_atTop ((t + k) * c)] with p l a m
    refine S.mono (sub_nonpos.1 (le_trans (le_of_eq (by module)) (sub_nonpos.2 ((add_le_add (nsmul_le_nsmul_right (le_sup_left.trans dom) t)
      (nsmul_le_nsmul_right (le_sup_right.trans dom) k)).trans (le_trans (le_of_eq (by module)) (nsmul_le_nsmul_left (add_nonneg X.nonneg X.z_nonneg) l)))))) (S.mul m (power p))
  have stable (D) ⦃c⦄ (a) (m : a ∈ R.cross.degrees.sec c) : (R.cross.hi R.bundle D).map (R.free.φ a) ≤ R.cross.hi R.bundle D :=
    (R.bundle.map_loc _ (nsmul_mem R.cross.mem c) m D).trans (R.bundle.loc_le _ c)
  filter_upwards [R.eventually_short tame (mul_pos pos u0), eventually_linear (mul_pos pos u0) (8 * R.free.u)] with k short large T L one agree bounded
  have sub (n) : R.free.mul (FreeRing.lift x '' L) (R.free.row T n) ≤ word (length R.free.values) R.free.φ 𝓐 (R.cross.hi R.bundle 0) :=
    times_le.2 <| Set.forall_mem_image.2 fun e i v m => (agree i ▸ lift_mem (S := subspaceStabilizer₂ R.free.φ _) (fun g => keeps_word (V := R.free.values) (stable 0) (acts g)) e) v <|
      le_word ((R.row T n).elim fun c l => R.bundle.row_le_loc _ c (zero_add _).ge (l m))
  filter_upwards [short ((sub 1).trans_eq (by rw [R.eq]; rfl)) ((R.row T 1).elim fun c l => ne_top_of_le_ne_top (bounded c) (R.free.G.mono_left (mul_mono l))),
    eventually_gt_atTop 0] with n ⟨t, deep, short⟩ n0
  obtain ⟨t', row⟩ := R.row T n
  obtain ⟨p, ⟨n', grid⟩, low, high, more⟩ := ((grid (n + 1)).and ((clears t k).and ((clears (t' + ((r + 1) ^ 2 * (k + 1 + 1) + n)) 0).and (eventually_ge_atTop k)))).exists
  refine ⟨n', fun Q₀ hi lo V N ι _ _ _ φ Z Z' Q a a0 cell cones fills big => ?_⟩
  have c0 : 0 ≤ n * u / a := by positivity
  have le (i) : Z' i ≤ (Q i).lo := le_word.trans (cell i).lo.ge
  let W := (target (Γ := R.grid) (n := n + 1) (T := T + 1) (u := σ * a) (d := 2 * δ * k * a) (x := x) (φ := φ) (Z := fun i => (Z i).map (φ (γ ^ p))) (P := Q)
    (fun i g => ⟨(cell i).hi ▸ keeps_word (cell i).stable (acts' g), (cell i).lo ▸ keeps_word (cell i).stable' (acts' g)⟩)
    (fun i => by rw [(cell i).hi, (cell i).lo]; exact word_mono le_rfl (cell i).le)
    (fun i c => map_le_iff_le_comap.1 ((map_comm (((central _).pow_left p).map φ)).ge.trans (map_mono ((cell i).stable _ (X.degrees.const 0 c)))))
    pos.le (by positivity) (by positivity) fun c μ cheap => by
      have := cheap.mem.2
      refine (Finset.sum_le_sum fun i _ => ((length V).triangle _ (Z i ⊔ (Q i).lo) _).trans (add_le_add le_rfl ?_)).trans <|
        (Finset.sum_add_distrib.trans_le (add_le_add fills (cones (cheap.mul (unit.pow p) grid)))).trans_eq ?_
      · rw [((central c).pow_left p).eq, map_mul, cone, Module.End.mul_eq_comp, map_comp]
        exact (gauge_sup_le le_sup_right).trans (Gauge.anti_right _ (sup_le_sup_left (le i) _))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf).scaled c0 (u' := n * R.free.u) (d' := 2 * δ * k * (n * u)) (by rw [h.area]; field_simp) (by field_simp)
  have words {D} {Y Y' : ι → Submodule V.R N} (m : D ∈ S.cone) (e : ∀ i, Y' i = word (length V) φ 𝓐 (Y i)) (l : ∀ b ∈ S.sec D, ∀ i, (Z i).map (φ (b * γ ^ p)) ≤ Y i) :
      R.free.mul 𝓐 (R.rows.row D) ≤ modelled R.𝓜 (into φ (fun i => (Z i).map (φ (γ ^ p))) Y') := by
    obtain rfl := funext e
    refine times_le.2 fun b i v j => keeps_modelled (D := into φ (fun i => (Z i).map (φ (γ ^ p))) (word (length V) φ 𝓐 <| Y ·)) R.models
      (mul_mem_into fun _ _ => mem_word i) (le_modelled (fun v j => (R.sec m j).mono fun σ s => ?_) j)
    rintro i _ ⟨z, m, rfl⟩; exact le_word (l _ s i ⟨z, m, by rw [map_mul]; rfl⟩)
  have upper := words (nsmul_mem R.cross.mem (t' + ((r + 1) ^ 2 * (k + 1 + 1) + n))) (cell · |>.hi) fun b m i =>
    (cell i).stable (c := 2 * p) _ (by simpa only [zero_smul, sub_zero] using! high b (by rwa [zero_smul, sub_zero]))
  have thin : R.cross.poles r k + n • R.f ≤ ((r + 1) ^ 2 * (k + 1 + 1) + n) • R.cross.A := by grw [nsmul_le_nsmul_right R.cross.fast.2.2.2 n, add_smul, Cross.poles]
  have alike := like_scaled (Ops.pi fun i => (Q i).ops (φ <| x ·)) c0
  have room : 0 ≤ δ * k * (n * u) := by positivity
  obtain ⟨U, X', Y', Γ, a, b, tie⟩ := W.areTied R.models R.eq n0 pos.le (ℓ := (X.width + δ) * k * (n * u)) (η := (X.width + 4) * δ * k * (n * u))
    (by linarith [mul_le_mul_of_nonneg_right large n.cast_nonneg, mul_le_mul_of_nonneg_right δ1 room, mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ n * R.free.u)]) (R := Q₀)
    (fun g => ⟨hi ▸ keeps_word (V := R.free.values) (stable 0) (acts g),
      lo ▸ keeps_word (V := R.free.values) (fun _ a m => (Submodule.map_sup ..).trans_le (sup_le_sup (stable _ a m) (stable _ a m))) (acts g)⟩) one agree
    (H := R.free.mul (FreeRing.lift x '' L) (R.free.row T n) ⊔ R.free.mul 𝓐 (R.rows.row (R.cross.poles r k + n • R.f)))
    (Y := R.free.mul 𝓐 (R.rows.row (t • R.cross.A - k • R.cross.U))) le_sup_left
    (le_inf ((sup_le (sub n) ((mul_mono (R.bundle.row_le_loc _ _ (thin.trans (zero_add _).ge))).trans (Gauge.le_closure ..))).trans hi.ge)
      (sup_le (times_le.2 <| Set.forall_mem_image.2 fun e _ v m => keeps_modelled R.models (W.keeps e).1
        (upper (le_times 𝓐.one_mem (R.rows.mono (nsmul_le_nsmul_left R.cross.nonneg le_self_add) (row m)))))
        ((mul_mono (R.rows.mono (thin.trans (nsmul_le_nsmul_left R.cross.nonneg le_add_self)))).trans upper)))
    (le_inf (((mul_mono (le_sup_of_le_left (R.bundle.row_le_loc _ t))).trans (Gauge.le_closure ..)).trans lo.ge)
      (words ((R.cross.band.smul k).mono deep).2 (cell · |>.lo) fun b m i => (cell i).depth _ (by omega) _ (low b m)))
    (by
      rw [hi, lo, R.eq, word, Gauge.closure_left]
      exact Gauge.eq_zero _ ((mul_mono (Cross.layer_spans R.bundle k n)).trans (Tiles.Space.mul_sup.trans_le (sup_le_sup le_sup_right (Gauge.le_closure ..)))))
    (by positivity) (short.trans_eq (by rw [h.width]; ring_nf))
    (by
      have := (ENNReal.ofReal_le_iff_le_toReal Q₀.finite).1 <| (R.cross.area_le R.bundle (b := k) (m := n) tame 𝓐.one_mem (zero_mem _)).trans_eq <|
        show _ = length R.free.values Q₀.hi Q₀.lo by rw [hi, lo, R.eq, word, word, Gauge.closure_left, Gauge.closure_right]
      change k * R.cross.width * (n * R.rows.u) ≤ Q₀.space.len at this
      linarith [congr(k * n * $h.width), mul_nonneg w0 room])
    (by
      have := mul_le_mul_of_nonneg_left big c0
      rw [mul_left_comm, div_mul_cancel₀ _ a0.ne'] at this
      rw [alike.len, Ops.len_pi]; linarith [mul_nonneg w0 room])
  exact ⟨U, X', Y', Γ, a, ⟨b.type.trans ((one_smul ..).trans alike.type), fun y z => b.zero y (alike.zero y z)⟩, tie⟩

end FormsAsCovers.Summit.Far.Boxes
