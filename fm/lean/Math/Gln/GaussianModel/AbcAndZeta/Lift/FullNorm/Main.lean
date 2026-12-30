import Gln.ForMathlib.Analysis.Integral.StepApproximation
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Criterion
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile AdelicModel Set
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.DigitProfile

variable {κ : Type} {d : κ → ℕ} {n : ℕ} {lo hi : ℝ} {γ δ : ModP.Profile}

variable (d lo hi) in
def column : ModP.Profile →ₗ[ℝ≥0] κ → DigitProfile where
  toFun γ k := onLowDigits (d k) (γ.onArc lo hi)
  map_add' _ _ := by
    ext k i μ
    by_cases i < d k <;> by_cases μ ∈ Ioc lo hi <;> simp [*, -mem_Ioc]
  map_smul' _ _ := by
    ext k i μ
    by_cases i < d k <;> by_cases μ ∈ Ioc lo hi <;> simp [*, -mem_Ioc]

theorem column_apply {k i μ} :
    column d lo hi γ k i μ = if i < d k ∧ μ ∈ Ioc lo hi then γ μ else 0 := by
  by_cases i < d k <;> by_cases μ ∈ Ioc lo hi <;> simp [column, *, -mem_Ioc]

theorem isSupportedIn_column (le : ∀ k, d k ≤ n) (k) :
    (column d lo hi γ k).IsSupportedIn n lo hi := by
  grind [IsSupportedIn, column_apply]

theorem column_mono (le : γ ≤ δ) : column d lo hi γ ≤ column d lo hi δ :=
  fun _ _ μ => by grind [column_apply, le μ]

theorem eq_sum_column [Fintype κ] [DecidableEq κ] {a : κ → DigitProfile}
    (inside : ∀ k, (a k).IsSupportedIn n lo hi) :
    a = ∑ k, ∑ j ∈ .range n, column (Pi.single k (j + 1)) lo hi (a k j - a k (j + 1)) := by
  ext k i μ
  let f (j) : ℝ := a k (max i j) μ
  have term (j) : column (Pi.single k (j + 1)) lo hi (a k j - a k (j + 1)) k i μ =
      f j - f (j + 1) := by
    obtain le | lt := le_or_gt i j
    · have zero (off : μ ∉ Ioc lo hi) (l) : a k l μ = 0 := by_contra fun ne => off (inside k ne).2
      have drop := NNReal.coe_sub ((a k).antitone j.le_succ μ)
      by_cases μ ∈ Ioc lo hi <;> simp [f, column_apply, le_add_right, *, -mem_Ioc]
    · simp [f, column_apply, lt.le, lt.not_ge, lt]
  calc (a k i μ : ℝ) = f 0 - f n := by simp [f, (inside k).apply_eq_zero_of_le]
    _ = ∑ j ∈ .range n, (f j - f (j + 1)) := (Finset.sum_range_sub' f n).symm
    _ = _ := by
      rw [Finset.sum_apply, sum_apply, Finset.sum_eq_single k _ (by simp)]
      · simp [term, sum_apply]
      · simp +contextual [sum_apply, column_apply, eq_comm]

end ModP.DigitProfile

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  [DecidableEq κ] {a b c : κ → DigitProfile} {V H : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α}
  {d : κ → ℕ} {lo hi : ℝ}

local notation "τ" => limitDigitFiltration A
local notation "ζ" => digitPoint (A := A)

local notation "𝓛" => range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)

namespace HasFullNorm

theorem limitDigitFiltration_add_coneAdd (h : A.HasFullNorm a V) {ξ}
    (absorbs : A.AbsorbsTranslation a H ξ)
    (hH : IsLocal H) (obtuse : ⟪τ a V, ξ⟫ ≤ 0) : τ a (V + H) ∔ ξ = τ a V ∔ ξ := by
  have compact := h.isCompactlySupported
  have near : dist (τ a (V + H) ∔ ξ) ξ ≤ ‖τ a V‖ := by
    grw [dist_coneAdd_self, A.norm_limitDigitFiltration_le compact,
      ← h.norm_limitDigitFiltration_sq,
      Real.sqrt_sq (EuclideanCone.norm_nonneg _)]
  have difference : A.AbsorbsTranslation a V (τ a (V + H) ∔ ξ) := by
    simpa using (A.absorbsTranslation_limitDigitFiltration compact (h.isLocal.add hH)).coneAdd
      (absorbs.smul_of_le le_rfl (-1))
  have full : ⟪τ a V, ξ⟫ + ‖τ a V‖ ^ 2 ≤ ⟪τ a V, τ a (V + H) ∔ ξ⟫ := by
    grw [obtuse, zero_add, h.norm_limitDigitFiltration_sq,
      h.profileInner_le_inner difference compact]
  rw [eq_coneAdd_of_dist_le near full, coneAdd_comm]

theorem lifts_and_eq_coneAdd (h : A.HasFullNorm a V) {x y : A} [IsCentered x]
    (absorbs : A.AbsorbsTranslation c V (A.reduce x)) (hc : ∀ k, (c k).IsCompactlySupported)
    (near : dist x y ^ 2 ≤ profileInner a a)
    (small : ⟪ζ a V, y⟫ + profileInner a a ≤ profileInner a c) :
    A.reduce (ζ a V) = τ a V ∧ x = y ∔ ζ a V := by
  have gain : ⟪ζ a V, y⟫ + profileInner a a ≤ ⟪ζ a V, x⟫ := by
    grw [small, h.profileInner_le_inner absorbs hc,
      A.inner_limitDigitFiltration_le_inner_digitPoint]
  have long : profileInner a a ≤ ‖ζ a V‖ ^ 2 := by
    linarith [inner_sub_inner_le (ζ a V) x y, two_mul_le_add_sq ‖ζ a V‖ (dist x y)]
  have short : ‖ζ a V‖ ^ 2 ≤ profileInner a a :=
    h.norm_limitDigitFiltration_sq ▸ A.norm_digitPoint_sq_le
  exact ⟨(hasFullNorm_and_reduce_eq h.isCompactlySupported h.isLocal long).2,
    eq_coneAdd_of_dist_le (le_of_sq_le_sq (near.trans long) (EuclideanCone.norm_nonneg _))
      (by grw [short, gain])⟩

variable (h : A.HasFullNorm a V) (hb : A.HasFullNorm b H)
    (sum : A.HasFullNorm (b + a) (V + H)) {s : ℝ≥0}
  (level : ∀ k, b k = (b k + a k) ⊓ s • 1)
include h hb sum level

theorem lifts_and_coneAdd_info_eq {C : ℝ≥0} (le : b + a ≤ C • 1) {β : Type}
    {G : SampleSpace → β} (hG : Uniform G)
    (indep : Independent Z G) (hV : V.FactorsThrough G) (hH : H.FactorsThrough Z) {x : A}
    [IsCentered x] (lifts : A.reduce x = τ (b + a) (V + H)) :
    A.reduce (ζ a V) = τ a V ∧
      x ∔ s • info _ G ∔ C • info _ Z = (ζ a V ∔ s • info _ G) ∔ (ζ b H ∔ C • info _ Z) := by
  have embeds := A.isConeEmbedding_reduce
  set f : A := s • info _ G
  set g : A := C • info _ Z
  have on_G : DependsOnVar f G := (dependsOnVar_info hG.isLocal).nnreal_smul s
  have on_Z : DependsOnVar g Z := (dependsOnVar_info indep.left).nnreal_smul C
  have on_H : DependsOnVar (ζ b H) Z := dependsOnVar_digitPoint.mono hH
  have on_V : DependsOnVar (ζ a V) G := dependsOnVar_digitPoint.mono hV
  have apart : Independent G H := indep.symm.mono .rfl hH
  have hx : A.AbsorbsTranslation (b + a) (V + H) (A.reduce x) :=
    lifts ▸ A.absorbsTranslation_limitDigitFiltration sum.isCompactlySupported sum.isLocal
  have hf : A.AbsorbsTranslation b V (A.reduce f) := A.absorbsTranslation_info hG.isLocal hV
    fun k i μ => congr($(level k) i μ).trans_le (min_le_right ..)
  have hg : A.AbsorbsTranslation (b + a) H (A.reduce g) :=
    A.absorbsTranslation_info indep.left hH le
  have absorbs : A.AbsorbsTranslation (b + a) V (A.reduce (x ∔ f ∔ g)) := by
    simpa [embeds.map_coneAdd] using (hx.coneAdd hf.zero).coneAdd (hg.smul_of_le le_rfl (-1))
  have moved : τ b (V + H) ∔ A.reduce f = τ b H ∔ A.reduce f := add_comm H V ▸
    hb.limitDigitFiltration_add_coneAdd hf h.isLocal
      ((inner_comm ..).trans (A.inner_limitDigitFiltration_info hb.isCompactlySupported apart)).le
  have near := calc dist (x ∔ f ∔ g) (ζ b H ∔ f ∔ g)
    _ ≤ dist (x ∔ f) (ζ b H ∔ f) := dist_coneAdd_right_le ..
    _ ≤ dist (A.reduce (x ∔ f)) (τ b H ∔ A.reduce f) := by
        grw [← A.nearest_coneAdd_info hb.isCompactlySupported apart,
          ← A.isConeEmbedding_reduce_centered.dist_nearest_le,
          A.isConeEmbedding_reduce_centered.nearest_apply ⟨x ∔ f, IsCentered.mem⟩]
        rfl
    _ ≤ dist (τ (b + a) (V + H)) (τ b (V + H)) := by
        grw [← moved, embeds.map_coneAdd, dist_coneAdd_right_le, lifts]
    _ = ‖τ a (V + H)‖ := by rw [sum.limitDigitFiltration_add, coneAdd_comm, dist_coneAdd_self]
  have regroup : ζ b H ∔ f ∔ g = ζ b H ∔ g ∔ f := indep.coneAdd_right_comm on_H on_G on_Z
  have seen := calc ⟪ζ a V, ζ b H ∔ f ∔ g⟫
    _ = ⟪ζ a V, f⟫ := by
        rw [regroup, inner_comm, indep.inner_coneAdd_left (on_H.coneAdd on_Z) on_G on_V, inner_comm]
    _ ≤ profileInner a (s • 1) := by
        grw [EuclideanCone.inner_smul_right,
          A.inner_digitPoint_info_le h.isCompactlySupported hG hV,
          profileInner_smul_right, profileInner_one_right]
    _ ≤ profileInner a b := profileInner_le_profileInner_of_le_on_support h.isCompactlySupported
        fun k i μ ne => by simpa [ne] using congr($(level k) i μ).ge
  obtain ⟨reduces, eq⟩ :=
    h.lifts_and_eq_coneAdd (y := ζ b H ∔ f ∔ g) absorbs sum.isCompactlySupported
    (by grw [near, A.norm_limitDigitFiltration_sq_le h.isCompactlySupported])
    (by grw [seen, profileInner_add_right h.isCompactlySupported])
  exact ⟨reduces, by
    rw [eq, regroup, indep.coneAdd_assoc (on_H.coneAdd on_Z) on_G on_V,
      coneAdd_comm, coneAdd_comm f]⟩

theorem limitDigitFiltration_mem_range_of_cut (indep : Independent V H)
    (lifts : τ (b + a) (V + H) ∈ 𝓛) :
    τ a V ∈ 𝓛 := by
  obtain ⟨_, G, u, hG, apart, eq⟩ := indep.symm.exists_eq_comp
  have known : V.FactorsThrough G := eq ▸ .comp_left .rfl u
  obtain ⟨C, le⟩ := exists_le_smul_one (b + a)
  obtain ⟨x, lifts⟩ := lifts
  exact ⟨⟨_, IsCentered.mem⟩,
    (h.lifts_and_coneAdd_info_eq hb sum level le hG apart known .rfl lifts).1⟩

end HasFullNorm

section Uniform

variable (A) {v : PadicPoint (𝓞 F)} {n : ℕ} (hV : IsLocal V)
include hV

local notation "θ" lo:max hi:max => fun k => window (d k) lo hi

omit [NumberField F] [DecidableEq κ] in
theorem exists_independent_uniform_residuesAt (k : Stage F) : ∃ H : SampleSpace → κ → 𝓞 F,
    Independent V H ∧ Uniform (residuesAt k H) ∧ Uniform (residuesAt k (V + H)) := by
  obtain ⟨D, hD, fresh⟩ := hV.exists_uniform_independent (κ → ZMod (k.2.p ^ k.1))
  let H (o i) : 𝓞 F := (D o i).val
  have residues : residuesAt k H = D := by
    ext
    simp [H]
  have indep : Independent H V := fresh.comp_left fun x i => ((x i).val : 𝓞 F)
  refine ⟨H, indep.symm, by rwa [residues], ?_⟩
  rw [add_comm, residuesAt, map_comp_add, ← residuesAt, residues]
  exact (hD.add_comp_and_independent fresh _).1

variable (uniform : Uniform (residuesAt (n * 2, v) V)) (pos : 0 < lo)
include uniform pos

theorem hasFullNorm_window_and_reduce_eq (low : ∀ k, d k ≤ n) {w : ℕ} (hw : w ≤ 2)
    (eq : v.p ^ w * lo = hi) :
    A.HasFullNorm (θ lo hi) V ∧ A.reduce (ζ (θ lo hi) V) = τ (θ lo hi) V := by
  have le (k) : d k * w ≤ n * 2 := mul_le_mul' (low k) hw
  let π (k) := ZMod.castHom (pow_dvd_pow v.p (le k)) (ZMod (v.p ^ (d k * w)))
  have residues : Uniform fun o k => v.toZModPow (d k * w) (V o k) := by
    convert uniform.comp (.of_surjective_addMonoidHom (.piMap fun k => (π k).toAddMonoidHom)
      (.piMap fun k => ZMod.ringHom_surjective (π k))) with o k
    exact (PadicInt.cast_toZModPow _ _ (le k) _).symm
  have stack (k) : IsIndicatorSum v.p (d k * w) (d k • (Ioc lo (v.p ^ w * lo)).indicator 1) :=
    .nsmul (.indicator (mod_cast v.prime.out.one_le) pos w) _
  simpa only [← eq, window_eq_ofCount] using!
    hasFullNorm_ofCount_and_reduce_eq A v stack hV residues

variable (up : hi ≤ v.p * lo)
include up

theorem hasFullNorm_of_isSupportedIn (inside : ∀ k, (a k).IsSupportedIn n lo hi) :
    A.HasFullNorm a V :=
  (A.hasFullNorm_window_and_reduce_eq hV uniform pos (fun _ => le_rfl) one_le_two rfl).1.of_le_smul
    (exists_le_smul_window (inside · |>.mono le_rfl le_rfl (by simpa))).choose_spec

theorem limitDigitFiltration_window_mem_range (low : ∀ k, d k ≤ n) : τ (θ lo hi) V ∈ 𝓛 := by
  have cone := A.isConeEmbedding_reduce_centered.isSubcone_range
  obtain empty | le := le_total hi lo
  · rw [show (θ lo hi) = 0 by ext; simp [window_apply, empty], limitDigitFiltration_zero]
    exact cone.zero_mem
  obtain ⟨H, indep, noise, sum⟩ := exists_independent_uniform_residuesAt hV (n * 2, v)
  have p_pos : (0 : ℝ) < v.p := mod_cast v.prime.out.pos
  obtain ⟨t, rfl⟩ : ∃ t, hi = v.p * t := ⟨_, (mul_div_cancel₀ _ p_pos.ne').symm⟩
  have t_pos : 0 < t := pos_of_mul_pos_right (pos.trans_le le) p_pos.le
  have t_le : t ≤ lo := le_of_mul_le_mul_left up p_pos
  have hS := hV.add indep.right
  have union {W} (hW : IsLocal W) (flat : Uniform (residuesAt (n * 2, v) W)) :
      A.HasFullNorm (θ t (v.p * lo)) W := by
    have two_periods : A.HasFullNorm (θ t (v.p ^ 2 * t)) W :=
      (A.hasFullNorm_window_and_reduce_eq hW flat t_pos low le_rfl rfl).1
    exact two_periods.of_le fun _ => window_mono le_rfl (by grw [le, sq, mul_assoc])
  have inner : A.HasFullNorm (θ lo (v.p * t)) V :=
    (union hV uniform).of_le fun _ => window_mono t_le up
  have outer : A.HasFullNorm (θ t (v.p * lo)) H := union indep.right noise
  have both : A.HasFullNorm ((θ t (v.p * lo)) + θ lo (v.p * t)) (V + H) :=
    (union hS sum).of_le_smul (c := 2) fun _ => by grw [two_smul, Pi.add_apply, window_mono t_le up]
  have period {l} (pos : 0 < l) : τ (θ l (v.p * l)) (V + H) ∈ 𝓛 :=
    ⟨⟨_, IsCentered.mem⟩,
      (A.hasFullNorm_window_and_reduce_eq hS sum pos low one_le_two (by simp)).2⟩
  have periods : (θ t (v.p * lo)) + (θ lo (v.p * t)) = (θ t (v.p * t)) + θ lo (v.p * lo) :=
    funext fun _ => window_add_window t_le le up
  have lifts : τ ((θ t (v.p * lo)) + θ lo (v.p * t)) (V + H) ∈ 𝓛 := by
    rw [periods] at both ⊢
    rw [both.limitDigitFiltration_add]
    exact cone.coneAdd_mem _ (period t_pos) _ (period pos)
  exact inner.limitDigitFiltration_mem_range_of_cut outer both
    (fun _ => window_eq_add_inf t_le up) indep
    lifts

open Filter Topology in
theorem limitDigitFiltration_column_mem_range (low : ∀ k, d k ≤ n) (γ) :
    τ (column d lo hi γ) V ∈ 𝓛 := by
  set c := column d lo hi
  have full (δ) : A.HasFullNorm (c δ) V :=
    A.hasFullNorm_of_isSupportedIn hV uniform pos up (isSupportedIn_column low)
  have interval (s t) : τ (c (.onArc 1 s t)) V ∈ 𝓛 := by
    have eq : c (.onArc 1 s t) = θ (max lo s) (min hi t) := by
      ext
      simp [c, column, window, indicator_indicator, Ioc_inter_Ioc, apply_ite]
    simpa only [eq] using A.limitDigitFiltration_window_mem_range hV uniform (lt_max_of_lt_left pos)
      (by grw [min_le_left, up, ← le_max_left]) low
  have cone := A.isConeEmbedding_reduce_centered.isSubcone_range
  have closed := A.isConeEmbedding_reduce_centered.isometry.isClosedEmbedding.isClosed_range
  obtain ⟨C, bounded⟩ := γ.exists_upper_bound
  refine Profile.induction_on_Ioc (P := fun δ => τ (c δ) V ∈ 𝓛)
    (fun δ δ' hδ hδ' => ?add) (fun s δ hδ => ?smul) interval bounded fun δ hδ le lim => ?limit
  case add =>
    have sum : A.HasFullNorm (c δ + c δ') V := map_add c .. ▸ full _
    simpa only [map_add, sum.limitDigitFiltration_add] using cone.coneAdd_mem _ hδ _ hδ'
  case smul => simpa only [map_smul, limitDigitFiltration_smul] using cone.smul_mem s _ hδ
  have limit : Tendsto (fun m => τ (c (δ m)) V) atTop (𝓝 (τ (c γ) V)) :=
    A.tendsto_limitDigitFiltration (full (.const C)).isCompactlySupported (column_mono <| le ·)
      (column_mono bounded) <| lim.mono fun μ lim k i => by
        simp only [c, column_apply]
        split_ifs <;> simp [lim]
  exact closed.mem_of_tendsto limit (.of_forall hδ)

theorem limitDigitFiltration_mem_range (inside : ∀ k, (a k).IsSupportedIn n lo hi) : τ a V ∈ 𝓛 := by
  have cone := A.isConeEmbedding_reduce_centered.isSubcone_range
  let P (b : κ → DigitProfile) := A.HasFullNorm b V → τ b V ∈ 𝓛
  have add (b c) (hb : P b) (hc : P c) : P (b + c) := fun full => full.limitDigitFiltration_add ▸
    cone.coneAdd_mem _ (hb (full.of_le (by simp))) _ (hc (full.of_le (by simp)))
  have zero : P 0 := fun _ => by simpa using cone.zero_mem
  have all : P a := by
    rw [eq_sum_column inside]
    exact Finset.sum_induction _ P add zero fun k _ => Finset.sum_induction _ P add zero
      fun j mem _ => A.limitDigitFiltration_column_mem_range hV uniform pos up (by grind) _
  exact all (A.hasFullNorm_of_isSupportedIn hV uniform pos up inside)

end Uniform

theorem HasFullNorm.reduce_digitPoint (h : A.HasFullNorm a V) : A.reduce (ζ a V) = τ a V := by
  obtain ⟨n, lo, pos, hi, inside⟩ :=
    IsCompactlySupported.exists_forall_isSupportedIn h.isCompactlySupported
  obtain ⟨v, lt⟩ := PadicPoint.exists_lt_p F ⌈hi / lo⌉₊
  have up : hi ≤ v.p * lo := by grw [← div_le_iff₀ pos, Nat.le_ceil (hi / _), lt]
  obtain ⟨H, indep, noise, sum⟩ := exists_independent_uniform_residuesAt h.isLocal (n * 2, v)
  have hS := h.isLocal.add indep.right
  have zero : A.HasFullNorm 0 H :=
    (A.hasFullNorm_of_isSupportedIn indep.right noise pos up inside).of_le zero_le
  have full : A.HasFullNorm (0 + a) (V + H) := by
    simpa using A.hasFullNorm_of_isSupportedIn hS sum pos up inside
  have lifts : τ (0 + a) (V + H) ∈ 𝓛 := by
    simpa using A.limitDigitFiltration_mem_range hS sum pos up inside
  obtain ⟨x, eq⟩ : τ a V ∈ 𝓛 :=
    h.limitDigitFiltration_mem_range_of_cut (s := 0) zero full (fun _ => by ext; simp) indep lifts
  rwa [digitPoint_eq_of_reduce_eq eq]

end FiltrationCone
