import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.DigitFiltration
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP
  DigitProfile Filter Topology FastGrowingBounds
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

namespace FiltrationCone

abbrev concat {κ κ' R : Type} (V : SampleSpace → κ → R) (U : SampleSpace → κ' → R) (o) :=
  Sum.elim (V o) (U o)

theorem _root_.Discrete.IsLocal.concat {κ κ' R : Type} {V : SampleSpace → κ → R}
    {U : SampleSpace → κ' → R} (hV : IsLocal V) (hU : IsLocal U) : IsLocal (concat V U) :=
  (hV.prodMk hU).comp fun x => Sum.elim x.1 x.2

variable (A) {κ κ' β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {c : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F}
  {U : SampleSpace → κ' → 𝓞 F} {Z : SampleSpace → β} {ϱ : ℝ≥0}

variable {A} in
def digitPoint (a : κ → DigitProfile) (V : SampleSpace → κ → 𝓞 F) : A :=
  (A.isConeEmbedding_reduce_centered.nearest (A.limitDigitFiltration a V)).1

instance : IsCentered (A.digitPoint a V) := ⟨Subtype.property _⟩

theorem smul_digitPoint (g : LocalPerm) : g • A.digitPoint a V = A.digitPoint a (g • V) := by
  let move (g : LocalPerm) (ξ : EntropyCone.centered A) : EntropyCone.centered A :=
    ⟨g • ξ.1, EntropyCone.smul_mem_centered g _ ξ.2⟩
  have embeds := A.isConeEmbedding_reduce_centered
  rw [digitPoint, digitPoint, ← A.smul_limitDigitFiltration,
    embeds.nearest_map _ embeds (isometry_smul _ g) (g := move g)
      (fun ξ => ⟨move g⁻¹ ξ, by simp [move]⟩) (reduce_smul g ·.1)]

theorem digitPoint_smul (t : ℝ≥0) : A.digitPoint (t • a) V = t • A.digitPoint a V := by
  classical
  simp only [digitPoint, A.limitDigitFiltration_smul,
    A.isConeEmbedding_reduce_centered.nearest_smul]
  rfl

attribute [irreducible] digitPoint

theorem digitPoint_zero : A.digitPoint 0 V = 0 := by
  rw [← zero_smul ℝ≥0 (0 : κ → DigitProfile), A.digitPoint_smul, EuclideanCone.zero_smul]

variable {A} in
theorem dependsOnVar_digitPoint : DependsOnVar (A.digitPoint a V) V := fun g hg => by
  rw [A.smul_digitPoint, hg]

theorem digitPoint_comp (e : κ' ↪ κ) (hV : IsLocal V) (zero : ∀ i ∉ Set.range e, a i = 0) :
    A.digitPoint (a ∘ e) (V · ∘ e) = A.digitPoint a V := by
  classical simp only [digitPoint, A.limitDigitFiltration_comp e hV zero]

section Symmetries

variable (hV : IsLocal V)
include hV

theorem digitPoint_linearMap [DecidableEq κ] {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F}
    (det_ne_zero : T.det ≠ 0)
    (graded : ∀ i j, T.toMatrix' i j ≠ 0 → a i ≤ a j) :
    A.digitPoint a (T ∘ V) = A.digitPoint a V := by
  rw [digitPoint, digitPoint, A.limitDigitFiltration_linearMap hV]
  filter_upwards [eventually_exists_linearEquiv det_ne_zero] with k ⟨e, eq⟩
  exact ⟨eq ▸ .of_bijective e.bijective,
    CenteredFamily.IsSelfAbsorbing.comap_eq_self_of_leAlong
      (A.digitFiltrationModP_leAlong k graded) _⟩

variable {A} in
theorem digitPoint_smul_right {r : 𝓞 F} (ne : r ≠ 0) :
    A.digitPoint a (r • V) = A.digitPoint a V := by
  classical
  exact A.digitPoint_linearMap hV (T := r • .id)
    (by simp [ne]) (by simp +contextual)

theorem dist_digitPoint_le_mul_sqrt_entropy (hV' : IsLocal V') (le : ∀ i, a i ≤ ϱ • 1) :
    dist (A.digitPoint a V) (A.digitPoint a V') ≤ 4 * ϱ * √(entropy (V - V')) := by
  classical
  obtain ⟨I, hI, hI'⟩ := hV.exists_dependsOn_and hV'
  obtain ⟨⟨u, rfl⟩, u', rfl⟩ := And.intro (exists_eq_comp_pattern hI) (exists_eq_comp_pattern hI')
  have hW := uniform_pattern I
  rw [digitPoint, digitPoint, A.limitDigitFiltration_eq hW, A.limitDigitFiltration_eq hW]
  refine (A.isConeEmbedding_reduce_centered.dist_nearest_le ..).trans
    (dist_ofFamily_le (.of_forall fun k => ?_))
  have absorbs : LeAlong (residuesAt k u - residuesAt k u') (A.digitFiltrationModP k a)
      (ϱ • infoComp _ (u - u')) := by
    rw [← map_comp_sub]
    exact CenteredFamily.leAlong_infoComp ((A.spectralMeasure k).piFiltration_le_smul_one le) ..
  calc _ ≤ 2 * ‖ϱ • infoComp _ (u - u')‖ :=
        (CenteredFamily.dist_apply ..).trans_le absorbs.dist_joinAlong_joinAlong_le
    _ ≤ 4 * ϱ * √(entropy ((u - u') ∘ pattern I)) := by
        grw [EuclideanCone.norm_smul, Real.le_sqrt_of_sq_le (norm_infoComp_sq_le _ hW), mul_assoc]
        gcongr
        norm_num

end Symmetries

variable {A} in
theorem digitPoint_eq_of_reduce_eq {y : A} [IsCentered y]
    (eq : A.reduce y = A.limitDigitFiltration a V) :
    A.digitPoint a V = y := by
  rw [digitPoint, ← eq, A.isConeEmbedding_reduce_centered.nearest_apply ⟨y, IsCentered.mem⟩]

theorem inner_limitDigitFiltration_le_inner_digitPoint (η) [IsCentered η] :
    ⟪A.limitDigitFiltration a V, A.reduce η⟫ ≤ ⟪A.digitPoint a V, η⟫ := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_le_inner_nearest _ ⟨η, IsCentered.mem⟩

theorem inner_reduce_digitPoint :
    ⟪A.limitDigitFiltration a V, A.reduce (A.digitPoint a V)⟫ = ‖A.digitPoint a V‖ ^ 2 := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_apply_nearest _

theorem norm_digitPoint_sq_le : ‖A.digitPoint a V‖ ^ 2 ≤ ‖A.limitDigitFiltration a V‖ ^ 2 := by
  rw [digitPoint]
  exact pow_le_pow_left₀ dist_nonneg (A.isConeEmbedding_reduce_centered.norm_nearest_le _) 2

variable [DecidableEq κ] [DecidableEq κ']

section Bounds

variable (ha : ∀ i, (a i).IsCompactlySupported)
include ha

theorem norm_digitPoint_le : ‖A.digitPoint a V‖ ≤ √(profileInner a a) :=
  Real.le_sqrt_of_sq_le (A.norm_digitPoint_sq_le.trans (A.norm_limitDigitFiltration_sq_le ha))

section Limits

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {b : ι → κ → DigitProfile}
  {b' : κ → DigitProfile} (le : ∀ n, b n ≤ a) (le' : b' ≤ a)
  (lim : ∀ᵐ μ, ∀ k i, Tendsto (b · k i μ) l (𝓝 (b' k i μ)))
include le le' lim

theorem tendsto_limitDigitFiltration :
    Tendsto (fun n => A.limitDigitFiltration (b n) V) l (𝓝 (A.limitDigitFiltration b' V)) := by
  let d (n) := √(profileInner b' b' + profileInner (b n) (b n) - 2 * profileInner b' (b n))
  have small : Tendsto (2 * d ·) l (𝓝 0) := by
    have mixed : Tendsto (fun n => profileInner b' (b n)) l (𝓝 (profileInner b' b')) :=
      tendsto_profileInner ha (fun _ => le') le (by simp [tendsto_const_nhds]) lim
    have squares : Tendsto (fun n => profileInner (b n) (b n)) l (𝓝 (profileInner b' b')) :=
      tendsto_profileInner ha le le lim lim
    simpa [two_mul (profileInner b' b')] using
      ((squares.const_add (profileInner b' b')).sub (mixed.const_mul 2)).sqrt.const_mul 2
  suffices near :
      ∀ n, dist (A.limitDigitFiltration b' V) (A.limitDigitFiltration (b n) V) ≤ 2 * d n from
    tendsto_const_nhds.congr_dist (squeeze_zero (fun _ => dist_nonneg) near small)
  intro n
  have at_stages :
      ∀ᶠ k in stageUltrafilter F, dist (A.digitFiltrationModP k b')
        (A.digitFiltrationModP k (b n)) = d n := by
    have products {u} (hu : u ≤ a) := A.eventually_inner_sum_eq fun k => (ha k).of_le (hu k)
    filter_upwards
      [products le' b', products (le n) (b n), products le' (b n)] with k left right mixed
    simp [d, ← left, ← right, ← mixed, inner_self, ← dist_sq_eq]
  by_cases hV : IsLocal V
  · simp only [limitDigitFiltration, hV, ↓reduceDIte]
    refine dist_ofFamily_le (at_stages.mono fun k eq => ?_)
    grw [CenteredFamily.dist_apply, CenteredFamily.dist_joinAlong_joinAlong_le, eq]
  · simp [limitDigitFiltration, hV, d]

theorem tendsto_digitPoint : Tendsto (fun n => A.digitPoint (b n) V) l (𝓝 (A.digitPoint b' V)) := by
  have continuous :=
    (LipschitzWith.mk_one A.isConeEmbedding_reduce_centered.dist_nearest_le).continuous.subtype_val
  simpa only [digitPoint] using! (continuous.tendsto _).comp
    (A.tendsto_limitDigitFiltration ha le le' lim)

end Limits

omit [DecidableEq κ] in
theorem neg_profileMass_le_inner_digitPoint_of_isOppositeInfo (hV : IsLocal V) {o}
    (ho : IsOppositeInfo Z o) :
    -profileMass a ≤ ⟪A.digitPoint a V, o⟫ := by
  classical
  obtain ⟨g, I, same, o_eq⟩ := ho
  obtain ⟨J, u, V_eq⟩ := hV.exists_eq_comp_pattern
  let τ (k : Stage F) := (A.digitFiltrationModP k a).joinAlong 0 (residuesAt k u) (pattern J)
  have τ_lim : Represents τ (A.limitDigitFiltration a V) :=
    V_eq ▸ A.represents_limitDigitFiltration ha (uniform_pattern J)
  have o_lim : Represents (fun _ => g • oppositeInfo I) (A.reduce o) := by
    rw [o_eq, reduce_smul]
    exact (A.reduce_point _).group_smul g
  have at_stages : ∀ᶠ k in stageUltrafilter F, -profileMass a ≤ ⟪τ k, g • oppositeInfo I⟫ := by
    filter_upwards [A.eventually_inner_one_eq ha] with k mass_eq
    calc -profileMass a = -⟪1, A.digitFiltrationModP k a⟫ := by rw [mass_eq]
      _ ≤ ⟪τ k, g • oppositeInfo I⟫ :=
        CenteredFamily.neg_le_inner_joinAlong (uniform_pattern J) ⟨g, I, same, rfl⟩
  have : IsCentered o := o_eq ▸ inferInstance
  calc -profileMass a ≤ ⟪A.limitDigitFiltration a V, A.reduce o⟫ :=
        ge_of_tendsto (τ_lim.tendsto_inner o_lim) at_stages
    _ ≤ ⟪A.digitPoint a V, o⟫ := A.inner_limitDigitFiltration_le_inner_digitPoint o

omit [DecidableEq κ] in
theorem inner_digitPoint_info_le (hZ : Uniform Z) (factors : V.FactorsThrough Z) :
    ⟪A.digitPoint a V, info _ Z⟫ ≤ profileMass a := by
  obtain ⟨o, ho⟩ := hZ.exists_isOppositeInfo A
  simpa only [(ho.splits (dependsOnVar_digitPoint.mono factors)).inner_eq_neg, neg_le_neg_iff] using
    A.neg_profileMass_le_inner_digitPoint_of_isOppositeInfo ha
      (hZ.isLocal.of_factorsThrough factors) ho

theorem nearest_coneAdd_info (indep : Independent Z V) : letI f : A := ϱ • info _ Z
    (A.isConeEmbedding_reduce_centered.nearest (A.limitDigitFiltration a V ∔ A.reduce f)).1 =
      A.digitPoint a V ∔ f := by
  set f : A := ϱ • info _ Z
  have hidden : ⟪f, A.digitPoint a V⟫ = ⟪A.reduce f, A.limitDigitFiltration a V⟫ := by
    rw [A.inner_limitDigitFiltration_info ha indep,
      indep.inner_eq_zero ((dependsOnVar_info indep.left).nnreal_smul ϱ) dependsOnVar_digitPoint]
  rw [digitPoint] at hidden ⊢
  exact congrArg Subtype.val
    (A.isConeEmbedding_reduce_centered.nearest_coneAdd (y := ⟨f, IsCentered.mem⟩) hidden.le)

theorem dist_digitPoint_coneAdd_sq_le (hc : ∀ i, (c i).IsCompactlySupported)
    (indep : Independent Z V) : letI f : A := ϱ • info _ Z
    A.AbsorbsTranslation c U (A.limitDigitFiltration a V ∔ A.reduce f) → IsLocal U →
      dist (A.digitPoint c U) (A.digitPoint a V ∔ f) ^ 2 ≤ profileInner a a + ‖f‖ ^ 2 -
        profileInner c c + 2 * (√(A.normLoss c U) * √(profileInner c c)) := by
  intro absorbs hU
  set f : A := ϱ • info _ Z
  set τ := A.limitDigitFiltration c U
  set ξ := A.limitDigitFiltration a V ∔ A.reduce f
  have near : dist (A.digitPoint c U) (A.digitPoint a V ∔ f) ≤ dist τ ξ := by
    rw [← A.nearest_coneAdd_info ha indep, digitPoint]
    exact A.isConeEmbedding_reduce_centered.dist_nearest_le ..
  have short : ‖ξ‖ ^ 2 ≤ profileInner a a + ‖f‖ ^ 2 := by
    grw [norm_coneAdd_sq, inner_comm, A.inner_limitDigitFiltration_info ha indep,
      mul_zero, add_zero,
      A.norm_limitDigitFiltration_sq_le ha, A.isConeEmbedding_reduce.norm_map]
  have law : profileInner c c ≤ ⟪τ, ξ⟫ + √(A.normLoss c U) * √(profileInner c c) :=
    absorbs.profileInner_le_inner hc hc hU
  grw [near, dist_sq_eq, short, A.norm_limitDigitFiltration_sq_le hc]
  linarith

end Bounds

variable {A}

theorem hasFullNorm_and_reduce_eq (ha : ∀ i, (a i).IsCompactlySupported) (hV : IsLocal V)
    (long : profileInner a a ≤ ‖A.digitPoint a V‖ ^ 2) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  refine ⟨hasFullNorm_of_le_norm_sq ha hV (long.trans A.norm_digitPoint_sq_le),
    eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_⟩
  grw [A.norm_limitDigitFiltration_sq_le ha, long, inner_comm, A.inner_reduce_digitPoint,
    A.isConeEmbedding_reduce.norm_map, two_mul]

theorem profileInner_le_inner_digitPoint (hc : ∀ j, (c j).IsCompactlySupported) (hU : IsLocal U)
    (e : κ → κ') (weights : a = c ∘ e) (eq : V = (U · ∘ e))
    (long : profileInner a a ≤ ‖A.digitPoint a V‖ ^ 2) :
    profileInner a a ≤ ⟪A.digitPoint c U, A.digitPoint a V⟫ := by
  subst weights eq
  obtain ⟨full, lifts⟩ := hasFullNorm_and_reduce_eq (a := c ∘ e) (V := (U · ∘ e)) (hc <| e ·)
    (hU.comp (· ∘ e)) long
  have absorbs : A.AbsorbsTranslation (c ∘ e) (U · ∘ e) (A.limitDigitFiltration c U) :=
    (A.absorbsTranslation_limitDigitFiltration hc hU).comp (.funLeft _ _ e)
      (by simp [Pi.single_apply])
  grw [← A.inner_limitDigitFiltration_le_inner_digitPoint, lifts, inner_comm,
    full.profileInner_le_inner absorbs full.isCompactlySupported]

omit [DecidableEq κ] in
theorem HasFullNorm.inner_digitPoint_info (h : A.HasFullNorm a V) {γ : Type} {Y : SampleSpace → γ}
    (hY : Uniform Y) (factors : V.FactorsThrough Y) :
    ⟪A.digitPoint a V, info _ Y⟫ = profileMass a := by
  classical
  refine (A.inner_digitPoint_info_le h.isCompactlySupported hY factors).antisymm ?_
  obtain ⟨n, lo, pos, hi, inside⟩ :=
    IsCompactlySupported.exists_forall_isSupportedIn h.isCompactlySupported
  have absorbs :
      A.AbsorbsTranslation (fun _ => window n lo hi) V (A.reduce ((1 : ℝ≥0) • info _ Y)) :=
    A.absorbsTranslation_info hY.isLocal factors fun _ => by simp [window_le_one]
  grw [← profileInner_window inside,
    h.profileInner_le_inner absorbs fun _ => isCompactlySupported_window n pos hi,
    A.inner_limitDigitFiltration_le_inner_digitPoint, one_smul]

end FiltrationCone
