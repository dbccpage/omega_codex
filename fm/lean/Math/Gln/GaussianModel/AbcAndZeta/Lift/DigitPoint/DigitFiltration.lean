import Gln.ForMathlib.Compatibility02.Zeta
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.ReductionModuloPrime
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Entropy
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Frobenius
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Vector
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.NearlyUniform.Extension
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.CenteredPoints
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.Integral
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP
  DigitProfile Filter FastGrowingBounds Topology AdelicModel
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ κ' α β : Type}
  [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {a b c : κ → DigitProfile}
  {d : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F} {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ' → 𝓞 F}
  {Z : SampleSpace → β} {ϱ : ℝ≥0} {ξ ξ' : A.LimitFiltrationModP} {Θ : Type} [Finite Θ] [Nonempty Θ]
  {u : Θ → κ → 𝓞 F} {W : SampleSpace → Θ}

local notation "𝒰" => FiltrationCone.stageUltrafilter F

namespace FiltrationCone

section Stage

abbrev residuesAt (k : Stage F) (V : α → κ → 𝓞 F) : α → κ → ZMod (k.2.p ^ k.1) :=
  (k.2.toZModPow k.1).compLeft κ ∘ V

variable (A) (k : Stage F)

def spectralMeasure : SpectralMeasure (A.fibre k.2) k.2.p :=
  (exists_spectralMeasure k.2.p _ (dyadicScale k.1)).choose

@[simp] theorem scale_spectralMeasure : (A.spectralMeasure k).scale = dyadicScale k.1 :=
  (exists_spectralMeasure ..).choose_spec

abbrev digitFiltrationModP (a : κ → DigitProfile) :
    CenteredFamily (A.fibre k.2).M.Filtration (κ → ZMod (k.2.p ^ k.1)) :=
  (A.spectralMeasure k).piFiltration k.1 a

variable (T) in
def Stage.linearMap : (κ → ZMod (k.2.p ^ k.1)) →+ κ' → ZMod (k.2.p ^ k.1) :=
  (T.toMatrix'.map (k.2.toZModPow k.1)).toLin'.toAddMonoidHom

omit [NumberField F] [Fintype κ'] [DecidableEq κ'] in
theorem residuesAt_comp (V : α → κ → 𝓞 F) : residuesAt k (T ∘ V) = k.linearMap T ∘ residuesAt k V :=
  funext₂ fun o i => by simpa using! (k.2.toZModPow k.1).map_mulVec T.toMatrix' (V o) i

omit [NumberField F] [Fintype κ'] [DecidableEq κ'] in
theorem linearMap_funLeft (e : κ' → κ) : ⇑(k.linearMap (.funLeft _ _ e)) = (· ∘ e) := by
  ext
  simp [Stage.linearMap, Matrix.mulVec, dotProduct, Pi.single_apply]

omit [DecidableEq κ'] in
theorem digitFiltrationModP_leAlong (graded : ∀ i j, T.toMatrix' i j ≠ 0 → d i ≤ a j) :
    (A.digitFiltrationModP k d).LeAlong (k.linearMap T) (A.digitFiltrationModP k a) := by
  refine CenteredFamily.pi_leAlong_pi_of_entries fun i j ne =>
    CenteredFamily.leAlong_const_mul_of_le ?_ _
  have le : d i ≤ a j := graded i j (ne_zero_of_map (f := k.2.toZModPow k.1) ne)
  exact SpectralMeasure.filtration_mono _ fun l _ => le l

end Stage

theorem eventually_isUnit_stageUltrafilter {x : 𝓞 F} (hx : x ≠ 0) :
    ∀ᶠ k : Stage F in stageUltrafilter F, IsUnit (k.2.toPadicInt x) :=
  tendsto_snd_stageUltrafilter.eventually (PadicPoint.eventually_isUnit hx)

variable (F) in
theorem eventually_le_depth (n : ℕ) : ∀ᶠ k : Stage F in stageUltrafilter F, n ≤ k.1 :=
  tendsto_fst_stageUltrafilter.eventually (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))

theorem eventually_exists_linearEquiv {g : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (det : g.det ≠ 0) :
    ∀ᶠ k : Stage F in stageUltrafilter F,
      ∃ e : _ ≃ₗ[ZMod (k.2.p ^ k.1)] _, ⇑e = k.linearMap g := by
  filter_upwards [eventually_isUnit_stageUltrafilter det] with k unit
  have invertible : IsUnit (g.toMatrix'.map (k.2.toZModPow k.1)).toLin'.det := by
    rw [LinearMap.det_toLin', ← RingHom.mapMatrix_apply, ← RingHom.map_det, LinearMap.det_toMatrix']
    exact unit.map (PadicInt.toZModPow k.1)
  exact ⟨LinearMap.equivOfIsUnitDet invertible, funext (LinearMap.equivOfIsUnitDet_apply _)⟩

variable (A)

omit [DecidableEq κ] in
theorem eventually_isInRange (ha : ∀ i, (a i).IsCompactlySupported) :
    ∀ᶠ k : Stage F in stageUltrafilter F, ∀ i, (A.spectralMeasure k).IsInRange k.1 (a i) := by
  obtain ⟨n, lo, pos, hi, inside⟩ := IsCompactlySupported.exists_forall_isSupportedIn ha
  filter_upwards [eventually_le_depth F n, eventually_le_prime (dyadicScale · * hi),
    (tendsto_dyadicScale_stageUltrafilter.atTop_mul_const pos).eventually_ge_atTop 1]
    with k deep le_p one_le i
  rw [SpectralMeasure.IsInRange, scale_spectralMeasure]
  have scale_pos : (0 : ℝ) < dyadicScale k.1 := dyadicScale_pos k.1
  exact (inside i).mono deep ((div_le_iff₀' scale_pos).2 one_le) ((le_div_iff₀' scale_pos).2 le_p)

local notation "𝐞" k:max a:max u:max =>
  CenteredFamily.joinAlong (digitFiltrationModP A k a) 0 (residuesAt k u)

open Classical in
variable (a V) in
def limitDigitFiltration : A.LimitFiltrationModP :=
  if h : IsLocal V then ofFamily 𝒰 fun k => (𝐞 k a (V ∘ ofPattern h.choose)) (pattern _) else 0

omit [DecidableEq κ] in
theorem limitDigitFiltration_eq (hW : Uniform W) :
    A.limitDigitFiltration a (u ∘ W) = ofFamily 𝒰 fun k => (𝐞 k a u) W := by
  have hV := hW.isLocal.comp u
  rw [limitDigitFiltration, dif_pos hV]
  exact congrArg _ <| funext fun k => CenteredFamily.joinAlong_zero_apply_eq (uniform_pattern _) hW
    (congrArg (residuesAt k) (comp_ofPattern_comp_pattern hV.choose_spec))

omit [DecidableEq κ] in
theorem limitDigitFiltration_smul (t : ℝ≥0) :
    A.limitDigitFiltration (t • a) V = t • A.limitDigitFiltration a V := by
  unfold limitDigitFiltration
  split_ifs
  · simp only [← ofFamily_smul, SpectralMeasure.piFiltration_smul,
      ← CenteredFamily.nnreal_smul_apply,
      CenteredFamily.smul_joinAlong, EuclideanCone.smul_zero]
  · simp

omit [DecidableEq κ] in
@[simp] theorem limitDigitFiltration_zero : A.limitDigitFiltration 0 V = 0 := by
  rw [← zero_smul ℝ≥0 (0 : κ → DigitProfile), limitDigitFiltration_smul, EuclideanCone.zero_smul]

omit [DecidableEq κ] in
theorem smul_limitDigitFiltration (g : LocalPerm) :
    g • A.limitDigitFiltration a V = A.limitDigitFiltration a (g • V) := by
  by_cases hV : IsLocal V
  · obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
    calc _ = ofFamily 𝒰 fun k => (𝐞 k a u) (g • pattern I) := by
          simp only [A.limitDigitFiltration_eq (uniform_pattern I), ← ofFamily_group_smul,
            CenteredFamily.smul_apply_eq_apply_smul _ g (uniform_pattern I)]
      _ = _ := (A.limitDigitFiltration_eq ((uniform_pattern I).smul g)).symm
  · have hgV : ¬IsLocal (g • V) := fun h => hV (by simpa only [inv_smul_smul] using h.smul g⁻¹)
    rw [limitDigitFiltration, limitDigitFiltration, dif_neg hV,
      dif_neg hgV, group_smul_zero]

omit [DecidableEq κ'] in
theorem limitDigitFiltration_linearMap (hV : IsLocal V)
    (same : ∀ᶠ k in 𝒰, ∃ h, (A.digitFiltrationModP k d).comap (Stage.linearMap T k) h =
      A.digitFiltrationModP k a) :
    A.limitDigitFiltration d (T ∘ V) = A.limitDigitFiltration a V := by
  obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
  rw [← comp_assoc, A.limitDigitFiltration_eq (uniform_pattern I),
    A.limitDigitFiltration_eq (uniform_pattern I)]
  exact ofFamily_congr <| same.mono fun k ⟨_, eq⟩ => by
    rw [← eq, CenteredFamily.joinAlong_comap, residuesAt_comp]

omit [DecidableEq κ'] in
theorem limitDigitFiltration_comp (e : κ' ↪ κ) (hV : IsLocal V)
    (zero : ∀ i ∉ Set.range e, a i = 0) :
    A.limitDigitFiltration (a ∘ e) (V · ∘ e) = A.limitDigitFiltration a V := by
  refine A.limitDigitFiltration_linearMap (T := .funLeft _ _ e) hV (.of_forall fun k => ?_)
  rw [linearMap_funLeft]
  refine ⟨isBalanced_restrict e.injective, CenteredFamily.ext fun E hE => ?_⟩
  conv_rhs => rw [digitFiltrationModP, ← e.extend_comp_zero zero,
    (A.spectralMeasure k).piFiltration_extend e _ hE]
  exact CenteredFamily.comap_apply _ _ _ hE

variable (a V) in
def normLoss : ℝ := profileInner a a - ‖A.limitDigitFiltration a V‖ ^ 2

theorem reduce_point (u) :
    Represents (fun _ => EntropyCone.point _ u) (A.reduce (EntropyCone.point _ u)) := by
  simpa only [EntropyCone.point, ← mapFiltration_filtration] using
    represents_reduce (A := A) (.const _)

theorem reduce_info (hZ : IsLocal Z) :
    Represents (fun _ => info _ Z) (A.reduce (info _ Z)) := by
  obtain ⟨I, hI⟩ := id hZ
  have dist_eq (X) [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] :
      dist (info X (pattern I)) (info X Z) ^ 2 = entropy (pattern I) - entropy Z := by
    rw [← norm_info_sq (X := X) hZ, ← norm_info_sq (X := X) (isLocal_pattern I),
      info_eq_condProj hI,
      ← info_pattern, dist_condProj_sq]
  let u := A.reduce (info _ (pattern I))
  have word_limit : Represents (fun _ => info _ (pattern I)) u := by
    simpa only [u, info_pattern] using A.reduce_point _
  let τ := u.map fun _ => condProj Z
  have limit : Represents (fun _ => info _ Z) τ := by
    simpa only [info_eq_condProj hI, info_pattern] using word_limit.map
      (fun _ => lipschitzWith_condProj Z) fun _ => (DependsOnVar.zero _).condProj_eq_self
  have on_Z : DependsOnVar τ Z := fun g hg => (limit.group_smul g).unique limit fun _ =>
    dependsOnVar_info hZ g hg
  have projection : A.reduce (info _ Z) = condProj Z u := by
    rw [info_eq_condProj hI, map_condProj A.isConeEmbedding_reduce reduce_smul, ← info_pattern]
  have near : dist u τ ^ 2 ≤ dist u (condProj Z u) ^ 2 := by
    rw [← projection, A.isConeEmbedding_reduce.isometry.dist_eq, dist_eq]
    exact le_of_tendsto' ((word_limit.tendsto_dist limit).pow 2) fun _ => (dist_eq _).le
  rwa [projection, ← on_Z.eq_condProj_of_dist_le (le_of_sq_le_sq near dist_nonneg)]

section Compact

variable (ha : ∀ i, (a i).IsCompactlySupported)
include ha

set_option linter.unusedSectionVars false in
theorem eventually_inner_sum_eq (b : κ → DigitProfile) :
    ∀ᶠ k : Stage F in stageUltrafilter F, ⟪A.digitFiltrationModP k a, A.digitFiltrationModP k b⟫ =
      profileInner a b :=
  (A.eventually_isInRange ha).mono fun _ => SpectralMeasure.inner_piFiltration_eq

theorem eventually_norm_sum_eq : ∀ᶠ k :
    Stage F in stageUltrafilter F, ‖A.digitFiltrationModP k a‖ = √(profileInner a a) := by
  filter_upwards [A.eventually_inner_sum_eq ha a] with k inner_eq
  rw [← Real.sqrt_sq (EuclideanCone.norm_nonneg _), ← inner_self, inner_eq]

theorem represents_digitFiltrationModP (E : ∀ _, _) :
    Represents (fun k => A.digitFiltrationModP k a (E k))
    (ofFamily (stageUltrafilter F) fun k => A.digitFiltrationModP k a (E k)) :=
  ⟨⟨_, by simpa using (A.eventually_norm_sum_eq ha).mono fun _ => Eq.le⟩, rfl⟩

theorem eventually_norm_joinAlong_le : ∀ᶠ k in 𝒰, ‖(𝐞 k a u) W‖ ≤ √(profileInner a a) := by
  filter_upwards [A.eventually_norm_sum_eq ha] with k norm_eq
  grw [CenteredFamily.norm_apply, CenteredFamily.norm_joinAlong_zero_le, norm_eq]

theorem represents_limitDigitFiltration (hW : Uniform W) :
    Represents (fun k => (𝐞 k a u) W) (A.limitDigitFiltration a (u ∘ W)) :=
  ⟨⟨_, A.eventually_norm_joinAlong_le ha⟩, (A.limitDigitFiltration_eq hW).symm⟩

theorem tendsto_normLoss (hW : Uniform W) :
    Tendsto (fun k => ‖A.digitFiltrationModP k a‖ ^ 2 - ‖𝐞 k a u‖ ^ 2) 𝒰
      (𝓝 (A.normLoss a (u ∘ W))) := by
  refine (((A.represents_limitDigitFiltration ha hW).tendsto_norm.pow 2).const_sub _).congr' ?_
  filter_upwards [A.eventually_inner_sum_eq ha a] with k inner_eq
  rw [← inner_eq, inner_self, CenteredFamily.norm_apply]

theorem norm_limitDigitFiltration_le : ‖A.limitDigitFiltration a V‖ ≤ √(profileInner a a) := by
  unfold limitDigitFiltration
  split_ifs
  · exact dist_ofFamily_le (A.eventually_norm_joinAlong_le ha)
  · simp

theorem norm_limitDigitFiltration_sq_le : ‖A.limitDigitFiltration a V‖ ^ 2 ≤ profileInner a a := by
  grw [A.norm_limitDigitFiltration_le ha, Real.sq_sqrt (profileInner_nonneg ..)]
  exact EuclideanCone.norm_nonneg _

theorem inner_limitDigitFiltration_info (indep : Independent Z V) :
    ⟪A.reduce (ϱ • info _ Z), A.limitDigitFiltration a V⟫ = 0 := by
  obtain ⟨I, W, u, hW, apart, rfl⟩ := indep.exists_eq_comp
  rw [A.isConeEmbedding_reduce.map_smul, EuclideanCone.inner_smul_left]
  refine mul_eq_zero_of_right _ <| tendsto_nhds_unique
    ((A.reduce_info apart.left).tendsto_inner (A.represents_limitDigitFiltration ha hW))
    (tendsto_const_nhds.congr fun k => .symm ?_)
  exact apart.inner_eq_zero (dependsOnVar_info apart.left) (CenteredFamily.dependsOnVar _ hW)

theorem eventually_inner_one_eq :
    ∀ᶠ k in stageUltrafilter F, ⟪1, A.digitFiltrationModP k a⟫ = profileMass a := by
  filter_upwards [A.eventually_inner_sum_eq ha 1] with k gram_eq
  rw [← profileInner_one_right, ← gram_eq, inner_comm]
  exact congrArg _ (SpectralMeasure.piFiltration_one_eq _).symm

theorem le_inner_limitDigitFiltration (hW : Uniform W) {z : ∀ _, CenteredFamily ..} {γ r : ℝ}
    (limit : Represents (z · W) ξ) (absorbs : ∀ᶠ k in 𝒰, ∃ m,
      LeAlong (residuesAt k u) m (z k) ∧ γ ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧ ‖m‖ ≤ r) :
    γ ≤ ⟪A.limitDigitFiltration a (u ∘ W), ξ⟫ + √(A.normLoss a (u ∘ W)) * r := by
  set τ := A.limitDigitFiltration a (u ∘ W)
  have ball (t : ℝ≥0) :
      dist τ (t • ξ) ^ 2 ≤ profileInner a a + (t * r) ^ 2 - 2 * (t * γ) + ‖t • ξ‖ ^ 2 := by
    have stage : ∀ᶠ k in 𝒰, dist ((𝐞 k a u) W) (t • z k W) ^ 2 ≤
        profileInner a a + (t * r) ^ 2 - 2 * (t * γ) + ‖t • z k W‖ ^ 2 := by
      filter_upwards [absorbs, A.eventually_inner_sum_eq ha a] with k ⟨m, le, large, short⟩ inner_eq
      calc dist ((𝐞 k a u) W) (t • z k W) ^ 2
        _ ≤ dist (A.digitFiltrationModP k a) (t • m) ^ 2 + ‖t • z k W‖ ^ 2 := by
          rw [← CenteredFamily.nnreal_smul_apply, CenteredFamily.dist_apply,
            CenteredFamily.norm_apply,
            norm_def, dist_comm _ 0]
          exact (le.smul t).dist_joinAlong_sq_le _ 0
        _ = profileInner a a + (t * ‖m‖) ^ 2 - 2 * (t * ⟪A.digitFiltrationModP k a, m⟫) +
          ‖t • z k W‖ ^ 2 := by
          rw [dist_sq_eq, ← inner_self, inner_eq, EuclideanCone.norm_smul,
            EuclideanCone.inner_smul_right]
        _ ≤ profileInner a a + (t * r) ^ 2 - 2 * (t * γ) + ‖t • z k W‖ ^ 2 := by
          grw [short, ← large]
          exact mul_nonneg t.2 (EuclideanCone.norm_nonneg _)
    have hτ : Represents (fun k => (𝐞 k a u) W) τ := A.represents_limitDigitFiltration ha hW
    have hξ : Represents (fun k => t • z k W) (t • ξ) := limit.smul t
    exact le_of_tendsto_of_tendsto ((hτ.tendsto_dist hξ).pow 2)
      ((hξ.tendsto_norm.pow 2).const_add _) stage
  have quadratic (t : ℝ≥0) :
      2 * (t * (γ - ⟪τ, ξ⟫)) ≤ (t * r) ^ 2 + √(A.normLoss a (u ∘ W)) ^ 2 := by
    grw [Real.sq_sqrt', ← le_max_left, normLoss]
    linarith [ball t, dist_sq_eq τ (t • ξ), EuclideanCone.inner_smul_right t τ ξ]
  obtain ⟨k, m, -, -, short⟩ := absorbs.exists
  have discriminant : γ - ⟪τ, ξ⟫ ≤ r * √(A.normLoss a (u ∘ W)) :=
    Real.le_mul_of_forall_two_mul_le_sq_add_sq ((EuclideanCone.norm_nonneg _).trans short)
      (Real.sqrt_nonneg _) quadratic
  linarith

end Compact

variable (a V ξ) in
def AbsorbsTranslation : Prop :=
  ∀ᶠ I in atTop, ∃ z : ∀ _, CenteredFamily .., Represents (z · (pattern I)) ξ ∧
    ∀ k, LeAlong (residuesAt k (V ∘ ofPattern I)) (A.digitFiltrationModP k a) (z k)

theorem absorbsTranslation_limitDigitFiltration (ha : ∀ i, (a i).IsCompactlySupported)
    (hV : IsLocal V) :
    A.AbsorbsTranslation a V (A.limitDigitFiltration a V) := by
  filter_upwards [hV.eventually_comp_pattern] with I eq
  refine ⟨_, ?_, fun _ => CenteredFamily.leAlong_joinAlong_left (z := 0)⟩
  simpa only [eq] using A.represents_limitDigitFiltration (u := V ∘ ofPattern I) ha
    (uniform_pattern I)

omit [DecidableEq κ] in
theorem absorbsTranslation_info (hZ : IsLocal Z) (factors : V.FactorsThrough Z) (le : a ≤ ϱ • 1) :
    A.AbsorbsTranslation a V (A.reduce (ϱ • info _ Z)) := by
  obtain ⟨f, rfl⟩ := (factorsThrough_iff _).1 factors
  filter_upwards [hZ.eventually_comp_pattern] with I eq
  refine ⟨_, ?_, fun k => CenteredFamily.leAlong_infoComp
    ((A.spectralMeasure k).piFiltration_le_smul_one le) (residuesAt k f) (Z ∘ ofPattern I)⟩
  simpa [infoComp_apply _ (uniform_pattern I), eq, A.isConeEmbedding_reduce.map_smul] using
    (A.reduce_info hZ).smul ϱ

namespace AbsorbsTranslation

variable {A} (h : A.AbsorbsTranslation a V ξ)
include h

omit [DecidableEq κ] in
theorem smul (t : ℝ≥0) : A.AbsorbsTranslation (t • a) V (t • ξ) :=
  h.mono fun _ ⟨z, hz, le⟩ => ⟨(t • z ·), by simpa using hz.smul t,
    fun k => by simpa only [SpectralMeasure.piFiltration_smul] using (le k).smul t⟩

omit [DecidableEq κ] in
theorem coneAdd (h' : A.AbsorbsTranslation a V' ξ') : A.AbsorbsTranslation a (V + V') (ξ ∔ ξ') := by
  filter_upwards [h, h'] with I ⟨z, hz, le⟩ ⟨z', hz', le'⟩
  exact ⟨fun k => z k ∔ z' k, by simpa using hz.coneAdd hz', fun k =>
    (((le k).coneAdd_right _).add ((le' k).coneAdd_left _)).congr fun _ => (map_add ..).symm⟩

omit [DecidableEq κ] in
theorem congr (eq : ∀ i, a i ≠ 0 → ∀ o, V' o i = V o i) : A.AbsorbsTranslation a V' ξ := by
  have unseen : A.AbsorbsTranslation a (V' - V) 0 := .of_forall fun I =>
    ⟨0, by simpa using .zero, fun k => .pi_left fun i => by
      obtain zero | ne := eq_or_ne (a i) 0
      · simpa [zero, SpectralMeasure.filtration_zero] using .zero_left
      · simpa [eq i ne] using! .zero⟩
  simpa using h.coneAdd unseen

variable (T) in
omit [DecidableEq κ'] in
theorem comp (graded : ∀ i j, T.toMatrix' i j ≠ 0 → d i ≤ a j) :
    A.AbsorbsTranslation d (T ∘ V) ξ :=
  h.mono fun _ ⟨z, hz, le⟩ => ⟨z, hz, fun k => by
    simpa only [comp_assoc, residuesAt_comp] using
      (A.digitFiltrationModP_leAlong k graded).trans (le k)⟩

omit [DecidableEq κ'] in
theorem zero : A.AbsorbsTranslation d 0 ξ := h.comp 0 (by simp)

theorem smul_of_le (le : b ≤ a) (r : 𝓞 F) : A.AbsorbsTranslation b (r • V) ξ :=
  (h.comp (d := b) (r • .id) (by simp +contextual [le _]) :)

theorem profileInner_le_inner (ha : ∀ i, (a i).IsCompactlySupported)
    (hb : ∀ i, (b i).IsCompactlySupported) (hV : IsLocal V) :
    profileInner b a ≤ ⟪A.limitDigitFiltration b V, ξ⟫ +
      √(A.normLoss b V) * √(profileInner a a) := by
  obtain ⟨I, ⟨z, hz, le⟩, eq⟩ := (h.and hV.eventually_comp_pattern).exists
  rw [← eq]
  refine A.le_inner_limitDigitFiltration hb (uniform_pattern I) hz ?_
  filter_upwards [A.eventually_inner_sum_eq hb a, A.eventually_norm_sum_eq ha]
    with k inner_eq norm_eq using ⟨_, le k, inner_eq.ge, norm_eq.le⟩

end AbsorbsTranslation

section Noise

variable {γ γ' : Stage F → Type} {B : ∀ k : Stage F, SampleSpace → κ → ZMod (k.2.p ^ k.1)}
  {Y : ∀ k, SampleSpace → γ k} {Y' : ∀ k, SampleSpace → γ' k} {x : A.FiltrationsModP}

variable (a B Y) in
def condProjAddIndependentNoise (ξ : A.LimitFiltrationModP) : A.LimitFiltrationModP :=
  (ofFamily _ (fun k => A.digitFiltrationModP k a (B k)) ∔ ξ).map fun k => condProj (Y k)

omit [DecidableEq κ] in
theorem dist_condProjAddIndependentNoise_le :
    dist (A.condProjAddIndependentNoise a B Y ξ) (A.condProjAddIndependentNoise a B Y ξ') ≤ dist ξ ξ' := by
  have contracts : LipschitzWith 1 (map fun k => condProj (Y k) : A.LimitFiltrationModP → _) :=
    lipschitzWith_map (fun _ => lipschitzWith_condProj _)
      fun _ => (DependsOnVar.zero _).condProj_eq_self
  grw [condProjAddIndependentNoise, condProjAddIndependentNoise, contracts.dist_le_mul, dist_coneAdd_coneAdd_le]
  simp

variable {A}

omit [DecidableEq κ] in
theorem dist_eq_of_condProjAddIndependentNoise_eq {η η'}
    (h : A.condProjAddIndependentNoise a B Y η = ξ ∧ A.condProjAddIndependentNoise a B Y' ξ = η)
    (h' : A.condProjAddIndependentNoise a B Y η' = ξ' ∧ A.condProjAddIndependentNoise a B Y' ξ' = η') :
    dist ξ ξ' = dist η η' :=
  le_antisymm ((congrArg₂ dist h.1 h'.1).ge.trans A.dist_condProjAddIndependentNoise_le)
    ((congrArg₂ dist h.2 h'.2).ge.trans A.dist_condProjAddIndependentNoise_le)

variable (ha : ∀ i, (a i).IsCompactlySupported) (hx : Represents x ξ)
include ha hx

theorem represents_condProjAddIndependentNoise :
    Represents (fun k => condProj (Y k) (A.digitFiltrationModP k a (B k) ∔ x k))
      (A.condProjAddIndependentNoise a B Y ξ) :=
  ((A.represents_digitFiltrationModP ha B).coneAdd hx).map (fun _ => lipschitzWith_condProj _)
    fun _ => (DependsOnVar.zero _).condProj_eq_self

theorem condProjAddIndependentNoise_eq_self [∀ k, IsCentered (x k)] (joint : ∀ k, Uniform (pair (B k) (Y k)))
    (depends : ∀ k, DependsOnVar (x k) (Y k)) : A.condProjAddIndependentNoise a B Y ξ = ξ :=
  (represents_condProjAddIndependentNoise ha hx).unique hx fun k => ((joint k).independent.condProj_coneAdd
    (CenteredFamily.dependsOnVar _ (joint k).fst) (depends k) .rfl).trans
      (depends k).condProj_eq_self

end Noise

variable (a V) in
structure HasFullNorm : Prop where
  isCompactlySupported : ∀ k, (a k).IsCompactlySupported
  isLocal : IsLocal V
  norm_limitDigitFiltration_sq : ‖A.limitDigitFiltration a V‖ ^ 2 = profileInner a a

variable {A}

theorem hasFullNorm_of_le_norm_sq (ha : ∀ i, (a i).IsCompactlySupported) (hV : IsLocal V)
    (long : profileInner a a ≤ ‖A.limitDigitFiltration a V‖ ^ 2) : A.HasFullNorm a V :=
  ⟨ha, hV, (A.norm_limitDigitFiltration_sq_le ha).antisymm long⟩

namespace HasFullNorm

variable (h : A.HasFullNorm a V)
include h

omit [DecidableEq κ] in
theorem normLoss_eq : A.normLoss a V = 0 := sub_eq_zero.2 h.norm_limitDigitFiltration_sq.symm

theorem profileInner_le_inner (absorbs : A.AbsorbsTranslation b V ξ)
    (hb : ∀ i, (b i).IsCompactlySupported) :
    profileInner a b ≤ ⟪A.limitDigitFiltration a V, ξ⟫ := by
  simpa [h.normLoss_eq] using absorbs.profileInner_le_inner hb h.isCompactlySupported h.isLocal

section Noise

variable {B : ∀ k : Stage F, SampleSpace → κ → ZMod (k.2.p ^ k.1)} {I : Finset Site}
  (hI : DependsOn V I) (joint : ∀ k, Uniform (pair (B k) (pattern I)))
include hI joint

local notation "μ" => condProjAddIndependentNoise A a B fun k => B k + residuesAt k V
local notation "ν" => condProjAddIndependentNoise A a B fun _ => pattern I

theorem condProjAddIndependentNoise_zero : μ 0 = 0 ∧ ν 0 = 0 := by
  have compact := h.isCompactlySupported
  constructor
  ·
    obtain ⟨u, eq⟩ := exists_eq_comp_pattern hI
    let y (k) := condProj (B k + residuesAt k V) (A.digitFiltrationModP k a (B k))
    have stage (k) : ‖y k‖ ≤ √(‖A.digitFiltrationModP k a‖ ^ 2 - ‖𝐞 k a u‖ ^ 2) := by
      simpa only [y, eq] using! CenteredFamily.norm_condProj_le_sqrt
        (v := A.digitFiltrationModP k a) (ψ := residuesAt k u) (joint k)
    have limit : Represents y (μ 0) := by simpa using represents_condProjAddIndependentNoise compact .zero
    have loss : Tendsto (fun k => ‖A.digitFiltrationModP k a‖ ^ 2 - ‖𝐞 k a u‖ ^ 2) 𝒰 (𝓝 0) := by
      simpa only [← eq, h.normLoss_eq] using A.tendsto_normLoss (u := u) compact (uniform_pattern I)
    have short : ‖μ 0‖ ≤ √0 := le_of_tendsto_of_tendsto' limit.tendsto_norm loss.sqrt stage
    simpa [norm_def] using short
  ·
    exact condProjAddIndependentNoise_eq_self compact .zero joint fun _ => .zero _

theorem condProjAddIndependentNoise_limitDigitFiltration (hd : ∀ i, (d i).IsCompactlySupported)
    (onto : ∀ᶠ k in 𝒰, Surjective (Stage.linearMap T k))
    (graded : ∀ i j, T.toMatrix' i j ≠ 0 → d i ≤ a j) :
    letI σ := ofFamily 𝒰 fun k => A.digitFiltrationModP k d (k.linearMap T ∘ (B k + residuesAt k V))
    μ (A.limitDigitFiltration d (T ∘ V)) = σ ∧ ν σ = A.limitDigitFiltration d (T ∘ V) := by
  obtain ⟨u, eq⟩ := exists_eq_comp_pattern hI
  have hW := uniform_pattern I
  let s (k) := A.digitFiltrationModP k d (k.linearMap T ∘ (B k + residuesAt k V))
  let e (k) := (𝐞 k d (T ∘ u)) (pattern I)
  let n (k) := A.digitFiltrationModP k a (B k)
  have depends : ∀ᶠ k in 𝒰, DependsOnVar (s k) (B k + residuesAt k V) := onto.mono fun k onto =>
    have uniform : Uniform (B k + residuesAt k V) := eq ▸ ((joint k).shear (residuesAt k u)).fst
    (CenteredFamily.dependsOnVar _ (uniform.comp (.of_surjective_addMonoidHom _ onto))).mono
      (.comp_left .rfl _)
  have pairs : ∀ᶠ k in 𝒰, ‖s k‖ ^ 2 ≤ ⟪s k, n k ∔ e k⟫ := onto.mono fun k onto => by
    simpa only [s, e, eq, residuesAt_comp, CenteredFamily.norm_apply] using!
      (A.digitFiltrationModP_leAlong k graded).norm_sq_le_inner_coneAdd
        (ψ := residuesAt k u) (joint k) onto
        CenteredFamily.leAlong_joinAlong_left
  set σ := ofFamily 𝒰 s
  set τ := A.limitDigitFiltration d (T ∘ V)
  let β := ofFamily 𝒰 n
  have compact := h.isCompactlySupported
  have hσ : Represents s σ := A.represents_digitFiltrationModP hd _
  have hτ : Represents e τ := by simpa only [τ, eq] using! A.represents_limitDigitFiltration hd hW
  have hβ : Represents n β := A.represents_digitFiltrationModP compact B
  have short : ‖τ‖ ≤ ‖σ‖ := by
    have stage (k) : ‖e k‖ ≤ ‖s k‖ := by simpa [s, e] using CenteredFamily.norm_joinAlong_zero_le
    exact le_of_tendsto_of_tendsto' hτ.tendsto_norm hσ.tendsto_norm stage
  have full : ‖σ‖ ^ 2 ≤ ⟪σ, β ∔ τ⟫ :=
    le_of_tendsto_of_tendsto (hσ.tendsto_norm.pow 2) (hσ.tendsto_inner (hβ.coneAdd hτ)) pairs
  have seen (ξ) : ⟪β ∔ ξ, σ⟫ ≤ ⟪μ ξ, σ⟫ := by
    obtain ⟨x, hx⟩ : ∃ x, Represents x ξ := ⟨_, ξ.represents_out⟩
    have stage : ∀ᶠ k in 𝒰,
        ⟪n k ∔ x k, s k⟫ ≤ ⟪condProj (B k + residuesAt k V) (n k ∔ x k), s k⟫ :=
      depends.mono fun _ h => h.inner_le_inner_condProj _
    exact le_of_tendsto_of_tendsto ((hβ.coneAdd hx).tendsto_inner hσ)
      ((represents_condProjAddIndependentNoise compact hx).tendsto_inner hσ) stage
  have masked : μ 0 = 0 := (h.condProjAddIndependentNoise_zero hI joint).1
  constructor
  ·
    have image := calc ‖μ τ‖
      _ = dist (μ τ) (μ 0) := by rw [masked, norm_def]
      _ ≤ ‖σ‖ := A.dist_condProjAddIndependentNoise_le.trans short
    apply eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    calc ‖μ τ‖ ^ 2 + ‖σ‖ ^ 2
      _ ≤ 2 * ‖σ‖ ^ 2 := by nlinarith [EuclideanCone.norm_nonneg (μ τ)]
      _ ≤ 2 * ⟪β ∔ τ, σ⟫ := by grw [full, inner_comm]
      _ ≤ 2 * ⟪μ τ, σ⟫ := by grw [seen]
  ·
    have obtuse : ⟪σ, β⟫ ≤ 0 := by simpa [masked, inner_comm σ] using seen 0
    have near : dist (β ∔ τ) β ≤ ‖σ‖ := by rwa [dist_comm, dist_self_coneAdd]
    have gain : ⟪σ, β⟫ + ‖σ‖ ^ 2 ≤ ⟪σ, β ∔ τ⟫ := by linarith
    have same : β ∔ τ = β ∔ σ := eq_coneAdd_of_dist_le near gain
    calc ν σ = ν τ := by rw [condProjAddIndependentNoise, condProjAddIndependentNoise, same]
      _ = τ := condProjAddIndependentNoise_eq_self compact hτ joint fun _ => CenteredFamily.dependsOnVar _ hW

end Noise

theorem inner_limitDigitFiltration (le : b ≤ a) (le' : c ≤ a) :
    ⟪A.limitDigitFiltration b V, A.limitDigitFiltration c V⟫ = profileInner b c := by
  obtain ⟨I, hI⟩ := h.isLocal
  choose B hB fresh using
    fun k : Stage F => (isLocal_pattern I).exists_uniform_independent (κ → ZMod (k.2.p ^ k.1))
  have joint (k) := uniform_pair_iff.2 ⟨hB k, uniform_pattern I, fresh k⟩
  let σ (d : κ → DigitProfile) :=
    ofFamily 𝒰 fun k => A.digitFiltrationModP k d (k.linearMap .id ∘ (B k + residuesAt k V))
  let τ (d : κ → DigitProfile) := A.limitDigitFiltration d V
  have compact {d} (le : d ≤ a) (i) := (h.isCompactlySupported i).of_le (le i)
  have exchange {d} (le : d ≤ a) :
      A.condProjAddIndependentNoise a B (fun k => B k + residuesAt k V) (τ d) = σ d ∧
        A.condProjAddIndependentNoise a B (fun _ => pattern I) (σ d) = τ d :=
    h.condProjAddIndependentNoise_limitDigitFiltration (T := .id) hI joint (compact le)
      (.of_forall fun k => by simpa [Stage.linearMap] using! surjective_id)
      (by simp +contextual [le _])
  have norm_eq {d} (le : d ≤ a) : ‖σ d‖ = ‖τ d‖ :=
    dist_eq_of_condProjAddIndependentNoise_eq (exchange le) (h.condProjAddIndependentNoise_zero hI joint)
  have dist_eq : dist (σ b) (σ c) = dist (τ b) (τ c) :=
    dist_eq_of_condProjAddIndependentNoise_eq (exchange le) (exchange le')
  calc ⟪τ b, τ c⟫ = ⟪σ b, σ c⟫ := by
        rw [EuclideanCone.inner_def, EuclideanCone.inner_def, norm_eq le, norm_eq le', dist_eq]
    _ = _ := tendsto_nhds_unique ((A.represents_digitFiltrationModP (compact le) _).tendsto_inner
        (A.represents_digitFiltrationModP (compact le') _)) <|
          tendsto_nhds_of_eventually_eq (by simpa using A.eventually_inner_sum_eq (compact le) c)

omit [DecidableEq κ] h in
theorem of_le (h : A.HasFullNorm b V) (le : a ≤ b) : A.HasFullNorm a V := by
  classical
  exact ⟨fun i => (h.isCompactlySupported i).of_le (le i), h.isLocal,
    (inner_self _).symm.trans (h.inner_limitDigitFiltration le le)⟩

omit [DecidableEq κ] h in
theorem of_le_smul (h : A.HasFullNorm b V) {c : ℝ≥0} (le : ∀ k, a k ≤ c • b k) :
    A.HasFullNorm a V := by
  classical
  refine of_le (b := c • b) ⟨(h.isCompactlySupported · |>.smul c), h.isLocal, ?_⟩ le
  rw [limitDigitFiltration_smul, EuclideanCone.norm_smul, mul_pow, h.norm_limitDigitFiltration_sq,
    profileInner_smul_right, profileInner_comm (c • b), profileInner_smul_right, sq, mul_assoc]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem comp_of_injective {e : κ' → κ} (he : Injective e) : A.HasFullNorm (a ∘ e) (V · ∘ e) := by
  classical
  let b := (Set.range e).indicator a
  have zero (k) (off : k ∉ Set.range e) : b k = 0 := Set.indicator_of_notMem off a
  have smaller : A.HasFullNorm b V := h.of_le (GeneralLemmas.indicator_le_self _ _)
  refine ⟨(h.isCompactlySupported <| e ·), h.isLocal.comp (· ∘ e), ?_⟩
  rw [← Set.indicator_range_comp e a]
  calc _ = ‖A.limitDigitFiltration b V‖ ^ 2 :=
        congr(‖$(A.limitDigitFiltration_comp ⟨e, he⟩ h.isLocal zero)‖ ^ 2)
    _ = profileInner b b := smaller.norm_limitDigitFiltration_sq
    _ = _ := .symm <|
      Fintype.sum_of_injective e he _ _ (fun k off => by simp [zero k off, logInner]) fun _ => rfl

omit h in
theorem limitDigitFiltration_add (h : A.HasFullNorm (a + b) V) :
    A.limitDigitFiltration (a + b) V = A.limitDigitFiltration a V ∔ A.limitDigitFiltration b V := by
  refine eq_coneAdd_of_norm_sq_add_le_inner (le_of_eq ?_)
  have left : a ≤ a + b := by simp
  have right : b ≤ a + b := by simp
  simp only [← inner_self, h.inner_limitDigitFiltration, left, right, le_rfl,
    profileInner_add_left h.isCompactlySupported, profileInner_comm _ (a + b),
    profileInner_comm b a]
  ring

end HasFullNorm

end FiltrationCone
