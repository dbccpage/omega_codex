import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DigitUniformTuple
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone MetricLattice CompleteMetricLattice
  RealFiltration ModP Filter Topology EuclideanCone.Ultralimit ParabolicBundle IsSortingLattice
open scoped NNReal RealInnerProductSpace

variable {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ]

local notation "𝒰" => FiltrationCone.stageUltrafilter F

namespace FiltrationCone

variable {A : FiltrationCone F} {β : Stage F → Type} {Z : ∀ k, SampleSpace → β k}
  {ξ ξ' : A.LimitFiltrationModP}

theorem monotone_reduce : Monotone A.reduce := fun _ _ le =>
  have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
  (represents_reduce hx).le (represents_reduce hy)
    (.of_forall fun k a => (A.reductionAt k.2).isLax.monotone (le k.1 a))

variable {β' : Stage F → Type} {Z' : ∀ k : Stage F, SampleSpace → β' k}
  {η η' : A.LimitFiltrationModP} {a : σ → DigitProfile}
  {B : ∀ k : Stage F, SampleSpace → σ → ZMod (k.2.p ^ k.1)}
  (ha : ∀ i, (a i).IsCompactlySupported)
include ha

local notation "P" => condProjAddIndependentNoise A a B

theorem monotone_condProjAddIndependentNoise : Monotone (P Z) := fun _ _ le =>
  have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
  (represents_condProjAddIndependentNoise ha hx).le (represents_condProjAddIndependentNoise ha hy)
    (.of_forall fun k => monotone_condProj monotone_smul _ (coneAdd_mono le_rfl (le k)))

theorem condProjAddIndependentNoise_sup_and_inf (h : P Z η = ξ ∧ P Z' ξ = η) (h' : P Z η' = ξ' ∧ P Z' ξ' = η') :
    P Z (η ⊔ η') = ξ ⊔ ξ' ∧ P Z (η ⊓ η') = ξ ⊓ ξ' := by
  have kept : dist η η' ≤ dist (P Z η) (P Z η') := by
    rw [h.1, h'.1, dist_eq_of_condProjAddIndependentNoise_eq h h']
  simpa only [h.1, h'.1] using
    map_sup_and_inf (monotone_condProjAddIndependentNoise ha) (fun _ _ => A.dist_condProjAddIndependentNoise_le) kept

theorem condProjAddIndependentNoise_coneAdd_const {c : ℝ} {γ} (constant : Represents (fun _ => const c) γ) :
    P Z (ξ ∔ γ) = P Z ξ ∔ γ := by
  have out := ξ.represents_out
  refine (represents_condProjAddIndependentNoise ha (out.coneAdd constant)).unique
    ((represents_condProjAddIndependentNoise ha out).coneAdd constant) fun k => ?_
  rw [coneAdd_const, coneAdd_const, ← condProj_translate]
  simpa [RealFiltration.translate_zero] using congrArg _ (translate_coneAdd_translate _ _ 0 c)

end FiltrationCone

namespace DigitHeight.HeightScales

open DigitWeight FiltrationCone

variable {n : ℕ} {S : HeightScales F n}

namespace DigitUniformTuple

variable (G : S.DigitUniformTuple σ) (k : Stage F) {E E' : S.FiltrationsModP} {T T' : S.Cone}

local notation "𝐖" => pattern (Exists.choose (isLocal G))

noncomputable def noise : SampleSpace → σ → ZMod (k.2.p ^ k.1) :=
  ((isLocal_pattern G.isLocal.choose).exists_uniform_independent _).choose

omit [DecidableEq σ] in
theorem noise_uniform_pair_independentUniformResidues : Uniform (pair (G.noise k) 𝐖) :=
  have ⟨uniform, fresh⟩ := ((isLocal_pattern _).exists_uniform_independent _).choose_spec
  uniform_pair_iff.2 ⟨uniform, uniform_pattern _, fresh⟩

noncomputable def uniformModel := G.noise k + residuesAt k G

omit [DecidableEq σ] in
theorem uniform_uniformModel : Uniform (G.uniformModel k) := by
  obtain ⟨u, eq⟩ := exists_eq_comp_pattern G.isLocal.choose_spec
  rw [uniformModel, eq]
  exact ((G.noise_uniform_pair_independentUniformResidues k).shear (residuesAt k u)).fst

variable (S σ) in
noncomputable abbrev constantDigitNoiseWeights (_ : σ) : DigitProfile :=
  (S.U * 2 : ℝ≥0) • .window n 2⁻¹ (3 / 2)

omit [DecidableEq σ] in
theorem hasFullNorm_constantDigitWeights_for_noise : S.HasFullNorm (constantDigitNoiseWeights σ S) G :=
  G.hasFullNorm.of_le_smul fun _ => le_rfl

local notation "μ" =>
  condProjAddIndependentNoise (toFiltrationCone S) (constantDigitNoiseWeights σ S) G.noise G.uniformModel
local notation "ν" =>
  condProjAddIndependentNoise (toFiltrationCone S) (constantDigitNoiseWeights σ S) G.noise fun _ => 𝐖

variable (E T) in
def ReducesAddingUniformNoise : Prop := ∃ ξ, Represents E ξ ∧ μ (S.reduce T) = ξ ∧ ν ξ = S.reduce T

theorem reducesAddingUniformNoise_point {g det A} (h : S.IsModerate A) :
    G.ReducesAddingUniformNoise (fun k => S.digitFiltrationModP k (A ·) (k.linearMap g ∘ G.uniformModel k))
      ((G.map g det).point A) := by
  have full := (G.map g det).hasFullNorm_weight A
  let D (k) := S.digitFiltrationModP k (A ·) (k.linearMap g ∘ G.uniformModel k)
  have exchange : μ (S.limitDigitFiltration (A ·) (g ∘ G)) = ofFamily 𝒰 D ∧
      ν (ofFamily 𝒰 D) = S.limitDigitFiltration (A ·) (g ∘ G) :=
    G.hasFullNorm_constantDigitWeights_for_noise.condProjAddIndependentNoise_limitDigitFiltration G.isLocal.choose_spec
      G.noise_uniform_pair_independentUniformResidues
      full.isCompactlySupported
      ((eventually_exists_linearEquiv det).mono fun _ ⟨e, eq⟩ => eq ▸ e.surjective)
      fun i _ _ => h.le_smul_window i
  have reduces : S.reduce ((G.map g det).point A) = S.limitDigitFiltration (A ·) (g ∘ G) :=
    full.reduce_digitPoint
  exact ⟨_, S.represents_digitFiltrationModP full.isCompactlySupported _, by rwa [reduces]⟩

namespace ReducesAddingUniformNoise

variable {G}

theorem zero : G.ReducesAddingUniformNoise 0 0 :=
  have apex : μ 0 = 0 ∧ ν 0 = 0 :=
    G.hasFullNorm_constantDigitWeights_for_noise.condProjAddIndependentNoise_zero G.isLocal.choose_spec G.noise_uniform_pair_independentUniformResidues
  ⟨0, .zero, by rwa [S.isConeEmbedding_reduce.map_zero]⟩

variable (h : G.ReducesAddingUniformNoise E T)
include h

omit [DecidableEq σ] in
theorem congr (agree : ∀ᶠ k in 𝒰, E k = E' k) : G.ReducesAddingUniformNoise E' T :=
  h.imp fun _ => .imp_left fun limit => limit.congr_dist <|
    tendsto_const_nhds.congr' (agree.mono (by simp +contextual))

theorem translate (c : ℝ) : G.ReducesAddingUniformNoise (fun k => (E k).translate c) (T.translate c) := by
  obtain ⟨ξ, limit, forth, back⟩ := h
  let γ := S.reduce (ofConst _ (const c))
  have constant : Represents (fun _ => const c) γ :=
    (represents_reduce (.const _)).congr_dist
      (by simp [ValuedModule.Reduction.mapFiltration, RealFiltration.map_const])
  have reduces : S.reduce (T.translate c) = S.reduce T ∔ γ :=
    S.isConeEmbedding_reduce.map_coneAdd ..
  have compact := G.hasFullNorm_constantDigitWeights_for_noise.isCompactlySupported
  refine ⟨ξ ∔ γ, by simpa only [coneAdd_const] using limit.coneAdd constant, ?_⟩
  simp only [reduces, condProjAddIndependentNoise_coneAdd_const compact constant, forth, back, and_self]

omit h in
theorem const (c : ℝ) : G.ReducesAddingUniformNoise (fun _ => const c) (ofConst _ (const c)) := by
  simpa [Ultralimit.translate] using! zero.translate c

variable (h' : G.ReducesAddingUniformNoise E' T')
include h'

omit [DecidableEq σ] in
theorem tendsto_dist : Tendsto (fun k => dist (E k) (E' k)) 𝒰 (𝓝 (dist T T')) := by
  obtain ⟨⟨ξ, limit, exchange⟩, ξ', limit', exchange'⟩ := And.intro h h'
  rw [← S.isConeEmbedding_reduce.isometry.dist_eq,
    ← dist_eq_of_condProjAddIndependentNoise_eq exchange exchange']
  exact limit.tendsto_dist limit'

theorem tendsto_inner : Tendsto (fun k => ⟪E k, E' k⟫) 𝒰 (𝓝 ⟪T, T'⟫) := by
  simpa only [EuclideanCone.inner_def, EuclideanCone.norm_def] using!
    ((((h.tendsto_dist zero).pow 2).add ((h'.tendsto_dist zero).pow 2)).sub
      ((h.tendsto_dist h').pow 2)).div_const 2

theorem sup_and_inf :
    G.ReducesAddingUniformNoise (E ⊔ E') (T ⊔ T') ∧ G.ReducesAddingUniformNoise (E ⊓ E') (T ⊓ T') := by
  obtain ⟨⟨ξ, limit, exchange⟩, ξ', limit', exchange'⟩ := And.intro h h'
  have isometry := S.isConeEmbedding_reduce.isometry.dist_eq
  obtain ⟨reduce_sup, reduce_inf⟩ :=
    map_sup_and_inf monotone_reduce (isometry · · |>.le) (isometry T T').ge
  have compact := G.hasFullNorm_constantDigitWeights_for_noise.isCompactlySupported
  obtain ⟨forth_sup, forth_inf⟩ := condProjAddIndependentNoise_sup_and_inf compact exchange exchange'
  obtain ⟨back_sup, back_inf⟩ := condProjAddIndependentNoise_sup_and_inf compact exchange.symm exchange'.symm
  exact ⟨⟨ξ ⊔ ξ', limit.sup limit', reduce_sup ▸ ⟨forth_sup, back_sup⟩⟩,
    ξ ⊓ ξ', limit.inf limit', reduce_inf ▸ ⟨forth_inf, back_inf⟩⟩

theorem sup : G.ReducesAddingUniformNoise (E ⊔ E') (T ⊔ T') := (h.sup_and_inf h').1

theorem inf : G.ReducesAddingUniformNoise (E ⊓ E') (T ⊓ T') := (h.sup_and_inf h').2

theorem le (le : ∀ᶠ k in 𝒰, E k ≤ E' k) : T ≤ T' := by
  have meet : G.ReducesAddingUniformNoise E (T ⊓ T') := (h.inf h').congr (le.mono fun _ => inf_of_le_left)
  simpa [eq_comm (a := (0 : ℝ))] using meet.tendsto_dist h

theorem tendsto_relVal : Tendsto (fun k => relVal (E k) (E' k)) 𝒰 (𝓝 (T.relMean T')) := by
  simpa only [inner_const_right, one_mul] using!
    (h.tendsto_inner (const 1)).sub ((h.inf h').tendsto_inner (const 1))

end ReducesAddingUniformNoise

end DigitUniformTuple

end DigitHeight.HeightScales
