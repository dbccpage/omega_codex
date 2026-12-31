import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.LocalBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation
@[instance_reducible] def subgroupFilterBasis {G ι : Type} [Group G] [Nonempty ι] (U : ι → Subgroup G) (h1 : ∀ i j, ∃ k, U k ≤ U i ⊓ U j)
    (h2 : ∀ x i, ∃ k, ∀ y ∈ U k, x * y * x⁻¹ ∈ U i) : GroupFilterBasis G where
  sets := Set.range fun i => (U i : Set G)
  nonempty := Set.range_nonempty _
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := h1 i j
    exact ⟨_, ⟨k, rfl⟩, fun x hx => hk hx⟩
  one' := by rintro _ ⟨i, rfl⟩; exact one_mem _
  mul' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact mul_mem ha hb⟩
  inv' := by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, fun x hx => inv_mem hx⟩
  conj' := by
    rintro x _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := h2 x i
    exact ⟨_, ⟨k, rfl⟩, hk⟩
theorem hasBasis_nhds_one_groupFilterBasis {G ι : Type} [Group G] [Nonempty ι] (U : ι → Subgroup G) (h1 h2) :
    (@nhds G (subgroupFilterBasis U h1 h2).topology 1).HasBasis (fun _ => True) fun i => (U i : Set G) := by
  refine ⟨fun t => ((subgroupFilterBasis U h1 h2).nhds_one_hasBasis.mem_iff).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, trivial, h⟩
  · rintro ⟨i, -, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
def LiftedCongruenceSubgroup (m : ℕ) : Subgroup N.G := ((Kvc n v m).comap N.K'.subtype).map N.s
theorem mem_liftedCongruenceSubgroup_iff {m x} : x ∈ LiftedCongruenceSubgroup N m ↔ ∃ j : N.K', j.1 ∈ Kvc n v m ∧ x = N.s j :=
  ⟨fun ⟨j, a, b⟩ => ⟨j, a, b.symm⟩, fun ⟨j, a, b⟩ => ⟨j, a, b.symm⟩⟩
theorem Lv_antitone {m m'} (h : m ≤ m') : LiftedCongruenceSubgroup N m' ≤ LiftedCongruenceSubgroup N m := fun _ ⟨j, a, b⟩ => ⟨j, Kvc_anti h a, b⟩
theorem ev_Kvc (m) : ∀ᶠ k : N.K' in 𝓝 1, k.1 ∈ Kvc n v m :=
  continuous_subtype_val.continuousAt.eventually ((Kvc_open m).mem_nhds (one_mem _))
theorem exists_Kvc {p : N.K' → Prop} (h : ∀ᶠ k in 𝓝 1, p k) :
    ∃ m, (∀ g ∈ Kvc n v m, g ∈ N.K') ∧ ∀ k : N.K', k.1 ∈ Kvc n v m → p k := by
  obtain ⟨m, -, hm⟩ := Kvc_basis.mem_iff.1 (ev_G N h)
  exact ⟨m, fun g hg => let ⟨k, e, _⟩ := hm hg; e ▸ k.2,
    fun k hk => let ⟨k', e, a⟩ := hm hk; Subtype.ext e ▸ a⟩
theorem exists_conj_mem_Lv (x : N.G) (m) : ∃ k, ∀ y ∈ LiftedCongruenceSubgroup N k, x * y * x⁻¹ ∈ LiftedCongruenceSubgroup N m := by
  obtain ⟨k, -, hk⟩ := exists_Kvc N (LA.ev_conj N x (ev_Kvc N m))
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨j, a, rfl⟩ := (mem_liftedCongruenceSubgroup_iff N).1 hy
  obtain ⟨k', b, c⟩ := hk j a
  exact (mem_liftedCongruenceSubgroup_iff N).2 ⟨k', b, by rw [c]; group⟩
@[instance_reducible] def localLevelFilterBasis : GroupFilterBasis N.G := subgroupFilterBasis (LiftedCongruenceSubgroup N)
  (fun i j => ⟨max i j, le_inf (Lv_antitone N (le_max_left _ _)) (Lv_antitone N (le_max_right _ _))⟩) (exists_conj_mem_Lv N)
scoped instance topL : TopologicalSpace N.G := (localLevelFilterBasis N).topology
scoped instance tgL : IsTopologicalGroup N.G := (localLevelFilterBasis N).isTopologicalGroup
theorem basisL : (𝓝 (1 : N.G)).HasBasis (fun _ => True) fun m => (LiftedCongruenceSubgroup N m : Set N.G) := hasBasis_nhds_one_groupFilterBasis _ _ _
theorem isOpenQuotientMap_localProj : IsOpenQuotientMap N.pr := by
  refine ⟨N.surj, continuous_of_continuousAt_one _ ?_, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_⟩
  · rw [ContinuousAt, map_one, (basisL N).tendsto_iff Kvc_basis]
    refine fun m _ => ⟨m, trivial, fun x hx => ?_⟩
    obtain ⟨j, a, rfl⟩ := (mem_liftedCongruenceSubgroup_iff N).1 hx
    rwa [N.projSection]
  · rw [((basisL N).map _).ge_iff]
    intro m _
    filter_upwards [ev_G N (ev_Kvc N m)] with g ⟨k, a, b⟩
    exact ⟨N.s k, (mem_liftedCongruenceSubgroup_iff N).2 ⟨k, b, rfl⟩, by rw [N.projSection, a]⟩
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
abbrev FinitelySupportedLevels (S0 : Finset (Pl F)) := {m : Pf F S0 → ℕ // ∀ᶠ v in cofinite, m v = 0}
instance : Nonempty (FinitelySupportedLevels S0) := ⟨⟨0, .of_forall fun _ => rfl⟩⟩
variable (M) in
def LF (m : FinitelySupportedLevels S0) : Subgroup (Ghf M) where
  carrier := {k | ∀ v, k.1.2 v ∈ LiftedCongruenceSubgroup (M v) (m.1 v)}
  one_mem' _ := one_mem _
  mul_mem' a b v := mul_mem (a v) (b v)
  inv_mem' a v := inv_mem (a v)
theorem splitting_mem_liftedCongruenceSubgroup_zero {v : Pf F S0} (h : OddUnram v.1 (ψ.loc v)) (j) : (M v).s j ∈ LiftedCongruenceSubgroup (M v) 0 :=
  (mem_liftedCongruenceSubgroup_iff _).2 ⟨j, by rw [Kvc_zero, ← ((M v).good h).1]; exact j.2, rfl⟩
theorem choose_m {p : ∀ v : Pf F S0, ℕ → Prop} (h1 : ∀ v, ∃ k, p v k) (h2 : ∀ᶠ v in cofinite, p v 0) :
    ∃ m : FinitelySupportedLevels S0, ∀ v, p v (m.1 v) := by
  classical
  refine ⟨⟨fun v => if p v 0 then 0 else (h1 v).choose, h2.mono fun v h => if_pos h⟩, fun v => ?_⟩
  dsimp only
  split_ifs with h
  exacts [h, (h1 v).choose_spec]
variable (M) in
@[instance_reducible] def finiteAdelicLevelFilterBasis : GroupFilterBasis (Ghf M) := subgroupFilterBasis (LF M)
  (fun i j => ⟨⟨fun v => max (i.1 v) (j.1 v), (i.2.and j.2).mono fun v h => by simp [h.1, h.2]⟩, fun x hx =>
    ⟨fun v => Lv_antitone _ (le_max_left _ _) (hx v), fun v => Lv_antitone _ (le_max_right _ _) (hx v)⟩⟩)
  (fun x i => by
    obtain ⟨m, hm⟩ := choose_m (p := fun v k => ∀ y ∈ LiftedCongruenceSubgroup (M v) k, x.1.2 v * y * (x.1.2 v)⁻¹ ∈ LiftedCongruenceSubgroup (M v) (i.1 v))
      (fun v => exists_conj_mem_Lv _ _ _) (by
        filter_upwards [ae_good ψ, Ghf_ae x, i.2] with v a ⟨κ, b⟩ c y hy
        obtain ⟨j, -, rfl⟩ := (mem_liftedCongruenceSubgroup_iff _).1 hy
        rw [b, c, ← map_inv, ← map_mul, ← map_mul]
        exact splitting_mem_liftedCongruenceSubgroup_zero a _)
    exact ⟨m, fun y hy v => hm v _ (hy v)⟩)
scoped instance topF : TopologicalSpace (Ghf M) := (finiteAdelicLevelFilterBasis M).topology
scoped instance tgF : IsTopologicalGroup (Ghf M) := (finiteAdelicLevelFilterBasis M).isTopologicalGroup
theorem basisF : (𝓝 (1 : Ghf M)).HasBasis (fun _ => True) fun m => (LF M m : Set (Ghf M)) := hasBasis_nhds_one_groupFilterBasis _ _ _
def prF : Ghf M →* FiniteAdelicSymplecticGroup F S0 n := (MonoidHom.fst _ _).comp (Ghf M).subtype
theorem isOpenQuotientMap_finiteProj : IsOpenQuotientMap (prF (M := M)) := by
  refine ⟨exists_Ghf, continuous_of_continuousAt_one _ ?_, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_⟩
  · rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨m, h1, h2⟩ := exists_adelicCongruenceSp_subset_of_nhds_one hU
    refine mem_map.2 (mem_of_superset (basisF.mem_of_mem (i := ⟨m, h1⟩) trivial) fun x hx => h2 _ fun v => ?_)
    obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 (hx v)
    have := finiteCover_proj_component x v
    rw [b, Mp.projSection] at this
    exact this ▸ a
  · rw [(basisF.map _).ge_iff]
    intro m _
    have hJ : IsOpenLevelFamily (M := M) fun v => (Kvc n v.1 (m.1 v)).comap (M v).K'.subtype :=
      ⟨fun v => (Kvc_open _).preimage continuous_subtype_val, by
        filter_upwards [ae_good ψ, m.2] with v a c
        refine eq_top_iff.2 fun j _ => ?_
        rw [c, Subgroup.mem_comap, Kvc_zero, ← ((M v).good a).1]; exact j.2⟩
    filter_upwards [ev_glob 1 hJ] with g ⟨y, k, e1, _, e3, e4⟩
    rw [mul_one, one_mul] at e4
    exact ⟨k, fun v => (mem_liftedCongruenceSubgroup_iff _).2 (e3 v), e4 ▸ e1⟩
theorem isOpenQuotientMap_adelicProj : IsOpenQuotientMap (prH C M) :=
  (isOpenQuotientMap_realCover_pr.prodMap (IsOpenQuotientMap.piMap fun v => isOpenQuotientMap_localProj (C.fin v))).prodMap isOpenQuotientMap_finiteProj
theorem continuous_adelicProj : Continuous (prH C M) := isOpenQuotientMap_adelicProj.continuous
theorem genFn_cont {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) : Continuous f := by
  obtain ⟨-, a2, J0, J, a3, a4, a5, a6⟩ := h
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h0 : ∀ᶠ k : ∀ v, (C.fin v).G in 𝓝 1, ∀ v, ∃ j ∈ J0 v, k v = (C.fin v).s j :=
    eventually_all.2 fun v => by
      obtain ⟨m, -, hm⟩ := exists_Kvc (C.fin v) (p := (· ∈ J0 v)) ((a3 v).mem_nhds (one_mem _))
      refine ((continuous_apply v).tendsto' 1 1 rfl).eventually
        (p := fun y => ∃ j ∈ J0 v, y = (C.fin v).s j) ?_
      filter_upwards [(basisL (C.fin v)).mem_of_mem (i := m) trivial] with y hy
      obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 hy
      exact ⟨j, hm j a, b⟩
  have h1 : ∀ᶠ k : Ghf M in 𝓝 1, ∀ v, ∃ j ∈ J v, k.1.2 v = (M v).s j := by
    obtain ⟨m, hm⟩ := choose_m (p := fun v k => ∀ j : (M v).K', j.1 ∈ Kvc n v.1 k → j ∈ J v)
      (fun v => (exists_Kvc (M v) (p := (· ∈ J v)) ((a4 v).mem_nhds (one_mem _))).imp fun _ h => h.2)
      (a5.mono fun v h j _ => by simp [h])
    filter_upwards [basisF.mem_of_mem (i := m) trivial] with y hy v
    obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 (hy v)
    exact ⟨j, hm v j a, b⟩
  have c1 : Continuous fun k : AdelicMetaplecticGroup C M => x⁻¹ * k := continuous_const_mul _
  have e : ∀ᶠ y in 𝓝 x, f (x * (((x⁻¹ * y).1.1, 1), 1)) = f y := by
    filter_upwards [((continuous_snd.comp (continuous_fst.comp c1)).tendsto' x 1 (by simp)).eventually h0,
      ((continuous_snd.comp c1).tendsto' x 1 (by simp)).eventually h1] with y b c
    have := congrFun (a6 ((1, (x⁻¹ * y).1.2), (x⁻¹ * y).2) rfl b c) (x * (((x⁻¹ * y).1.1, 1), 1))
    rw [← this, rt]
    congr 1
    ext : 2 <;> simp
  exact (((a2 x).comp (continuous_fst.comp (continuous_fst.comp c1))).continuousAt).congr e
theorem desc {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {Φ : T → AdelicMetaplecticGroup C M → Y}
    (hc : Continuous fun p : T × AdelicMetaplecticGroup C M => Φ p.1 p.2)
    (hi : ∀ t x y, prH C M x = prH C M y → Φ t x = Φ t y) :
    Continuous fun p : T × GA F S0 n => Φ p.1 (liftH C M p.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_adelicProj (C := C) (M := M))).continuous_comp_iff]
  exact hc.congr fun p => hi _ _ _ (metaplecticProjection_lift _).symm
end EisensteinContinuation.D
end
end
section
open MeasureTheory Filter Topology Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.D
section par
variable {K P E : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [T2Space K] (ν : Measure K) [IsFiniteMeasure ν]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
theorem par_cont {X V : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → K → V} (hf : Continuous f.uncurry) :
    Continuous fun x => ∫ k, f x k ∂ν := by
  simpa using continuous_parametric_integral_of_continuous (μ := ν) hf isCompact_univ
theorem cont_int {V : Type} [NormedAddCommGroup V] {g : K → V} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
theorem par_smooth {p : K → P} (hp : Continuous p) (m : ℕ) : ∀ (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (Ψ : P × E → V), ContDiff ℝ m Ψ →
    ContDiff ℝ m fun A => ∫ k, Ψ (p k, A) ∂ν := by
  induction m with
  | zero =>
    intro V _ _ _ Ψ h
    rw [Nat.cast_zero, contDiff_zero] at h ⊢
    exact par_cont ν (h.comp ((hp.comp continuous_snd).prodMk continuous_fst))
  | succ m ih =>
    intro V _ _ _ Ψ h
    rw [Nat.cast_succ] at h ⊢
    obtain ⟨Ψ', h1, h2⟩ := contDiff_succ_iff_hasFDerivAt.1 h
    have h3 : ContDiff ℝ m fun q => (Ψ' q).comp (ContinuousLinearMap.inr ℝ P E) := h1.clm_comp contDiff_const
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih _ _ h3, fun A => ?_⟩
    have c : ∀ A : E, Continuous fun k => (p k, A) := fun A => hp.prodMk continuous_const
    obtain ⟨B, hB⟩ := ((isCompact_range hp).prod (isCompact_closedBall A 1)).exists_bound_of_continuousOn
      h3.continuous.continuousOn
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (closedBall_mem_nhds A one_pos)
      (F' := fun A k => (Ψ' (p k, A)).comp (ContinuousLinearMap.inr ℝ P E)) (bound := fun _ => B)
      (.of_forall fun A => (h.continuous.comp (c A)).aestronglyMeasurable)
      (cont_int ν (h.continuous.comp (c A))) (Continuous.aestronglyMeasurable (h3.continuous.comp (c A)))
      (.of_forall fun k x hx => hB _ ⟨⟨k, rfl⟩, hx⟩) (integrable_const B)
      (.of_forall fun k x _ => (h2 (p k, x)).comp x (hasFDerivAt_prodMk_right (p k) x))
end par
theorem inj_of_close {X : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] :
    ∃ (s : Finset (V × X)) (δ : ℝ), 0 < δ ∧ ∀ T : V →ₗ[ℂ] X → ℂ,
      (∀ p ∈ s, ‖T p.1 p.2 - p.1.1 p.2‖ ≤ δ) → ∀ φ, T φ = 0 → φ = 0 := by
  classical
  have e : Submodule.span ℂ (Set.range (Subtype.val : V → X → ℂ)) = V := by simp
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (Subtype.val : V → X → ℂ))) := by rwa [e]
  obtain ⟨m, t, c, hc⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion (Subtype.val : V → X → ℂ)
  rw [e] at hc
  set A := ∑ i, ∑ x ∈ (c i).support, ‖c i x‖
  have A0 : 0 ≤ A := by positivity
  refine ⟨Finset.univ.image t ×ˢ Finset.univ.biUnion fun i => (c i).support, 1 / (2 * (A + 1)), by positivity,
    fun T hT φ h0 => ?_⟩
  set a : Fin m → ℂ := fun j => (c j).sum fun x a => a * φ.1 x with ha
  have e1 : φ = ∑ j, a j • t j := Subtype.ext (by simpa using hc φ.1 φ.2)
  have e2 : ∀ x, ‖φ.1 x‖ ≤ ∑ j, ‖a j‖ * ‖T (t j) x - (t j).1 x‖ := fun x => by
    have : φ.1 x = -∑ j, a j * (T (t j) x - (t j).1 x) := by
      have h1 := congrFun h0 x
      have h2 := congrFun (congrArg Subtype.val e1) x
      rw [e1] at h1
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Submodule.coe_sum, Submodule.coe_smul] at h1 h2
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]; ring
    rw [this, norm_neg]
    exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  set S := ∑ j, ‖a j‖
  have S0 : 0 ≤ S := by positivity
  have e3 : S ≤ A * (S * (1 / (2 * (A + 1)))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((e2 x).trans ?_) (norm_nonneg _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hT (t j, x) (by
      simp only [Finset.mem_product, Finset.mem_image, Finset.mem_biUnion]
      exact ⟨⟨j, by simp, rfl⟩, i, by simp, hx⟩)) (norm_nonneg _)
  have e4 : S = 0 := by
    rw [mul_one_div, ← mul_div_assoc, le_div_iff₀ (by positivity)] at e3
    nlinarith
  rw [e1]
  exact Finset.sum_eq_zero fun j _ => by
    rw [norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 e4 j (by simp)), zero_smul]
theorem riesz {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V → V → ℂ)
    (h1 : ∀ a b c, B (a + b) c = B a c + B b c) (h2 : ∀ (z : ℂ) a c, B (z • a) c = z * B a c)
    (h3 : ∀ a b, B a b = starRingEnd ℂ (B b a)) (h4 : ∀ a, B a a = 0 → a = 0) (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ e, ∀ a, ℓ a = B a e := by
  set b := Module.finBasis ℂ V
  let L : V → V →ₗ[ℂ] ℂ := fun c => ⟨⟨fun a => B a c, fun a b => h1 a b c⟩, fun z a => h2 z a c⟩
  let G : V →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := LinearMap.pi fun i => L (b i)
  have inj : Function.Injective G := (injective_iff_map_eq_zero _).2 fun a ha => h4 a (by
    have : ∀ i, B (b i) a = 0 := fun i => by rw [h3, show B a (b i) = 0 from congrFun ha i, map_zero]
    change L a a = 0
    conv_lhs => rw [← congrArg (L a) (b.sum_repr a), map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; exact (congrArg _ (this i)).trans (smul_zero _))
  obtain ⟨e, he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj
    fun i => starRingEnd ℂ (ℓ (b i))
  refine ⟨e, fun a => LinearMap.congr_fun (b.ext (f₁ := ℓ) (f₂ := L e) fun i => ?_) a⟩
  change _ = B (b i) e
  rw [h3, show B e (b i) = _ from congrFun he i]; simp
end EisensteinContinuation.D
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem isCompact_symplectic_entries_mem {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {S : Set A}
    (hS : IsCompact S) : IsCompact {g : Sp n A | ∀ i j, g.val i j ∈ S} := by
  convert (isClosedEmbedding_symplectic_val (n := n)).isCompact_preimage
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hS) using 1
  ext g; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
theorem exists_nat_mul_norm_le_one {T : ℝ} (hT : 1 ≤ T) : ∃ D : ℕ, 0 < D ∧ ∀ (v : Pl F) (x : Fv F v), ‖x‖ ≤ T →
    ‖(D : Fv F v) * x‖ ≤ 1 := by
  refine ⟨⌈T⌉₊.factorial, Nat.factorial_pos _, fun v x hx => ?_⟩
  obtain ⟨D, h0, h1, h2⟩ := exists_D v hT
  obtain ⟨e, he⟩ := Nat.dvd_factorial h0 (Nat.cast_le.1 (h1.trans (Nat.le_ceil T)))
  rw [he, Nat.cast_mul, mul_comm (D : Fv F v), mul_assoc, norm_mul]
  exact mul_le_one₀ (nat_le v e) (norm_nonneg _) (h2 x hx)
theorem single_le {ι : Type} [Fintype ι] {f : ι → ℝ} {c : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (h : ∀ i, c ≤ f i) (i) :
    c ^ Fintype.card ι * f i ≤ ∏ j, f j := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (c0.le.trans (h i))
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => c0.le) fun j _ => h j)
  rw [Finset.prod_const]
  exact pow_le_pow_of_le_one c0.le c1 Finset.card_erase_le
theorem ht_ent [NeZero n] (R : ℝ) : ∃ T, 1 ≤ T ∧ ∀ g : GA F S0 n, htA g ≤ R → (∀ w, matrixEntrySupNorm (g.1.1 w).val ≤ T) ∧
    (∀ v, matrixEntrySupNorm (g.1.2 v).val ≤ T) ∧ ∀ v, matrixEntrySupNorm (spMap (finiteAdeleEval v) g.2).val ≤ T := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * n : ℝ)⁻¹ := ⟨_, rfl⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c ≤ 1 := hc ▸ inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c ^ Fintype.card (InfinitePlace F) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  refine ⟨max 1 (R / κ), le_max_left _ _, fun g hg => ?_⟩
  have lo : ∀ w, c ≤ matrixEntrySupNorm (g.1.1 w).val := fun w => by
    have := inv_card_le_glHeight (symplecticToGL (g.1.1 w))
    rwa [glHeight_symplecticToGL, show (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n by simp [two_mul], ← hc] at this
  have a1 : κ ≤ ∏ w, matrixEntrySupNorm (g.1.1 w).val := by
    simpa [hκ] using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => c0.le) fun w _ => lo w
  have a2 : 1 ≤ ∏ v, matrixEntrySupNorm (g.1.2 v).val := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => zero_le_one) fun v _ => one_le_norm_symplectic (g.1.2 v)
  have a3 : 1 ≤ ∏ᶠ v, matrixEntrySupNorm (spMap (finiteAdeleEval v) g.2).val := one_le_finprod fun v => one_le_norm_symplectic _
  have key : ∀ x : ℝ, κ * x ≤ htA g → x ≤ max 1 (R / κ) := fun x hx =>
    le_max_of_le_right ((le_div_iff₀' κ0).2 (hx.trans hg))
  unfold htA at key
  refine ⟨fun w => key _ ?_, fun v => key _ ?_, fun v => key _ ?_⟩
  · rw [hκ, mul_assoc]
    exact (single_le c0 c1 lo w).trans
      (le_mul_of_one_le_right (κ0.le.trans a1) (one_le_mul_of_one_le_of_one_le a2 a3))
  · have := single_le one_pos le_rfl (fun v : S0 => one_le_norm_symplectic (g.1.2 v)) v
    rw [one_pow, one_mul] at this
    exact (mul_le_mul a1 this (mnorm_nonneg' _) (κ0.le.trans a1)).trans
      (le_mul_of_one_le_right (mul_nonneg (κ0.le.trans a1) (zero_le_one.trans a2)) a3)
  · obtain ⟨T', hT'⟩ := ae_T (eventually_norm_symplectic_eq_one g.2)
    have b : matrixEntrySupNorm (spMap (finiteAdeleEval v) g.2).val ≤ ∏ᶠ v, matrixEntrySupNorm (spMap (finiteAdeleEval v) g.2).val := by
      rw [finprod_eq_prod_of_mulSupport_subset (s := insert v T') _ fun u hu => by
        by_contra h; exact hu (hT' u fun h' => h (by simp [h']))]
      simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (s := {v}) (t := insert v T') (by simp)
        (fun _ _ => mnorm_nonneg' _) fun u _ _ => one_le_norm_symplectic (spMap (finiteAdeleEval u) g.2)
    exact mul_le_mul (a1.trans (le_mul_of_one_le_right (κ0.le.trans a1) a2)) b (mnorm_nonneg' _)
      (mul_nonneg (κ0.le.trans a1) (zero_le_one.trans a2))
theorem ball_v (v : Pl F) {T : ℝ} (hT : 1 ≤ T) : ∃ K : Set (Fv F v), IsCompact K ∧ ∀ x, ‖x‖ ≤ T → x ∈ K := by
  obtain ⟨D, D0, hD⟩ := exists_nat_mul_norm_le_one (F := F) hT
  have DF : (D : F) ≠ 0 := by exact_mod_cast D0.ne'
  have : ((D : ℕ) : Fv F v) ≠ 0 := by
    rw [← map_natCast (toV v)]; exact (map_ne_zero _).2 DF
  exact ⟨_, (isCompact_int v).image (continuous_const_mul (D : Fv F v)⁻¹), fun x hx =>
    ⟨_, hD v x hx, by simp [this]⟩⟩
theorem ball_f {T : ℝ} (hT : 1 ≤ T) : ∃ K : Set (Af F S0), IsCompact K ∧ ∀ x, (∀ v, ‖finiteAdeleEval v x‖ ≤ T) → x ∈ K := by
  obtain ⟨D, D0, hD⟩ := exists_nat_mul_norm_le_one (F := F) hT
  have DF : (D : F) ≠ 0 := by exact_mod_cast D0.ne'
  refine ⟨_, isCompact_integralFiniteAdeles₃.image (continuous_const_mul (toFiniteAdelesAway F S0 (D : F)⁻¹)), fun x hx =>
    ⟨toFiniteAdelesAway F S0 D * x, mem_integralFiniteAdeles_iff.2 fun v => ?_, ?_⟩⟩
  · rw [map_mul, map_natCast, map_natCast]; exact hD v.1 _ (hx v)
  · dsimp only; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ DF, map_one, one_mul]
theorem ht_proper [NeZero n] (R : ℝ) : ∃ K : Set (GA F S0 n), IsCompact K ∧ ∀ g, htA g ≤ R → g ∈ K := by
  obtain ⟨T, T1, hT⟩ := ht_ent (F := F) (S0 := S0) (n := n) R
  choose Kv' h1 h2 using fun v : S0 => ball_v v.1 T1
  obtain ⟨K, h3, h4⟩ := ball_f (F := F) (S0 := S0) T1
  refine ⟨_, ((isCompact_univ_pi fun w => isCompact_symplectic_entries_mem (isCompact_closedBall (0 : ℝ) T)).prod
    (isCompact_univ_pi fun v => isCompact_symplectic_entries_mem (h1 v))).prod (isCompact_symplectic_entries_mem h3), fun g hg => ?_⟩
  obtain ⟨a, b, c⟩ := hT g hg
  exact ⟨⟨fun w _ i j => mem_closedBall_zero_iff.2 ((le_mnorm _ i j).trans (a w)),
    fun v _ i j => h2 v _ ((le_mnorm _ i j).trans (b v))⟩,
    fun i j => h4 _ fun v => (le_mnorm (spMap (finiteAdeleEval v) g.2).val i j).trans (c v)⟩
theorem nrm_cpt [NeZero n] (R : ℝ) : ∃ K : Set (GA F S0 n), IsCompact K ∧ ∀ g, quotientNormSp g ≤ R →
    ∃ γ, ιG S0 γ * g ∈ K := by
  obtain ⟨K, hK, h⟩ := ht_proper (F := F) (S0 := S0) (n := n) R
  refine ⟨K, hK, fun g hg => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt (f := fun γ : Sp n F => 1 + htA (ιG S0 γ * g))
    (lt_of_le_of_lt hg (lt_add_one R))
  exact ⟨γ, h _ (by linarith)⟩
theorem nrm_mul [NeZero n] {K : Set (GA F S0 n)} (hK : IsCompact K) : ∃ c, 1 ≤ c ∧ ∀ g, ∀ y ∈ K,
    quotientNormSp (g * y) ≤ c * quotientNormSp g := by
  obtain ⟨B, hB⟩ := htA_bdd hK
  set c := max 1 ((2 * n : ℝ) ^ Fintype.card (InfinitePlace F) * B)
  have c0 : 0 < c := lt_max_of_lt_left one_pos
  refine ⟨c, le_max_left _ _, fun g y hy => ?_⟩
  rw [← div_le_iff₀' c0]
  refine le_ciInf fun γ => ?_
  rw [div_le_iff₀' c0]
  refine (quotientNormSp_le_one_add_height_mul γ _).trans ?_
  rw [← mul_assoc, mul_add, mul_one]
  refine add_le_add (le_max_left _ _) ((htA_mul _ _).trans ?_)
  rw [mul_comm (htA _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_of_le_right (mul_le_mul_of_nonneg_left (hB y hy) (by positivity)))
    (ht_nonneg _)
theorem nrm_rpow [NeZero n] {K : Set (GA F S0 n)} (hK : IsCompact K) (r : ℝ) : ∃ c, 0 ≤ c ∧ ∀ g, ∀ y ∈ K,
    quotientNormSp (g * y) ^ r ≤ c * quotientNormSp g ^ r := by
  have p := fun g : GA F S0 n => one_pos.trans_le (one_le_quotientNormSp g)
  rcases le_total 0 r with h | h
  · obtain ⟨c, c1, hc⟩ := nrm_mul hK
    exact ⟨c ^ r, by positivity, fun g y hy => by
      rw [← Real.mul_rpow (by positivity) (p g).le]; exact Real.rpow_le_rpow (p _).le (hc g y hy) h⟩
  · obtain ⟨c, c1, hc⟩ := nrm_mul hK.inv
    refine ⟨c⁻¹ ^ r, by positivity, fun g y hy => ?_⟩
    have := hc (g * y) y⁻¹ (Set.inv_mem_inv.2 hy)
    rw [mul_inv_cancel_right] at this
    rw [← Real.mul_rpow (by positivity) (p g).le]
    refine Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (p g)) ?_ h
    rwa [inv_mul_le_iff₀ (by positivity)]
variable {m : SymplecticMeasureData F S0 n}
theorem loc_L1 [NeZero n] (m : SymplecticMeasureData F S0 n) [m.μ.IsMulRightInvariant] {K : Set (GA F S0 n)} (hK : IsCompact K) : ∃ B r : ℝ, 0 ≤ B ∧
    ∀ Φ : GA F S0 n → ℂ, Measurable Φ → (∀ γ ∈ ΓG S0 n, ∀ g, ‖Φ (γ * g)‖ₑ = ‖Φ g‖ₑ) → ∀ g,
    ∫⁻ y in K, ‖Φ (g * y)‖ₑ ∂m.μ ≤ ENNReal.ofReal (B * (1 + htA g) ^ r) * eLpNorm Φ 2 (m.μ.restrict m.D) := by
  have := m.haar
  obtain ⟨B, r, hB⟩ := tCount F S0 n K hK
  refine ⟨Real.sqrt (m.μ.real K) * Real.sqrt |B|, r / 2, by positivity, fun Φ hm hi g => ?_⟩
  have p : 0 < 1 + htA g := add_pos_of_pos_of_nonneg one_pos (ht_nonneg g)
  have h1 := WhittakerL2Bounds.holder (μ := m.μ.restrict K) (u := fun _ => 1) (f := fun y => Φ (g * y))
    aestronglyMeasurable_const (hm.comp (measurable_const_mul g)).aestronglyMeasurable
  simp only [enorm_one, one_mul] at h1
  refine h1.trans ?_
  have mS : MeasurableSet {y | g⁻¹ * y ∈ K} := measurable_const_mul _ hK.measurableSet
  have h2 : ∫⁻ y in K, ‖Φ (g * y)‖ₑ ^ 2 ∂m.μ = ∫⁻ y in {y | g⁻¹ * y ∈ K}, ‖Φ y‖ₑ ^ 2 ∂m.μ := by
    rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator mS,
      ← lintegral_mul_left_eq_self (μ := m.μ) (Set.indicator {y | g⁻¹ * y ∈ K} _) g]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ K <;> simp [Set.indicator, hy]
  have h3 := WhittakerL2Bounds.lint_count (Γ := ΓG S0 n) m.fd mS (N := |B| * (1 + htA g) ^ r) (fun x => by
    have inj : Function.Injective fun γ : Sp n F => (⟨ιG S0 γ, mem_ΓG.2 ⟨γ, rfl⟩⟩ : ΓG S0 n) :=
      fun a b e => ιG_injective (congrArg Subtype.val e)
    have e : {γ : ΓG S0 n | γ.1 * x ∈ {y | g⁻¹ * y ∈ K}} =
        (fun γ : Sp n F => (⟨ιG S0 γ, mem_ΓG.2 ⟨γ, rfl⟩⟩ : ΓG S0 n)) '' {γ | g⁻¹ * ιG S0 γ * x ∈ K} := by
      ext γ
      obtain ⟨a, ha⟩ := mem_ΓG.1 γ.2
      refine ⟨fun h => ⟨a, ?_, Subtype.ext ha⟩, ?_⟩
      · have ha' : ιG S0 a = γ.1 := ha
        simpa [ha', mul_assoc] using h
      · rintro ⟨a, h, rfl⟩; simpa [mul_assoc] using h
    rw [e, Set.ncard_image_of_injective _ inj]
    exact ⟨(hB g x).1.image _, (hB g x).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.rpow_nonneg p.le _))⟩)
    (f := fun y => ‖Φ y‖ₑ ^ 2) (hm.enorm.pow_const 2) fun γ hγ y => by rw [hi γ hγ]
  rw [WhittakerL2Bounds.eL2 _ aestronglyMeasurable_const, WhittakerL2Bounds.eL2 _ hm.aestronglyMeasurable,
    WhittakerL2Bounds.eL2 (fun y => Φ (g * y)) (hm.comp (measurable_const_mul g)).aestronglyMeasurable, h2]
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3 (by norm_num))).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
  congr 1
  simp only [enorm_one, one_pow, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul p.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    mul_assoc, Measure.real]
  congr 4; ring
end EisensteinContinuation.D
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def weightAux (σ : GA F S0 n → AdelicMetaplecticGroup C M) (r : ℝ) (φ : AdelicMetaplecticGroup C M → ℂ) (y : GA F S0 n) : ℂ :=
  φ (σ y) * (quotientNormSp (prH C M (σ y)) ^ (-r) : ℝ)
variable [NeZero n] {σ : GA F S0 n → AdelicMetaplecticGroup C M}
theorem npos (g : GA F S0 n) : 0 < quotientNormSp g := one_pos.trans_le (one_le_quotientNormSp g)
theorem measurable_weightedSectionPullback (hσ : IsSect σ) (r) {φ} (h : GenFn C M φ) : Measurable (weightAux σ r φ) := by
  unfold weightAux
  simp only [hσ.1]
  exact (hσ.2 φ h).mul (Complex.measurable_ofReal.comp (measurable_quotientNormSp.pow_const _))
theorem norm_eq_weightedSectionPullback_mul (hσ : IsSect σ) (r) {φ} (h : GenFn C M φ) (x : AdelicMetaplecticGroup C M) :
    ‖φ x‖ = ‖weightAux σ r φ (prH C M x)‖ * quotientNormSp (prH C M x) ^ r := by
  rw [weightAux, hσ.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (npos _).le _),
    mul_assoc, ← Real.rpow_add (npos _), neg_add_cancel, Real.rpow_zero, mul_one]
  exact (GenFn.gen h).norm_eq (hσ.1 _).symm
theorem norm_weightedSectionPullback_rational_mul (hε : IsEps C M ε) (hσ : IsSect σ) (r) {φ} (h : φ ∈ 𝒞 ε f) :
    ∀ γ ∈ ΓG S0 n, ∀ g, ‖weightAux σ r φ (γ * g)‖ = ‖weightAux σ r φ g‖ := fun γ hγ g => by
  obtain ⟨a, rfl⟩ := mem_ΓG.1 hγ
  have e := C_norm hε h a (x := σ g) (y := σ (ιG S0 a * g)) (by rw [hσ.1, hσ.1])
  have e2 : quotientNormSp (ιG S0 a * g) = quotientNormSp g := quotientNormSp_rational_mul a g
  show ‖weightAux σ r φ (ιG S0 a * g)‖ = _
  simp only [weightAux, norm_mul, hσ.1, e, e2]
theorem enorm_of {a b : ℂ} (h : ‖a‖ = ‖b‖) : ‖a‖ₑ = ‖b‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, h]
theorem key_L1 (hε : IsEps C M ε) (hσ : IsSect σ) (m : SymplecticMeasureData F S0 n) [m.μ.IsMulRightInvariant] {K : Set (GA F S0 n)} (hK : IsCompact K) :
    ∃ B r' : ℝ, 0 ≤ B ∧ ∀ r, ∀ φ ∈ 𝒞 ε f, MemLp (weightAux σ r φ) 2 (m.μ.restrict m.D) → ∀ g,
    ∫⁻ y in K, ‖weightAux σ r φ (g * y)‖ₑ ∂m.μ ≤
      ENNReal.ofReal (B * quotientNormSp g ^ r' * (eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D)).toReal) := by
  obtain ⟨B, r', B0, hB⟩ := loc_L1 m hK
  refine ⟨B * 2 ^ |r'|, |r'|, by positivity, fun r φ hφ hL g => ?_⟩
  have i := fun γ hγ g => enorm_of (norm_weightedSectionPullback_rational_mul hε hσ r hφ γ hγ g)
  have b := hB _ (measurable_weightedSectionPullback hσ r hφ.1.1) i
  set N := eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D)
  have fin : ∫⁻ y in K, ‖weightAux σ r φ (g * y)‖ₑ ∂m.μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.eLpNorm_ne_top) (b g)
  rw [← ENNReal.ofReal_toReal fin]
  refine ENNReal.ofReal_le_ofReal ((le_mul_quotientNormSp_rpow (B := B * N.toReal) (r := r') (g := g) fun γ => ?_).trans
    (le_of_eq ?_))
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.eLpNorm_ne_top) (b (ιG S0 γ * g))
    simp only [mul_assoc (ιG S0 γ), i _ (mem_ΓG.2 ⟨γ, rfl⟩)] at this
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg B0 (Real.rpow_nonneg
      (add_nonneg zero_le_one (ht_nonneg _)) _))] at this
    exact this.trans (le_of_eq (by ring))
  · rw [abs_of_nonneg (by positivity)]; ring
theorem key_int (hε : IsEps C M ε) (hσ : IsSect σ) (m : SymplecticMeasureData F S0 n) [m.μ.IsMulRightInvariant] {K : Set (GA F S0 n)} (hK : IsCompact K)
    (r : ℝ) : ∃ B r' : ℝ, 0 ≤ B ∧ ∀ φ ∈ 𝒞 ε f, MemLp (weightAux σ r φ) 2 (m.μ.restrict m.D) → ∀ (x : AdelicMetaplecticGroup C M) (δ : ℝ)
    (κ : GA F S0 n → ℂ), 0 ≤ δ → (∀ y, ‖κ y‖ ≤ δ) → (∀ y, κ y ≠ 0 → y ∈ K) →
    ‖∫ y, κ y * φ (x * liftH C M y) ∂m.μ‖ ≤
      B * δ * (eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D)).toReal * quotientNormSp (prH C M x) ^ r' := by
  obtain ⟨B, r', B0, hB⟩ := key_L1 (f := f) hε hσ m hK
  obtain ⟨c, c0, hc⟩ := nrm_rpow hK r
  refine ⟨c * B, r + r', by positivity, fun φ hφ hL x δ κ δ0 h1 h2 => ?_⟩
  set g := prH C M x
  have p := npos g
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have : ∀ y, ‖κ y * φ (x * liftH C M y)‖ₑ ≤ K.indicator (fun y => ENNReal.ofReal (δ * c * quotientNormSp g ^ r) *
      ‖weightAux σ r φ (g * y)‖ₑ) y := fun y => by
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul,
        norm_eq_weightedSectionPullback_mul hσ r hφ.1.1, metaplecticProjection_mul, metaplecticProjection_lift]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul (h1 y) (mul_le_mul_of_nonneg_left (hc g y hy)
        (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (npos _).le _)) δ0).trans (le_of_eq ?_))
      ring
    · rw [not_not.1 (mt (h2 y) hy)]; simp
  refine (lintegral_mono this).trans ?_
  rw [lintegral_indicator hK.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hB r φ hφ hL g)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add p]
  congr 1; ring
theorem test_bd {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) : ∃ K B, IsCompact K ∧ 0 ≤ B ∧ (∀ x, ‖h x‖ ≤ B) ∧
    ∀ x, h x ≠ 0 → prH C M x ∈ K := by
  obtain ⟨K, hK, e⟩ := hh.2.1
  obtain ⟨B, B0, hB⟩ := GenFn.bdd hh.1 hK
  refine ⟨K, B, hK, B0, fun x => ?_, e⟩
  by_cases h0 : h x = 0
  · simpa [h0] using B0
  · exact hB x (e x h0)
theorem bd_L2 (hε : IsEps C M ε) (hm : InMeas m) (hσ : IsSect σ) {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (r : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ φ ∈ 𝒞 ε f, MemLp (weightAux σ r φ) 2 (m.μ.restrict m.D) → GenFn C M (Rop m.μ h φ) →
    eLpNorm (weightAux σ r (Rop m.μ h φ)) 2 (m.μ.restrict m.D) ≤ B * eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D) := by
  have := m.haar
  have := hm.1
  obtain ⟨K, B, hK, B0, hB, hs⟩ := test_bd hh
  obtain ⟨c, c0, hc⟩ := nrm_rpow hK r
  obtain ⟨B', r', -, hL1⟩ := key_L1 (f := f) hε hσ m hK
  set α : GA F S0 n → ℂ := K.indicator fun _ => ((B * c : ℝ) : ℂ) with hα
  have αm : Measurable α := measurable_const.indicator hK.measurableSet
  have αi : Integrable α m.μ := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine ⟨∫⁻ y, ‖α y‖ₑ ∂m.μ, αi.2.ne, fun φ hφ hL hR => ?_⟩
  set Ψ : GA F S0 n → ℂ := fun g => (‖weightAux σ r φ g‖ : ℝ) with hΨ
  have Ψm : Measurable Ψ := Complex.measurable_ofReal.comp (measurable_weightedSectionPullback hσ r hφ.1.1).norm
  have e1 : eLpNorm Ψ 2 (m.μ.restrict m.D) = eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D) :=
    eLpNorm_congr_norm_ae Ψm.aestronglyMeasurable hL.aestronglyMeasurable (.of_forall fun g => by simp [hΨ])
  refine le_trans (eLpNorm_mono (measurable_weightedSectionPullback hσ r hR).aestronglyMeasurable fun g => ?_) (WhittakerL2Bounds.cs (ν := m.μ) αm.aestronglyMeasurable
    (F := fun y g => Ψ (g * y)) (Ψm.comp (measurable_snd.mul measurable_fst)) fun y _ => le_of_eq
    ((WhittakerL2Bounds.eLpNorm_mul_right_restrict (Γ := ΓG S0 n) m.fd (fun γ hγ g => by simp only [hΨ, norm_weightedSectionPullback_rational_mul hε hσ r hφ γ hγ]) y).trans e1))
  have p := npos g
  have e2 : (fun y => α y * Ψ (g * y)) = fun y => ((K.indicator (fun y => B * c * ‖weightAux σ r φ (g * y)‖) y : ℝ) : ℂ) := by
    funext y; by_cases hy : y ∈ K <;> simp [hα, hΨ, hy]
  have i : Integrable (K.indicator fun y => B * c * ‖weightAux σ r φ (g * y)‖) m.μ := by
    refine IntegrableOn.integrable_indicator (Integrable.const_mul (Integrable.norm ⟨((measurable_weightedSectionPullback hσ r hφ.1.1).comp
      (measurable_const_mul g)).aestronglyMeasurable, ?_⟩) _) hK.measurableSet
    exact lt_of_le_of_lt (hL1 r φ hφ hL g) ENNReal.ofReal_lt_top
  rw [e2, integral_complex_ofReal, Complex.norm_real, weightAux, hσ.1, Rop, ← integral_mul_const]
  refine (norm_integral_le_of_norm_le i (.of_forall fun y => ?_)).trans (le_abs_self _)
  by_cases hy : y ∈ K
  · rw [Set.indicator_of_mem hy, norm_mul, norm_mul, norm_eq_weightedSectionPullback_mul hσ r hφ.1.1, metaplecticProjection_mul, metaplecticProjection_lift, hσ.1,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg p.le _), Real.rpow_neg p.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos p _)]
    refine (mul_le_mul (hB _) (mul_le_mul_of_nonneg_left (hc g y hy) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (npos _).le _)) B0).trans (le_of_eq (by ring))
  · have : h (liftH C M y) = 0 := not_not.1 (mt (hs _) (by rwa [metaplecticProjection_lift]))
    simp [this, hy]
theorem gen_lt {h : AdelicMetaplecticGroup C M → ℂ} (hh : Gen h) (k : AdelicMetaplecticGroup C M) : Gen fun w => h (k * w) := fun z x hz => by
  dsimp only
  rw [← mul_assoc, ker_comm hz, mul_assoc, hh z _ hz]
theorem R_shift {h φ : AdelicMetaplecticGroup C M → ℂ} (hh : Gen h) (hφ : Gen φ) (x k : AdelicMetaplecticGroup C M) :
    Rop m.μ h φ (x * k) = ∫ y, h (k⁻¹ * liftH C M y) * φ (x * liftH C M y) ∂m.μ := by
  have := m.haar
  rw [Rop, ← integral_mul_left_eq_self (fun y => h (k⁻¹ * liftH C M y) * φ (x * liftH C M y)) (prH C M k)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have := (gen_lt hh k⁻¹).mul_eq (gen_lt hφ x) (x := k * liftH C M y) (y := liftH C M (prH C M k * y))
    (by rw [metaplecticProjection_mul, metaplecticProjection_lift, metaplecticProjection_lift])
  simpa [mul_assoc] using this
theorem unif {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) : ∃ K, IsCompact K ∧ ∀ δ > (0 : ℝ),
    ∀ᶠ g in 𝓝 (1 : GA F S0 n), ∃ k, prH C M k = g ∧ ∀ w, ‖h (k⁻¹ * w) - h w‖ ≤ δ ∧
      (h (k⁻¹ * w) - h w ≠ 0 → prH C M w ∈ K) ∧ (h (k⁻¹ * w) ≠ 0 → prH C M w ∈ K) := by
  obtain ⟨K, hK, e⟩ := hh.2.1
  obtain ⟨V, hV, V1⟩ := exists_compact_mem_nhds (1 : GA F S0 n)
  have g := GenFn.gen hh.1
  have c := genFn_cont hh.1
  refine ⟨V * K ∪ K, (hV.mul hK).union hK, fun δ hδ => ?_⟩
  have gs : ∀ k, Gen fun w => h (k⁻¹ * w) - h w := fun k z x hz => by
    have := gen_lt g k⁻¹ z x hz
    dsimp only at this ⊢
    rw [this, g z x hz, smul_sub]
  have cN := desc (Φ := fun (k : AdelicMetaplecticGroup C M) w => ‖h (k⁻¹ * w) - h w‖) (by fun_prop)
    fun k x y p => (gs k).norm_eq p
  have ev : ∀ᶠ k in 𝓝 (1 : AdelicMetaplecticGroup C M), ∀ y ∈ V * K ∪ K, ‖h (k⁻¹ * liftH C M y) - h (liftH C M y)‖ < δ :=
    ((hV.mul hK).union hK).eventually_forall_of_forall_eventually fun y _ =>
      cN.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  have ev2 : ∀ᶠ k in 𝓝 (1 : AdelicMetaplecticGroup C M), prH C M k ∈ V := continuous_adelicProj.continuousAt.eventually (by rwa [metaplecticProjection_one])
  have := isOpenQuotientMap_adelicProj.isOpenMap.image_mem_nhds (ev.and ev2)
  rw [metaplecticProjection_one] at this
  filter_upwards [this] with _ ⟨k, ⟨a, b⟩, hk⟩
  refine ⟨k, hk, fun w => ?_⟩
  have s1 : h (k⁻¹ * w) ≠ 0 → prH C M w ∈ V * K ∪ K := fun h0 =>
    .inl ⟨_, b, _, e _ h0, by simp [metaplecticProjection_mul, metaplecticProjection_inv]⟩
  have s2 : h (k⁻¹ * w) - h w ≠ 0 → prH C M w ∈ V * K ∪ K := fun h0 => by
    by_cases h1 : h w = 0
    · exact s1 (by simpa [h1] using h0)
    · exact .inr (e _ h1)
  refine ⟨?_, s2, s1⟩
  by_cases h0 : h (k⁻¹ * w) - h w = 0
  · rw [h0, norm_zero]; exact hδ.le
  · exact ((gs k).norm_eq (metaplecticProjection_lift _).symm).trans_le (a _ (s2 h0)).le
theorem convolution_equicontinuity_bound [m.μ.IsMulRightInvariant] (hε : IsEps C M ε) (hσ : IsSect σ) {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (r Rad δ : ℝ) (hδ : 0 < δ) :
    ∃ xs : Finset (AdelicMetaplecticGroup C M), ∀ x, quotientNormSp (prH C M x) ≤ Rad → ∃ x' ∈ xs, ∃ c : ℂ, ∀ φ ∈ 𝒞 ε f,
    MemLp (weightAux σ r φ) 2 (m.μ.restrict m.D) → ‖Rop m.μ h φ x - c * Rop m.μ h φ x'‖ ≤
      δ * (eLpNorm (weightAux σ r φ) 2 (m.μ.restrict m.D)).toReal := by
  classical
  have := m.haar
  obtain ⟨K0, hK0, h0⟩ := nrm_cpt (F := F) (S0 := S0) (n := n) Rad
  obtain ⟨K, hK, hu⟩ := unif hh
  obtain ⟨B, r', B0, hB⟩ := key_int (f := f) hε hσ m hK r
  obtain ⟨c, c0, hc⟩ := nrm_rpow hK0 r'
  set A := B * (c * quotientNormSp (1 : GA F S0 n) ^ r') + 1
  have A0 : 0 < A := by have := npos (1 : GA F S0 n); positivity
  obtain ⟨t, tK, ht⟩ := hK0.elim_nhds_subcover (fun g0 => (g0⁻¹ * ·) ⁻¹' {g | ∃ k, prH C M k = g ∧ ∀ w,
    ‖h (k⁻¹ * w) - h w‖ ≤ δ / A ∧ (h (k⁻¹ * w) - h w ≠ 0 → prH C M w ∈ K) ∧ (h (k⁻¹ * w) ≠ 0 → prH C M w ∈ K)})
    fun g0 _ => (continuous_const_mul _).continuousAt.preimage_mem_nhds (by
      rw [inv_mul_cancel]; exact hu _ (by positivity))
  refine ⟨t.image (liftH C M), fun x hx => ?_⟩
  obtain ⟨γ, hγ⟩ := h0 _ hx
  obtain ⟨g0, g0t, k, hk, hw⟩ := Set.mem_iUnion₂.1 (ht hγ)
  set x' := liftH C M g0
  have mem : prH C M (x * (x' * k)⁻¹) ∈ ΓG S0 n := by
    rw [metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_mul, metaplecticProjection_lift, hk, mul_inv_cancel_left, _root_.mul_inv_rev, mul_inv_cancel_left]
    exact inv_mem (mem_ΓG.2 ⟨γ, rfl⟩)
  refine ⟨x', Finset.mem_image_of_mem _ g0t, ε (x * (x' * k)⁻¹), fun φ hφ hL => ?_⟩
  have e1 : Rop m.μ h φ x = ε (x * (x' * k)⁻¹) * Rop m.μ h φ (x' * k) := by
    rw [Rop, Rop, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have := hφ.2 _ (x' * k * liftH C M y) mem
    rw [← mul_assoc, inv_mul_cancel_right] at this
    dsimp only
    rw [this]; ring
  have i1 : Integrable (fun y => h (k⁻¹ * liftH C M y) * φ (x' * liftH C M y)) m.μ :=
    (continuous_mul_lift_of_genuine (GlobalIntertwining.gen_left hh.1 k⁻¹) (GlobalIntertwining.gen_left hφ.1.1 x')).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => by
        rw [not_not.1 (mt (hw _).2.2 (by rwa [metaplecticProjection_lift])), zero_mul])
  rw [e1, ← mul_sub, norm_mul, GlobalIntertwining.eps_norm hε mem, one_mul, R_shift (GenFn.gen hh.1) (GenFn.gen hφ.1.1), Rop,
    ← integral_sub i1 (R_int hh hφ.1.1 x')]
  simp only [← sub_mul]
  refine (hB φ hφ hL x' (δ / A) _ (by positivity) (fun y => (hw _).1)
    fun y hy => by simpa [metaplecticProjection_lift] using (hw _).2.1 hy).trans ?_
  have := hc 1 g0 (tK g0 g0t)
  rw [one_mul] at this
  rw [metaplecticProjection_lift, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [mul_right_comm, ← mul_div_assoc, div_le_iff₀ A0, mul_comm δ]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left this B0).trans (le_add_of_nonneg_right zero_le_one))
    hδ.le
omit [NeZero n] in
theorem inBound (hε : IsEps C M ε) (hm : InMeas m) (hc : InConv m l ε) : InBound m l ε := by
  intro ρ hρ du f hf S
  have : NeZero n := ⟨by have := S.hn; omega⟩
  have := hm.1
  refine ⟨fun h r => ?_, fun h r => ?_, fun h r Rad δ hδ => ?_⟩
  · obtain ⟨K, B, hK, B0, hB, hs⟩ := test_bd h.2
    obtain ⟨B', r', -, h'⟩ := key_int (f := f) hε S.hσ m hK r
    exact ⟨B' * B, r', fun φ hφ x => h' φ hφ.1 hφ.2 x B _ B0 (fun y => hB _)
      fun y hy => by simpa [metaplecticProjection_lift] using hs _ hy⟩
  · obtain ⟨B, B0, hB⟩ := bd_L2 hε hm S.hσ h.2 r
    refine ⟨B.toReal, fun φ hφ => ?_⟩
    have mC := R_C hφ.1 ((hc ρ hρ du f hf S).1 h φ hφ.1.1)
    have b := hB φ hφ.1 hφ.2 mC.1.1
    have fin := ENNReal.mul_ne_top B0 hφ.2.eLpNorm_ne_top
    refine ⟨⟨mC, b.trans_lt fin.lt_top⟩, ?_⟩
    exact (ENNReal.toReal_mono fin b).trans_eq ENNReal.toReal_mul
  · obtain ⟨xs, h'⟩ := convolution_equicontinuity_bound (m := m) hε S.hσ h.2 r Rad δ hδ
    exact ⟨xs, fun x hx => let ⟨x', a, c, b⟩ := h' x hx; ⟨x', a, c, fun φ hφ => b φ hφ.1 hφ.2⟩⟩
end EisensteinContinuation.D
end
end
