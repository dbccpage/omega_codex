import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.MatrixCoefficientDecay
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.GlobalConverseIntegrability
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {S C : Subgroup H} [S.Normal]
  [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
def MemLpAboveTwo (S : Subgroup H) [MeasurableSpace S] (c : H → ℂ) : Prop :=
  ∀ ν : Measure S, ν.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp (fun x => c x.1) (ENNReal.ofReal p) ν
def HasCompactSupportOn (S : Subgroup H) (c : H → ℂ) : Prop := HasCompactSupport fun x : S => c x.1
theorem cjE (S : Subgroup H) [hS : S.Normal] (g : H) : ∃ e : S ≃ₜ* S, ∀ x, (e x).1 = g⁻¹ * x.1 * g := by
  have m : ∀ (g : H) (x : S), g⁻¹ * x.1 * g ∈ S := fun g x => by simpa using hS.conj_mem _ x.2 g⁻¹
  have c : ∀ g : H, Continuous fun x : S => (⟨_, m g x⟩ : S) := fun g =>
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  exact ⟨{ toFun := fun x => ⟨_, m g x⟩
           invFun := fun x => ⟨_, m g⁻¹ x⟩
           left_inv := fun x => Subtype.ext (by simp [mul_assoc])
           right_inv := fun x => Subtype.ext (by simp [mul_assoc])
           map_mul' := fun x y => Subtype.ext (by simp [mul_assoc])
           continuous_toFun := c g
           continuous_invFun := c g⁻¹ }, fun _ => rfl⟩
def cjS (S : Subgroup H) [S.Normal] (g : H) : S ≃ₜ* S := (cjE S g).choose
theorem conjInSubgroup_val (g : H) (x : S) : (cjS S g x).1 = g⁻¹ * x.1 * g := (cjE S g).choose_spec x
theorem niceL : Nice S (MemLpAboveTwo S) where
  zero := fun ν _ p _ => MemLp.zero
  add := fun f f' h h' ν hν p hp => (h ν hν p hp).add (h' ν hν p hp)
  smul := fun c f h ν hν p hp => (h ν hν p hp).const_mul c
  cg := fun f f' e h ν hν p hp => by
    have : (fun x : S => f' x.1) = fun x => f x.1 := funext fun x => (e _ x.2).symm
    rw [this]; exact h ν hν p hp
  left := fun s hs f h ν hν p hp => (h ν hν p hp).comp_measurePreserving (measurePreserving_mul_left ν ⟨s, hs⟩)
  conjugation₂ := fun g f h ν hν p hp => by
    have := (h (ν.map (cjS S g)) ((cjS S g).isHaarMeasure_map ν) p hp).comp_of_map (cjS S g).continuous.aemeasurable
    simpa only [Function.comp_def, conjInSubgroup_val] using this
theorem nice_hasCompactSupportOn : Nice S (HasCompactSupportOn S) where
  zero := HasCompactSupport.zero
  add := fun f f' h h' => HasCompactSupport.add h h'
  smul := fun c f h => HasCompactSupport.mul_left h
  cg := fun f f' e h => by
    have : (fun x : S => f' x.1) = fun x => f x.1 := funext fun x => (e _ x.2).symm
    unfold HasCompactSupportOn; rw [this]; exact h
  left := fun s hs f h => HasCompactSupport.comp_homeomorph h (Homeomorph.mulLeft (⟨s, hs⟩ : S))
  conjugation₂ := fun g f h => by
    have := HasCompactSupport.comp_homeomorph h (cjS S g).toHomeomorph
    unfold HasCompactSupportOn
    convert this using 2 with x
    exact congrArg f (conjInSubgroup_val g x).symm
theorem right_inv (Co : IsOpen (C : Set H)) (Cc : IsCompact {x : S | x.1 ∈ C}) (ν : Measure S) [ν.IsHaarMeasure] (b : S) (hb : b.1 ∈ C) :
    MeasurePreserving (· * b) ν ν := by
  refine ⟨measurable_mul_const b, ?_⟩
  set W := {x : S | x.1 ∈ C}
  have o : IsOpen W := Co.preimage continuous_subtype_val
  have e := Measure.isMulLeftInvariant_eq_smul (ν.map (· * b)) ν
  have e1 := congrArg (· W) e
  have : (· * b) ⁻¹' W = W := Set.ext fun x => C.mul_mem_cancel_right hb
  simp only [Measure.map_apply (measurable_mul_const b) o.measurableSet, this, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e1
  have e2 : ((ν.map (· * b)).haarScalarFactor ν : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj (o.measure_ne_zero ν ⟨1, C.one_mem⟩) Cc.measure_lt_top.ne).1 (by rw [← e1, one_mul])
  rw [e, ENNReal.coe_eq_one.1 e2, one_smul]
def IsStableUnderAverages (S C : Subgroup H) (P : (H → ℂ) → Prop) : Prop := ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] (τ : Measure T) [IsProbabilityMeasure τ] (α β : T → S), Continuous α → Continuous β →
  (∀ t, (β t).1 ∈ C) → ∀ f, Continuous f → P f → P fun h => ∫ t, f (α t * h * β t) ∂τ
theorem avC : IsStableUnderAverages S C (HasCompactSupportOn S) := by
  intro T _ _ _ _ _ τ _ α β a b _ f c h
  refine HasCompactSupport.intro ((isCompact_univ.prod h).image
    (f := fun p : T × S => (α p.1)⁻¹ * p.2 * (β p.1)⁻¹) (by fun_prop)) fun x hx => ?_
  have : ∀ t, f (α t * x * β t) = 0 := fun t => by
    by_contra h0
    exact hx ⟨(t, α t * x * β t), ⟨trivial, subset_tsupport _ h0⟩, by simp [mul_assoc]⟩
  simp [this]
theorem avL (Co : IsOpen (C : Set H)) (Cc : IsCompact {x : S | x.1 ∈ C}) : IsStableUnderAverages S C (MemLpAboveTwo S) := by
  intro T _ _ _ _ _ τ _ α β a b hb f c h ν hν p hp
  have p0 : 0 < p := by linarith
  have q0 : ENNReal.ofReal p ≠ 0 := by simpa using p0
  have cF : Continuous fun z : S × T => f (α z.2 * z.1 * β z.2) := by fun_prop
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top
    cF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).2 ?_
  have h1 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top q0 ENNReal.ofReal_ne_top (h ν hν p hp).eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal p0.le] at h1 ⊢
  have m : Measurable fun x : S => ‖f x.1‖ₑ ^ p := (c.comp continuous_subtype_val).measurable.enorm.pow_const p
  calc _ ≤ ∫⁻ x, ∫⁻ t, ‖f (α t * x * β t)‖ₑ ^ p ∂τ ∂ν := lintegral_mono fun x => by
        have ms : AEStronglyMeasurable (fun t => f (α t * x * β t)) τ := Continuous.aestronglyMeasurable (by fun_prop)
        have l := eLpNorm_le_eLpNorm_of_exponent_le (μ := τ) (p := 1) (q := ENNReal.ofReal p) (by simp; linarith)
          (f := fun t => f (α t * x * β t))
        rw [eLpNorm_one_eq_lintegral_enorm ms, eLpNorm_eq_lintegral_rpow_enorm_toReal q0 ENNReal.ofReal_ne_top ms,
          ENNReal.toReal_ofReal p0.le] at l
        have := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans l) p0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one] at this
    _ = ∫⁻ t, ∫⁻ x, ‖f (α t * x * β t)‖ₑ ^ p ∂ν ∂τ :=
        lintegral_lintegral_swap (cF.measurable.enorm.pow_const p).aemeasurable
    _ = ∫⁻ t, ∫⁻ x, ‖f x.1‖ₑ ^ p ∂ν ∂τ := lintegral_congr fun t =>
        ((right_inv Co Cc ν (β t) (hb t)).comp (measurePreserving_mul_left ν (α t))).lintegral_comp m
    _ < ⊤ := by simpa using h1
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
abbrev SL (n : ℕ) (v : Pl K) : Subgroup (GLv (Fin n) v) := (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker
instance : BorelSpace (SL n v) := ⟨rfl⟩
theorem SL_closed : IsClosed (SL n v : Set (GLv (Fin n) v)) := by
  have : (SL n v : Set (GLv (Fin n) v)) = {g | g.val.det = 1} :=
    Set.ext fun g => by simp [MonoidHom.mem_ker, Units.ext_iff]
  rw [this]
  exact isClosed_eq (Continuous.matrix_det Units.continuous_val) continuous_const
instance : LocallyCompactSpace (SL n v) := SL_closed.locallyCompactSpace
instance secondCountableTopology_localGL : SecondCountableTopology (GLv (Fin n) v) := SymplecticTransfer.glSecondCountable
instance : SecondCountableTopology (SL n v) := TopologicalSpace.Subtype.secondCountableTopology _
theorem almostSquareIntegrable_stable : Nice (SL n v) L2e ∧ IsStableUnderAverages (SL n v) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) L2e :=
  ⟨niceL, avL (SymplecticTransfer.principalCongruenceSubgroupGL_zero (v := v) (ι := Fin n) ▸ SymplecticTransfer.principalCongruenceSubgroupGL_open 0) CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact⟩
theorem nC : Nice (SL n v) Cpt ∧ IsStableUnderAverages (SL n v) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) Cpt := ⟨nice_hasCompactSupportOn, avC⟩
theorem hK : ∀ U ∈ 𝓝 (1 : GLv (Fin n) v), ∃ J : Subgroup (GLv (Fin n) v), IsOpen (J : Set (GLv (Fin n) v)) ∧
    IsCompact (J : Set (GLv (Fin n) v)) ∧ (J : Set (GLv (Fin n) v)) ⊆ U := fun U hU => by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := v) (ι := Fin n) hU
  exact ⟨_, SymplecticTransfer.principalCongruenceSubgroupGL_open m, SymplecticTransfer.principalCongruenceSubgroupGL_compact m, hm⟩
theorem hZ (hn : 0 < n) (J : Subgroup (GLv (Fin n) v)) (hJ : IsOpen (J : Set (GLv (Fin n) v))) :
    {g | ∃ z ∈ J, (∃ t, z = GeneralLinearGroup.scalar (Fin n) t) ∧ z⁻¹ * g ∈ J ⊓ SL n v} ∈ 𝓝 (1 : GLv (Fin n) v) := by
  have cs : Continuous (GeneralLinearGroup.scalar (Fin n) : (Fv K v)ˣ → GLv (Fin n) v) :=
    Continuous.units_map _ (by
      show Continuous fun x : Fv K v => (Matrix.diagonal fun _ : Fin n => x)
      fun_prop)
  have o : IsOpen (Units.val '' (GeneralLinearGroup.scalar (Fin n) ⁻¹' (J : Set (GLv (Fin n) v)))) :=
    Units.isOpenEmbedding_val.isOpenMap _ (hJ.preimage cs)
  have cz : CharZero (Fv K v) := algebraRat.charZero _
  have d := (hasStrictDerivAt_pow n (1 : Fv K v)).map_nhds_eq (by simpa using hn.ne')
  have u := image_mem_map (m := fun x : Fv K v => x ^ n) (o.mem_nhds ⟨1, by simp, rfl⟩ : _ ∈ 𝓝 (1 : Fv K v))
  rw [d, one_pow] at u
  have cd : ContinuousAt (fun g : GLv (Fin n) v => g.val.det) 1 := (Continuous.matrix_det Units.continuous_val).continuousAt
  filter_upwards [cd.preimage_mem_nhds (by simpa using u), hJ.mem_nhds J.one_mem]
  rintro g ⟨_, ⟨t, ht, rfl⟩, e⟩ hg
  refine ⟨_, ht, ⟨t, rfl⟩, J.mul_mem (J.inv_mem ht) hg, ?_⟩
  have : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) t) = GeneralLinearGroup.det g := Units.ext (by
    simpa [GeneralLinearGroup.scalar] using e)
  show GeneralLinearGroup.det _ = 1
  rw [map_mul, map_inv, this, inv_mul_cancel]
theorem sc_center (t : (Fv K v)ˣ) : GeneralLinearGroup.scalar (Fin n) t ∈ Subgroup.center (GLv (Fin n) v) :=
  Subgroup.mem_center_iff.2 fun g => Units.ext (Matrix.scalar_commute t.val (fun _ => mul_comm _ _) g.val).symm.eq
theorem nss {w : ℂ} (h : ∀ j : ℕ, ‖w ^ j - 1‖ < 1 / 2) : w = 1 := by
  have k : ∀ i : ℕ, (3 / 2 : ℝ) ^ i * ‖w - 1‖ ≤ ‖w ^ 2 ^ i - 1‖ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : w ^ 2 ^ (i + 1) - 1 = (2 + (w ^ 2 ^ i - 1)) * (w ^ 2 ^ i - 1) := by ring
      have := norm_sub_norm_le (2 : ℂ) (-(w ^ 2 ^ i - 1))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at this
      rw [e, norm_mul, pow_succ]
      have := h (2 ^ i)
      nlinarith [norm_nonneg (w ^ 2 ^ i - 1)]
  by_contra hne
  have p : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / 2 / ‖w - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ p] at hi
  linarith [k i, h (2 ^ i)]
end RamanujanSelberg.GlobalConverseIntegrability
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.GlobalConverseIntegrability
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ψ a b : G K n → ℂ}
instance instSecondCountableTopologyG_functoriality : SecondCountableTopology (G K n) := by
  obtain ⟨e, -⟩ := exists_adelicModelComparison K n
  exact e.toHomeomorph.secondCountableTopology
theorem jc : Continuous (finitePlaceEmbedding v : _ → G K n) := by
  obtain ⟨e, he⟩ := exists_adelicModelComparison K n
  have : (finitePlaceEmbedding v : _ → G K n) = fun k => e.symm (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) := funext fun k => by
    rw [← (isoB K n e he).2.1, e.symm_apply_apply]
  rw [this]; exact e.symm.continuous.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)
theorem finiteInclusion_mul_comm {u : Pl K} (h : u ≠ v) (x y) : (finitePlaceEmbedding u x : G K n) * finitePlaceEmbedding v y = finitePlaceEmbedding v y * finitePlaceEmbedding u x := by
  obtain ⟨e, he⟩ := exists_adelicModelComparison K n
  refine e.injective ?_
  simp only [map_mul, (isoB K n e he).2.1]
  exact FiniteVectorLocalAveraging.finitePlaceInclusion_comm_of_ne h x y
def Rel (ψ : G K n → ℂ) (v : Pl K) (a : G K n → ℂ) : Prop := ∀ (ι : Type) (s : Finset ι) (u x : ι → G K n) (d : ℂ),
  (∀ i h, x i * finitePlaceEmbedding v h = finitePlaceEmbedding v h * x i) → (∀ g, ∑ i ∈ s, ψ (u i * g * x i) = d * ψ g) → ∀ g, ∑ i ∈ s, a (u i * g * x i) = d * a g
def HasVanishingConstantTerms₃ (φ : G K n → ℂ) : Prop := ∀ i, 0 < i → i < n → ∀ (μ : Measure (Blk n i → Ad K)) [μ.IsAddHaarMeasure] (D : Set (Blk n i → Ad K)),
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 K) K) D μ →
    ∀ g, ∫ x in D, φ (uni x * g) ∂μ = 0
theorem uc {i : ℕ} : Continuous (uni : (Blk n i → Ad K) → G K n) := by
  have : Continuous (blk : (Blk n i → Ad K) → Matrix _ _ _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]
    split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
theorem ib {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    {f : X → ℂ} (c : Continuous f) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : Integrable f m :=
  .of_bound c.aestronglyMeasurable C (.of_forall h)
theorem isFiniteMeasure_restrict_blockFundamentalDomain {i : ℕ} (μ : Measure (Blk n i → Ad K)) [μ.IsAddHaarMeasure] {D}
    (h : IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 K) K) D μ) :
    IsFiniteMeasure (μ.restrict D) := ⟨by simpa using ((sanDom K n i).2 μ μ D D h h).2.1⟩
def BoundedCuspidalRelatedSpace (ψ : G K n → ℂ) (v : Pl K) : Submodule ℂ (G K n → ℂ) where
  carrier := {a | Continuous a ∧ (∃ C, ∀ g, ‖a g‖ ≤ C) ∧ Rel ψ v a ∧ HasVanishingConstantTerms₃ a}
  add_mem' := fun {a b} ⟨a1, ⟨C, a2⟩, a3, a4⟩ ⟨b1, ⟨C', b2⟩, b3, b4⟩ => ⟨a1.add b1, ⟨C + C', fun g => norm_add_le_of_le (a2 g) (b2 g)⟩,
    fun ι s u x d h h' g => by simp only [Pi.add_apply, Finset.sum_add_distrib, a3 ι s u x d h h' g, b3 ι s u x d h h' g, mul_add],
    fun i h h' μ _ D hD g => by
      have := isFiniteMeasure_restrict_blockFundamentalDomain μ hD
      simp only [Pi.add_apply]
      rw [integral_add (f := fun x => a (uni x * g)) (g := fun x => b (uni x * g)) (ib _ (a1.comp (uc.mul continuous_const)) fun _ => a2 _) (ib _ (b1.comp (uc.mul continuous_const)) fun _ => b2 _),
        a4 i h h' μ D hD, b4 i h h' μ D hD, add_zero]⟩
  zero_mem' := ⟨continuous_const, ⟨0, by simp⟩, fun ι s u x d h h' g => by simp, fun i h h' μ _ D hD g => by simp⟩
  smul_mem' := fun c a ⟨a1, ⟨C, a2⟩, a3, a4⟩ => ⟨a1.const_smul c, ⟨‖c‖ * C, fun g => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (a2 g) (norm_nonneg c)⟩,
    fun ι s u x d h h' g => by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, a3 ι s u x d h h' g, mul_left_comm],
    fun i h h' μ _ D hD g => by simp only [Pi.smul_apply, integral_smul, a4 i h h' μ D hD g, smul_zero]⟩
theorem H_self (h : IsCuspForm ψ) : ψ ∈ BoundedCuspidalRelatedSpace ψ v := ⟨h.cont, h.bdd, fun _ _ _ _ _ _ h => h, h.cusp⟩
theorem rightTranslate_finitePlaceEmbedding_mem (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (h) : rt (finitePlaceEmbedding v h) a ∈ BoundedCuspidalRelatedSpace ψ v := ⟨ha.1.comp (continuous_id.mul continuous_const),
  ha.2.1.imp fun C hC g => hC _, fun ι s u x d c c' g => by
    simpa only [rt, mul_assoc, c] using ha.2.2.1 ι s u x d c c' (g * finitePlaceEmbedding v h),
  fun i h1 h2 μ _ D hD g => by simpa only [rt, mul_assoc] using ha.2.2.2 i h1 h2 μ D hD _⟩
theorem H_left (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) {u c} (h : ∀ g, ψ (u * g) = c * ψ g) (g) : a (u * g) = c * a g := by
  simpa using ha.2.2.1 Unit {()} (fun _ => u) (fun _ => 1) c (by simp) (by simpa using h) g
theorem H_cusp (h : IsCuspForm ψ) (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (h0 : a ≠ 0) : IsCuspForm a :=
  ⟨ha.1, fun γ g => by simpa using H_left ha (c := 1) (by simpa using h.inv γ) g,
    fun z => (h.cen z).imp fun c hc => H_left ha hc, ha.2.1, ha.2.2.2, h0⟩
theorem H_sat (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) {u : Pl K} (hu : u ≠ v) {α} (h : Sat u ψ α) : Sat u a α := by
  refine ⟨h.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simpa using ha.2.2.1 Unit {()} (fun _ => 1) (fun _ => finitePlaceEmbedding u k) 1 (fun _ => finiteInclusion_mul_comm hu k) (by simpa using h.2.1 k hk) g
  · have hf := ((hkL K n u).2.2.2 ϖ hϖ i hi).1
    have := h.2.2 ϖ hϖ i hi
    simp only [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at this ⊢
    simpa only [one_mul] using ha.2.2.1 _ hf.toFinset (fun _ => 1) (fun h => finitePlaceEmbedding u h.out) _ (fun _ => finiteInclusion_mul_comm hu _)
      (by simpa only [one_mul] using this) g
theorem zg (h : IsCuspForm ψ) : ∀ u ∈ RationalTimesCentre K n, ∃ c : ℂ, c * star c = 1 ∧ ∀ g, ψ (u * g) = c * ψ g := by
  obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 h.ne
  replace h₀ : ψ g₀ ≠ 0 := h₀
  obtain ⟨C, hC⟩ := h.bdd
  have le : ∀ u c, (∀ g, ψ (u * g) = c * ψ g) → ‖c‖ ≤ 1 := fun u c hc => by
    have pw : ∀ k : ℕ, ψ (u ^ k * g₀) = c ^ k * ψ g₀ := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, hc, ih, pow_succ']; ring
    by_contra h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖ψ g₀‖) (not_le.1 h)
    have := hC (u ^ k * g₀)
    rw [pw, norm_mul, norm_pow] at this
    rw [div_lt_iff₀ (norm_pos_iff.2 h₀)] at hk
    linarith
  have iv : ∀ u c, (∀ g, ψ (u * g) = c * ψ g) → c ≠ 0 ∧ ∀ g, ψ (u⁻¹ * g) = c⁻¹ * ψ g := fun u c hc => by
    have c0 : c ≠ 0 := fun e => h₀ (by simpa [e] using hc (u⁻¹ * g₀))
    exact ⟨c0, fun g => by rw [eq_inv_mul_iff_mul_eq₀ c0, ← hc, mul_inv_cancel_left]⟩
  let M : Subgroup (G K n) :=
    { carrier := {u | ∃ c : ℂ, ∀ g, ψ (u * g) = c * ψ g}
      mul_mem' := fun {a b} ⟨c, ha⟩ ⟨d, hb⟩ => ⟨c * d, fun g => by rw [mul_assoc, ha, hb, mul_assoc]⟩
      one_mem' := ⟨1, by simp⟩
      inv_mem' := fun {a} ⟨c, ha⟩ => ⟨_, (iv a c ha).2⟩ }
  have : RationalTimesCentre K n ≤ M := sup_le (by rintro _ ⟨γ, rfl⟩; exact ⟨1, by simpa using h.inv γ⟩)
    (by rintro _ ⟨t, rfl⟩; rw [← CentralEquivariantCoefficient.dia_rank_eq_scalar]; exact h.cen t)
  intro u hu
  obtain ⟨c, hc⟩ := this hu
  refine ⟨c, ?_, hc⟩
  have h2 := le _ _ (iv u c hc).2
  rw [norm_inv, inv_le_one₀ (norm_pos_iff.2 (iv u c hc).1)] at h2
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, le_antisymm (le u c hc) h2]; simp
theorem out (h : IsCuspForm ψ) (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) (g : G K n) :
    a (g : G K n ⧸ RationalTimesCentre K n).out⁻¹ * star (b (g : G K n ⧸ RationalTimesCentre K n).out⁻¹) = a g⁻¹ * star (b g⁻¹) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RationalTimesCentre K n) g
  obtain ⟨c, c1, hc⟩ := zg h _ (inv_mem k.2)
  rw [hk, _root_.mul_inv_rev, H_left ha hc, H_left hb hc, star_mul']
  linear_combination (a g⁻¹ * star (b g⁻¹)) * c1
theorem continuous_family_mul_star_quotient (h : IsCuspForm ψ) {T : Type} [TopologicalSpace T] {A : T → G K n → ℂ} (hA : ∀ t, A t ∈ BoundedCuspidalRelatedSpace ψ v)
    (cA : Continuous fun p : G K n × T => A p.2 p.1) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) :
    Continuous fun p : (G K n ⧸ RationalTimesCentre K n) × T => A p.2 p.1.out⁻¹ * star (b p.1.out⁻¹) := by
  refine (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
  have : Continuous fun p : G K n × T => A p.2 (p.1 : G K n ⧸ RationalTimesCentre K n).out⁻¹ * star (b (p.1 : G K n ⧸ RationalTimesCentre K n).out⁻¹) := by
    simp only [out h (hA _) hb]
    exact (cA.comp (continuous_fst.inv.prodMk continuous_snd)).mul (continuous_star.comp (hb.1.comp continuous_fst.inv))
  exact this
theorem continuous_mul_star_quotient (h : IsCuspForm ψ) (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) :
    Continuous fun y : G K n ⧸ RationalTimesCentre K n => a y.out⁻¹ * star (b y.out⁻¹) :=
  (continuous_family_mul_star_quotient h (T := Unit) (fun _ => ha) (ha.1.comp continuous_fst) hb).comp (continuous_id.prodMk (continuous_const (y := ())))
def QuotientInnerProduct (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (a b : G K n → ℂ) : ℂ := ∫ y, a y.out⁻¹ * star (b y.out⁻¹) ∂μ
variable {μ : Measure (G K n ⧸ RationalTimesCentre K n)} [IsProbabilityMeasure μ] [SMulInvariantMeasure (G K n) _ μ]
theorem nb {x y : ℂ} {C C' : ℝ} (h : ‖x‖ ≤ C) (h' : ‖y‖ ≤ C') : ‖x * star y‖ ≤ C * C' := by
  rw [norm_mul, norm_star]; exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)
theorem integrable_mul_star_quotient (h : IsCuspForm ψ) (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) :
    Integrable (fun y : G K n ⧸ RationalTimesCentre K n => a y.out⁻¹ * star (b y.out⁻¹)) μ := by
  obtain ⟨C, hC⟩ := ha.2.1
  obtain ⟨C', hC'⟩ := hb.2.1
  exact ib _ (continuous_mul_star_quotient h ha hb) fun y => nb (hC _) (hC' _)
theorem B_herm (a b : G K n → ℂ) : QuotientInnerProduct μ a b = conj (QuotientInnerProduct μ b a) := by
  rw [QuotientInnerProduct, QuotientInnerProduct, ← integral_conj]; simp [mul_comm]
theorem B_smul (c : ℂ) (a b : G K n → ℂ) : QuotientInnerProduct μ (c • a) b = c * QuotientInnerProduct μ a b := by
  simp only [QuotientInnerProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem B_add (h : IsCuspForm ψ) {a'} (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (ha' : a' ∈ BoundedCuspidalRelatedSpace ψ v) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) :
    QuotientInnerProduct μ (a + a') b = QuotientInnerProduct μ a b + QuotientInnerProduct μ a' b := by
  simp only [QuotientInnerProduct, Pi.add_apply, add_mul]; exact integral_add (integrable_mul_star_quotient h ha hb) (integrable_mul_star_quotient h ha' hb)
theorem B_inv (h : IsCuspForm ψ) (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) (x) :
    QuotientInnerProduct μ (rt (finitePlaceEmbedding v x) a) (rt (finitePlaceEmbedding v x) b) = QuotientInnerProduct μ a b := by
  rw [QuotientInnerProduct, QuotientInnerProduct, ← integral_smul_eq_self (μ := μ) (g := (finitePlaceEmbedding v x : G K n))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have : (finitePlaceEmbedding v x : G K n) • y = ((finitePlaceEmbedding v x * y.out : G K n) : G K n ⧸ RationalTimesCentre K n) := (MulAction.Quotient.mk_smul_out _ _ y).symm
  simp only [this, out h (rightTranslate_finitePlaceEmbedding_mem ha x) (rightTranslate_finitePlaceEmbedding_mem hb x)]
  simp [rt]
theorem B_pos (h : IsCuspForm ψ) (ha : a ∈ BoundedCuspidalRelatedSpace ψ v) (h0 : a ≠ 0) : 0 < (QuotientInnerProduct μ a a).re := by
  have : μ.IsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ h0 => by
    obtain ⟨T, Tc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun g : G K n => (g • ·) ⁻¹' U)
      fun g => hU.preimage (continuous_const_smul g)
    have : ⋃ g : G K n, (g • ·) ⁻¹' U = Set.univ := Set.eq_univ_of_forall fun z => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (G K n) z y
      exact Set.mem_iUnion.2 ⟨g, show g • z ∈ U from hg ▸ hy⟩
    have e : μ Set.univ = 0 := by
      rw [← this, ← hT, measure_biUnion_null_iff Tc]
      intro g _; rw [measure_preimage_smul, h0]
    simp at e⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have i := integrable_mul_star_quotient (μ := μ) h ha ha
  have e : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [QuotientInnerProduct, ← RCLike.re_to_complex, ← integral_re i]
  refine integral_pos_of_integrable_nonneg_nonzero (x := ((g⁻¹ : G K n) : G K n ⧸ RationalTimesCentre K n))
    (RCLike.continuous_re.comp (continuous_mul_star_quotient h ha ha)) i.re (fun y => ?_) ?_
  · simp only [RCLike.re_to_complex, e]; positivity
  · simp only [RCLike.re_to_complex, out h ha ha, inv_inv, e]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
section fam
variable {T : Type} [TopologicalSpace T] [SecondCountableTopology T] {A : T → G K n → ℂ} {C : ℝ}
theorem B_cont (h : IsCuspForm ψ) (hA : ∀ t, A t ∈ BoundedCuspidalRelatedSpace ψ v) (cA : Continuous fun p : G K n × T => A p.2 p.1)
    (bA : ∀ t g, ‖A t g‖ ≤ C) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) : Continuous fun t => QuotientInnerProduct μ (A t) b := by
  obtain ⟨C', hC'⟩ := hb.2.1
  exact continuous_of_dominated (bound := fun _ => C * C') (fun t => (continuous_mul_star_quotient h (hA t) hb).aestronglyMeasurable)
    (fun t => .of_forall fun y => nb (bA _ _) (hC' _)) (integrable_const _)
    (.of_forall fun y => (continuous_family_mul_star_quotient h hA cA hb).comp (continuous_const.prodMk continuous_id))
variable [MeasurableSpace T] [BorelSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
theorem B_int (h : IsCuspForm ψ) (hA : ∀ t, A t ∈ BoundedCuspidalRelatedSpace ψ v) (cA : Continuous fun p : G K n × T => A p.2 p.1)
    (bA : ∀ t g, ‖A t g‖ ≤ C) (hb : b ∈ BoundedCuspidalRelatedSpace ψ v) : QuotientInnerProduct μ (fun g => ∫ t, A t g ∂τ) b = ∫ t, QuotientInnerProduct μ (A t) b ∂τ := by
  obtain ⟨C', hC'⟩ := hb.2.1
  simp only [QuotientInnerProduct, ← integral_mul_const]
  exact integral_integral_swap (ib _ (continuous_family_mul_star_quotient h hA cA hb) fun y => nb (bA _ _) (hC' _))
theorem H_int (hA : ∀ t, A t ∈ BoundedCuspidalRelatedSpace ψ v) (cA : Continuous fun p : G K n × T => A p.2 p.1)
    (bA : ∀ t g, ‖A t g‖ ≤ C) : (fun g => ∫ t, A t g ∂τ) ∈ BoundedCuspidalRelatedSpace ψ v := by
  have c1 : ∀ g, Continuous fun t => A t g := fun g => cA.comp (continuous_const.prodMk continuous_id)
  refine ⟨continuous_of_dominated (bound := fun _ => C) (fun g => (c1 g).aestronglyMeasurable)
    (fun g => .of_forall fun t => bA _ _) (integrable_const _) (.of_forall fun t => (hA t).1),
    ⟨C, fun g => by simpa using norm_integral_le_of_norm_le_const (μ := τ) (.of_forall fun t => bA t g)⟩,
    fun ι s u x d h h' g => ?_, fun i h h' μ _ D hD g => ?_⟩
  · rw [← integral_finset_sum _ fun i _ => ib τ (c1 _) fun t => bA t _, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t => (hA t).2.2.1 ι s u x d h h' g)
  · have := isFiniteMeasure_restrict_blockFundamentalDomain μ hD
    have cc : Continuous (Function.uncurry fun (x : Blk n i → Ad K) (t : T) => A t (uni x * g)) :=
      cA.comp (f := fun p : (Blk n i → Ad K) × T => (uni p.1 * g, p.2))
        (((uc.comp continuous_fst).mul continuous_const).prodMk continuous_snd)
    rw [integral_integral_swap (ib _ cc fun p => bA _ _)]
    simp [fun t => (hA t).2.2.2 i h h' μ D hD g]
end fam
end RamanujanSelberg.GlobalConverseIntegrability
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
namespace GlobalConverseIntegrability
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ψ : G K n → ℂ}
  {μ : Measure (G K n ⧸ RationalTimesCentre K n)} [IsProbabilityMeasure μ] [SMulInvariantMeasure (G K n) _ μ]
theorem rr (x y : GLv (Fin n) v) (a : G K n → ℂ) : rt (finitePlaceEmbedding v x) (rt (finitePlaceEmbedding v y) a) = rt (finitePlaceEmbedding v (x * y)) a := by
  funext g; simp [rt, mul_assoc]
theorem haar_exists_probability_leftInvariant_of_compact {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] :
    ∃ τ : Measure T, IsProbabilityMeasure τ ∧ τ.IsMulLeftInvariant :=
  ⟨Measure.haarMeasure ⊤, ⟨Measure.haarMeasure_self⟩, inferInstance⟩
set_option maxHeartbeats 600000 in
theorem avg (hn : 0 < n) (h : IsCuspForm ψ) : ∃ w ∈ BoundedCuspidalRelatedSpace ψ v, w ≠ 0 ∧ {k : GLv (Fin n) v | rt (finitePlaceEmbedding v k) w = w} ∈ 𝓝 1 ∧
    ∀ P, IsStableUnderAverages (SL n v) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) P → (P fun k => QuotientInnerProduct μ (rt (finitePlaceEmbedding v k) ψ) ψ) → P fun k => QuotientInnerProduct μ (rt (finitePlaceEmbedding v k) w) w := by
  obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 h.ne
  replace h₀ : 0 < ‖ψ g₀‖ := norm_pos_iff.2 h₀
  obtain ⟨C, hC⟩ := h.bdd
  have cj : Continuous (finitePlaceEmbedding v : GLv (Fin n) v → G K n) := jc
  have c0 : Continuous fun k : GLv (Fin n) v => ‖ψ (g₀ * finitePlaceEmbedding v k) - ψ g₀‖ :=
    ((h.cont.comp (continuous_const.mul cj)).sub continuous_const).norm
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := v) (ι := Fin n)
    ((isOpen_lt c0 (continuous_const (y := ‖ψ g₀‖ / 2))).mem_nhds (by simpa using h₀))
  replace hm : ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m, ‖ψ (g₀ * finitePlaceEmbedding v k) - ψ g₀‖ < ‖ψ g₀‖ / 2 := hm
  let T : Subgroup (GLv (Fin n) v) := SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m ⊓ SL n v
  have : CompactSpace T := isCompact_iff_compactSpace.1 ((SymplecticTransfer.principalCongruenceSubgroupGL_compact m).inter_right SL_closed)
  have : SecondCountableTopology T := TopologicalSpace.Subtype.secondCountableTopology _
  let _ : MeasurableSpace T := borel _
  have : BorelSpace T := ⟨rfl⟩
  obtain ⟨τ, _, _⟩ := haar_exists_probability_leftInvariant_of_compact (T := T)
  have cT : Continuous fun t : T => (finitePlaceEmbedding v t.1 : G K n) := cj.comp continuous_subtype_val
  have hψ : ψ ∈ BoundedCuspidalRelatedSpace ψ v := H_self h
  have cA : ∀ x : GLv (Fin n) v, Continuous fun p : G K n × T => rt (finitePlaceEmbedding v (x * p.2.1)) ψ p.1 := fun x =>
    h.cont.comp (continuous_fst.mul (cj.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  let w : G K n → ℂ := fun g => ∫ t : T, rt (finitePlaceEmbedding v (1 * t.1)) ψ g ∂τ
  have rw' : ∀ x, rt (finitePlaceEmbedding v x) w = fun g => ∫ t : T, rt (finitePlaceEmbedding v (x * t.1)) ψ g ∂τ := fun x => by
    funext g; simp only [w, rt, one_mul, map_mul, mul_assoc]
  have hw : w ∈ BoundedCuspidalRelatedSpace ψ v := H_int τ (fun t => rightTranslate_finitePlaceEmbedding_mem hψ _) (cA 1) fun t g => hC _
  have Bw : ∀ x, ∀ b ∈ BoundedCuspidalRelatedSpace ψ v, QuotientInnerProduct μ (rt (finitePlaceEmbedding v x) w) b = ∫ t : T, QuotientInnerProduct μ (rt (finitePlaceEmbedding v (x * t.1)) ψ) b ∂τ := fun x b hb => by
    rw [rw']; exact B_int τ h (fun t => rightTranslate_finitePlaceEmbedding_mem hψ _) (cA x) (fun t g => hC _) hb
  have cB : ∀ a ∈ BoundedCuspidalRelatedSpace ψ v, Continuous fun k : GLv (Fin n) v => QuotientInnerProduct μ (rt (finitePlaceEmbedding v k) a) ψ := fun a ha => by
    obtain ⟨C, hC⟩ := ha.2.1
    exact B_cont h (fun t => rightTranslate_finitePlaceEmbedding_mem ha _) (ha.1.comp (continuous_fst.mul (cj.comp continuous_snd))) (fun t g => hC _) hψ
  let ι : T → SL n v := fun t => ⟨t.1, t.2.2⟩
  have cι : Continuous ι := continuous_subtype_val.subtype_mk _
  refine ⟨w, hw, fun e => ?_, ?_, fun P hP p => ?_⟩
  · have e0 : w g₀ = 0 := congrFun e g₀
    have i1 : Integrable (fun t : T => rt (finitePlaceEmbedding v (1 * t.1)) ψ g₀) τ :=
      ib τ (f := fun t : T => ψ (g₀ * finitePlaceEmbedding v (1 * t.1))) (C := C) (h.cont.comp (f := fun t : T => g₀ * finitePlaceEmbedding v (1 * t.1))
        (continuous_const.mul (cj.comp (f := fun t : T => 1 * t.1) (continuous_const.mul continuous_subtype_val)))) fun t => hC _
    have := norm_integral_le_of_norm_le_const (μ := τ) (f := fun t : T => rt (finitePlaceEmbedding v (1 * t.1)) ψ g₀ - ψ g₀)
      (.of_forall fun t => (hm _ (mul_mem (one_mem _) t.2.1)).le)
    rw [integral_sub i1 (integrable_const _)] at this
    rw [show ∫ t : T, rt (finitePlaceEmbedding v (1 * t.1)) ψ g₀ ∂τ = 0 from e0] at this
    simp at this
    linarith
  · filter_upwards [hZ hn _ (SymplecticTransfer.principalCongruenceSubgroupGL_open m)]
    rintro g ⟨z, hz, ⟨t, rfl⟩, hg⟩
    have e1 : rt (finitePlaceEmbedding v ((GeneralLinearGroup.scalar (Fin n) t)⁻¹ * g)) w = w := by
      rw [rw']; funext y
      have := integral_mul_left_eq_self (μ := τ) (fun s : T => rt (finitePlaceEmbedding v (1 * s.1)) ψ y) ⟨_, hg⟩
      simpa only [w, one_mul, Subgroup.coe_mul] using this
    set z := GeneralLinearGroup.scalar (Fin n) t
    have zc : ∃ u : (Ad K)ˣ, (finitePlaceEmbedding v z : G K n) = blockScalarDiagonal n u := by
      obtain ⟨e, he⟩ := exists_adelicModelComparison K n
      obtain ⟨u, hu⟩ := (isoB K n e he).2.2.2.2.1 (localIdeleEmbedding₂ v t)
      exact ⟨u, e.injective (by rw [hu, (isoB K n e he).2.1]; exact AutomorphicRepresentationsGL.Loc.jF_scalar_eq_scA_jI t)⟩
    obtain ⟨u, hu⟩ := zc
    have cm : ∀ y : G K n, y * finitePlaceEmbedding v z = finitePlaceEmbedding v z * y := fun y => by
      rw [hu, CentralEquivariantCoefficient.dia_rank_eq_scalar]
      exact Units.ext (Matrix.scalar_commute u.val (fun _ => mul_comm _ _) y.val).symm.eq
    obtain ⟨c, hc⟩ := h.cen u
    rw [← hu] at hc
    have pw : ∀ j : ℕ, ψ (g₀ * finitePlaceEmbedding v (z ^ j)) = c ^ j * ψ g₀ := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, map_mul, ← mul_assoc, cm, hc, ih, pow_succ']; ring
    have c1 : c = 1 := nss fun j => by
      have := hm _ (pow_mem hz j)
      rw [pw, ← sub_one_mul, norm_mul] at this
      exact lt_of_mul_lt_mul_right (a := ‖ψ g₀‖) (by linarith) h₀.le
    show rt (finitePlaceEmbedding v g) w = w
    rw [← mul_inv_cancel_left z g, ← rr, e1]
    funext y
    simp only [rt]
    rw [cm, H_left hw hc, c1, one_mul]
  · have p1 := hP T τ (fun _ => 1) ι continuous_const cι (fun t => SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m t.2.1) _ (cB ψ hψ) p
    have e1 : (fun k => QuotientInnerProduct μ (rt (finitePlaceEmbedding v k) w) ψ) = fun k => ∫ t : T, QuotientInnerProduct μ (rt (finitePlaceEmbedding v (((1 : SL n v) : GLv (Fin n) v) * k * (ι t).1)) ψ) ψ ∂τ :=
      funext fun k => by rw [Bw k ψ hψ]; simp only [Subgroup.coe_one, one_mul, ι]
    rw [← e1] at p1
    have p2 := hP T τ (fun t => (ι t)⁻¹) (fun _ => 1) cι.inv continuous_const (fun t => one_mem _) _ (cB w hw) p1
    convert p2 using 2 with k
    have := Bw 1 _ (rightTranslate_finitePlaceEmbedding_mem hw k)
    rw [map_one, show rt 1 w = w from funext fun g => by simp [rt]] at this
    rw [B_herm, this, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [← B_herm]
    rw [← B_inv h (rightTranslate_finitePlaceEmbedding_mem hw _) (rightTranslate_finitePlaceEmbedding_mem hψ _) t.1⁻¹, rr, rr]
    simp only [one_mul, inv_mul_cancel, map_one, Subgroup.coe_one, mul_one, Subgroup.coe_inv, ι]
    rw [show rt 1 ψ = ψ from funext fun g => by simp [rt]]
def WW (v : Pl K) (w : G K n → ℂ) : Submodule ℂ (G K n → ℂ) := Submodule.span ℂ (Set.range fun g : GLv (Fin n) v => rt (finitePlaceEmbedding v g) w)
theorem localTranslateSpan_le_comap_rightTranslate (w : G K n → ℂ) (x : GLv (Fin n) v) : WW v w ≤ (WW v w).comap (SymplecticTransfer.rtL (finitePlaceEmbedding v x)) :=
  Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨x * g, (rr x g w).symm⟩)
def sg (v : Pl K) (w : G K n → ℂ) : Rp (GLv (Fin n) v) where
  Y := WW v w
  π := { toFun := fun x => (SymplecticTransfer.rtL (finitePlaceEmbedding v x)).restrict (localTranslateSpan_le_comap_rightTranslate w x)
         map_one' := LinearMap.ext fun a => Subtype.ext (funext fun g => congrArg a.1 (by simp))
         map_mul' := fun x y => LinearMap.ext fun a => Subtype.ext (rr x y a.1).symm }
theorem localTranslateRep_apply_val (w : G K n → ℂ) (x) (a : (sg v w).Y) : ((sg v w).π x a).1 = rt (finitePlaceEmbedding v x) a.1 := rfl
theorem W_le {w} (hw : w ∈ BoundedCuspidalRelatedSpace ψ v) : WW v w ≤ BoundedCuspidalRelatedSpace ψ v := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact rightTranslate_finitePlaceEmbedding_mem hw g)
theorem lam (sm : StrongMultiplicityOneSatake) (hn : 0 < n) (h : IsCuspForm ψ) (π : Cusp K (Fin n)) (hs : ∀ᶠ u in cofinite, Sat u ψ (satR π u))
    {w} (hw : w ∈ BoundedCuspidalRelatedSpace ψ v) (w0 : w ≠ 0) (smo : SymplecticTransfer.Smooth (sg v w).π) (χ : (sg v w).Y) (χ0 : χ ≠ 0) :
    ∃ l : (sg v w).Y →ₗ[ℂ] (π.loc v).Y, (∀ g y, l ((sg v w).π g y) = (π.loc v).π g (l y)) ∧ l χ ≠ 0 := by
  obtain ⟨e, he⟩ := exists_adelicModelComparison K n
  obtain ⟨-, hjF, -, -, hz, -⟩ := isoB K n e he
  let ph : (G K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
  have hc : ∀ a, (fun g => ph a (e g)) = a := fun a => funext fun g => congrArg a (e.symm_apply_apply g)
  have phr : ∀ x a, ph (rt (finitePlaceEmbedding v x) a) = rt (finitePlaceEmbeddingGL v x) (ph a) := fun x a => funext fun g => by
    show a (e.symm g * finitePlaceEmbedding v x) = a (e.symm (g * finitePlaceEmbeddingGL v x))
    rw [← hjF, map_mul, e.symm_apply_apply]
  have hχ : χ.1 ∈ BoundedCuspidalRelatedSpace ψ v := W_le hw χ.2
  have χ1 : χ.1 ≠ 0 := fun e => χ0 (Subtype.ext e)
  have cb : ∀ a ∈ BoundedCuspidalRelatedSpace ψ v, a ≠ 0 → Cb (ph a) := fun a ha a0 => isoC isoB K n e _ he (by rw [hc]; exact H_cusp h ha a0)
  obtain ⟨π', μ, D, hPr, φ, hφ, hne⟩ := cuspFormPairsWithCuspidal_holds K n _ hn (cb _ hχ χ1)
  have hL : ∀ u a, Sat u χ.1 a → satR π' u = a := by
    obtain ⟨B, hS, hB⟩ := spec2 K n _ π' μ D hn (cb _ hχ χ1) hPr
    have hex : ∃ φ ∈ π'.fin, B (ph χ.1) φ ≠ 0 := ⟨φ, hφ, by rw [hB φ hφ.1]; exact hne⟩
    refine fun u a ha => ((linkedFormLocalComparison_holds hkL satakeLocalComponentProperties_holds K n χ.1 π' u ⟨fun v hv => ?_, fun τ l hI => ?_⟩).1 a ha).2
    · have key : ∀ k g, ph χ.1 (e g * finitePlaceEmbeddingGL v k) = χ.1 (g * finitePlaceEmbedding v k) := fun k g => by
        rw [← hjF v k, ← map_mul]; exact congrFun (hc _) _
      have hset : {k | rt (finitePlaceEmbeddingGL v k) (ph χ.1) = ph χ.1} = {k | ∀ g, χ.1 (g * finitePlaceEmbedding v k) = χ.1 g} := by
        ext k
        constructor
        · intro h g
          exact (key k g).symm.trans ((congrFun h (e g)).trans (congrFun (hc _) g))
        · intro h
          funext x
          obtain ⟨g, rfl⟩ := e.surjective x
          exact (key k g).trans ((h g).trans (congrFun (hc _) g).symm)
      obtain ⟨y, hy, hA⟩ := finV K n _ π' B v hS hex (by rw [hset]; exact hv)
      refine ⟨y, hy, fun ι _ c g h => hA ι c g ?_⟩
      funext x
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [Finset.sum_apply, Pi.zero_apply, ← h x]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (key (g i) x)
    · obtain ⟨𝕜, _, j, hj, hi⟩ := FunctionRepresentationPassage.exists_infA_iff_infAt π' (jAll K n π') τ
      have hIA : HasInfCharProductModel τ (ph χ.1) l := (infE isoB K n e _ τ l he).1 (by rw [hc]; exact hI)
      exact (pairedInfCharTransfer_holds capCalc weak smFam smT K n _ π' B 𝕜 j l (π'.inf τ) hS hex hj ((hi _ _).1 hIA)
        fun ψ hψ => (hi _ _).1 (fin_inf K n π' ψ hψ τ)).symm
  obtain ⟨E, hE⟩ := (sm K n π' π hn (by
    filter_upwards [hs, (Set.finite_singleton v).eventually_cofinite_notMem] with u h1 h2
    exact hL u _ (H_sat hχ h2 h1)) v).1
  have hP' : PairsWithCuspidal (ph w) π' μ D := by
    obtain ⟨a1, a2, a3, s, s0, c1, c2⟩ := hPr
    refine ⟨a1, a2, a3, s, s0, c1, fun a ha t g => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨u, hu⟩ := hz (aI t)
    obtain ⟨d, hd⟩ := h.cen u
    have k : ∀ a ∈ BoundedCuspidalRelatedSpace ψ v, ∀ g, ph a (scA (aI t) * g) = d * ph a g := fun a ha g => by
      show a (e.symm (scA (aI t) * g)) = d * a (e.symm g)
      rw [← hu, map_mul, e.symm_apply_apply, H_left ha hd]
    obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 (cb _ hχ χ1).ne
    have := c2 _ (Submodule.mem_span_singleton_self _) t g₀
    rw [k _ hχ] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [k _ hw, mul_right_cancel₀ h₀ this, mul_left_comm]
  obtain ⟨B, hS, hB⟩ := FlathPullbackForm.exists_peterssonProductProperties_eq_inner (cb w hw w0) hP'
  have mV : ∀ a : (sg v w).Y, ph a.1 ∈ TranslateSpanSup (ph w) π' := fun a =>
    (show WW v w ≤ (TranslateSpanSup (ph w) π').comap ph from Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact Submodule.mem_sup_left (Submodule.subset_span ⟨finitePlaceEmbeddingGL v g, (phr g w).symm⟩))) a.2
  replace hne : B (ph χ.1) φ ≠ 0 := by rw [hB _ (mV χ) _ (Submodule.mem_sup_right hφ.1)]; exact hne
  obtain ⟨ρ, hg, ha, hsp⟩ := (LocalHarmonicAnalysis.flathAll K n π').fin v
  obtain ⟨j, hjf, hji, y₀, hy₀⟩ : ∃ j : ρ.Y →ₗ[ℂ] (GK K n → ℂ), (∀ y, j y ∈ π'.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ ∃ y₀, B (ph χ.1) (j y₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (Submodule.span_induction (p := fun x _ => B (ph χ.1) x = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) (hsp hφ))
    rintro x ⟨j, h1, h2, y, rfl⟩
    exact hc j h1 h2 y
  have hj1 : ∀ y, j y ∈ π'.1 := fun y => (hjf y).1
  have hj0 : j ≠ 0 := fun h => hy₀ (by simp [h])
  have hker : LinearMap.ker j = ⊥ := by
    refine (hg.2.2 (LinearMap.ker j) fun h x hx => ?_).resolve_right fun h => hj0 (LinearMap.ker_eq_top.1 h)
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hji, hx]; funext g; rfl
  let P := FlathPullbackForm.PullbackSesquilinearForm B j
  have hP : ∀ a b, P a b = B (j a) (j b) := fun _ _ => rfl
  have u : IsInvariantInnerProduct₂ ρ P := ⟨fun g a b => by rw [hP, hP, hji, hji]; exact hS.inv _ _ (Submodule.mem_sup_right (hj1 a)) _ (hj1 b),
    fun a b => hS.herm _ (hj1 a) _ (hj1 b), fun a a0 => hS.pos _ (hj1 a) fun h' => a0 (LinearMap.ker_eq_bot.1 hker (by simpa using h'))⟩
  have iv : ∀ g (a : (sg v w).Y) x, B (ph ((sg v w).π g a).1) (j (ρ.π g x)) = B (ph a.1) (j x) := fun g a x => by
    rw [localTranslateRep_apply_val, phr, hji]; exact hS.inv _ _ (mV a) _ (hj1 x)
  have ex : ∀ a : (sg v w).Y, ∃ y, ∀ x, P y x = B (ph a.1) (j x) := fun a => by
    obtain ⟨J, Jo, Jc, hJ⟩ := hK _ ((smo a).mem_nhds (by simp))
    obtain ⟨y, -, hy⟩ := GT.InvariantFormRiesz.rep_form ha Jo Jc P u.1 (fun a h e => h (pos' u a e)) ((B (ph a.1)).comp j) fun k hk x => by
      have := iv k a x
      rwa [show (sg v w).π k a = a from hJ hk] at this
    exact ⟨y, hy⟩
  choose f hf using ex
  have un : ∀ y y', (∀ x, P y x = P y' x) → y = y' := fun y y' h => sub_eq_zero.1 (pos' u _ (by rw [map_sub P, LinearMap.sub_apply, h, sub_self]))
  let l : (sg v w).Y →ₗ[ℂ] ρ.Y :=
    { toFun := f
      map_add' := fun a b => un _ _ fun x => by
        rw [map_add P, LinearMap.add_apply, hf, hf, hf, ← LinearMap.add_apply, ← map_add, ← map_add]; rfl
      map_smul' := fun c a => un _ _ fun x => by
        rw [RingHom.id_apply, map_smul P, LinearMap.smul_apply, hf, hf, ← LinearMap.smul_apply, ← map_smul, ← map_smul]; rfl }
  have hl : ∀ g a, f ((sg v w).π g a) = ρ.π g (f a) := fun g a => un _ _ fun x => by
    have : x = ρ.π g (ρ.π g⁻¹ x) := by rw [mm, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [this, hf, iv, u.1, hf]
  obtain ⟨E', hE'⟩ := (LocalHarmonicAnalysis.locAll.1 K n π' v).2.2.1 ρ ⟨hg, j, hj0, hj1, hji⟩
  refine ⟨E.toLinearMap.comp (E'.toLinearMap.comp l), fun g a => ?_, fun h0 => hy₀ ?_⟩
  · show E (E' (f _)) = (π.loc v).π g (E (E' (f a)))
    rw [hl, hE', hE]
  · have : l χ = 0 := E'.injective (E.injective (by simpa using h0))
    rw [← hf, show f χ = 0 from this]; simp
end GlobalConverseIntegrability
open GlobalConverseIntegrability SymplecticTransfer in
theorem formCoefficientToAllCoefficients_holds : FormCoefficientToAllCoefficients := by
  intro sm K _ _ n ψ π v μ hn h hs _ _
  have ha := (LocalHarmonicAnalysis.locAll.1 K n π v).2.1
  refine ⟨ha, ?_⟩
  obtain ⟨w, hw, w0, o, hP⟩ := avg (v := v) (μ := μ) hn h
  have r1 : rt (finitePlaceEmbedding v 1) w = w := funext fun g => by simp [rt]
  let x : (sg v w).Y := ⟨w, Submodule.subset_span ⟨1, r1⟩⟩
  have m : ∀ a : (sg v w).Y, a.1 ∈ BoundedCuspidalRelatedSpace ψ v := fun a => W_le hw a.2
  let B : (sg v w).Y →ₗ[ℂ] (sg v w).Y →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => QuotientInnerProduct μ a.1 b.1)
    (fun a a' b => B_add h (m a) (m a') (m b)) (fun c a b => B_smul c a.1 b.1)
    (fun a b b' => by
      rw [B_herm, B_herm a.1, B_herm a.1, ← map_add]; exact congrArg _ (B_add h (m b) (m b') (m a)))
    (fun c a b => by
      rw [B_herm, B_herm a.1, smul_eq_mul, ← map_mul]; exact congrArg _ (B_smul c b.1 a.1))
  have u : IsInvariantInnerProduct₂ (sg v w) B := ⟨fun g a b => B_inv h (m a) (m b) g, fun a b => B_herm _ _,
    fun a a0 => B_pos h (m a) fun e => a0 (Subtype.ext e)⟩
  have c : Cyc (sg v w) x := by
    refine Submodule.map_injective_of_injective (WW v w).subtype_injective ?_
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]; rfl
  have o' : IsOpen {g | (sg v w).π g x = x} :=
    (VectorStabilizer₇ (sg v w) x).isOpen_of_mem_nhds (mem_of_superset o fun k hk => Subtype.ext hk)
  obtain ⟨B', u', hB⟩ := main SL_closed hK (fun J hJ => mem_of_superset (hZ hn J hJ) (by
      rintro g ⟨z, h1, ⟨t, rfl⟩, h2⟩; exact ⟨_, h1, sc_center t, h2⟩)) u (fun e => w0 (congrArg Subtype.val e)) c o'
    (satakeLocalComponentProperties_holds K n π v).1 ha (lam sm hn h π hs hw w0 (smooth c o'))
  exact ⟨B', u', fun p => hB _ almostSquareIntegrable_stable.1 (hP _ almostSquareIntegrable_stable.2 p), fun p => hB _ nC.1 (hP _ nC.2 p)⟩
end RamanujanSelberg
end
end
