import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CasimirOperator
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
section
open MeasureTheory Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (L : LG G A)
  {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
def IsLocallySmooth (f : G → E) : Prop := ∀ x, ∃ F : A → E, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, f y = F (L.r y)
def RightDerivative₂ (Z : L.g) (f : G → E) (y : G) : E := deriv (fun t => f (y * L.ex Z t)) 0
def LeftDerivative₂ (Z : L.g) (f : G → E) (y : G) : E := deriv (fun t => f (L.ex Z t * y)) 0
variable {L} {f : G → E} {f' : G → E'}
theorem hd2 {F : A → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {y} (h : ∀ᶠ z in 𝓝 y, f z = F (L.r z)) (X Y : L.g) :
    HasDerivAt (fun t => f (L.ex X t * y * L.ex Y t)) (fderiv ℝ F (L.r y) (X.1 * L.r y + L.r y * Y.1)) 0 := by
  have c : Tendsto (fun t => L.ex X t * y * L.ex Y t) (𝓝 0) (𝓝 y) :=
    (((L.ex_cont X).mul continuous_const).mul (L.ex_cont Y)).tendsto' 0 y (by simp [L.ex_zero])
  refine HasDerivAt.congr_of_eventuallyEq ?_ (c.eventually h)
  have := (((L.ex_d X 0).mul_const (L.r y)).mul (L.ex_d Y 0))
  simp only [map_mul]
  refine HasDerivAt.congr_deriv ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 this) ?_
  simp [L.ex_zero]
theorem hdR {F : A → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {y} (h : ∀ᶠ z in 𝓝 y, f z = F (L.r z)) (Y : L.g) :
    HasDerivAt (fun t => f (y * L.ex Y t)) (fderiv ℝ F (L.r y) (L.r y * Y.1)) 0 := by
  simpa [L.ex_z] using hd2 hF h 0 Y
theorem hdL {F : A → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {y} (h : ∀ᶠ z in 𝓝 y, f z = F (L.r z)) (Y : L.g) :
    HasDerivAt (fun t => f (L.ex Y t * y)) (fderiv ℝ F (L.r y) (Y.1 * L.r y)) 0 := by
  simpa [L.ex_z] using hd2 hF h Y 0
theorem IsLocallySmooth.hR (h : IsLocallySmooth L f) (Y y) : HasDerivAt (fun t => f (y * L.ex Y t)) (RightDerivative₂ L Y f y) 0 :=
  let ⟨_, a, b⟩ := h y; (hdR a b Y).differentiableAt.hasDerivAt
theorem IsLocallySmooth.hL (h : IsLocallySmooth L f) (Y y) : HasDerivAt (fun t => f (L.ex Y t * y)) (LeftDerivative₂ L Y f y) 0 :=
  let ⟨_, a, b⟩ := h y; (hdL a b Y).differentiableAt.hasDerivAt
theorem IsLocallySmooth.cont (h : IsLocallySmooth L f) : Continuous f := continuous_iff_continuousAt.2 fun x =>
  let ⟨_, a, b⟩ := h x
  (a.continuous.comp L.emb.continuous).continuousAt.congr (b.mono fun _ e => e.symm)
theorem IsLocallySmooth.rd (h : IsLocallySmooth L f) (Y) : IsLocallySmooth L (RightDerivative₂ L Y f) := fun x =>
  let ⟨F, a, b⟩ := h x
  ⟨fun M => fderiv ℝ F M (M * Y.1), (a.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply (contDiff_id.mul contDiff_const),
    b.eventually_nhds.mono fun _ e => (hdR a e Y).deriv⟩
theorem IsLocallySmooth.ld (h : IsLocallySmooth L f) (Y) : IsLocallySmooth L (LeftDerivative₂ L Y f) := fun x =>
  let ⟨F, a, b⟩ := h x
  ⟨fun M => fderiv ℝ F M (Y.1 * M), (a.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply (contDiff_const.mul contDiff_id),
    b.eventually_nhds.mono fun _ e => (hdL a e Y).deriv⟩
theorem IsLocallySmooth.comp2 (h : IsLocallySmooth L f) (h' : IsLocallySmooth L f') {Θ : E × E' → E''} (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) :
    IsLocallySmooth L fun x => Θ (f x, f' x) := fun x =>
  let ⟨F, a, b⟩ := h x
  let ⟨F', a', b'⟩ := h' x
  ⟨fun M => Θ (F M, F' M), hΘ.comp (a.prodMk a'), (b.and b').mono fun _ e => by simp only [e.1, e.2]⟩
theorem IsLocallySmooth.comp (h : IsLocallySmooth L f) {Θ : E → E'} (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) : IsLocallySmooth L fun x => Θ (f x) :=
  h.comp2 h (hΘ.comp contDiff_fst)
theorem IsLocallySmooth.const (e : E) : IsLocallySmooth L fun _ => e := fun _ => ⟨fun _ => e, contDiff_const, .of_forall fun _ => rfl⟩
theorem IsLocallySmooth.add {f' : G → E} (h : IsLocallySmooth L f) (h' : IsLocallySmooth L f') : IsLocallySmooth L fun x => f x + f' x :=
  h.comp2 h' (contDiff_fst.add contDiff_snd)
theorem IsLocallySmooth.sum {I : Type} (s : Finset I) {f : I → G → E} (h : ∀ i, IsLocallySmooth L (f i)) : IsLocallySmooth L fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsLocallySmooth.const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih
theorem IsLocallySmooth.right (h : IsLocallySmooth L f) (g : G) : IsLocallySmooth L fun x => f (x * g) := fun x =>
  let ⟨F, a, b⟩ := h (x * g)
  ⟨fun M => F (M * L.r g), a.comp (contDiff_id.mul contDiff_const),
    (((continuous_mul_const g).tendsto x).eventually b).mono fun _ e => e.trans (by rw [map_mul])⟩
theorem IsLocallySmooth.jet (h : IsLocallySmooth L f) : ∃ (D : A →L[ℝ] E) (B : A →L[ℝ] A →L[ℝ] E), (∀ u v, B u v = B v u) ∧
    (∀ Z, RightDerivative₂ L Z f 1 = D Z.1) ∧ ∀ Z Z', RightDerivative₂ L Z (RightDerivative₂ L Z' f) 1 = B Z.1 Z'.1 + D (Z.1 * Z'.1) := by
  obtain ⟨F, a, b⟩ := h 1
  have a' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := a.fderiv_right (m := (⊤ : ℕ∞)) le_rfl
  refine ⟨fderiv ℝ F 1, fderiv ℝ (fderiv ℝ F) 1, fun u v => ?_, fun Z => (hdR a b Z).deriv.trans (by simp), fun Z Z' => ?_⟩
  · exact (a.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; skip)) u v
  · have := (hdR (F := fun M => fderiv ℝ F M (M * Z'.1)) (a'.clm_apply (contDiff_id.mul contDiff_const))
      (b.eventually_nhds.mono fun _ e => (hdR a e Z').deriv) Z).deriv
    refine this.trans ?_
    erw [((a'.differentiable (by simp) _).hasFDerivAt.clm_apply ((hasFDerivAt_id _).mul_const' Z'.1)).fderiv]
    simp [add_comm]
theorem IsLocallySmooth.ext (h : IsLocallySmooth L f) (Q : Set G) {C : Set G} (hC : IsCompact C) (h0 : ∀ y ∈ Q, y ∉ C → f y = 0) :
    ∃ F : A → E, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ y ∈ Q, f y = F (L.r y) := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ A)
    (t := fun M => {z | ∀ y ∈ Q, L.r y = M → f y = z}) (fun M z hz z' hz' a b _ _ e y hy e' => by
      rw [← hz y hy e', ← hz' y hy e', ← add_smul, e, one_smul]) fun M => by
    by_cases hM : M ∈ L.r '' C
    · obtain ⟨x, -, rfl⟩ := hM
      obtain ⟨F, a, b⟩ := h x
      rw [L.emb.isInducing.nhds_eq_comap, eventually_comap] at b
      exact ⟨_, b, F, a.contMDiff.contMDiffOn, fun N hN y _ e => (hN y e).trans (by rw [e])⟩
    · exact ⟨_, (hC.image L.emb.continuous).isClosed.isOpen_compl.mem_nhds hM, fun _ => 0, contMDiffOn_const,
        fun N hN y hy e => h0 y hy fun hc => hN ⟨y, hc, e⟩⟩
  exact ⟨g, g.contMDiff.contDiff, fun y hy => hg _ y hy rfl⟩
theorem IsLocallySmooth.test {f : G → ℂ} (h : IsLocallySmooth L f) (hc : HasCompactSupport f) : ∃ a, L.Test a ∧ f = fun y => a (L.r y) := by
  obtain ⟨F, a, b⟩ := h.ext univ hc fun y _ => image_eq_zero_of_notMem_tsupport
  have : f = fun y => F (L.r y) := funext fun y => b y trivial
  exact ⟨F, ⟨a, this ▸ hc⟩, this⟩
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem integral_testDeriv_eq_zero {a} (ha : L.Test a) (X Y) : ∫ g, L.dv X Y a (L.r g) ∂μ = 0 := by
  have := der_int μ (ρ := (1 : G →* ℂ →L[ℂ] ℂ)) ⟨fun _ _ => rfl, fun _ => continuous_const⟩ ha X Y 1 0
  simp only [MonoidHom.one_apply, one_apply_eq_self, smul_eq_mul, mul_one, L.ex_zero, one_mul] at this
  refine this.unique ((hasDerivAt_const (0 : ℝ) (∫ g, a (L.r g) ∂μ)).congr_of_eventuallyEq (.of_forall fun t => ?_))
  exact (integral_mul_left_eq_self (fun g => a (L.r (g * L.ex Y t))) _).trans
    (integral_mul_right_eq_self (fun g => a (L.r g)) _)
theorem IsLocallySmooth.integral_rightDeriv_eq_zero {f : G → ℂ} (h : IsLocallySmooth L f) (hc : HasCompactSupport f) (Y) :
    Integrable (RightDerivative₂ L Y f) μ ∧ ∫ g, RightDerivative₂ L Y f g ∂μ = 0 := by
  obtain ⟨a, ha, rfl⟩ := h.test hc
  have : RightDerivative₂ L Y (fun y => a (L.r y)) = fun g => L.dv 0 Y a (L.r g) := funext fun g =>
    (hdR ha.1 (.of_forall fun _ => rfl) Y).deriv.trans (by simp [LG.dv])
  rw [this]
  exact ⟨(ha.dv 0 Y).cont.integrable_of_hasCompactSupport (ha.dv 0 Y).2, integral_testDeriv_eq_zero μ ha 0 Y⟩
theorem IsLocallySmooth.integral_leftDerivative_eq_zero {f : G → ℂ} (h : IsLocallySmooth L f) (hc : HasCompactSupport f) (Y) :
    Integrable (LeftDerivative₂ L Y f) μ ∧ ∫ g, LeftDerivative₂ L Y f g ∂μ = 0 := by
  obtain ⟨a, ha, rfl⟩ := h.test hc
  have : LeftDerivative₂ L Y (fun y => a (L.r y)) = fun g => L.dv Y 0 a (L.r g) := funext fun g =>
    (hdL ha.1 (.of_forall fun _ => rfl) Y).deriv.trans (by simp [LG.dv])
  rw [this]
  exact ⟨(ha.dv Y 0).cont.integrable_of_hasCompactSupport (ha.dv Y 0).2, integral_testDeriv_eq_zero μ ha Y 0⟩
theorem IsLocallySmooth.locallySmooth_gardingIntegral [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {a} (ha : L.Test a) {f : G → E} (hf : Continuous f) :
    IsLocallySmooth L fun y => ∫ g, a (L.r (g * y)) • f g ∂μ := fun x => by
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds x
  have hC := IsCompact.mul ha.2 n1.inv
  refine ⟨fun M => ∫ g in tsupport (fun g => a (L.r g)) * N⁻¹, (fun p : A × A × E => a (p.2.1 * p.1) • p.2.2) (M, (L.r g, f g)) ∂μ,
    contDiff_infty.2 fun n => EisensteinContinuation.M.contDiff_parametric_setIntegral μ hC (L.emb.continuous.prodMk hf) n _
      (fun p : A × A × E => a (p.2.1 * p.1) • p.2.2) (contDiff_infty.1 ?_ n),
    mem_of_superset n2 fun y hy => ?_⟩
  · exact (ha.1.comp (contDiff_snd.fst.mul contDiff_fst)).smul contDiff_snd.snd
  · simp only [mem_setOf, ← map_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport (f := fun g => a (L.r g)), zero_smul]
    exact fun e => hg ⟨_, e, y⁻¹, inv_mem_inv.2 hy, by simp⟩
theorem IsLocallySmooth.avg [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (h : IsLocallySmooth L f) {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] (ν : Measure X)
    [IsLocallyFiniteMeasure ν] {j : X → G} (hj : Continuous j) {c : X → ℂ} (hc : Continuous c) :
    IsLocallySmooth L fun y => ∫ k, c k • f (y * j k) ∂ν := fun x => by
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds x
  have hC := n1.mul (isCompact_range hj)
  obtain ⟨F, a, b⟩ := h.ext _ hC fun _ h h' => (h' h).elim
  refine ⟨fun M => ∫ k in univ, (fun p : A × A × ℂ => p.2.2 • F (p.1 * p.2.1)) (M, (L.r (j k), c k)) ∂ν,
    contDiff_infty.2 fun n => EisensteinContinuation.M.contDiff_parametric_setIntegral ν isCompact_univ ((L.emb.continuous.comp hj).prodMk hc) n _
      (fun p : A × A × ℂ => p.2.2 • F (p.1 * p.2.1))
      (contDiff_infty.1 ?_ n), mem_of_superset n2 fun y hy => ?_⟩
  · exact contDiff_snd.snd.smul (a.comp (contDiff_fst.mul contDiff_snd.fst))
  · simp only [mem_setOf, ← map_mul, Measure.restrict_univ]
    exact integral_congr_ae (.of_forall fun k => by dsimp only; rw [b _ ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩])
end UnitaryBaseChange.SmoothVectorEstimates
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
section ten
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def cT (B : A → A → E) : E := ∑ i, B (S.Y i) (S.Y i) - ∑ a, B (S.X a) (S.X a)
def adL (g : G) : A →L[ℝ] A := ContinuousLinearMap.mulLeftRight ℝ A (S.r g⁻¹) (S.r g)
theorem adL_apply (g u) : adL S g u = S.r g⁻¹ * u * S.r g := rfl
theorem orth_sum {I : Type} [Fintype I] [DecidableEq I] (a : Matrix I I ℝ) (h : aᵀ * a = 1) (y : I → A)
    (B : A →L[ℝ] A →L[ℝ] E) : ∑ j, B (∑ i, a i j • y i) (∑ i, a i j • y i) = ∑ i, B (y i) (y i) := by
  have h' : ∀ i l, ∑ j, a l j * a i j = if l = i then 1 else 0 := fun i l => by
    have e : a * aᵀ = 1 := mul_eq_one_comm.1 h
    simpa [mul_apply, one_apply] using congrFun (congrFun e l) i
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h']
theorem adY {k} (hk : k ∈ S.K) (j) : adL S k (S.Y j) = ∑ i, S.adp k⁻¹ i j • (S.Y i).1 := by
  rw [adL_apply, S.adjointNoncompactEq _ (inv_mem hk), mul_assoc, S.toLG.rr, mul_one]
theorem cT_adL_invariant {k} (hk : k ∈ S.K) (B : A →L[ℝ] A →L[ℝ] E) : cT S (fun u v => B (adL S k u) (adL S k v)) = cT S fun u v => B u v := by
  have : ∀ j, adL S k (S.X j) = ∑ i, S.adk k⁻¹ i j • (S.X i).1 := fun j => by
    rw [adL_apply, S.adjointCompactEq _ (inv_mem hk), mul_assoc, S.toLG.rr, mul_one]
  simp only [cT, adY S hk, this, orth_sum _ (S.adjointP_orthogonal _ (inv_mem hk)), orth_sum _ (S.adjointK_orthogonal _ (inv_mem hk))]
theorem ad_d (Z u t) : HasDerivAt (fun t => adL S (S.ex Z t) u) (adL S (S.ex Z t) (u * Z.1 - Z.1 * u)) t := by
  simp only [adL_apply, ← S.toLG.ex_neg]
  refine (((S.toLG.ex_d (-Z) t).mul_const u).mul (S.toLG.ex_d Z t)).congr_deriv ?_
  rw [S.toLG.ex_c Z]; simp only [Submodule.coe_neg]; noncomm_ring
theorem hasDerivAt_cT_adL_ex (B : A →L[ℝ] A →L[ℝ] E) (Z t) : HasDerivAt (fun t => cT S fun u v => B (adL S (S.ex Z t) u) (adL S (S.ex Z t) v))
    (cT S fun u v => B.bilinearComp (adL S (S.ex Z t)) (adL S (S.ex Z t)) (u * Z.1 - Z.1 * u) v +
      B.bilinearComp (adL S (S.ex Z t)) (adL S (S.ex Z t)) u (v * Z.1 - Z.1 * v)) t := by
  have : ∀ u, HasDerivAt (fun t => B (adL S (S.ex Z t) u) (adL S (S.ex Z t) u)) _ t := fun u =>
    (B.hasFDerivAt.comp_hasDerivAt t (ad_d S Z u t)).clm_apply (ad_d S Z u t)
  exact (HasDerivAt.fun_sum fun i _ => this _).fun_sub (HasDerivAt.fun_sum fun i _ => this _)
theorem cT_commutator_eq_zero (B : A →L[ℝ] A →L[ℝ] E) (Z : S.g) :
    (cT S fun u v => B (u * Z.1 - Z.1 * u) v + B u (v * Z.1 - Z.1 * v)) = 0 := by
  let φ : A →ₗ[ℝ] E :=
    { toFun := fun Z => cT S fun u v => B (u * Z - Z * u) v + B u (v * Z - Z * v)
      map_add' := fun a b => by simp only [cT, mul_add, add_mul, map_sub, map_add, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
      map_smul' := fun a b => by simp [cT, smul_sub, Finset.smul_sum] }
  have hX : ∀ a, φ (S.X a) = 0 := fun a => by
    have := hasDerivAt_cT_adL_ex S B (S.X a) 0
    simp only [cT_adL_invariant S (S.exK _ _)] at this
    simpa [S.toLG.ex_zero, adL_apply, φ] using this.unique (hasDerivAt_const _ _)
  have hY : ∀ j, φ (S.Y j) = 0 := fun j => by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, cT, S.brXY, S.brYY, map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, Finset.sum_add_distrib]
    rw [Finset.sum_comm, add_comm, Finset.sum_comm, sub_self]
  obtain ⟨y, x, e⟩ := S.span Z Z.2
  show φ Z = 0
  rw [e]; simp [hX, hY]
theorem cT_adL_invariant₂ (g : G) (B : A →L[ℝ] A →L[ℝ] E) : cT S (fun u v => B (adL S g u) (adL S g v)) = cT S fun u v => B u v := by
  induction S.genG g using Subgroup.closure_induction generalizing B with
  | mem x hx =>
    obtain ⟨Z, t, rfl⟩ := hx
    have := is_const_of_deriv_eq_zero (fun t => (hasDerivAt_cT_adL_ex S B Z t).differentiableAt)
      (fun t => (hasDerivAt_cT_adL_ex S B Z t).deriv.trans (cT_commutator_eq_zero S _ Z)) t 0
    simpa [S.toLG.ex_zero, adL_apply] using this
  | one => simp [adL_apply]
  | mul x y _ _ hx hy =>
    have := (hx (B.bilinearComp (adL S y) (adL S y))).trans (hy B)
    simpa [adL_apply, mul_assoc] using this
  | inv x _ hx =>
    have := hx (B.bilinearComp (adL S x⁻¹) (adL S x⁻¹))
    simp only [ContinuousLinearMap.bilinearComp_apply] at this
    rw [← this]
    simp only [adL_apply, inv_inv, ← mul_assoc, S.toLG.rr', one_mul]
    simp only [mul_assoc, S.toLG.rr', mul_one]
end ten
variable (π : UnitaryContinuousRep G)
def SmoothVectors₄ : Submodule ℂ π.E where
  carrier := {v | IsLocallySmooth S.toLG fun y => π.ρ y v}
  zero_mem' := by simpa using IsLocallySmooth.const (L := S.toLG) (0 : π.E)
  add_mem' {a b} h h' := by simpa using IsLocallySmooth.add (L := S.toLG) h h'
  smul_mem' c v h := by simpa using IsLocallySmooth.comp (L := S.toLG) h (Θ := fun z => c • z) (contDiff_id.const_smul c)
variable {S π} {u v : π.E}
theorem cL {f : ℝ → π.E} {z t} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (T : π.E →L[ℂ] F)
    (h : HasDerivAt f z t) : HasDerivAt (fun t => T (f t)) (T z) t :=
  (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
theorem hD0 (h : v ∈ SmoothVectors₄ S π) (Z) : HasDerivAt (fun t => π.ρ (S.ex Z t) v) (S.DL π Z v) 0 := by
  have := IsLocallySmooth.hR (L := S.toLG) h Z 1
  simp only [one_mul] at this
  exact this.differentiableAt.hasDerivAt
theorem hD (h : v ∈ SmoothVectors₄ S π) (Z y) : HasDerivAt (fun t => π.ρ (y * S.ex Z t) v) (π.ρ y (S.DL π Z v)) 0 := by
  simp only [π.mul]; exact cL (π.L y) (hD0 h Z)
theorem rightDerivative_orbit_eq (h : v ∈ SmoothVectors₄ S π) (Z) : RightDerivative₂ S.toLG Z (fun y => π.ρ y v) = fun y => π.ρ y (S.DL π Z v) :=
  funext fun y => (hD h Z y).deriv
theorem DL_mem_smooth (h : v ∈ SmoothVectors₄ S π) (Z) : S.DL π Z v ∈ SmoothVectors₄ S π := by
  have := IsLocallySmooth.rd (L := S.toLG) h Z
  rwa [rightDerivative_orbit_eq h] at this
theorem rho_mem (h : v ∈ SmoothVectors₄ S π) (g) : π.ρ g v ∈ SmoothVectors₄ S π := by
  show IsLocallySmooth _ _
  simpa only [π.mul] using IsLocallySmooth.right (L := S.toLG) h g
variable (S π) in
def D (Z : S.g) : Module.End ℂ (SmoothVectors₄ S π) where
  toFun v := ⟨S.DL π Z v, DL_mem_smooth v.2 Z⟩
  map_add' a b := Subtype.ext ((hD0 (a + b).2 Z).unique (by simpa using (hD0 a.2 Z).fun_add (hD0 b.2 Z)))
  map_smul' c a := Subtype.ext ((hD0 (c • a).2 Z).unique (by simpa using (hD0 a.2 Z).fun_const_smul c))
theorem D_coe (Z) (v : SmoothVectors₄ S π) : (D S π Z v).1 = S.DL π Z v := rfl
theorem jet (h : v ∈ SmoothVectors₄ S π) : ∃ (D : A →L[ℝ] π.E) (B : A →L[ℝ] A →L[ℝ] π.E), (∀ u v, B u v = B v u) ∧
    (∀ Z, S.DL π Z v = D Z.1) ∧ ∀ Z Z', S.DL π Z (S.DL π Z' v) = B Z.1 Z'.1 + D (Z.1 * Z'.1) := by
  simpa only [rightDerivative_orbit_eq h, rightDerivative_orbit_eq (DL_mem_smooth h _), π.one] using IsLocallySmooth.jet (L := S.toLG) h
theorem inner_DL_eq_neg_inner (h : u ∈ SmoothVectors₄ S π) {Z z} (hv : HasDerivAt (fun t => π.ρ (S.ex Z t) v) z 0) :
    ⟪S.DL π Z u, v⟫_ℂ = -⟪u, z⟫_ℂ := by
  have := (hD0 h Z).inner ℂ hv
  simp only [LinearIsometryEquiv.inner_map_map, S.toLG.ex_zero, π.one] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact this.unique (hasDerivAt_const _ _)
theorem skew (Z) (u v : SmoothVectors₄ S π) : ⟪D S π Z u, v⟫_ℂ = -⟪u, D S π Z v⟫_ℂ := inner_DL_eq_neg_inner u.2 (hD0 v.2 Z)
theorem DL_rho_eq_rho_DL_Ad (h : v ∈ SmoothVectors₄ S π) (Z g) : S.DL π Z (π.ρ g v) = π.ρ g (S.DL π (S.Ad g Z) v) := by
  obtain ⟨F, a, b⟩ := h g
  have h1 := hdL (L := S.toLG) a b Z
  simp only [π.mul] at h1
  rw [(hD0 (rho_mem h g) Z).unique h1, (hD h _ g).unique (hdR (L := S.toLG) a b _)]
  simp [LG.Ad, ← mul_assoc, S.toLG.rr']
theorem D_Y_commutator : ∀ i j, D S π (S.Y i) * D S π (S.Y j) - D S π (S.Y j) * D S π (S.Y i) =
    ∑ a, (S.c a i j : ℂ) • D S π (S.X a) := fun i j => LinearMap.ext fun v => Subtype.ext (by
  obtain ⟨D', B, h1, h2, h3⟩ := jet v.2
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, D_coe, LinearMap.sum_apply,
    LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, h3]
  rw [h1 (S.Y j), add_sub_add_left_eq_sub, ← map_sub, S.brYY]
  simp [h2])
variable (S π) in
def CasimirOnSmoothVectors : Module.End ℂ (SmoothVectors₄ S π) := ∑ i, D S π (S.Y i) * D S π (S.Y i) - ∑ a, D S π (S.X a) * D S π (S.X a)
theorem Cas_coe (v : SmoothVectors₄ S π) : (CasimirOnSmoothVectors S π v).1 =
    ∑ i, S.DL π (S.Y i) (S.DL π (S.Y i) v) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) v) := by
  simp [CasimirOnSmoothVectors, D_coe]
theorem Cas_sym (u v : SmoothVectors₄ S π) : ⟪CasimirOnSmoothVectors S π u, v⟫_ℂ = ⟪u, CasimirOnSmoothVectors S π v⟫_ℂ := by
  simp only [CasimirOnSmoothVectors, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, inner_sub_left, inner_sub_right,
    sum_inner, inner_sum, skew, neg_neg]
theorem Cas_rho (v : SmoothVectors₄ S π) (g) : (CasimirOnSmoothVectors S π ⟨π.ρ g v, rho_mem v.2 g⟩).1 = π.ρ g (CasimirOnSmoothVectors S π v) := by
  obtain ⟨D', B, -, -, h3⟩ := jet v.2
  have := cT_adL_invariant₂ S g (B + (ContinuousLinearMap.compL ℝ A A π.E D').comp (ContinuousLinearMap.mul ℝ A))
  simp only [Cas_coe, DL_rho_eq_rho_DL_Ad v.2, DL_rho_eq_rho_DL_Ad (DL_mem_smooth v.2 _), ← map_sum, ← map_sub, h3]
  congr 1
end UnitaryBaseChange.SmoothVectorEstimates
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
section ten
variable {J E : Type} [Fintype J] [DecidableEq J] [AddCommGroup E] [Module ℂ E] (B B' : Matrix J J ℂ) (M M' : E →ₗ[ℂ] E)
theorem matrixTensorOperator_apply (c p) : matrixTensorOperator B M c p = ∑ q, B p q • M (c q) := rfl
theorem matrixTensorOperator_mul₂ : matrixTensorOperator B M * matrixTensorOperator B' M' = matrixTensorOperator (B * B') (M * M') := LinearMap.ext fun c => funext fun p => by
  simp only [Module.End.mul_apply, matrixTensorOperator_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
theorem matrixTensorOperator_mul_apply (c) : matrixTensorOperator B M (matrixTensorOperator B' M' c) = matrixTensorOperator (B * B') (M * M') c := by rw [← matrixTensorOperator_mul₂]; rfl
theorem matrixTensorOperator_one_apply (c p) : matrixTensorOperator (1 : Matrix J J ℂ) M c p = M (c p) := by simp [matrixTensorOperator_apply, one_apply]
theorem matrixTensorOperator_one₂ : matrixTensorOperator (1 : Matrix J J ℂ) (1 : E →ₗ[ℂ] E) = 1 := LinearMap.ext fun c => funext fun p => matrixTensorOperator_one_apply _ c p
def matrixTensorBilinear : Matrix J J ℂ →ₗ[ℂ] (E →ₗ[ℂ] E) →ₗ[ℂ] Module.End ℂ (J → E) := LinearMap.mk₂ ℂ matrixTensorOperator
  (fun _ _ _ => LinearMap.ext fun c => funext fun p => by simp [matrixTensorOperator_apply, add_smul, Finset.sum_add_distrib])
  (fun _ _ _ => LinearMap.ext fun c => funext fun p => by simp [matrixTensorOperator_apply, Finset.smul_sum, smul_smul])
  (fun _ _ _ => LinearMap.ext fun c => funext fun p => by simp [matrixTensorOperator_apply, Finset.sum_add_distrib])
  (fun z _ _ => LinearMap.ext fun c => funext fun p => by simp [matrixTensorOperator_apply, Finset.smul_sum, smul_comm z])
theorem tenC_eq_tenB : matrixTensorOperator B M = matrixTensorBilinear B M := rfl
end ten
section ip
variable {J E : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def ip : (J → E) →ₗ⋆[ℂ] (J → E) →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ _ (fun x y => ∑ p, ⟪x p, y p⟫_ℂ)
  (fun _ _ _ => by simp [inner_add_left, Finset.sum_add_distrib]) (fun _ _ _ => by simp only [Pi.smul_apply, inner_smul_left, Finset.mul_sum, smul_eq_mul])
  (fun _ _ _ => by simp [inner_add_right, Finset.sum_add_distrib]) (fun _ _ _ => by simp [inner_smul_right, Finset.mul_sum])
theorem ip_eq_sum_inner (x y : J → E) : ip x y = ∑ p, ⟪x p, y p⟫_ℂ := rfl
theorem ip_self_eq_sum_norm_sq (x : J → E) : ip x x = ((∑ p, ‖x p‖ ^ 2 : ℝ) : ℂ) := by simp [ip_eq_sum_inner, inner_self_eq_norm_sq_to_K]
theorem eq_zero_of_ip_self_eq_zero {x : J → E} (h : ip x x = 0) : x = 0 := funext fun p => by
  rw [ip_self_eq_sum_norm_sq, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h
  simpa using h p (Finset.mem_univ _)
theorem ip_conj_symm₂ (x y : J → E) : ip y x = starRingEnd ℂ (ip x y) := by simp [ip_eq_sum_inner]
theorem ip_tenC_adjoint (B : Matrix J J ℂ) {M M' : E →ₗ[ℂ] E} (h : ∀ u v, ⟪u, M v⟫_ℂ = ⟪M' u, v⟫_ℂ) (x y : J → E) :
    ip x (matrixTensorOperator B M y) = ip (matrixTensorOperator Bᴴ M' x) y := by
  simp only [ip_eq_sum_inner, matrixTensorOperator_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right, h, conjTranspose_apply]
  rw [Finset.sum_comm]; simp
theorem norm_matrixTensorOperator_le (B : Matrix J J ℂ) {M : E →ₗ[ℂ] E} (h : ∀ v, ‖M v‖ = ‖v‖) (x : J → E) :
    ‖matrixTensorOperator B M x‖ ≤ (∑ p, ∑ q, ‖B p q‖) * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => ?_).trans ((Finset.sum_mul _ _ ‖x‖).ge.trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun p => ∑ q, ‖B p q‖) (fun _ _ => by positivity)
      (Finset.mem_univ p)) (norm_nonneg _))))
  rw [norm_smul, h]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x q) (norm_nonneg _)
theorem int_mem [CompleteSpace E] {X : Type} [MeasurableSpace X] {ν : Measure X} {W : Submodule ℂ E}
    (hW : IsClosed (W : Set E)) {f : X → E} (hf : Integrable f ν) (h : ∀ x, f x ∈ W) : ∫ x, f x ∂ν ∈ W := by
  have := hW.completeSpace_coe
  rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro u hu
  rw [← integral_inner hf]; simp [Submodule.inner_left_of_mem_orthogonal (h _) hu]
end ip
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable (S π) in
def gardingVector (a : A → ℂ) (v : π.E) : π.E := ∫ g, a (S.r g) • π.ρ g⁻¹ v ∂μ
theorem integrable_garding_integrand {a} (ha : S.Test a) (v) : Integrable (fun g => a (S.r g) • π.ρ g⁻¹ v) μ :=
  int_t μ ha ((π.cont v).comp continuous_inv)
theorem garding_mem_smooth {a} (ha : S.Test a) (v) : gardingVector S π μ a v ∈ SmoothVectors₄ S π := by
  have : (fun y => π.ρ y (gardingVector S π μ a v)) = fun y => ∫ g, a (S.r (g * y)) • π.ρ g⁻¹ v ∂μ := funext fun y => by
    rw [gardingVector, ← π.L_apply, ← (π.L y).integral_comp_comm (integrable_garding_integrand μ ha v), ← integral_mul_right_eq_self _ y]
    simp [UnitaryContinuousRep.L_apply, ← π.mul]
  show IsLocallySmooth _ _
  rw [this]; exact IsLocallySmooth.locallySmooth_gardingIntegral μ ha ((π.cont v).comp continuous_inv)
variable (S) in
theorem exists_test_norm_garding_sub_le {I : Type} [Finite I] (v : I → π.E) {ε : ℝ} (h : 0 < ε) :
    ∃ a, S.Test a ∧ ∀ i, ‖gardingVector S π μ a (v i) - v i‖ ≤ ε := by
  simpa only [inv_one, π.one, gardingVector] using approx' S.toLG μ (f := fun i g => π.ρ g⁻¹ (v i))
    (fun i => (π.cont _).comp continuous_inv) h
variable (S) in
include μ in
theorem mem_closure_smooth_vectors {W} (hW : π.IsClosedInvariant W) {v} (hv : v ∈ W) : v ∈ closure {u | u ∈ W ∧ u ∈ SmoothVectors₄ S π} :=
  Metric.mem_closure_iff.2 fun ε h => by
    obtain ⟨a, a1, a2⟩ := exists_test_norm_garding_sub_le S μ (fun _ : Unit => v) (half_pos h)
    exact ⟨_, ⟨int_mem hW.1 (integrable_garding_integrand μ a1 v) fun g => W.smul_mem _ (hW.2 _ _ hv), garding_mem_smooth μ a1 v⟩, by
      rw [dist_comm, dist_eq_norm]; exact (a2 ()).trans_lt (half_lt_self h)⟩
variable (S) in
theorem ex_lam : ∃ l : A →L[ℝ] ι → ℝ, ∀ i, l (S.Y i) = Pi.single i 1 := by
  have h := ((S.actionSmooth 1 0 S.U_zero).differentiableAt (by simp)).hasFDerivAt
  refine ⟨(fderiv ℝ (fun p : A × (ι → ℝ) => S.act p.1 p.2) (S.r 1, 0)).comp (.inl ℝ _ _), fun i => ?_⟩
  have := h.comp_hasDerivAt_of_eq 0 ((S.toLG.ex_d (S.Y i) 0).prodMk (hasDerivAt_const _ 0)) (by rw [S.toLG.ex_zero])
  simpa [S.toLG.ex_zero] using this.unique (S.act_Y i)
theorem adp_one_mul_hasDerivAt : ContinuousOn S.adp S.K ∧ S.adp 1 = 1 ∧ (∀ k ∈ S.K, ∀ k' ∈ S.K, S.adp (k * k') = S.adp k * S.adp k') ∧
    ∀ a i j, HasDerivAt (fun t => S.adp (S.ex (S.X a) t) i j) (S.c a i j) 0 := by
  obtain ⟨l, hl⟩ := ex_lam S
  have e0 : ∀ (y : ι → ℝ) i, l (∑ i, y i • (S.Y i).1) i = y i := fun y i => by simp [hl, Pi.single_apply]
  have e : ∀ k ∈ S.K, ∀ i j, S.adp k i j = l (adL S k⁻¹ (S.Y j)) i := fun k hk i j => by
    rw [adY S (inv_mem hk), inv_inv, e0]
  refine ⟨ContinuousOn.congr (f := fun k => of fun i j => l (adL S k⁻¹ (S.Y j)) i) (Continuous.continuousOn ?_)
    fun k hk => Matrix.ext (e k hk), Matrix.ext fun i j => ?_, fun k hk k' hk' => Matrix.ext fun i j => ?_, fun a i j => ?_⟩
  · have := S.emb.continuous
    refine continuous_matrix fun i j => ?_
    simp only [of_apply, adL_apply]; fun_prop
  · simp [e 1 (one_mem _), adL_apply, hl, Pi.single_apply, one_apply]
  · rw [e _ (mul_mem hk hk'), show adL S (k * k')⁻¹ (S.Y j) = adL S k⁻¹ (adL S k'⁻¹ (S.Y j)) by
      simp [adL_apply, mul_assoc], adY S (inv_mem hk')]
    simp [mul_apply, e k hk, mul_comm]
  · simp only [e _ (S.exK _ _), ← S.toLG.ex_neg]
    have := hasDerivAt_pi.1 (l.hasFDerivAt.comp_hasDerivAt 0 (ad_d S (-S.X a) (S.Y j) 0)) i
    refine this.congr_deriv ?_
    rw [← e0 (fun i => S.c a i j) i, ← S.brXY]
    simp only [adL_apply, S.toLG.ex_zero, inv_one, map_one, one_mul, mul_one, Submodule.coe_neg]
    noncomm_ring
theorem adjointMatrix_inv_of_mem {k} (hk : k ∈ S.K) : S.adp k⁻¹ = (S.adp k)ᵀ := by
  have := adp_one_mul_hasDerivAt.2.2.1 _ hk _ (inv_mem hk)
  rw [mul_inv_cancel, adp_one_mul_hasDerivAt.2.1] at this
  rw [← one_mul (S.adp k⁻¹), ← S.adjointP_orthogonal k hk, mul_assoc, ← this, mul_one]
theorem RD_eq_sum_adp_LD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (h : IsLocallySmooth S.toLG f) {k} (hk : k ∈ S.K) (j) :
    RightDerivative₂ S.toLG (S.Y j) f k = ∑ i, S.adp k i j • LeftDerivative₂ S.toLG (S.Y i) f k := by
  obtain ⟨F, a, b⟩ := h k
  simp only [RightDerivative₂, LeftDerivative₂, (hdR a b _).deriv, (hdL a b _).deriv, S.adjointNoncompactEq k hk, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul]
theorem rho_D {v} (h : v ∈ SmoothVectors₄ S π) {k} (hk : k ∈ S.K) (j) :
    π.ρ k (S.DL π (S.Y j) v) = ∑ i, (S.adp k i j : ℂ) • S.DL π (S.Y i) (π.ρ k v) := by
  have := RD_eq_sum_adp_LD h hk j
  simpa only [rightDerivative_orbit_eq h, LeftDerivative₂, π.mul, Complex.coe_smul, Sym.DL] using this
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem W_R (Z y a b) : HasDerivAt (fun t => w.W (y * S.ex Z t) a b) ((w.W y * w.dW Z) a b) 0 := by
  simp only [map_mul, mul_apply]; exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient Z c b).const_mul _
theorem W_L (Z y a b) : HasDerivAt (fun t => w.W (S.ex Z t * y) a b) ((w.dW Z * w.W y) a b) 0 := by
  simp only [map_mul, mul_apply]; exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient Z a c).mul_const _
theorem W_K {k} (hk : k ∈ S.K) (j) : w.W k * w.dW (S.Y j) = ∑ i, (S.adp k i j : ℂ) • (w.dW (S.Y i) * w.W k) :=
  Matrix.ext fun a b => by
    simpa only [RightDerivative₂, LeftDerivative₂, (W_R w _ _ _ _).deriv, (W_L w _ _ _ _).deriv, Matrix.sum_apply, Matrix.smul_apply,
      Complex.coe_smul] using RD_eq_sum_adp_LD (w.sm a b) hk j
theorem dW_Y_commutator (i j) : w.dW (S.Y i) * w.dW (S.Y j) - w.dW (S.Y j) * w.dW (S.Y i) =
    ∑ a, (S.c a i j : ℂ) • w.dW (S.X a) := Matrix.ext fun a b => by
  obtain ⟨D', B, h1, h2, h3⟩ := IsLocallySmooth.jet (w.sm a b)
  have e : ∀ Z, RightDerivative₂ S.toLG Z (fun y => w.W y a b) = fun y => (w.W y * w.dW Z) a b := fun Z =>
    funext fun y => (W_R w _ _ _ _).deriv
  have e' : ∀ Z Z', RightDerivative₂ S.toLG Z (fun y => (w.W y * w.dW Z') a b) 1 = (w.dW Z * w.dW Z') a b := fun Z Z' => by
    simp only [RightDerivative₂, mul_apply, one_mul]
    exact (HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient Z a c).mul_const _).deriv
  simp only [e, e', map_one, one_mul] at h2 h3
  rw [Matrix.sub_apply, h3, h3, h1 (S.Y j), add_sub_add_left_eq_sub, ← map_sub, S.brYY]
  simp [Matrix.sum_apply, h2]
theorem ss : S.s * S.s = 1 := by rcases S.hs with h | h <;> simp [h]
theorem W_I (i) : w.dW (S.Y i) * w.I = (S.s : ℂ) • (w.I * w.dW (S.Y i)) := Matrix.ext fun a b => by
  have h1 : HasDerivAt (fun t => (w.W (S.ex (S.Y i) t) * w.I) a b) ((w.dW (S.Y i) * w.I) a b) 0 := by
    simp only [mul_apply]; exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient _ a c).mul_const _
  have h2 : HasDerivAt (fun t => (w.I * w.W (S.ex (S.Y i) t)) a b) ((w.I * w.dW (S.Y i)) a b) 0 := by
    simp only [mul_apply]; exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient _ c b).const_mul _
  have h3 := h2.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_mul S.s) (by simp)
  simp only [Function.comp_def, w.I_eq, S.θY, id, ← mul_assoc, ss, one_mul] at h3
  simpa using h1.unique h3
theorem W_inv {k} (hk : k ∈ S.K) : (w.W k)ᴴ = w.W k⁻¹ := by
  rw [← mul_one (w.W k)ᴴ, ← map_one w.W, ← mul_inv_cancel k, map_mul, ← mul_assoc, w.unit k hk, one_mul]
theorem M_D {M : π.E →L[ℂ] π.E} (hM : ∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) {v} (h : v ∈ SmoothVectors₄ S π) (i) :
    HasDerivAt (fun t => π.ρ (S.ex (S.Y i) t) (M v)) ((S.s : ℂ) • M (S.DL π (S.Y i) v)) 0 := by
  have h3 := (cL M (hD0 h (S.Y i))).scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_mul S.s) (by simp)
  simpa only [Function.comp_def, hM, S.θY, id, ← mul_assoc, ss, one_mul, mul_one, Complex.coe_smul] using h3
end UnitaryBaseChange.SmoothVectorEstimates
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
theorem kuga_ring {R ι κ : Type} [Ring R] [Algebra ℂ R] [Fintype ι] [DecidableEq ι] [Fintype κ] (e f a b : ι → R) (u : κ → R)
    (c : κ → ι → ι → ℂ) (h1 : ∀ i j, a i * f j = f j * a i) (h2 : ∀ i j, b j * e i = e i * b j)
    (h3 : ∀ i j, e i * f j + f j * e i = if i = j then 1 else 0) (h4 : ∀ i j, a i * b j - b j * a i = ∑ x, c x i j • u x)
    (h5 : ∀ x i j, e i * f j * u x = u x * (e i * f j)) :
    (∑ i, e i * a i) * (∑ j, f j * b j) + (∑ j, f j * b j) * (∑ i, e i * a i) =
      ∑ i, b i * a i + ∑ x, u x * ∑ i, ∑ j, c x i j • (e i * f j) := by
  have t : ∀ i j, e i * a i * (f j * b j) + f j * b j * (e i * a i) =
      (if i = j then 1 else 0) * (b j * a i) + ∑ x, u x * c x i j • (e i * f j) := fun i j => by
    simp only [mul_smul_comm, ← h5]
    simp only [← mul_smul_comm, ← Finset.mul_sum, ← h4, ← h3]
    rw [mul_assoc, ← mul_assoc (a i), h1, mul_assoc (f j) (b j), ← mul_assoc (b j), h2]; noncomm_ring
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i => f j * b j * (e i * a i))]
  simp only [← Finset.sum_add_distrib, t]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp
  · exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem eqv_ring {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι] [DecidableEq ι] (e q : ι → R) (r : R) (a : Matrix ι ι ℝ)
    (h : aᵀ * a = 1) (h1 : ∀ j, r * e j = (∑ i, (a i j : ℂ) • e i) * r) (h2 : ∀ j, r * q j = (∑ i, (a i j : ℂ) • q i) * r) :
    r * ∑ j, e j * q j = (∑ j, e j * q j) * r := by
  have h' : ∀ i l, ∑ j, (a l j : ℂ) * a i j = if l = i then 1 else 0 := fun i l => by
    have e : a * aᵀ = 1 := mul_eq_one_comm.1 h
    have := congrArg Complex.ofReal (congrFun (congrFun e l) i)
    simpa [mul_apply, one_apply, apply_ite] using this
  simp only [Finset.mul_sum, ← mul_assoc, h1]
  simp only [mul_assoc, h2]
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h']
section
variable {I δ : Type} [Fintype I] [DecidableEq I] [Fintype δ] [DecidableEq δ] (E : Type) [AddCommGroup E] [Module ℂ E]
variable (δ) in
def LeftKroneckerOperator : Matrix I I ℂ →ₗ[ℂ] Module.End ℂ (I × δ → E) where
  toFun B := matrixTensorOperator (B ⊗ₖ 1) 1
  map_add' _ _ := by simp [add_kronecker, tenC_eq_tenB]
  map_smul' _ _ := by simp [smul_kronecker, tenC_eq_tenB]
variable (I) in
def WW : Matrix δ δ ℂ →ₗ[ℂ] Module.End ℂ (I × δ → E) where
  toFun B := matrixTensorOperator (1 ⊗ₖ B) 1
  map_add' _ _ := by simp [kronecker_add, tenC_eq_tenB]
  map_smul' _ _ := by simp [kronecker_smul, tenC_eq_tenB]
variable (I δ) {E} in
def PP : Module.End ℂ E →ₗ[ℂ] Module.End ℂ (I × δ → E) := matrixTensorBilinear 1
variable {E} (B B' : Matrix I I ℂ) (C C' : Matrix δ δ ℂ) (M M' : Module.End ℂ E)
theorem leftKroneckerOperator_eq : LeftKroneckerOperator δ E B = matrixTensorOperator (B ⊗ₖ 1) 1 := rfl
theorem rightKroneckerOperator_eq : WW I E C = matrixTensorOperator (1 ⊗ₖ C) 1 := rfl
theorem PP_eq_matrixTensorOperator : PP I δ M = matrixTensorOperator 1 M := rfl
theorem PP_apply₂ (x p) : PP I δ M x p = M (x p) := matrixTensorOperator_one_apply _ _ _
theorem leftKroneckerOperator_mul : LeftKroneckerOperator δ E B * LeftKroneckerOperator δ E B' = LeftKroneckerOperator δ E (B * B') := by simp [leftKroneckerOperator_eq, matrixTensorOperator_mul₂, ← mul_kronecker_mul]
theorem rightKroneckerOperator_mul : WW I E C * WW I E C' = WW I E (C * C') := by simp [rightKroneckerOperator_eq, matrixTensorOperator_mul₂, ← mul_kronecker_mul]
theorem diagonalOperator_mul : PP I δ M * PP I δ M' = PP I δ (M * M') := by simp [PP_eq_matrixTensorOperator, matrixTensorOperator_mul₂]
theorem leftKroneckerOperator_one : LeftKroneckerOperator δ E (1 : Matrix I I ℂ) = 1 := by simp [leftKroneckerOperator_eq, matrixTensorOperator_one₂]
theorem WW_map_one₂ : WW I E (1 : Matrix δ δ ℂ) = 1 := by simp [rightKroneckerOperator_eq, matrixTensorOperator_one₂]
theorem diagonalOperator_one : PP I δ (1 : Module.End ℂ E) = 1 := matrixTensorOperator_one₂
theorem rightKroneckerOperator_comm_leftKroneckerOperator : WW I E C * LeftKroneckerOperator δ E B = LeftKroneckerOperator δ E B * WW I E C := by simp [leftKroneckerOperator_eq, rightKroneckerOperator_eq, matrixTensorOperator_mul₂, ← mul_kronecker_mul]
theorem diagonalOperator_comm_leftKronecker : PP I δ M * LeftKroneckerOperator δ E B = LeftKroneckerOperator δ E B * PP I δ M := by simp [leftKroneckerOperator_eq, PP_eq_matrixTensorOperator, matrixTensorOperator_mul₂]
theorem diagonalOperator_comm_rightKronecker : PP I δ M * WW I E C = WW I E C * PP I δ M := by simp [rightKroneckerOperator_eq, PP_eq_matrixTensorOperator, matrixTensorOperator_mul₂]
theorem tensorOperator_kronecker_eq_mul : matrixTensorOperator (B ⊗ₖ C) M = LeftKroneckerOperator δ E B * (WW I E C * PP I δ M) := by
  simp [leftKroneckerOperator_eq, rightKroneckerOperator_eq, PP_eq_matrixTensorOperator, matrixTensorOperator_mul₂, ← mul_kronecker_mul]
end
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
variable (S) in
def LC (k : G) : Matrix (Finset ι) (Finset ι) ℂ := (Lam (S.adp k)).map Complex.ofReal
theorem LC_eq_Lam_adp (k) : LC S k = Lam ((S.adp k).map Complex.ofReal) := Lam_map Complex.ofRealHom _
theorem LC_conjTranspose {k} (hk : k ∈ S.K) : (LC S k)ᴴ = LC S k⁻¹ := Matrix.ext fun P Q => by
  simp [LC, adjointMatrix_inv_of_mem hk, Lam_transpose]
theorem LC_mul {k k'} (hk : k ∈ S.K) (hk' : k' ∈ S.K) : LC S (k * k') = LC S k * LC S k' := by
  rw [LC, adp_one_mul_hasDerivAt.2.2.1 k hk k' hk', Lam_mul]; exact Matrix.map_mul (f := Complex.ofRealHom)
theorem LC_one : LC S 1 = 1 := by rw [LC, adp_one_mul_hasDerivAt.2.1, Lam_one]; exact Matrix.map_one _ rfl rfl
variable (π) in
def rE (g : G) : Module.End ℂ π.E := (π.ρ g).toLinearEquiv.toLinearMap
theorem rE_apply₂ (g v) : rE π g v = π.ρ g v := rfl
theorem rE_mul (g h) : rE π (g * h) = rE π g * rE π h := LinearMap.ext (π.mul g h)
theorem rE_one : rE π 1 = 1 := LinearMap.ext π.one
variable (S π) in
def smoothVectorAction (g : G) : Module.End ℂ (SmoothVectors₄ S π) := (rE π g).restrict fun _ h => rho_mem h g
theorem coe_rV (g) (v : SmoothVectors₄ S π) : (smoothVectorAction S π g v).1 = π.ρ g v := rfl
theorem mem_Co {x} : x ∈ w.RelativeLieCochains π ↔ ∀ k ∈ S.K, matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k) x = x := by
  simp only [Sym.CoefficientSystem.RelativeLieCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
def val {J : Type} : (J → SmoothVectors₄ S π) →ₗ[ℂ] (J → π.E) := (SmoothVectors₄ S π).subtype.compLeft J
theorem val_ap {J : Type} (x : J → SmoothVectors₄ S π) (p) : val x p = x p := rfl
theorem val_inj {J : Type} : Function.Injective (val : (J → SmoothVectors₄ S π) → _) := fun _ _ e =>
  funext fun p => Subtype.ext (congrFun e p)
theorem val_matrixTensorOperator {J : Type} [Fintype J] (B : Matrix J J ℂ) {M : Module.End ℂ π.E} {M' : Module.End ℂ (SmoothVectors₄ S π)}
    (h : ∀ v, (M' v).1 = M v) (x) : val (matrixTensorOperator B M' x) = matrixTensorOperator B M (val x) := funext fun p => by
  simp [val_ap, matrixTensorOperator, h]
variable (π) in
def SmoothInvariantCochains : Submodule ℂ (Finset ι × δ → SmoothVectors₄ S π) := (w.RelativeLieCochains π).comap val
variable (π) in
def SmoothCochainAction (k : G) : Module.End ℂ (Finset ι × δ → SmoothVectors₄ S π) := matrixTensorOperator (LC S k ⊗ₖ w.W k) (smoothVectorAction S π k)
theorem mem_Cs {x} : x ∈ SmoothInvariantCochains π w ↔ ∀ k ∈ S.K, SmoothCochainAction π w k x = x := by
  rw [SmoothInvariantCochains, Submodule.mem_comap, mem_Co]
  refine forall₂_congr fun k _ => ?_
  rw [← val_matrixTensorOperator (M' := smoothVectorAction S π k) _ fun _ => rfl]; exact val_inj.eq_iff
theorem ip_RV_eq_ip_RV_inv {k} (hk : k ∈ S.K) (x y) : ip x (SmoothCochainAction π w k y) = ip (SmoothCochainAction π w k⁻¹ x) y := by
  rw [SmoothCochainAction, ip_tenC_adjoint (M' := smoothVectorAction S π k⁻¹), conjTranspose_kronecker, LC_conjTranspose hk, W_inv w hk]; rfl
  intro u v
  have := π.adj k⁻¹ u v
  rw [inv_inv] at this; exact this.symm
variable (π)
def aa (Z : S.g) : Module.End ℂ (Finset ι × δ → SmoothVectors₄ S π) := PP _ _ (D S π Z) + WW _ _ (w.dW Z)
def bb (Z : S.g) : Module.End ℂ (Finset ι × δ → SmoothVectors₄ S π) := WW _ _ (w.dW Z) - PP _ _ (D S π Z)
def dd : Module.End ℂ (Finset ι × δ → SmoothVectors₄ S π) := ∑ i, LeftKroneckerOperator _ _ (eps ℂ i) * aa π w (S.Y i)
def ds : Module.End ℂ (Finset ι × δ → SmoothVectors₄ S π) := ∑ i, LeftKroneckerOperator _ _ (eps ℂ i)ᵀ * bb π w (S.Y i)
variable {π}
theorem eps_conjTranspose (i : ι) : (eps ℂ i)ᴴ = (eps ℂ i)ᵀ := Matrix.ext fun P Q => by
  simp only [conjTranspose_apply, transpose_apply, eps, of_apply]; split_ifs <;> simp
theorem ip_EE_eq_conjTranspose {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (B : Matrix (Finset ι) _ ℂ) (x y) :
    ip x (LeftKroneckerOperator δ E B y) = ip (LeftKroneckerOperator δ E Bᴴ x) y := by
  rw [leftKroneckerOperator_eq, ip_tenC_adjoint (M' := 1) _ fun _ _ => rfl, conjTranspose_kronecker, conjTranspose_one]; rfl
theorem ip_aa_eq_ip_bb (i x y) : ip x (aa π w (S.Y i) y) = ip (bb π w (S.Y i) x) y := by
  have : ip x (PP _ _ (D S π (S.Y i)) y) = -ip (PP _ _ (D S π (S.Y i)) x) y := by
    simp only [ip_eq_sum_inner, PP_apply₂, skew, Finset.sum_neg_distrib, neg_neg]
  rw [aa, bb, LinearMap.add_apply, map_add, this, rightKroneckerOperator_eq, ip_tenC_adjoint (M' := 1) _ fun _ _ => rfl, conjTranspose_kronecker,
    conjTranspose_one, w.herm]
  simp [sub_eq_neg_add]
theorem aE (Z B) : aa π w Z * LeftKroneckerOperator _ _ B = LeftKroneckerOperator _ _ B * aa π w Z := by rw [aa, add_mul, mul_add, diagonalOperator_comm_leftKronecker, rightKroneckerOperator_comm_leftKroneckerOperator]
theorem bE (Z B) : bb π w Z * LeftKroneckerOperator _ _ B = LeftKroneckerOperator _ _ B * bb π w Z := by rw [bb, sub_mul, mul_sub, diagonalOperator_comm_leftKronecker, rightKroneckerOperator_comm_leftKroneckerOperator]
theorem ip_dd_eq_ip_ds (x y) : ip x (dd π w y) = ip (ds π w x) y := by
  simp only [dd, ds, ← bE, LinearMap.sum_apply, map_sum, Module.End.mul_apply, ip_EE_eq_conjTranspose, ip_aa_eq_ip_bb, eps_conjTranspose]
theorem RV_mul_dd_comm {k} (hk : k ∈ S.K) : SmoothCochainAction π w k * dd π w = dd π w * SmoothCochainAction π w k := by
  refine eqv_ring _ _ _ _ (S.adjointP_orthogonal k hk) (fun j => ?_) fun j => ?_
  · rw [SmoothCochainAction, tensorOperator_kronecker_eq_mul, mul_assoc, mul_assoc, diagonalOperator_comm_leftKronecker, ← mul_assoc (WW _ _ _), rightKroneckerOperator_comm_leftKroneckerOperator, ← mul_assoc, ← mul_assoc, leftKroneckerOperator_mul, LC_eq_Lam_adp,
      Lam_eps, ← leftKroneckerOperator_mul]
    simp [mul_assoc]
  · have h1 : smoothVectorAction S π k * D S π (S.Y j) = (∑ i, (S.adp k i j : ℂ) • D S π (S.Y i)) * smoothVectorAction S π k :=
      LinearMap.ext fun v => Subtype.ext (by simpa [D_coe, coe_rV] using rho_D v.2 hk j)
    have h2 := W_K w hk j
    simp only [← smul_mul_assoc, ← Finset.sum_mul] at h2
    simp only [aa, smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum, mul_add, add_mul]
    simp only [SmoothCochainAction, PP_eq_matrixTensorOperator, rightKroneckerOperator_eq, matrixTensorOperator_mul₂, ← mul_kronecker_mul, mul_one, one_mul, h1, h2]
theorem dd_mem_smoothInvariantCochains {x} (hx : x ∈ SmoothInvariantCochains π w) : dd π w x ∈ SmoothInvariantCochains π w := (mem_Cs w).2 fun k hk => by
  rw [← Module.End.mul_apply, RV_mul_dd_comm w hk, Module.End.mul_apply, (mem_Cs w).1 hx k hk]
theorem eq_of_ip_sub_eq {J E : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x y : J → E}
    (h : ip x (x - y) = ip y (x - y)) : x = y := sub_eq_zero.1 (eq_zero_of_ip_self_eq_zero (by rw [map_sub ip, LinearMap.sub_apply, h, sub_self]))
theorem ds_mem_smoothInvariantCochains {x} (hx : x ∈ SmoothInvariantCochains π w) : ds π w x ∈ SmoothInvariantCochains π w := (mem_Cs w).2 fun k hk => eq_of_ip_sub_eq (by
  have := ip_RV_eq_ip_RV_inv (π := π) w (inv_mem hk)
  simp only [inv_inv] at this
  rw [← this, ← ip_dd_eq_ip_ds, ← Module.End.mul_apply, ← RV_mul_dd_comm w (inv_mem hk), Module.End.mul_apply, this, (mem_Cs w).1 hx k hk,
    ip_dd_eq_ip_ds])
theorem X_id {x} (hx : x ∈ SmoothInvariantCochains π w) (a) :
    LeftKroneckerOperator _ _ (dLam ((S.c a).map Complex.ofReal)) x = -aa π w (S.X a) x := by
  rw [eq_neg_iff_add_eq_zero]
  refine val_inj (funext fun p => ?_)
  have h0 : ∀ t, ∑ q, (LC S (S.ex (S.X a) t) p.1 q.1 * w.W (S.ex (S.X a) t) p.2 q.2) • π.ρ (S.ex (S.X a) t) (x q) = x p :=
    fun t => congrFun ((mem_Co w).1 hx _ (S.exK a t)) p
  have h1 : ∀ P Q, HasDerivAt (fun t => LC S (S.ex (S.X a) t) P Q) (dLam ((S.c a).map Complex.ofReal) P Q) 0 := fun P Q => by
    have := (hasDerivAt_Lam (fun t => S.adp (S.ex (S.X a) t)) (S.c a) 0 (fun i j => by
      simpa [S.toLG.ex_zero, adp_one_mul_hasDerivAt.2.1] using adp_one_mul_hasDerivAt.2.2.2 a i j) P Q).ofReal_comp
    refine this.congr_deriv ?_
    rw [S.toLG.ex_zero, adp_one_mul_hasDerivAt.2.1, Lam_one, mul_one]
    simp [dLam, Matrix.sum_apply, mul_apply, ← eps_map Complex.ofRealHom]
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => ((h1 p.1 q.1).fun_mul (w.hasDerivAtCoefficient (S.X a) p.2 q.2)).fun_smul (hD0 (x q).2 (S.X a))
  simp only [h0] at h2
  simp only [S.toLG.ex_zero, π.one] at h2
  refine Eq.trans ?_ (h2.unique (hasDerivAt_const _ _))
  simp only [S.toLG.ex_zero, LC_one, map_one, π.one, aa, LinearMap.add_apply, val_ap, leftKroneckerOperator_eq, rightKroneckerOperator_eq, PP_eq_matrixTensorOperator, matrixTensorOperator_apply,
    Pi.add_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, ← Finset.sum_add_distrib, add_smul,
    ← one_kronecker_one (m := Finset ι) (n := δ), kroneckerMap_apply, D_coe, Module.End.one_apply]
  exact Finset.sum_congr rfl fun _ _ => by abel
theorem kuga {c : ℝ} (hc : S.CasimirActsByScalar π c) {x} (hx : x ∈ SmoothInvariantCochains π w) :
    dd π w (ds π w x) + ds π w (dd π w x) = ((w.cas - c : ℝ) : ℂ) • x := by
  have ba : ∀ Z Z', bb π w Z * aa π w Z' = WW _ _ (w.dW Z * w.dW Z') - PP _ _ (D S π Z * D S π Z') +
      (WW _ _ (w.dW Z) * PP _ _ (D S π Z') - WW _ _ (w.dW Z') * PP _ _ (D S π Z)) := fun Z Z' => by
    simp only [aa, bb, mul_add, sub_mul, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul]; abel
  have := kuga_ring (fun i => LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i)) (fun i => LeftKroneckerOperator δ _ (eps ℂ i)ᵀ) (fun i => aa π w (S.Y i))
    (fun i => bb π w (S.Y i)) (fun a => bb π w (S.X a)) (fun a i j => S.c a i j) (fun _ _ => aE w _ _) (fun _ _ => bE w _ _)
    (fun i j => by rw [leftKroneckerOperator_mul, leftKroneckerOperator_mul, ← map_add, eps_iota]; split_ifs <;> simp [leftKroneckerOperator_one]) (fun i j => by
      simp only [bb, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← dW_Y_commutator, ← D_Y_commutator]
      simp only [aa, mul_add, sub_mul, add_mul, mul_sub, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul, map_sub]; abel)
    fun _ _ _ => by rw [leftKroneckerOperator_mul, bE]
  have e : ∀ a, ∑ i, ∑ j, (S.c a i j : ℂ) • (LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i) * LeftKroneckerOperator δ _ (eps ℂ j)ᵀ) =
      LeftKroneckerOperator _ _ (dLam ((S.c a).map Complex.ofReal)) := fun a => by simp only [dLam, leftKroneckerOperator_mul, map_sum, map_smul, map_apply]
  have h := congrArg (fun T => T x) (show dd π w * ds π w + ds π w * dd π w = _ from this)
  simp only [e, LinearMap.add_apply, LinearMap.sum_apply _ _ x, Module.End.mul_apply _ _ x, X_id w hx, map_neg] at h
  refine h.trans ?_
  have hC : CasimirOnSmoothVectors S π = (c : ℂ) • 1 := LinearMap.ext fun v => Subtype.ext ((Cas_coe v).trans (hc v v.2))
  have : ∑ i, bb π w (S.Y i) * aa π w (S.Y i) - ∑ a, bb π w (S.X a) * aa π w (S.X a) = ((w.cas - c : ℝ) : ℂ) • 1 := by
    simp only [ba, sub_self, add_zero, Finset.sum_sub_distrib, ← map_sum]
    rw [sub_sub_sub_comm, ← map_sub, ← map_sub, w.casimirEq, ← CasimirOnSmoothVectors, hC]
    simp only [map_smul, WW_map_one₂, diagonalOperator_one, Complex.ofReal_sub]
    exact (sub_smul _ _ _).symm
  simpa [sub_eq_add_neg] using congrArg (fun T => T x) this
end UnitaryBaseChange.SmoothVectorEstimates
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem tau_cont (p q) : Continuous fun k : S.K => (LC S k ⊗ₖ w.W k) p q :=
  (Complex.continuous_ofReal.comp ((contDiff_Lam p.1 q.1).continuous.comp
    (continuousOn_iff_continuous_restrict.1 (adp_one_mul_hasDerivAt (S := S)).1))).mul
    ((IsLocallySmooth.cont (w.sm p.2 q.2)).comp continuous_subtype_val)
include μ in
theorem Co_dense {x} (hx : x ∈ w.RelativeLieCochains π) : x ∈ closure ((SmoothInvariantCochains π w).map val : Set (Finset ι × δ → π.E)) := by
  have : CompactSpace S.K := isCompact_iff_compactSpace.1 S.cpt
  let ν : Measure S.K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let R : S.K → Module.End ℂ (Finset ι × δ → π.E) := fun k => matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k)
  have i0 : ∀ {f : S.K → π.E}, Continuous f → Integrable f ν := fun h =>
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c1 : ∀ v p q, Continuous fun k : S.K => (LC S k ⊗ₖ w.W k) p q • π.ρ k v := fun v p q =>
    (tau_cont w p q).smul ((π.cont v).comp continuous_subtype_val)
  have c2 : ∀ y p, Continuous fun k => R k y p := fun y p => continuous_finsetSum _ fun q _ => c1 _ p q
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun k : S.K => ∑ p, ∑ q, ‖(LC S k ⊗ₖ w.W k) p q‖)
    (continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => (tau_cont w p q).norm).continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 trivial)
  refine Metric.mem_closure_iff.2 fun ε h => ?_
  obtain ⟨a, a1, a2⟩ := exists_test_norm_garding_sub_le S μ x (ε := ε / 2 / (C + 1)) (by positivity)
  set y := fun p => gardingVector S π μ a (x p)
  have sm : ∀ p, ∫ k, R k y p ∂ν ∈ SmoothVectors₄ S π := fun p => by
    rw [show ∫ k, R k y p ∂ν = _ from integral_finsetSum _ fun q _ => i0 (c1 _ p q)]
    refine Submodule.sum_mem _ fun q _ => ?_
    have := IsLocallySmooth.avg (garding_mem_smooth (π := π) μ a1 (x q)) ν continuous_subtype_val (tau_cont w p q)
    show IsLocallySmooth _ _
    convert this using 2 with z
    refine ((π.L z).integral_comp_comm (i0 (c1 (y q) p q))).symm.trans ?_
    simp only [map_smul, π.L_apply, π.mul]; rfl
  refine ⟨_, ⟨fun p => ⟨_, sm p⟩, (mem_Co w).2 fun k hk => funext fun p => ?_, rfl⟩, ?_⟩
  · refine Eq.trans ?_ (integral_mul_left_eq_self (fun k => R k y p) (⟨k, hk⟩ : S.K))
    have : ∀ k', R (⟨k, hk⟩ * k') y p = ∑ q, (LC S k ⊗ₖ w.W k) p q • π.L k (R k' y q) := fun k' => by
      simp only [R, Subgroup.coe_mul, LC_mul hk k'.2, map_mul, mul_kronecker_mul, rE_mul, ← matrixTensorOperator_mul_apply]; rfl
    simp only [this]
    refine Eq.trans ?_ (integral_finsetSum _ fun q _ => i0 (((π.L k).continuous.comp (c2 y q)).fun_const_smul _)).symm
    simp only [integral_smul, Function.comp, (π.L k).integral_comp_comm (i0 (c2 y _))]; rfl
  · rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos h).le).2 fun p => ?_) (half_lt_self h)
    have : ∫ k, R k y p ∂ν - x p = ∫ k, R k (y - x) p ∂ν := by
      have : ∀ k, R k x = x := fun k => (mem_Co w).1 hx k k.2
      simp only [map_sub, Pi.sub_apply, this]
      rw [integral_sub (i0 (c2 _ _)) (integrable_const _)]; simp
    refine (congrArg norm this).trans_le ((norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun k => ?_)).trans (by simp))
    refine (norm_le_pi_norm _ p).trans ((norm_matrixTensorOperator_le _ (π.ρ k).norm_map _).trans ?_)
    have h1 := (le_abs_self _).trans (hC k trivial)
    have h2 : ‖y - x‖ ≤ ε / 2 / (C + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 a2
    calc _ ≤ (C + 1) * (ε / 2 / (C + 1)) := mul_le_mul (by linarith) h2 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
include μ in
theorem Co_eq [FiniteDimensional ℂ ((SmoothInvariantCochains π w).map val)] : (SmoothInvariantCochains π w).map val = w.RelativeLieCochains π :=
  le_antisymm (Submodule.map_comap_le _ _) fun x hx => by
    have := Co_dense w μ hx
    rwa [(Submodule.closed_of_finiteDimensional _).closure_eq] at this
theorem fd_of_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Submodule ℂ E) (T : E →L[ℂ] E)
    (hT : IsCompactOperator T) (h : ∀ x ∈ F, ‖T x - x‖ ≤ ‖x‖ / 2) : FiniteDimensional ℂ F := by
  by_contra hF
  obtain ⟨R, f, -, h1, h2⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℂ) hF
  obtain ⟨K, k1, k2⟩ := hT.image_closedBall_subset_compact (𝕜₁ := ℂ) R
  obtain ⟨z, -, φ, hφ, hz⟩ := k1.tendsto_subseq (x := fun n => T (f n)) fun n =>
    k2 ⟨_, mem_closedBall_zero_iff.2 (h1 n), rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hz.cauchySeq (1 / 2) (by norm_num)
  have a := hN (N + 1) (by omega)
  have b := h2 (hφ.injective.ne (show N + 1 ≠ N by omega))
  have c := h _ (f (φ (N + 1)) - f (φ N)).2
  rw [dist_eq_norm] at a
  have d := norm_sub_norm_le (f (φ (N + 1)) - f (φ N)).1 (T (f (φ (N + 1)) - f (φ N)).1)
  rw [norm_sub_rev] at c
  simp only [Function.comp, ← map_sub, ← Submodule.coe_sub, Submodule.coe_norm] at a b c d
  linarith
theorem sum_norm_sq_DL_Y_of_casimir_scalar {c : ℝ} (hc : S.CasimirActsByScalar π c) {v} (hv : v ∈ SmoothVectors₄ S π) :
    ∑ i, ‖S.DL π (S.Y i) v‖ ^ 2 = ∑ a, ‖S.DL π (S.X a) v‖ ^ 2 - c * ‖v‖ ^ 2 := by
  have e : ∀ Z, ⟪S.DL π Z (S.DL π Z v), v⟫_ℂ = -((‖S.DL π Z v‖ ^ 2 : ℝ) : ℂ) := fun Z => by
    rw [inner_DL_eq_neg_inner (DL_mem_smooth hv Z) (hD0 hv Z), inner_self_eq_norm_sq_to_K]; simp
  have := congrArg (fun z => (⟪z, v⟫_ℂ).re) (hc v hv)
  simp only [inner_sub_left, sum_inner, e, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.re_sum,
    Complex.neg_re, Complex.ofReal_re, Finset.sum_neg_distrib, Complex.conj_ofReal] at this
  rw [show ((c : ℂ) * (RCLike.ofReal ‖v‖ : ℂ) ^ 2).re = c * ‖v‖ ^ 2 by simp [pow_two]] at this
  linarith
theorem ex_near {v} (hv : v ∈ SmoothVectors₄ S π) (Z) : ‖π.ρ (S.ex Z 1) v - v‖ ≤ ‖S.DL π Z v‖ := by
  have d : ∀ t, HasDerivAt (fun t => π.ρ (S.ex Z t) v) (π.ρ (S.ex Z t) (S.DL π Z v)) t := fun t => by
    have := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hD hv Z (S.ex Z t))
    simpa only [← S.toLG.ex_add, add_sub_cancel] using this
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (d t).hasDerivWithinAt)
    fun t _ => ((π.ρ _).norm_map _).le
  simpa only [S.toLG.ex_zero, π.one] using this
theorem near_one {c : ℝ} (hc : S.CasimirActsByScalar π c) : ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ SmoothInvariantCochains π w, ∀ p, ‖π.ρ g (x p) - x p‖ ≤ ‖x‖ / 2 := by
  obtain ⟨C1, c0, h1⟩ : ∃ C, 0 ≤ C ∧ ∀ x ∈ SmoothInvariantCochains π w, ∀ p a, ‖S.DL π (S.X a) (x p)‖ ≤ C * ‖x‖ := by
    let N := fun a => -(dLam ((S.c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) + (1 : Matrix (Finset ι) _ ℂ) ⊗ₖ w.dW (S.X a))
    refine ⟨∑ a, ∑ p, ∑ q, ‖N a p q‖, by positivity, fun x hx p a => ?_⟩
    have : PP _ _ (D S π (S.X a)) x = matrixTensorOperator (N a) 1 x := by
      have := X_id w hx a
      simp only [N, tenC_eq_tenB, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply]
      rw [← tenC_eq_tenB, ← tenC_eq_tenB, ← leftKroneckerOperator_eq, this, aa, ← rightKroneckerOperator_eq]; simp
    rw [← D_coe, ← PP_apply₂, this]
    exact (norm_le_pi_norm _ p).trans ((norm_matrixTensorOperator_le _ (fun _ => rfl) x).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun a => ∑ p, ∑ q, ‖N a p q‖) (fun _ _ => by positivity) (Finset.mem_univ a)) (norm_nonneg _)))
  obtain ⟨C2, c2, h2⟩ : ∃ C, 0 ≤ C ∧ ∀ x ∈ SmoothInvariantCochains π w, ∀ p i, ‖S.DL π (S.Y i) (x p)‖ ≤ C * ‖x‖ := by
    refine ⟨√(Fintype.card κ * C1 ^ 2 + |c|), by positivity, fun x hx p i => ?_⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (Finset.single_le_sum (f := fun i => ‖S.DL π (S.Y i) (x p)‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans ?_
    rw [sum_norm_sq_DL_Y_of_casimir_scalar hc (x p).2]
    have a := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => pow_le_pow_left₀ (norm_nonneg _) (h1 x hx p a) 2
    have b : ‖(x p).1‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x p) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a
    nlinarith [neg_abs_le c, abs_nonneg c, sq_nonneg ‖(x p).1‖]
  let φ : ((ι → ℝ) × (κ → ℝ)) →ₗ[ℝ] S.g := (Fintype.linearCombination ℝ S.Y).coprod (Fintype.linearCombination ℝ S.X)
  have sj : Function.Surjective φ := fun Z => by
    obtain ⟨y, x, e⟩ := S.span Z Z.2
    exact ⟨(y, x), Subtype.ext (by simp [φ, Fintype.linearCombination_apply, e])⟩
  have ct : Continuous fun z : (ι → ℝ) × (κ → ℝ) => ∑ i, |z.1 i| * C2 + ∑ a, |z.2 a| * C1 := by fun_prop
  have := (φ.isOpenMap_of_finiteDimensional sj).image_mem_nhds (x := 0)
    ((ct.tendsto' 0 0 (by simp)).eventually_le_const (u := 1 / 2) (by norm_num))
  rw [map_zero] at this
  filter_upwards [S.loc _ this]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ x hx p
  refine (ex_near (x p).2 _).trans ?_
  obtain ⟨D', -, -, h3, -⟩ := jet (x p).2
  have : S.DL π (φ z) (x p) = ∑ i, z.1 i • S.DL π (S.Y i) (x p) + ∑ a, z.2 a • S.DL π (S.X a) (x p) := by
    simp [h3, φ, Fintype.linearCombination_apply]
  rw [this]
  refine (norm_add_le_of_le (norm_sum_le_of_le _ (n := fun i => |z.1 i| * C2 * ‖x‖) fun i _ => ?_)
    (norm_sum_le_of_le _ (n := fun i => |z.2 i| * C1 * ‖x‖) fun i _ => ?_)).trans ?_
  · rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 x hx p i) (abs_nonneg _)
  · rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 x hx p i) (abs_nonneg _)
  · rw [← Finset.sum_mul _ _ ‖x‖, ← Finset.sum_mul _ _ ‖x‖, ← add_mul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_eq (by ring)
theorem Co_fd {c : ℝ} (hc : S.CasimirActsByScalar π c) (h : CompactApproximateIdentity π μ) : FiniteDimensional ℂ (w.RelativeLieCochains π) := by
  obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := h _ (near_one w hc)
  have ia : Integrable α μ := a1.integrable_of_hasCompactSupport a2
  have ia' : Integrable (fun x => (α x : ℂ)) μ := ia.ofReal
  have := fd_of_near ((SmoothInvariantCochains π w).map val) (ContinuousLinearMap.pi fun p => (π.op μ ia').comp (.proj p)) ?_ ?_
  · rw [← Co_eq w μ]; exact this
  · obtain ⟨K, k1, k2⟩ := a6
    refine ⟨Set.univ.pi fun _ => K, isCompact_univ_pi fun _ => k1, ?_⟩
    filter_upwards [eventually_all.2 fun p : Finset ι × δ => (continuous_apply p).continuousAt.tendsto.eventually k2]
      with x hx p _ using hx p
  · rintro _ ⟨x, hx, rfl⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => near ia a4 a5 (π.op_int ia' _) fun g hg => a3 hg x hx p
end UnitaryBaseChange.SmoothVectorEstimates
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
variable (π) in
def CoefficientTensorAction (g : G) : Module.End ℂ (Finset ι × δ → SmoothVectors₄ S π) := matrixTensorOperator (1 ⊗ₖ w.W g) (smoothVectorAction S π g)
theorem rV_map_mul (g h) : smoothVectorAction S π (g * h) = smoothVectorAction S π g * smoothVectorAction S π h := LinearMap.ext fun v => Subtype.ext (π.mul g h v)
theorem coefficientTensorAction_mul (g h x) : CoefficientTensorAction π w (g * h) x = CoefficientTensorAction π w g (CoefficientTensorAction π w h x) := by
  simp only [CoefficientTensorAction, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, map_mul, rV_map_mul, one_mul]
theorem coefficientTensorAction_one (x) : CoefficientTensorAction π w 1 x = x := funext fun p => Subtype.ext (by
  rw [CoefficientTensorAction, map_one, one_kronecker_one, matrixTensorOperator_one_apply]; exact π.one _)
theorem UE (g B x) : CoefficientTensorAction π w g (LeftKroneckerOperator _ _ B x) = LeftKroneckerOperator _ _ B (CoefficientTensorAction π w g x) := by
  simp only [CoefficientTensorAction, leftKroneckerOperator_eq, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, one_mul, mul_one]
theorem RV_eq_EE_UU (k x) : SmoothCochainAction π w k x = LeftKroneckerOperator _ _ (LC S k) (CoefficientTensorAction π w k x) := by
  simp only [SmoothCochainAction, CoefficientTensorAction, leftKroneckerOperator_eq, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, one_mul, mul_one]
theorem exists_adjoint_UU (g) : ∃ T : Module.End ℂ _, ∀ y x, ip y (CoefficientTensorAction π w g x) = ip (T y) x :=
  ⟨_, ip_tenC_adjoint (M' := smoothVectorAction S π g⁻¹) _ fun u v => by
    have := π.adj g⁻¹ u v
    rw [inv_inv] at this; exact this.symm⟩
theorem ip_coefficientTensorAction_eq_sum (y x g) : ip y (CoefficientTensorAction π w g x) =
    ∑ p, ∑ q, (1 : Matrix (Finset ι) _ ℂ) p.1 q.1 * w.W g p.2 q.2 * ⟪(y p).1, π.ρ g (x q)⟫_ℂ := by
  simp only [ip_eq_sum_inner, CoefficientTensorAction, matrixTensorOperator_apply, inner_sum, inner_smul_right]; rfl
theorem locallySmooth_ip_UU (y x) : IsLocallySmooth S.toLG fun g => ip y (CoefficientTensorAction π w g x) := by
  simp only [ip_coefficientTensorAction_eq_sum]
  refine IsLocallySmooth.sum _ fun p => IsLocallySmooth.sum _ fun q => IsLocallySmooth.comp2 (w.sm p.2 q.2) (x q).2
    (Θ := fun z => (1 : Matrix (Finset ι) _ ℂ) p.1 q.1 * z.1 * ⟪(y p).1, z.2⟫_ℂ) ?_
  exact (contDiff_const.mul contDiff_fst).mul (contDiff_const.inner ℂ contDiff_snd)
theorem hasDerivAt_ip_coefficientTensorAction (Z y x) : HasDerivAt (fun t => ip y (CoefficientTensorAction π w (S.ex Z t) x)) (ip y (aa π w Z x)) 0 := by
  simp only [ip_coefficientTensorAction_eq_sum]
  refine (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ((w.hasDerivAtCoefficient Z p.2 q.2).const_mul _).fun_mul
    (cL (innerSL ℂ (y p).1) (hD0 (x q).2 Z))).congr_deriv ?_
  simp only [S.toLG.ex_zero, π.one]
  simp only [map_one, aa, LinearMap.add_apply, rightKroneckerOperator_eq, PP_eq_matrixTensorOperator, matrixTensorOperator_apply, ip_eq_sum_inner, Pi.add_apply, inner_add_right, inner_sum,
    inner_smul_right, ← Finset.sum_add_distrib, ← one_kronecker_one (m := Finset ι) (n := δ), kroneckerMap_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => add_comm _ _
theorem hasDerivAt_ip_coefficientTensorAction_right (Z B y x g) : HasDerivAt (fun t => ip y (LeftKroneckerOperator _ _ B (CoefficientTensorAction π w (g * S.ex Z t) x)))
    (ip y (LeftKroneckerOperator _ _ B (CoefficientTensorAction π w g (aa π w Z x)))) 0 := by
  obtain ⟨T, hT⟩ := exists_adjoint_UU (π := π) w g
  simp only [coefficientTensorAction_mul, ip_EE_eq_conjTranspose, hT]; exact hasDerivAt_ip_coefficientTensorAction w Z _ x
theorem hasDerivAt_ip_coefficientTensorAction_left (i B y x g) : HasDerivAt (fun t => ip y (LeftKroneckerOperator _ _ B (CoefficientTensorAction π w (S.ex (S.Y i) t * g) x)))
    (ip (bb π w (S.Y i) y) (LeftKroneckerOperator _ _ B (CoefficientTensorAction π w g x))) 0 := by
  rw [← ip_aa_eq_ip_bb, ← Module.End.mul_apply, aE, Module.End.mul_apply]
  simp only [coefficientTensorAction_mul, ip_EE_eq_conjTranspose]; exact hasDerivAt_ip_coefficientTensorAction w _ _ _
theorem ip_EE_eq_sum_single (B : Matrix (Finset ι) _ ℂ) (y u : Finset ι × δ → SmoothVectors₄ S π) :
    ip y (LeftKroneckerOperator δ _ B u) = ∑ P, ∑ Q, B P Q * ip y (LeftKroneckerOperator _ _ (single P Q 1) u) := by
  conv_lhs => rw [matrix_eq_sum_single B]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← LinearMap.smul_apply, ← map_smul, smul_single, smul_eq_mul, mul_one]
def pr (y u : Finset ι × δ → SmoothVectors₄ S π) : Matrix (Finset ι) (Finset ι) ℂ := of fun P Q => ip y (LeftKroneckerOperator _ _ (single Q P 1) u)
theorem trace_mul_pr_eq_ip (B) (y u : Finset ι × δ → SmoothVectors₄ S π) : (B * pr y u).trace = ip y (LeftKroneckerOperator _ _ B u) := by
  rw [ip_EE_eq_sum_single]; rfl
theorem mul_pr_eq_pr_EE (B) (y u : Finset ι × δ → SmoothVectors₄ S π) : B * pr y u = pr y (LeftKroneckerOperator _ _ B u) := ext_iff_trace_mul_left.2 fun C => by
  rw [← mul_assoc, trace_mul_pr_eq_ip, trace_mul_pr_eq_ip, ← leftKroneckerOperator_mul]; rfl
theorem pr_mul_eq_pr_EE_conjTranspose (B) (y u : Finset ι × δ → SmoothVectors₄ S π) : pr y u * B = pr (LeftKroneckerOperator _ _ Bᴴ y) u := ext_iff_trace_mul_left.2 fun C => by
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, trace_mul_pr_eq_ip, trace_mul_pr_eq_ip, ← leftKroneckerOperator_mul, ← ip_EE_eq_conjTranspose]; rfl
theorem dd_eq_sum_aa (x) : dd π w x = ∑ i, aa π w (S.Y i) (LeftKroneckerOperator _ _ (eps ℂ i) x) := by simp [dd, ← aE]
theorem ds_eq_sum (x) : ds π w x = ∑ i, bb π w (S.Y i) (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ x) := by simp [ds, ← bE, eps_conjTranspose]
theorem coefficientTensorAction_of_mem_compact {k} (hk : k ∈ S.K) {x} (hx : x ∈ SmoothInvariantCochains π w) : CoefficientTensorAction π w k x = LeftKroneckerOperator _ _ (LC S k⁻¹) x := by
  conv_rhs => rw [← (mem_Cs w).1 hx k hk, RV_eq_EE_UU, ← Module.End.mul_apply, leftKroneckerOperator_mul, ← LC_mul (inv_mem hk) hk, inv_mul_cancel,
    LC_one, leftKroneckerOperator_one]
  rfl
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
def ta (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (y x : Finset ι × δ → SmoothVectors₄ S π) (g : G) : ℂ :=
  ip y (LeftKroneckerOperator _ _ ((Φ g).map Complex.ofReal) (CoefficientTensorAction π w g x))
theorem integral_ta_eq_ip (h : ∀ b : G → Matrix (Finset ι) (Finset ι) ℂ,
  (∀ P Q x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, b y P Q = F (S.r y)) →
  (∀ k ∈ S.K, ∀ x, b (k * x) = b x * (Lam (S.adp k⁻¹)).map Complex.ofReal ∧ b (x * k) = (Lam (S.adp k⁻¹)).map Complex.ofReal * b x) →
  (∀ x, ∑ i, eps ℂ i * (of fun P Q => deriv (fun t => b (x * S.ex (S.Y i) t) P Q) 0) = 0) →
  (∀ x, ∑ i, (of fun P Q => deriv (fun t => b (S.ex (S.Y i) t * x) P Q) 0) * eps ℂ i = 0) →
  ∫ x, ((Φ x).map Complex.ofReal * b x).trace ∂μ = (b 1).trace) {x y} (hx : x ∈ SmoothInvariantCochains π w) (hy : y ∈ SmoothInvariantCochains π w)
    (dx : dd π w x = 0) (dy : ds π w y = 0) : ∫ g, ta w Φ y x g ∂μ = ip y x := by
  have := h (fun g => pr y (CoefficientTensorAction π w g x)) (fun P Q => ?_) (fun k hk g => ⟨?_, ?_⟩) (fun g => ?_) fun g => ?_
  · rw [← one_mul (pr y (CoefficientTensorAction π w 1 x))] at this
    simpa only [trace_mul_pr_eq_ip, leftKroneckerOperator_one, coefficientTensorAction_one, Module.End.one_apply, ta] using this
  · simp only [pr, of_apply, ip_EE_eq_conjTranspose]; exact locallySmooth_ip_UU w _ _
  · refine ext_iff_trace_mul_left.2 fun C => ?_
    rw [← LC, pr_mul_eq_pr_EE_conjTranspose, trace_mul_pr_eq_ip, trace_mul_pr_eq_ip, ← ip_EE_eq_conjTranspose, coefficientTensorAction_mul, ← UE]
    conv_rhs => rw [← (mem_Cs w).1 hy _ (inv_mem hk), ← ip_RV_eq_ip_RV_inv w hk, RV_eq_EE_UU, ← UE, ← Module.End.mul_apply (LeftKroneckerOperator _ _ _),
      leftKroneckerOperator_mul, ← LC_mul hk (inv_mem hk), mul_inv_cancel, LC_one, leftKroneckerOperator_one]
    rfl
  · rw [← LC, mul_pr_eq_pr_EE, coefficientTensorAction_mul, coefficientTensorAction_of_mem_compact w hk hx, UE]
  · have : ∀ i, (of fun P Q => deriv (fun t => pr y (CoefficientTensorAction π w (g * S.ex (S.Y i) t) x) P Q) 0) =
        pr y (CoefficientTensorAction π w g (aa π w (S.Y i) x)) := fun i => Matrix.ext fun P Q => (hasDerivAt_ip_coefficientTensorAction_right w _ _ _ _ _).deriv
    refine ext_iff_trace_mul_left.2 fun C => ?_
    simp only [this, mul_pr_eq_pr_EE (eps ℂ _), Finset.mul_sum, trace_sum, trace_mul_pr_eq_ip, ← UE]
    have : ∑ i, LeftKroneckerOperator _ _ (eps ℂ i) (aa π w (S.Y i) x) = 0 := by simpa [dd] using dx
    simp only [← map_sum, this, map_zero, mul_zero, trace_zero]
  · have : ∀ i, (of fun P Q => deriv (fun t => pr y (CoefficientTensorAction π w (S.ex (S.Y i) t * g) x) P Q) 0) =
        pr (bb π w (S.Y i) y) (CoefficientTensorAction π w g x) := fun i => Matrix.ext fun P Q => (hasDerivAt_ip_coefficientTensorAction_left w _ _ _ _ _).deriv
    refine ext_iff_trace_mul_left.2 fun C => ?_
    simp only [this, pr_mul_eq_pr_EE_conjTranspose, Finset.mul_sum, trace_sum, trace_mul_pr_eq_ip, eps_conjTranspose]
    simp only [← map_sum, ← Module.End.mul_apply (LeftKroneckerOperator _ _ (eps ℂ _)ᵀ), ← LinearMap.sum_apply]
    rw [← ds, dy]; simp
variable (hΦ : EulerPoincareKernel S μ Φ)
include hΦ
theorem locallySmooth_Phi_entry (P Q) : IsLocallySmooth S.toLG fun g => (Φ g P Q : ℂ) := IsLocallySmooth.comp (hΦ.sm P Q) Complex.ofRealCLM.contDiff
theorem locallySmooth_ta_and_hasCompactSupport (y x : Finset ι × δ → SmoothVectors₄ S π) : IsLocallySmooth S.toLG (ta w Φ y x) ∧ HasCompactSupport (ta w Φ y x) := by
  have : ta w Φ y x = fun g => ∑ P, ∑ Q, (Φ g P Q : ℂ) * ip y (LeftKroneckerOperator _ _ (single P Q 1) (CoefficientTensorAction π w g x)) :=
    funext fun g => ip_EE_eq_sum_single _ _ _
  rw [this]
  refine ⟨IsLocallySmooth.sum _ fun P => IsLocallySmooth.sum _ fun Q => ?_, HasCompactSupport.intro (isCompact_iUnion fun P => isCompact_iUnion
    fun Q => hΦ.cs P Q) fun g hg => ?_⟩
  · simp only [ip_EE_eq_conjTranspose]; exact (locallySmooth_Phi_entry hΦ P Q).comp2 (locallySmooth_ip_UU w _ _) (contDiff_fst.mul contDiff_snd)
  · simp only [Set.mem_iUnion, not_exists] at hg
    simp [fun P Q => image_eq_zero_of_notMem_tsupport (hg P Q)]
theorem integrable_ta (y x : Finset ι × δ → SmoothVectors₄ S π) : Integrable (ta w Φ y x) μ :=
  (locallySmooth_ta_and_hasCompactSupport w hΦ y x).1.cont.integrable_of_hasCompactSupport (locallySmooth_ta_and_hasCompactSupport w hΦ y x).2
theorem integral_ta_dd_eq_integral_ta_ds (y x : Finset ι × δ → SmoothVectors₄ S π) : ∫ g, ta w Φ y (dd π w x) g ∂μ = ∫ g, ta w Φ (ds π w y) x g ∂μ := by
  have hR : ∀ i y x g, RightDerivative₂ S.toLG (S.Y i) (ta w Φ y x) g = ip y (LeftKroneckerOperator _ _ ((of fun P Q => deriv (fun t =>
      Φ (g * S.ex (S.Y i) t) P Q) 0).map Complex.ofReal) (CoefficientTensorAction π w g x)) + ta w Φ y (aa π w (S.Y i) x) g := fun i y x g => by
    refine HasDerivAt.deriv ?_
    simp only [ta, ip_EE_eq_sum_single (Matrix.map _ _), ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun P _ => HasDerivAt.fun_sum fun Q _ => ?_
    have := (IsLocallySmooth.hR (hΦ.sm P Q) (S.Y i) g).ofReal_comp.fun_mul (hasDerivAt_ip_coefficientTensorAction_right w (S.Y i) (single P Q 1) y x g)
    simp only [S.toLG.ex_zero, mul_one] at this
    exact this
  have hL : ∀ i y x g, LeftDerivative₂ S.toLG (S.Y i) (ta w Φ y x) g = ip y (LeftKroneckerOperator _ _ ((of fun P Q => deriv (fun t =>
      Φ (S.ex (S.Y i) t * g) P Q) 0).map Complex.ofReal) (CoefficientTensorAction π w g x)) + ta w Φ (bb π w (S.Y i) y) x g := fun i y x g => by
    refine HasDerivAt.deriv ?_
    simp only [ta, ip_EE_eq_sum_single (Matrix.map _ _), ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun P _ => HasDerivAt.fun_sum fun Q _ => ?_
    have := (IsLocallySmooth.hL (hΦ.sm P Q) (S.Y i) g).ofReal_comp.fun_mul (hasDerivAt_ip_coefficientTensorAction_left w i (single P Q 1) y x g)
    simp only [S.toLG.ex_zero, one_mul] at this
    exact this
  have iR := fun i => (locallySmooth_ta_and_hasCompactSupport w hΦ y (LeftKroneckerOperator _ _ (eps ℂ i) x)).1.integral_rightDeriv_eq_zero μ (locallySmooth_ta_and_hasCompactSupport w hΦ _ _).2 (S.Y i)
  have iL := fun i => (locallySmooth_ta_and_hasCompactSupport w hΦ (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x).1.integral_leftDerivative_eq_zero μ (locallySmooth_ta_and_hasCompactSupport w hΦ _ _).2 (S.Y i)
  have e : ∀ g, ta w Φ y (dd π w x) g - ta w Φ (ds π w y) x g = ∑ i, (RightDerivative₂ S.toLG (S.Y i) (ta w Φ y (LeftKroneckerOperator _ _ (eps ℂ i) x)) g -
      LeftDerivative₂ S.toLG (S.Y i) (ta w Φ (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x) g) := fun g => by
    have := congrArg (fun B => ip y (LeftKroneckerOperator _ _ (Complex.ofRealHom.mapMatrix B) (CoefficientTensorAction π w g x))) (hΦ.chain g)
    simp only [map_sum, map_mul, RingHom.mapMatrix_apply, eps_map, LinearMap.sum_apply, ← leftKroneckerOperator_mul, Module.End.mul_apply] at this
    simp only [show ⇑Complex.ofRealHom = Complex.ofReal from rfl] at this
    simp only [hR, hL, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← ip_EE_eq_conjTranspose, UE, ta, dd_eq_sum_aa, ds_eq_sum, map_sum, LinearMap.sum_apply]
    rw [this]; ring
  rw [← sub_eq_zero, ← integral_sub (integrable_ta w hΦ _ _) (integrable_ta w hΦ _ _)]
  simp only [e]
  refine (integral_finsetSum _ fun i _ => (iR i).1.sub (iL i).1).trans ?_
  exact Finset.sum_eq_zero fun i _ => (integral_sub (iR i).1 (iL i).1).trans (by rw [(iR i).2, (iL i).2, sub_zero])
end UnitaryBaseChange.SmoothVectorEstimates
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
section tr
variable {E : Type} [AddCommGroup E] [Module ℂ E]
theorem fTr_of_eq_sum_smul {I : Type} [Fintype I] (f : I → E →ₗ[ℂ] ℂ) (v : I → E) (Q : E →ₗ[ℂ] E) (h : ∀ x, Q x = ∑ i, f i x • v i) :
    FTr Q (∑ i, f i (v i)) := by
  have m : ∀ i, v i ∈ Submodule.span ℂ (Set.range v) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have fd := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  refine ⟨_, fun x => h x ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (m i), fd, ?_⟩
  rw [show Q.restrict _ = ∑ i, (f i ∘ₗ Submodule.subtype _).smulRight ⟨v i, m i⟩ from
    LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply, h])]
  simp [LinearMap.trace_smulRight]
theorem finiteRankTrace_partialTrace {J : Type} [Fintype J] [DecidableEq J] (Q : Module.End ℂ (J → E)) (F : Submodule ℂ (J → E))
    [FiniteDimensional ℂ F] (h : ∀ x, Q x ∈ F) (R : E →ₗ[ℂ] E) (hR : ∀ v, R v = ∑ p, Q (Pi.single p v) p) :
    FTr R (LinearMap.trace ℂ F (Q.restrict fun x _ => h x)) := by
  let b := Module.finBasis ℂ F
  let f := fun i => b.coord i ∘ₗ Q.codRestrict F h
  have e : ∀ x, Q x = ∑ i, f i x • (b i).1 := fun x => by
    have := congrArg Subtype.val (b.sum_repr ⟨Q x, h x⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this
  have := fTr_of_eq_sum_smul (fun j : J × _ => f j.2 ∘ₗ LinearMap.single ℂ (fun _ => E) j.1) (fun j => (b j.2).1 j.1) R fun v => by
    simp [hR, e, Fintype.sum_prod_type]
  convert this using 1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single, diag_apply, LinearMap.toMatrix_apply]
  rfl
theorem tr_zero [FiniteDimensional ℂ E] (N d e : Module.End ℂ E) {c : ℂ} (hc : c ≠ 0) (h : N * d = -(d * N))
    (h' : d * e + e * d = c • 1) : LinearMap.trace ℂ E N = 0 := by
  have := congrArg (fun T => LinearMap.trace ℂ E (N * T)) h'
  simp only [mul_add, map_add, ← mul_assoc, h, mul_smul_comm, mul_one, map_smul, neg_mul, map_neg] at this
  rw [LinearMap.trace_mul_comm ℂ (N * e), mul_assoc, neg_add_cancel] at this
  exact (smul_eq_zero.1 this.symm).resolve_left hc
end tr
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
variable (S) in
def sC : Matrix (Finset ι) (Finset ι) ℂ := (exteriorParityMatrix ℝ * Lam (S.s • (1 : Matrix ι ι ℝ))).map Complex.ofReal
theorem sC_eq : sC S = exteriorParityMatrix ℂ * Lam ((S.s : ℂ) • (1 : Matrix ι ι ℂ)) := Matrix.ext fun P Q => by
  simp only [sC, Lam_smul_one, exteriorParityMatrix, diagonal_mul_diagonal, map_apply, diagonal_apply]; split_ifs <;> simp
theorem sC_eps (i) : (S.s : ℂ) • (eps ℂ i * sC S) = -(sC S * eps ℂ i) := by
  rw [sC_eq, mul_assoc, Lam_eps, ← mul_assoc (eps ℂ i), ← neg_neg (eps ℂ i * _), ← sgn_eps]
  simp [one_apply, mul_assoc]
theorem LC_mul_sC_comm (k) : LC S k * sC S = sC S * LC S k := by
  rw [sC_eq, LC_eq_Lam_adp, ← mul_assoc, ← sgn_Lam, mul_assoc, mul_assoc, ← Lam_mul, ← Lam_mul]; simp
theorem sθ_eq (M : Module.End ℂ π.E) : w.sθ M = matrixTensorOperator (sC S ⊗ₖ w.I) M := rfl
theorem val_dd_eq_sum (x) : val (dd π w x) =
    ∑ i, LeftKroneckerOperator _ _ (eps ℂ i) ((fun p => S.DL π (S.Y i) (val x p)) + WW _ _ (w.dW (S.Y i)) (val x)) := by
  simp only [dd, aa, LinearMap.sum_apply, map_sum, Module.End.mul_apply, leftKroneckerOperator_eq, rightKroneckerOperator_eq, LinearMap.add_apply,
    val_matrixTensorOperator (π := π) (S := S) (M := 1) (M' := 1) _ fun _ => rfl, map_add val]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2; exact funext fun p => congrArg Subtype.val (PP_apply₂ (D S π (S.Y i)) x p)
theorem d_val (x) : w.d π (val x) = val (dd π w x) := by
  simp only [val_dd_eq_sum, map_add, ← Module.End.mul_apply (LeftKroneckerOperator _ _ _) (WW _ _ _), Sym.CoefficientSystem.d]
  simp only [leftKroneckerOperator_eq, rightKroneckerOperator_eq, matrixTensorOperator_mul₂, ← mul_kronecker_mul, mul_one, one_mul]
variable {M : π.E →L[ℂ] π.E} (hM : ∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v))
include hM in
theorem sθ_mem : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π := fun x hx => (mem_Co w).2 fun k hk => by
  have e1 : w.W k * w.I = w.I * w.W k := by rw [w.I_eq, S.θK k hk]
  have e2 : rE π k * M.toLinearMap = M.toLinearMap * rE π k := LinearMap.ext fun v => by
    have := hM k v
    rw [S.θK k hk] at this; exact this.symm
  rw [sθ_eq, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, LC_mul_sC_comm, e1, e2, mul_kronecker_mul, ← matrixTensorOperator_mul_apply, (mem_Co w).1 hx k hk]
include hM in
theorem val_dd_eq_neg_twist {x x'} (h : val x' = w.sθ M.toLinearMap (val x)) : val (dd π w x') = -w.sθ M.toLinearMap (val (dd π w x)) := by
  have e1 : ∀ i, (fun p => S.DL π (S.Y i) (w.sθ M.toLinearMap (val x) p)) =
      (S.s : ℂ) • w.sθ M.toLinearMap fun p => S.DL π (S.Y i) (val x p) := fun i => funext fun p => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (M_D hM (x q).2 i).fun_const_smul ((sC S ⊗ₖ w.I) p q)
    simp only [← map_smul (π.ρ _), ← map_sum] at this
    refine this.deriv.trans ?_
    simp only [sθ_eq, Pi.smul_apply, matrixTensorOperator_apply, Finset.smul_sum, smul_comm (S.s : ℂ)]; rfl
  have e2 : ∀ i, WW _ _ (w.dW (S.Y i)) * w.sθ M.toLinearMap = (S.s : ℂ) • (w.sθ M.toLinearMap * WW _ _ (w.dW (S.Y i))) :=
    fun i => by
      simp only [sθ_eq, rightKroneckerOperator_eq, matrixTensorOperator_mul₂, ← mul_kronecker_mul, mul_one, one_mul, W_I, kronecker_smul]
      simp only [tenC_eq_tenB, map_smul, LinearMap.smul_apply]
  have e3 : ∀ i, (S.s : ℂ) • (LeftKroneckerOperator _ _ (eps ℂ i) * w.sθ M.toLinearMap) = -(w.sθ M.toLinearMap * LeftKroneckerOperator _ _ (eps ℂ i)) :=
    fun i => by
      simp only [sθ_eq, leftKroneckerOperator_eq, matrixTensorOperator_mul₂, ← mul_kronecker_mul, mul_one, one_mul]
      rw [tenC_eq_tenB, tenC_eq_tenB, ← LinearMap.smul_apply, ← map_smul, ← smul_kronecker, sC_eps, ← neg_one_smul ℂ, smul_kronecker]
      simp
  simp only [val_dd_eq_sum, h, e1, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.End.mul_apply (WW _ _ _), e2, ← Module.End.mul_apply (w.sθ _), ← LinearMap.neg_apply, ← e3]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, ← smul_add, ← map_add, map_smul]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
  (hΦ : EulerPoincareKernel S μ Φ)
include hΦ
theorem ker_int (p q) : Integrable (fun g => ((Φ g).map Complex.ofReal ⊗ₖ w.W g) p q) μ :=
  ((locallySmooth_Phi_entry hΦ p.1 q.1).cont.mul (IsLocallySmooth.cont (w.sm p.2 q.2))).integrable_of_hasCompactSupport
    ((hΦ.cs p.1 q.1).comp_left (g := Complex.ofReal) rfl).mul_right
variable (π) in
def TT : Module.End ℂ (Finset ι × δ → π.E) :=
  LinearMap.pi fun p => ∑ q, (π.op μ (ker_int w hΦ p q)).toLinearMap ∘ₗ LinearMap.proj q
theorem TT_ap (x p) : TT π w hΦ x p = ∑ q, ∫ g, ((Φ g).map Complex.ofReal ⊗ₖ w.W g) p q • π.ρ g (x q) ∂μ := by
  simp only [TT, LinearMap.pi_apply, LinearMap.sum_apply]; rfl
theorem ip_TT_eq_integral (z x) : ip z (TT π w hΦ x) = ∫ g, ip z (matrixTensorOperator ((Φ g).map Complex.ofReal ⊗ₖ w.W g) (rE π g) x) ∂μ := by
  have i0 := fun p q => π.op_int (ker_int w hΦ p q) (x q)
  simp only [ip_eq_sum_inner, TT_ap, matrixTensorOperator_apply, inner_sum, ← integral_inner (i0 _ _), rE_apply₂]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (i0 p q).const_inner _]
  exact Finset.sum_congr rfl fun p _ => (integral_finsetSum _ fun q _ => (i0 p q).const_inner _).symm
theorem ip_TT_eq_integral_ta (y x : Finset ι × δ → SmoothVectors₄ S π) : ip (val y) (TT π w hΦ (val x)) = ∫ g, ta w Φ y x g ∂μ := by
  rw [ip_TT_eq_integral]; congr 1; funext g
  rw [← val_matrixTensorOperator (M' := smoothVectorAction S π g) _ fun _ => rfl, ta, CoefficientTensorAction, leftKroneckerOperator_eq, matrixTensorOperator_mul_apply, ← mul_kronecker_mul]
  simp only [mul_one, one_mul]; rfl
theorem TT_mem (x) : TT π w hΦ x ∈ w.RelativeLieCochains π := (mem_Co w).2 fun k hk => eq_of_ip_sub_eq (x := _) (y := _) (by
  have ad : ∀ z x : Finset ι × δ → π.E, ip z (matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k) x) = ip (matrixTensorOperator (LC S k ⊗ₖ w.W k)ᴴ (rE π k⁻¹) z) x := ip_tenC_adjoint (M' := rE π k⁻¹) _ fun u v => by
    have := π.adj k⁻¹ u v
    rw [inv_inv] at this; exact this.symm
  have : ∀ z, ip z (matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k) (TT π w hΦ x)) = ip z (TT π w hΦ x) := fun z => by
    rw [ad, ip_TT_eq_integral, ip_TT_eq_integral, ← integral_mul_left_eq_self (μ := μ) (fun g => ip z (matrixTensorOperator ((Φ g).map Complex.ofReal ⊗ₖ w.W g) (rE π g) x)) k]
    congr 1; funext g
    rw [← ad, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, hΦ.eqL k hk, map_mul, rE_mul]
    rw [show (Lam (S.adp k) * Φ g).map Complex.ofReal = LC S k * (Φ g).map Complex.ofReal from
      Matrix.map_mul (f := Complex.ofRealHom)]
  rw [ip_conj_symm₂, this, ← ip_conj_symm₂])
theorem TT_dd_comm {x x' z : Finset ι × δ → SmoothVectors₄ S π} (h : val x' = TT π w hΦ (val x)) (h' : val z = TT π w hΦ (val (dd π w x))) :
    z = dd π w x' := eq_of_ip_sub_eq (by
  generalize z - dd π w x' = y
  rw [ip_conj_symm₂ y, ip_conj_symm₂ y, ip_dd_eq_ip_ds]
  exact congrArg _ (show ip (val y) (val z) = ip (val (ds π w y)) (val x') by rw [h, h', ip_TT_eq_integral_ta, ip_TT_eq_integral_ta, integral_ta_dd_eq_integral_ta_ds w hΦ]))
theorem op_part (h : Integrable (w.φ Φ) μ) (M : π.E →L[ℂ] π.E) (v) :
    M (π.op μ h v) = ∑ p, w.sθ M.toLinearMap (TT π w hΦ (Pi.single p v)) p := by
  have i0 := fun p q => π.op_int (ker_int w hΦ p q) v
  have : ∀ p q, TT π w hΦ (Pi.single p v) q = ∫ g, ((Φ g).map Complex.ofReal ⊗ₖ w.W g) q p • π.ρ g v ∂μ := fun p q => by
    rw [TT_ap, Finset.sum_eq_single p (fun r _ hr => by simp [hr]) (by simp)]; simp
  simp only [sθ_eq, matrixTensorOperator_apply, this, ← map_smul M.toLinearMap, ← map_sum, ← integral_smul]
  refine congrArg M ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => (integral_finsetSum _ fun q _ => (i0 q p).fun_smul _))
  refine Eq.trans ?_ (integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (i0 q p).fun_smul _)
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  show _ = ((sC S ⊗ₖ w.I) * ((Φ g).map Complex.ofReal ⊗ₖ w.W g)).trace
  rw [← mul_kronecker_mul, trace_kronecker, Sym.CoefficientSystem.φ, Sym.sc]
  congr 1
  simp [sC, trace, mul_apply]
end UnitaryBaseChange.SmoothVectorEstimates
namespace UnitaryBaseChange
open SmoothVectorEstimates
theorem eulerPoincare_casimir_eigenvalue : EulerPoincareCasimirEigenvalue := by
  intro hid G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ _ _
  obtain ⟨V, V1, V2, V3⟩ := hid G A ι κ S μ ‹_› ‹_›
  refine ⟨V, V1, V2, fun Φ hΦ hV δ _ _ w π c hc hF => ?_⟩
  have : FiniteDimensional ℂ ((SmoothInvariantCochains π w).map val) := Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
  have lift : ∀ X ∈ w.RelativeLieCochains π, ∃ x ∈ SmoothInvariantCochains π w, val x = X := fun X hX => by rwa [← Co_eq w μ] at hX
  have en : ∀ x ∈ SmoothInvariantCochains π w, ∑ p, ‖ds π w x p‖ ^ 2 + ∑ p, ‖dd π w x p‖ ^ 2 = (w.cas - c) * ∑ p, ‖x p‖ ^ 2 := fun x hx => by
    have := congrArg (ip x) (kuga w hc hx)
    rw [map_add, ip_dd_eq_ip_ds, ip_conj_symm₂ (ds π w (dd π w x)) x, ← ip_dd_eq_ip_ds w (dd π w x), ← ip_conj_symm₂] at this
    simp only [map_smul, ip_self_eq_sum_norm_sq, smul_eq_mul] at this
    exact_mod_cast this
  have z0 : c = w.cas → ∀ x ∈ SmoothInvariantCochains π w, dd π w x = 0 ∧ ds π w x = 0 := fun e x hx => by
    have := en x hx
    rw [e, sub_self, zero_mul, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at this
    exact ⟨eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, this.2]; rfl), eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, this.1]; rfl)⟩
  refine ⟨fun X hX p => ?_, fun e X hX => ?_, fun h => ?_, fun h M hM => ⟨sθ_mem w hM, ?_⟩⟩
  · obtain ⟨x, -, rfl⟩ := lift X hX; exact (x p).2
  · obtain ⟨x, hx, rfl⟩ := lift X hX; rw [d_val, (z0 e x hx).1, map_zero]
  · obtain ⟨X, hX, h0⟩ := (Submodule.ne_bot_iff _).1 h
    obtain ⟨x, hx, rfl⟩ := lift X hX
    have h1 : ∑ p, ‖x p‖ ^ 2 ≠ 0 := fun e => h0 (by rw [eq_zero_of_ip_self_eq_zero (x := x) (by rw [ip_self_eq_sum_norm_sq, e]; rfl), map_zero])
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (en x hx ▸ by positivity) (lt_of_le_of_ne (by positivity) h1.symm))
  have hN : ∀ x, (w.sθ M.toLinearMap * TT π w hΦ) x ∈ w.RelativeLieCochains π := fun x => sθ_mem w hM _ (TT_mem w hΦ x)
  convert finiteRankTrace_partialTrace _ _ hN (M ∘L π.op μ h).toLinearMap (op_part w hΦ h M) using 1
  split_ifs with e
  · congr 1
    refine LinearMap.ext fun X => Subtype.ext (congrArg (w.sθ M.toLinearMap) ?_)
    obtain ⟨x, hx, ex⟩ := lift X X.2
    obtain ⟨x', hx', ex'⟩ := lift _ (TT_mem w hΦ X)
    show X.1 = TT π w hΦ X
    rw [← ex', ← ex]
    refine congrArg val (eq_of_ip_sub_eq ?_)
    rw [ip_conj_symm₂ (x - x'), ip_conj_symm₂ (x - x'), ← integral_ta_eq_ip w (V3 Φ hΦ hV) hx (sub_mem hx hx') (z0 e x hx).1
      (z0 e _ (sub_mem hx hx')).2, ← ip_TT_eq_integral_ta w hΦ, ex, ← ex']; rfl
  · let ε : SmoothInvariantCochains π w ≃ₗ[ℂ] w.RelativeLieCochains π := .ofBijective (val.restrict fun _ h => h) ⟨fun a b e =>
      Subtype.ext (val_inj (congrArg Subtype.val e)), fun X => let ⟨x, hx, e⟩ := lift X X.2; ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
    have cj : ∀ T x, ε.conj T (ε x) = ε (T x) := fun T x => by simp [LinearEquiv.conj_apply]
    refine (tr_zero _ (ε.conj ((dd π w).restrict fun _ => dd_mem_smoothInvariantCochains w)) (ε.conj ((ds π w).restrict fun _ => ds_mem_smoothInvariantCochains w))
      (c := (w.cas - c : ℝ)) (by exact_mod_cast sub_ne_zero.2 (Ne.symm e)) (LinearMap.ext fun X => ?_) (LinearMap.ext fun X => ?_)).symm
    · obtain ⟨x, rfl⟩ := ε.surjective X
      obtain ⟨x', hx', ex'⟩ := lift _ (TT_mem w hΦ (val x.1))
      obtain ⟨z, hz, ez⟩ := lift _ (TT_mem w hΦ (val (dd π w x.1)))
      obtain ⟨y, hy⟩ := ε.surjective (((w.sθ M.toLinearMap * TT π w hΦ).restrict fun x _ => hN x) (ε x))
      rw [LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply, ← hy, cj, cj]
      refine Subtype.ext ?_
      show w.sθ M.toLinearMap (TT π w hΦ (val (dd π w x.1))) = -val (dd π w y.1)
      rw [val_dd_eq_neg_twist w hM (x := x') (x' := y.1) (by rw [ex']; exact congrArg Subtype.val hy), neg_neg, ← ez, TT_dd_comm w hΦ ex' ez]
    · obtain ⟨x, rfl⟩ := ε.surjective X
      simp only [LinearMap.add_apply, Module.End.mul_apply, cj, LinearMap.smul_apply, Module.End.one_apply, ← map_add, ← map_smul]
      exact congrArg ε (Subtype.ext (kuga w hc x.2))
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable (S π) in
def CasimirAdjointGraph (v z : π.E) : Prop := ∀ u : SmoothVectors₄ S π, ⟪(CasimirOnSmoothVectors S π u).1, v⟫_ℂ = ⟪u.1, z⟫_ℂ
theorem CasimirAdjointGraph.rho {v z} (h : CasimirAdjointGraph S π v z) (g) : CasimirAdjointGraph S π (π.ρ g v) (π.ρ g z) := fun u => by
  have := h ⟨_, rho_mem u.2 g⁻¹⟩
  rwa [Cas_rho, π.adj, π.adj, inv_inv] at this
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
theorem CasimirAdjointGraph.int {v z} (h : CasimirAdjointGraph S π v z) {a : G → ℂ} {f : G → G} (h1 : ∀ v, Integrable (fun g => a g • π.ρ (f g) v) μ) :
    CasimirAdjointGraph S π (∫ g, a g • π.ρ (f g) v ∂μ) (∫ g, a g • π.ρ (f g) z ∂μ) := fun u => by
  simp only [← integral_inner (h1 _), inner_smul_right, h.rho _ u]
theorem CasimirAdjointGraph.sm (v : SmoothVectors₄ S π) : CasimirAdjointGraph S π v (CasimirOnSmoothVectors S π v) := fun u => Cas_sym u v
include μ in
theorem CasimirAdjointGraph.uniq {v z z'} (h : CasimirAdjointGraph S π v z) (h' : CasimirAdjointGraph S π v z') : z = z' := by
  have : z - z' ∈ {u | ⟪u, z - z'⟫_ℂ = 0} := closure_minimal (fun u hu => by
    show ⟪u, z - z'⟫_ℂ = 0
    rw [inner_sub_right, ← h ⟨u, hu.2⟩, ← h' ⟨u, hu.2⟩, sub_self]) (isClosed_eq (by fun_prop) continuous_const)
    (mem_closure_smooth_vectors S μ (W := ⊤) ⟨isClosed_univ, fun _ _ _ => trivial⟩ trivial)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
variable (S π) in
def WeakCasimirEigenspace (c : ℝ) : Submodule ℂ π.E where
  carrier := {v | CasimirAdjointGraph S π v ((c : ℂ) • v)}
  zero_mem' u := by simp
  add_mem' h h' u := by simp only [inner_add_right, smul_add, h u, h' u]
  smul_mem' z v h u := by simp only [inner_smul_right, h u]; ring
theorem CI_Zc (c) : π.IsClosedInvariant (WeakCasimirEigenspace S π c) := ⟨by
  show IsClosed {v | ∀ u : SmoothVectors₄ S π, _}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun u => isClosed_eq (by fun_prop) (by fun_prop), fun g v h => by
  show CasimirAdjointGraph _ _ _ _
  simpa only [map_smul] using CasimirAdjointGraph.rho h g⟩
include μ
theorem casimir_eq_smul_of_mem_Zc {c} {v : SmoothVectors₄ S π} (h : v.1 ∈ WeakCasimirEigenspace S π c) : (CasimirOnSmoothVectors S π v).1 = (c : ℂ) • v.1 := (CasimirAdjointGraph.sm v).uniq μ h
theorem Zc_isOrtho_of_ne {c c'} (h : c ≠ c') : WeakCasimirEigenspace S π c ⟂ WeakCasimirEigenspace S π c' := Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv =>
  show u ∈ {u | ⟪u, v⟫_ℂ = 0} from closure_minimal (fun u hu => by
    have := hv ⟨u, hu.2⟩
    rw [casimir_eq_smul_of_mem_Zc μ hu.1, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by exact_mod_cast h)))
    (isClosed_eq (by fun_prop) continuous_const) (mem_closure_smooth_vectors S μ (CI_Zc c) hu)
theorem mem_Zc_of_intertwining (c) (M : π.E →L[ℂ] π.E) (h : (∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) ∨ ∀ x v, M (π.ρ x v) = π.ρ x (M v)) :
    ∀ v ∈ WeakCasimirEigenspace S π c, M v ∈ WeakCasimirEigenspace S π c := fun v hv => by
  have hK : ∀ k ∈ S.K, ∀ v, M (π.ρ k v) = π.ρ k (M v) := fun k hk v => h.elim (fun h => by rw [h, S.θK k hk]) fun h => h k v
  have hX : ∀ a (u v : SmoothVectors₄ S π), ⟪(D S π (S.X a) u).1, M v⟫_ℂ = -⟪u.1, M (D S π (S.X a) v)⟫_ℂ := fun a u v =>
    inner_DL_eq_neg_inner u.2 (by simpa only [hK _ (S.exK _ _), D_coe] using cL M (hD0 v.2 (S.X a)))
  obtain ⟨s, s1, hY⟩ : ∃ s : ℂ, s * s = 1 ∧ ∀ i (u v : SmoothVectors₄ S π),
      ⟪(D S π (S.Y i) u).1, M v⟫_ℂ = -(s * ⟪u.1, M (D S π (S.Y i) v)⟫_ℂ) := h.elim
    (fun h => ⟨S.s, by exact_mod_cast ss, fun i u v => (inner_DL_eq_neg_inner u.2 (M_D h v.2 i)).trans (by rw [inner_smul_right]; rfl)⟩)
    fun h => ⟨1, one_mul _, fun i u v => by
      rw [one_mul]; exact inner_DL_eq_neg_inner u.2 (by simpa only [h, D_coe] using cL M (hD0 v.2 (S.Y i)))⟩
  refine closure_minimal (t := M ⁻¹' WeakCasimirEigenspace S π c) (fun v hv u => ?_) ((CI_Zc c).1.preimage M.continuous) (mem_closure_smooth_vectors S μ (CI_Zc c) hv)
  rw [← map_smul, ← casimir_eq_smul_of_mem_Zc μ (v := ⟨v, hv.2⟩) hv.1]
  show ⟪_, M (⟨v, hv.2⟩ : SmoothVectors₄ S π).1⟫_ℂ = _
  generalize (⟨v, hv.2⟩ : SmoothVectors₄ S π) = v
  simp only [CasimirOnSmoothVectors, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_sum,
    inner_sub_left, sum_inner, map_sub, map_sum, inner_sub_right, inner_sum, hX, hY, neg_neg, mul_neg, ← mul_assoc, s1, one_mul]
theorem casimirActsByScalar_Zc (c) : S.CasimirActsByScalar (π.sub (CI_Zc (S := S) c)) c := fun v hv => Subtype.ext (by
  have e : ∀ v ∈ SmoothVectors₄ S (π.sub (CI_Zc (S := S) c)), v.1 ∈ SmoothVectors₄ S π := fun v hv =>
    IsLocallySmooth.comp (L := S.toLG) hv ((WeakCasimirEigenspace S π c).subtypeL.restrictScalars ℝ).contDiff
  have e' : ∀ Z, ∀ v ∈ SmoothVectors₄ S (π.sub (CI_Zc (S := S) c)), (S.DL _ Z v).1 = S.DL π Z v.1 := fun Z v hv =>
    (cL (WeakCasimirEigenspace S π c).subtypeL (hD0 hv Z)).unique (hD0 (e v hv) Z)
  have := casimir_eq_smul_of_mem_Zc μ (v := ⟨v.1, e v hv⟩) v.2
  rw [Cas_coe] at this
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, e' _ _ (DL_mem_smooth hv _), e' _ _ hv, this])
omit μ in
theorem D_mem_of_invariant {W} (hW : π.IsClosedInvariant W) (Z) (v : SmoothVectors₄ S π) (h : v.1 ∈ W) : (D S π Z v).1 ∈ W := by
  have := hW.hop
  rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro u hu
  have := cL (innerSL ℂ u) (hD0 v.2 Z)
  simp only [innerSL_apply_apply, Submodule.inner_left_of_mem_orthogonal (hW.2 _ _ h) hu] at this
  exact this.unique (hasDerivAt_const _ _)
variable (hc : ∀ (a : G → ℂ) (h : Integrable a μ), Continuous a → HasCompactSupport a → IsCompactOperator (π.op μ h))
include hc
theorem eigen {W} (hW : π.IsClosedInvariant W) (h0 : W ≠ ⊥) : ∃ c, ∃ v ∈ W, v ≠ 0 ∧ v ∈ WeakCasimirEigenspace S π c := by
  have := hW.hop
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨a, a1, a2⟩ := exists_test_norm_garding_sub_le S μ (fun _ : Unit => x) (half_pos (norm_pos_iff.2 x0))
  have c1 : Continuous fun g => starRingEnd ℂ (a (S.r g)) := Complex.continuous_conj.comp a1.cont
  have c2 : HasCompactSupport fun g => starRingEnd ℂ (a (S.r g)) := a1.2.comp_left (map_zero _)
  have ia := c1.integrable_of_hasCompactSupport (μ := μ) c2
  set T := π.op μ ia
  have ad : ∀ v, ContinuousLinearMap.adjoint T v = gardingVector S π μ a v := fun v => ext_inner_left ℂ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, gardingVector, ← integral_inner (integrable_garding_integrand μ a1 v)]
    rw [show ⟪v, T u⟫_ℂ = _ from (integral_inner (π.op_int ia u) v).symm, ← integral_conj]
    simp only [map_mul, inner_conj_symm, inner_smul_right, π.adj, Complex.conj_conj]
  obtain ⟨R, hR⟩ : ∃ R : π.E →L[ℂ] π.E, ∀ y, R y = ContinuousLinearMap.adjoint T (T y) :=
    ⟨ContinuousLinearMap.adjoint T ∘L T, fun _ => rfl⟩
  have gW : ∀ {W}, π.IsClosedInvariant W → ∀ v ∈ W, gardingVector S π μ a v ∈ W := fun hW v hv =>
    int_mem hW.1 (integrable_garding_integrand μ a1 v) fun g => Submodule.smul_mem _ _ (hW.2 _ _ hv)
  have RW : ∀ {W}, π.IsClosedInvariant W → ∀ v ∈ W, R v ∈ W := fun hW v hv => by
    rw [hR, ad]; exact gW hW _ (int_mem hW.1 (π.op_int ia v) fun g => Submodule.smul_mem _ _ (hW.2 _ _ hv))
  have Rc : IsCompactOperator R := by
    rw [show (R : π.E → π.E) = ContinuousLinearMap.adjoint T ∘ T from funext hR]
    exact (hc _ ia c1 c2).clm_comp (ContinuousLinearMap.adjoint T)
  obtain ⟨c, c0, y, yW, y0, e⟩ := eig_abs W (T := T) Rc
    (fun a b => by rw [hR, ContinuousLinearMap.adjoint_inner_left])
    (fun a b => by rw [hR, ContinuousLinearMap.adjoint_inner_right]) (proj_comm W R (RW hW) (RW hW.orth)) (gW hW x hx) fun e => by
      have := ContinuousLinearMap.adjoint_inner_right T (gardingVector S π μ a x) x
      rw [e, ad, inner_zero_left, inner_self_eq_zero] at this
      have h := a2 ()
      rw [this, zero_sub, norm_neg] at h
      linarith [norm_pos_iff.2 x0]
  have := ContinuousLinearMap.finite_dimensional_eigenspace Rc c c0
  let F := W ⊓ Module.End.eigenspace R.toLinearMap c
  have Fs : F ≤ SmoothVectors₄ S π := fun v hv => ((SmoothVectors₄ S π).smul_mem_iff c0).1 (by
    rw [← show R v = _ from Module.End.mem_eigenspace_iff.1 hv.2, hR, ad]; exact garding_mem_smooth μ a1 _)
  have FC : ∀ v : F, (CasimirOnSmoothVectors S π ⟨v, Fs v.2⟩).1 ∈ F := fun v => ⟨by
    simp only [CasimirOnSmoothVectors, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_sum]
    exact sub_mem (sum_mem fun _ _ => D_mem_of_invariant hW _ _ (D_mem_of_invariant hW _ _ v.2.1)) (sum_mem fun _ _ => D_mem_of_invariant hW _ _ (D_mem_of_invariant hW _ _ v.2.1)),
    Module.End.mem_eigenspace_iff.2 (by
      have h1 : CasimirAdjointGraph S π (R v) (R (CasimirOnSmoothVectors S π ⟨v, Fs v.2⟩)) := by
        simp only [hR, ad]; exact ((CasimirAdjointGraph.sm ⟨v, Fs v.2⟩).int μ (π.op_int ia)).int μ (integrable_garding_integrand μ a1)
      rw [show R v = _ from Module.End.mem_eigenspace_iff.1 v.2.2] at h1
      exact (h1.uniq μ (CasimirAdjointGraph.sm (c • ⟨v, Fs v.2⟩))).trans (by rw [map_smul]; rfl))⟩
  let C : Module.End ℂ F := ((SmoothVectors₄ S π).subtype ∘ₗ CasimirOnSmoothVectors S π ∘ₗ Submodule.inclusion Fs).codRestrict F FC
  have : Nontrivial F := Submodule.nontrivial_iff_ne_bot.2
    ((Submodule.ne_bot_iff _).2 ⟨y, ⟨yW, Module.End.mem_eigenspace_iff.2 e⟩, y0⟩)
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨l, hl⟩ := C.exists_eigenvalue
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  have v0 : v.1 ≠ 0 := fun e => hv.2 (Subtype.ext e)
  have e1 : (CasimirOnSmoothVectors S π ⟨v, Fs v.2⟩).1 = l • v.1 := congrArg Subtype.val hv.apply_eq_smul
  have e2 := CasimirAdjointGraph.sm (⟨v, Fs v.2⟩ : SmoothVectors₄ S π)
  have e3 := e2 ⟨v, Fs v.2⟩
  rw [e1, inner_smul_left, inner_smul_right, mul_left_inj' (inner_self_ne_zero.2 v0), Complex.conj_eq_iff_re] at e3
  exact ⟨l.re, v, v.2.1, v0, by rw [e1, ← e3] at e2; exact e2⟩
theorem compactApproximateIdentity₂ (S : Sym G A ι κ) {W} (hW : π.IsClosedInvariant W) : CompactApproximateIdentity (π.sub hW) μ := fun U hU => by
  obtain ⟨a, a1, a2, a3, a4⟩ := approx S.toLG μ hU
  have ia := a1.cont.integrable_of_hasCompactSupport (μ := μ) a1.2
  have := hW.1.completeSpace_coe
  refine ⟨fun g => a (S.r g), Complex.continuous_re.comp a1.cont, a1.2.comp_left (g := Complex.re) rfl, a4,
    fun _ => a2 _, a3, ?_⟩
  have := IsCompactOperator.restrict' (f := (π.op μ ia).toLinearMap) (V := W) (hc _ ia a1.cont a1.2) fun v hv =>
    int_mem hW.1 (π.op_int ia v) fun g => W.smul_mem _ (hW.2 _ _ hv)
  refine (congrArg IsCompactOperator (funext fun v => Subtype.ext ?_)).mp this
  exact W.subtypeL.integral_comp_comm ((π.sub hW).op_int ia v)
theorem countable_Zc_ne_bot : {c | WeakCasimirEigenspace S π c ≠ ⊥}.Countable := by
  obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose a a1 a2 a3 a4 using fun n => approx S.toLG μ (hU.mem n)
  have ia := fun n => (a1 n).cont.integrable_of_hasCompactSupport (μ := μ) (a1 n).2
  have : TopologicalSpace.SeparableSpace π.E := by
    refine TopologicalSpace.isSeparable_univ_iff.1 (TopologicalSpace.IsSeparable.mono (TopologicalSpace.IsSeparable.closure
      (TopologicalSpace.isSeparable_iUnion.2 fun n => TopologicalSpace.isSeparable_iUnion.2 fun m : ℕ =>
      ((hc _ (ia n) (a1 n).cont (a1 n).2).isCompact_closure_image_closedBall (𝕜₁ := ℂ)
        (f := (π.op μ (ia n)).toLinearMap) m).isSeparable)) fun v _ => Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨n, hn⟩ := hU.mem_iff.1 ((((π.cont v).sub (continuous_const (y := v))).norm.tendsto' 1 0
      (by simp [π.one])).eventually_le_const (half_pos h))
    obtain ⟨m, hm⟩ := exists_nat_ge ‖v‖
    refine ⟨_, Set.mem_iUnion₂.2 ⟨n, m, subset_closure ⟨v, mem_closedBall_zero_iff.2 hm, rfl⟩⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (near (by simpa using (ia n).re) (fun _ => a2 n _) (a3 n) (π.op_int (ia n) v) fun g hg => hn (a4 n g hg)).trans_lt
      (half_lt_self h)
  have : ∀ c : {c | WeakCasimirEigenspace S π c ≠ ⊥}, ∃ v ∈ WeakCasimirEigenspace S π c, ‖v‖ = 1 := fun c => by
    obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 c.2
    exact ⟨_, Submodule.smul_mem _ ((‖v‖ : ℂ)⁻¹) hv, norm_smul_inv_norm v0⟩
  choose v v1 v2 using this
  refine Pairwise.countable_of_isOpen_disjoint (s := fun c => Metric.ball (v c) (1 / 2)) (fun c c' h => ?_)
    (fun _ => Metric.isOpen_ball) fun _ => Metric.nonempty_ball.2 (by norm_num)
  refine Metric.ball_disjoint_ball ?_
  have := norm_sub_sq (𝕜 := ℂ) (v c) (v c')
  rw [Submodule.isOrtho_iff_inner_eq.1 (Zc_isOrtho_of_ne μ (Subtype.val_injective.ne h)) _ (v1 c) _ (v1 c'), v2, v2] at this
  rw [dist_eq_norm]
  simp only [map_zero] at this
  nlinarith [norm_nonneg (v c - v c')]
end UnitaryBaseChange.SmoothVectorEstimates
namespace UnitaryBaseChange
open SmoothVectorEstimates
theorem eulerPoincare_decomposition : EulerPoincareDecomposition := by
  intro G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ _ _
  refine ⟨fun π hc => ?_, fun Φ Φ' hΦ hΦ' δ _ _ w => ?_⟩
  · have h1 := ((countable_Zc_ne_bot (S := S) μ hc).union (Set.countable_range (Nat.cast : ℕ → ℝ))).to_subtype
    have h2 := ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
      (Set.subset_union_right (s := {c | WeakCasimirEigenspace S π c ≠ ⊥}))).to_subtype
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥({c | WeakCasimirEigenspace S π c ≠ ⊥} ∪ Set.range (Nat.cast : ℕ → ℝ))) := nonempty_equiv_of_countable
    have inj : Function.Injective fun m => (e m).1 := Subtype.val_injective.comp e.injective
    have key : ∀ W, π.IsClosedInvariant W → W ≠ ⊥ → ∃ m, ∃ v ∈ W, v ≠ 0 ∧ v ∈ WeakCasimirEigenspace S π (e m) := fun W hW h0 => by
      obtain ⟨c, v, a, b, d⟩ := eigen (S := S) μ hc hW h0
      obtain ⟨m, hm⟩ := e.surjective ⟨c, .inl ((Submodule.ne_bot_iff _).2 ⟨v, d, b⟩)⟩
      exact ⟨m, v, a, b, by rwa [hm]⟩
    refine ⟨fun m => WeakCasimirEigenspace S π (e m), fun m => CI_Zc _, _, inj, fun m m' h => Zc_isOrtho_of_ne μ (inj.ne h), ?_, fun m => casimirActsByScalar_Zc μ _,
      fun m δ _ _ w => Co_fd w μ (casimirActsByScalar_Zc μ _) (compactApproximateIdentity₂ μ hc S _), fun m => mem_Zc_of_intertwining μ _, fun W hW => ?_⟩
    · rw [Submodule.topologicalClosure_eq_top_iff]
      by_contra h0
      obtain ⟨m, v, a, b, d⟩ := key _ ⟨Submodule.isClosed_orthogonal _, fun g => π.orth_inv
        (iSup_le (a := (⨆ m, WeakCasimirEigenspace S π (e m)).comap (rE π g⁻¹)) fun m v hv =>
          le_iSup (fun m => WeakCasimirEigenspace S π (e m)) m ((CI_Zc _).2 _ v hv))⟩ h0
      exact b (inner_self_eq_zero.1 (a v (le_iSup (fun m => WeakCasimirEigenspace S π (e m)) m d)))
    · obtain ⟨m, v, a, b, d⟩ := key W hW.1 hW.2.1
      exact ⟨m, inf_eq_left.1 ((hW.2.2 _ inf_le_left (hW.1.inf (CI_Zc _))).resolve_left
        ((Submodule.ne_bot_iff _).2 ⟨v, ⟨a, d⟩, b⟩))⟩
  · let J := (Finset ι × δ) × (Finset ι × δ)
    let e := (Fintype.equivFin J).symm
    let a : J → G → ℂ := fun j x => ((sC S ⊗ₖ w.I) * ((Φ x).map Complex.ofReal ⊗ₖ w.W x)) j.1 j.2
    let b : J → G → ℂ := fun j y => ((Φ' y⁻¹).map Complex.ofReal ⊗ₖ w.W y⁻¹) j.2 j.1
    have kc : ∀ {Φ}, EulerPoincareKernel S μ Φ → ∀ p q, Continuous (fun x => ((Φ x).map Complex.ofReal ⊗ₖ w.W x) p q) ∧
        HasCompactSupport fun x => ((Φ x).map Complex.ofReal ⊗ₖ w.W x) p q := fun hΦ p q =>
      ⟨(locallySmooth_Phi_entry hΦ p.1 q.1).cont.mul (IsLocallySmooth.cont (w.sm p.2 q.2)), ((hΦ.cs p.1 q.1).comp_left (g := Complex.ofReal) rfl).mul_right⟩
    have ha : ∀ j, Continuous (a j) := fun j => continuous_finsetSum _ fun q _ => continuous_const.mul (kc hΦ q j.2).1
    have hb : ∀ j, Continuous (b j) ∧ HasCompactSupport (b j) := fun j =>
      ⟨(kc hΦ' j.2 j.1).1.comp continuous_inv, (kc hΦ' j.2 j.1).2.comp_homeomorph (Homeomorph.inv G)⟩
    refine ⟨_, fun j => a (e j), fun j => b (e j), fun j => ⟨ha _, ?_, hb _⟩, fun x => ?_⟩
    · refine HasCompactSupport.intro (isCompact_iUnion fun q => (kc hΦ q (e j).2).2) fun g hg => ?_
      simp only [Set.mem_iUnion, not_exists] at hg
      exact Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ (by have := image_eq_zero_of_notMem_tsupport (hg q); exact this)
    rw [e.sum_comp fun j => ∫ y, b j y * a j (x * y) ∂μ]
    refine Eq.trans ?_ (integral_finsetSum _ fun j _ =>
      ((hb j).1.fun_mul ((ha j).comp (continuous_const_mul x))).integrable_of_hasCompactSupport (hb j).2.mul_right)
    have e1 : ∀ y, ∑ j, b j y * a j (x * y) = (∑ P, ∑ Q, sC S P Q * (Φ (x * y) * Φ' y⁻¹) Q P) * (w.I * w.W x).trace := fun y => by
      have : ∑ j, b j y * a j (x * y) = ((sC S ⊗ₖ w.I) * ((Φ (x * y)).map Complex.ofReal ⊗ₖ w.W (x * y)) *
          ((Φ' y⁻¹).map Complex.ofReal ⊗ₖ w.W y⁻¹)).trace := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this, ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, mul_assoc w.I, ← map_mul, mul_inv_cancel_right,
        mul_assoc]
      simp [trace, mul_apply]
    have i1 : ∀ P Q, Integrable (fun y => (Φ (x * y) * Φ' y⁻¹) P Q) μ := fun P Q => integrable_finsetSum _ fun R _ =>
      (((hΦ.cont P R).comp (continuous_const_mul x)).mul ((hΦ'.cont R Q).comp continuous_inv)).integrable_of_hasCompactSupport
        ((hΦ'.cs R Q).comp_homeomorph (Homeomorph.inv G)).mul_left
    simp only [Function.comp, e1]
    rw [integral_mul_const, Sym.CoefficientSystem.φ]
    congr 1
    refine Eq.trans ?_ (integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => (i1 Q P).ofReal.const_mul _).symm
    refine Eq.trans ?_ (Finset.sum_congr rfl fun P _ => integral_finsetSum _ fun Q _ => (i1 Q P).ofReal.const_mul _).symm
    simp only [integral_const_mul, integral_complex_ofReal, Sym.sc, trace, diag_apply, mul_apply (M := exteriorParityMatrix ℝ * _), of_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
    rfl
end UnitaryBaseChange
end
end
