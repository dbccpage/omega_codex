import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer AdelicSymplecticBasics
theorem ex_int {X V : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [AddCommGroup V] [Module ℂ V] {φ : X → V} (hφ : IsLocallyConstant φ) (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] {J : Set X} (hJ : IsCompact J) :
    ∃ z, ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ z = ∫ x in J, ℓ (φ x) ∂ν := by
  classical
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have hf : (φ '' J).Finite := by
    rw [image_eq_range]
    exact (hφ.comp_continuous continuous_subtype_val).range_finite
  have : IsFiniteMeasure (ν.restrict J) := isFiniteMeasure_restrict.2 hJ.measure_lt_top.ne
  have hm : ∀ m, MeasurableSet (φ ⁻¹' {m}) := fun m => (hφ _).measurableSet
  refine ⟨∑ m ∈ hf.toFinset, (((ν.restrict J).real (φ ⁻¹' {m}) : ℝ) : ℂ) • m, fun ℓ => ?_⟩
  rw [setIntegral_congr_fun hJ.measurableSet (g := fun x => ∑ m ∈ hf.toFinset,
    (φ ⁻¹' {m}).indicator (fun _ => ℓ m) x), integral_finsetSum, map_sum]
  · refine Finset.sum_congr rfl fun m h => ?_
    rw [integral_indicator_const _ (hm m)]
    simp
  · exact fun m _ => (integrable_const _).indicator (hm m)
  · intro x hx
    simp only
    rw [Finset.sum_eq_single (φ x)]
    · simp
    · intro m _ h; exact indicator_of_notMem (fun h' => h (Eq.symm h')) _
    · intro h; exact absurd (hf.mem_toFinset.2 ⟨x, hx, rfl⟩) h
variable {F : Type} [Field F] [NumberField F] {d : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {x : (Fin d → Fv F v) → G}
structure IsPositiveSemidefiniteForm (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  symm : ∀ x y, B y x = starRingEnd ℂ (B x y)
  pos : ∀ x, 0 ≤ (B x x).re
theorem IsPositiveSemidefiniteForm.rad (h : IsPositiveSemidefiniteForm B) {z} (hz : B z z = 0) (w) : B w z = 0 := by
  by_contra c
  have n : 0 < Complex.normSq (B w z) := Complex.normSq_pos.2 c
  let t : ℝ := ((B w w).re + 1) / (2 * Complex.normSq (B w z))
  have := h.pos (w + (-(t * starRingEnd ℂ (B w z))) • z)
  simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, hz, h.symm w z, smul_eq_mul,
    RingHom.id_apply, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_zero, add_zero, neg_mul,
    mul_assoc, Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self, LinearMap.neg_apply, neg_zero,
    ← Complex.ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at this
  have e : t * Complex.normSq (B w z) = ((B w w).re + 1) / 2 := by simp only [t]; field_simp
  rw [e] at this; linarith
structure SemidefiniteFourierData (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ G V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (x : (Fin d → Fv F v) → G) : Prop where
  hc : Continuous ψ
  h1 : ψ ≠ 1
  sm : Smooth π
  xc : Continuous x
  xa : ∀ u w, x (u + w) = x u * x w
  psd : IsPositiveSemidefiniteForm B
  inv : ∀ u y y', B (π (x u) y) (π (x u) y') = B y y'
def IsScalingConjugation₂ (π : Representation ℂ G V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x : (Fin d → Fv F v) → G) (g : G)
    (a : GL (Fin d) (Fv F v)) (θ : ℝ) : Prop :=
  (∀ u, g * x u = x (u ᵥ* a.val) * g) ∧ ∀ y y', B (π g y) (π g y') = θ * B y y'
def FormFourierCoefficient (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ G V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (x : (Fin d → Fv F v) → G) (ξ : Fin d → Fv F v) (D : Set (Fin d → Fv F v)) (y y' : V) : ℂ :=
  ∫ u in D, (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B y (π (x u) y') ∂integralVectorHaar d v
def NormClosedBall (v : Pl F) (d : ℕ) (R : ℝ) : Set (Fin d → Fv F v) := {u | ‖u‖ ≤ R}
def perp (ψ : AddChar (Fv F v) Circle) (d : ℕ) (ρ : ℝ) : Set (Fin d → Fv F v) := {u | ∀ l, ‖l‖ ≤ ρ → ψ (u ⬝ᵥ l) = 1}
theorem dot_le (u w : Fin d → Fv F v) : ‖u ⬝ᵥ w‖ ≤ ‖u‖ * ‖w‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
    rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
theorem vol_pos {D : Set (Fin d → Fv F v)} (h : D ∈ 𝓝 0) (hc : IsCompact D) : (((integralVectorHaar d v).real D : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast ENNReal.toReal_ne_zero.2 ⟨(Measure.measure_pos_of_mem_nhds _ h).ne', hc.measure_lt_top.ne⟩
theorem normClosedBall_mem_nhds {R : ℝ} (h : 0 < R) : NormClosedBall v d R ∈ 𝓝 0 := (vec_ball_open h).mem_nhds (by simpa using h.le)
theorem add_mem_Bl_iff {R : ℝ} {u0 : Fin d → Fv F v} (h : ‖u0‖ ≤ R) (u) : u + u0 ∈ NormClosedBall v d R ↔ u ∈ NormClosedBall v d R := by
  have a : ∀ x z : Fin d → Fv F v, ‖x‖ ≤ R → ‖z‖ ≤ R → ‖x + z‖ ≤ R := fun x z a b =>
    (IsUltrametricDist.norm_add_le_max x z).trans (max_le a b)
  exact ⟨fun b => by simpa [NormClosedBall] using a _ _ b ((norm_neg u0).trans_le h), fun b => a _ _ b h⟩
variable (S : SemidefiniteFourierData ψ π B x) {ξ : Fin d → Fv F v} {D : Set (Fin d → Fv F v)}
include S
theorem SemidefiniteFourierData.x0 : x 0 = 1 := (mul_eq_left (a := x 0)).1 (by rw [← S.xa, add_zero])
theorem SemidefiniteFourierData.adj (u y y') : B (π (x u) y) y' = B y (π (x (-u)) y') := by
  rw [← S.inv u y, ← Module.End.mul_apply, ← map_mul, ← S.xa]; simp [S.x0]
theorem SemidefiniteFourierData.lc (y : V) : IsLocallyConstant fun u => π (x u) y := (orb_lc S.sm y).comp_continuous S.xc
theorem SemidefiniteFourierData.lψ {X : Type} [TopologicalSpace X] {f : X → Fv F v} (h : Continuous f) :
    IsLocallyConstant fun u => (ψ (f u) : ℂ)⁻¹ := ((char_lc S.hc).comp_continuous h).comp (·⁻¹)
theorem SemidefiniteFourierData.cont (ξ y y') : Continuous fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B y (π (x u) y') :=
  (S.lψ (by fun_prop)).continuous.mul ((S.lc y').comp (B y)).continuous
theorem SemidefiniteFourierData.perp_closed (ρ) : IsClosed (perp ψ d ρ) := by
  simp only [perp, Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_eq (S.hc.comp (by fun_prop)) continuous_const
theorem SemidefiniteFourierData.perp_bd : ∃ C, ∀ ρ, 0 < ρ → ∀ u ∈ perp ψ d ρ, ‖u‖ ≤ C / ρ := by
  obtain ⟨y0, hy⟩ : ∃ y, ψ y ≠ 1 := by
    by_contra h; push Not at h; exact S.h1 (DFunLike.ext _ _ h)
  refine ⟨‖y0‖, fun ρ hρ u hu => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => not_lt.1 fun k => ?_⟩
  have u0 : 0 < ‖u i‖ := lt_of_le_of_lt (by positivity) k
  have := hu (Pi.single i (y0 / u i)) (by
    rw [Pi.norm_single, norm_div, div_le_iff₀ u0, mul_comm, ← div_le_iff₀ hρ]; exact k.le)
  rw [dotProduct_single, mul_div_cancel₀ _ (norm_pos_iff.1 u0)] at this
  exact hy this
theorem SemidefiniteFourierData.perp_nhds {ρ : ℝ} (h : 0 < ρ) : perp ψ d ρ ∈ 𝓝 0 := by
  obtain ⟨η, a, b⟩ := char_triv' ψ S.hc
  exact mem_of_superset (normClosedBall_mem_nhds (div_pos a h)) fun u hu l hl => b _ ((dot_le u l).trans
    ((mul_le_mul hu hl (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ h.ne')))
theorem SemidefiniteFourierData.conj {g a θ} (h : IsScalingConjugation₂ π B x g a θ) (hD : MeasurableSet D) (y y') : FormFourierCoefficient ψ π B x ξ D (π g y) (π g y') =
    θ * ‖a.val.det‖ * FormFourierCoefficient ψ π B x (a.val *ᵥ ξ) ((· ᵥ* a.val) ⁻¹' D) y y' := by
  have m : MeasurableSet ((· ᵥ* a.val) ⁻¹' D) := (vecMulH a).continuous.measurable hD
  have := vec_integral_vecMul (integralVectorHaar d v) a (D.indicator fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B (π g y) (π (x u) (π g y')))
  have n : (‖a.val.det‖ : ℂ) ≠ 0 := by simpa using a.det_ne_zero
  rw [integral_indicator hD] at this
  rw [FormFourierCoefficient, FormFourierCoefficient, ← integral_indicator m, mul_comm (θ : ℂ), mul_assoc, ← integral_const_mul, ← inv_mul_eq_iff_eq_mul₀ n,
    ← Complex.ofReal_inv, ← this]
  congr 1; funext u
  by_cases e : u ᵥ* a.val ∈ D
  · rw [indicator_of_mem e, indicator_of_mem (show u ∈ (· ᵥ* a.val) ⁻¹' D from e), ← Module.End.mul_apply, ← map_mul,
      ← h.1, map_mul, Module.End.mul_apply, h.2, dotProduct_mulVec]; ring
  · rw [indicator_of_notMem e, indicator_of_notMem (show u ∉ (· ᵥ* a.val) ⁻¹' D from e), mul_zero]
theorem SemidefiniteFourierData.four (hD : IsCompact D) (ρ : ℝ) (y y') : ∫ l in NormClosedBall v d ρ, FormFourierCoefficient ψ π B x (ξ + l) D y y' ∂integralVectorHaar d v =
    (integralVectorHaar d v).real (NormClosedBall v d ρ) * FormFourierCoefficient ψ π B x ξ (D ∩ perp ψ d ρ) y y' := by
  have c : Continuous fun p : (Fin d → Fv F v) × (Fin d → Fv F v) =>
      (ψ (p.2 ⬝ᵥ (ξ + p.1)) : ℂ)⁻¹ * B y (π (x p.2) y') :=
    (S.lψ (by fun_prop)).continuous.mul (((S.lc y').comp (B y)).continuous.comp continuous_snd)
  simp only [FormFourierCoefficient]
  rw [integral_integral_swap (by
    rw [Measure.prod_restrict]; exact c.continuousOn.integrableOn_compact ((vec_ball_compact ρ).prod hD)),
    ← setIntegral_indicator (S.perp_closed ρ).measurableSet, ← integral_const_mul]
  congr 1; funext u
  simp only [dotProduct_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv, mul_right_comm _ (_⁻¹ : ℂ),
    integral_const_mul]
  by_cases e : u ∈ perp ψ d ρ
  · rw [indicator_of_mem e, setIntegral_congr_fun (s := NormClosedBall v d ρ) (meas_ball ρ) (g := fun _ => (1 : ℂ)) fun l hl => by simp [e l hl]]
    simp [mul_comm, NormClosedBall]
  · obtain ⟨l, a, b⟩ : ∃ l, ‖l‖ ≤ ρ ∧ ψ (u ⬝ᵥ l) ≠ 1 := by simpa [perp] using e
    have := integral_char_ball_vec (integralVectorHaar d v) (ψ⁻¹.compAddMonoidHom
      (AddMonoidHom.mk' (u ⬝ᵥ ·) (dotProduct_add u))) a (by simpa [AddChar.map_neg_eq_inv] using b)
    rw [indicator_of_notMem e, mul_zero, show ∫ l in NormClosedBall v d ρ, (ψ (u ⬝ᵥ l) : ℂ)⁻¹ ∂integralVectorHaar d v = 0 by
      simpa [AddChar.map_neg_eq_inv, NormClosedBall] using this, mul_zero]
theorem SemidefiniteFourierData.tr {R : ℝ} {u0} (h : ‖u0‖ ≤ R) (w y) :
    FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) w (π (x u0) y) = ψ (u0 ⬝ᵥ ξ) * FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) w y := by
  have := (measurePreserving_add_right (integralVectorHaar d v) u0).setIntegral_preimage_emb (measurableEmbedding_addRight u0)
    (fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B w (π (x u) y)) (NormClosedBall v d R)
  rw [show (· + u0) ⁻¹' NormClosedBall v d R = NormClosedBall v d R from Set.ext (add_mem_Bl_iff h)] at this
  rw [FormFourierCoefficient, FormFourierCoefficient, ← this, ← integral_const_mul]
  congr 1; funext u
  simp [S.xa, AddChar.map_add_eq_mul, mul_left_comm, ← mul_assoc]
theorem SemidefiniteFourierData.symm (R : ℝ) (y y') : FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) y' y = starRingEnd ℂ (FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) y y') := by
  have := (Measure.measurePreserving_neg (integralVectorHaar d v)).setIntegral_preimage_emb (measurableEmbedding_neg)
    (fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ * B y' (π (x u) y)) (NormClosedBall v d R)
  rw [show Neg.neg ⁻¹' NormClosedBall v d R = NormClosedBall v d R from Set.ext fun u => by simp [NormClosedBall]] at this
  rw [FormFourierCoefficient, FormFourierCoefficient, ← this, ← integral_conj]
  congr 1; funext u
  rw [map_mul, ← S.psd.symm, S.adj, neg_dotProduct, AddChar.map_neg_eq_inv, ← Circle.coe_inv (ψ _),
    ← Circle.coe_inv_eq_conj, Circle.coe_inv (ψ _)⁻¹]
def SemidefiniteFourierData.L (hD : IsCompact D) (ξ : Fin d → Fv F v) (w : V) : V →ₗ[ℂ] ℂ where
  toFun := FormFourierCoefficient ψ π B x ξ D w
  map_add' y y' := by
    simp only [FormFourierCoefficient, map_add, mul_add]
    exact integral_add ((S.cont ξ w y).continuousOn.integrableOn_compact hD)
      ((S.cont ξ w y').continuousOn.integrableOn_compact hD)
  map_smul' c y := by simp [FormFourierCoefficient, mul_left_comm _ c, integral_const_mul]
theorem SemidefiniteFourierData.formFourierCoefficient_eq_measure_mul (hD : IsCompact D) (ξ) (y : V) : ∃ z, (∀ w, B w z = FormFourierCoefficient ψ π B x ξ D w y) ∧ ∀ R ξ' w, D ⊆ NormClosedBall v d R →
    (∀ u ∈ D, ψ (u ⬝ᵥ ξ') = ψ (u ⬝ᵥ ξ)) →
    FormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w z = (integralVectorHaar d v).real D * FormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w y := by
  obtain ⟨z, hz⟩ := ex_int (φ := fun u => (ψ (u ⬝ᵥ ξ) : ℂ)⁻¹ • π (x u) y)
    (((S.lψ (f := (· ⬝ᵥ ξ)) (by fun_prop)).prodMk (S.lc y)).comp fun p => p.1 • p.2) (integralVectorHaar d v) hD
  refine ⟨z, fun w => by simp [hz, FormFourierCoefficient], fun R ξ' w l e => (hz (S.L (vec_ball_compact R) ξ' w)).trans ?_⟩
  rw [setIntegral_congr_fun hD.measurableSet (g := fun _ => FormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w y) fun u hu => by
    simp only [map_smul, smul_eq_mul]
    rw [show S.L (vec_ball_compact R) ξ' w _ = _ from S.tr (l hu) w y, e u hu, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]]
  simp
theorem SemidefiniteFourierData.sq (R : ℝ) (y : V) : ∃ z, (∀ w, B w z = FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) w y) ∧
    B z z = (integralVectorHaar d v).real (NormClosedBall v d R) * FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) y y := by
  obtain ⟨z, a, b⟩ := S.formFourierCoefficient_eq_measure_mul (vec_ball_compact R) ξ y
  refine ⟨z, a, ?_⟩
  rw [show B z z = FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) z y from a z, S.symm, b R ξ y subset_rfl fun _ _ => rfl, map_mul,
    ← S.symm, Complex.conj_ofReal]; rfl
theorem SemidefiniteFourierData.mono (hD : IsCompact D) (h0 : D ∈ 𝓝 0) {y} (h : ∀ w, FormFourierCoefficient ψ π B x ξ D w y = 0) {R ξ'} (l : D ⊆ NormClosedBall v d R)
    (e : ∀ u ∈ D, ψ (u ⬝ᵥ ξ') = ψ (u ⬝ᵥ ξ)) (w) : FormFourierCoefficient ψ π B x ξ' (NormClosedBall v d R) w y = 0 := by
  obtain ⟨z, a, b⟩ := S.formFourierCoefficient_eq_measure_mul hD ξ y
  have := b R ξ' w l e
  rw [FormFourierCoefficient, show (fun u => _) = fun _ => (0 : ℂ) from funext fun u => by
    rw [← neg_neg u, ← S.adj, a, h, mul_zero], integral_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (vol_pos h0 hD)
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {d : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {B B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
  {x : (Fin d → Fv F v) → G} {ξ : Fin d → Fv F v}
def Tr (π : Representation ℂ G V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x : (Fin d → Fv F v) → G) (ξ : Fin d → Fv F v) : Prop :=
  ∀ s ∈ 𝓝 (1 : G), ∀ᶠ l in 𝓝 (0 : Fin d → Fv F v), ∃ k ∈ s, ∃ a, IsScalingConjugation₂ π B x k a 1 ∧ ‖a.val.det‖ = 1 ∧
    a.val *ᵥ ξ = ξ + l ∧ ∀ u, u ᵥ* a.val = u + (u ⬝ᵥ l) • ξ
def Lat (b : GL (Fin d) (Fv F v)) (R : ℝ) : Set (Fin d → Fv F v) := (· ᵥ* b.val) ⁻¹' NormClosedBall v d R
theorem Lat_one (R : ℝ) : Lat (1 : GL (Fin d) (Fv F v)) R = NormClosedBall v d R := Set.ext fun u => by simp [Lat]
theorem Lat_cpt (b : GL (Fin d) (Fv F v)) (R : ℝ) : IsCompact (Lat b R) :=
  (vecMulH b).isCompact_preimage.2 (vec_ball_compact R)
theorem Lat_nhds (b : GL (Fin d) (Fv F v)) {R : ℝ} (h : 0 < R) : Lat b R ∈ 𝓝 0 :=
  (vecMulH b).continuous.continuousAt.preimage_mem_nhds (by simpa [vecMulH] using normClosedBall_mem_nhds h)
theorem exists_norm_vecMul_le (M : Matrix (Fin d) (Fin d) (Fv F v)) : ∃ C, 0 ≤ C ∧ ∀ u, ‖u ᵥ* M‖ ≤ ‖u‖ * C :=
  ⟨‖fun j i => M i j‖, norm_nonneg _, fun u => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (dot_le u _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun j i => M i j) j) (norm_nonneg _))⟩
variable (S : SemidefiniteFourierData ψ π B x) (T : Tr π B x ξ)
include S T
theorem SemidefiniteFourierData.stab (b : GL (Fin d) (Fv F v)) (y y' : V) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop,
    FormFourierCoefficient ψ π B x ξ (Lat b R) y y' = FormFourierCoefficient ψ π B x ξ (perp ψ d ρ) y y' := by
  obtain ⟨C1, p1, h1⟩ := exists_norm_vecMul_le (b⁻¹).val
  obtain ⟨C2, p2, h2⟩ := exists_norm_vecMul_le b.val
  obtain ⟨C, hC⟩ := S.perp_bd
  have c : Continuous fun l : Fin d → Fv F v => C1 * ‖l‖ * ‖ξ ᵥ* b.val‖ := by fun_prop
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 ((T _ (inter_mem ((S.sm y).mem_nhds (by simp))
    ((S.sm y').mem_nhds (by simp)))).and (c.continuousAt.eventually_lt_const (u := 1) (by simp)))
  filter_upwards [Ioo_mem_nhdsGT e0] with ρ hρ
  filter_upwards [eventually_ge_atTop (C / ρ * C2)] with R hR
  have sub : perp ψ d ρ ⊆ Lat b R := fun u hu =>
    (h2 u).trans ((mul_le_mul_of_nonneg_right (hC ρ hρ.1 u hu) p2).trans hR)
  have := S.four (ξ := ξ) (Lat_cpt b R) ρ y y'
  rw [setIntegral_congr_fun (s := NormClosedBall v d ρ) (meas_ball ρ) (g := fun _ => FormFourierCoefficient ψ π B x ξ (Lat b R) y y') fun l hl => by
    obtain ⟨⟨k, hk, a, a1, a2, a3, a4⟩, lt⟩ := hε (y := l) (by simpa using lt_of_le_of_lt hl hρ.2)
    have := S.conj (ξ := ξ) a1 (Lat_cpt b R).measurableSet y y'
    rw [show π k y = y from hk.1, show π k y' = y' from hk.2, a2, a3] at this
    simp only [this, Complex.ofReal_one, one_mul]
    congr 1
    ext u
    simp only [Lat, mem_preimage, a4, add_vecMul, smul_vecMul, NormClosedBall, mem_setOf_eq]
    by_cases z : u = 0
    · simp [z]
    have u0 : 0 < ‖u ᵥ* b.val‖ := norm_pos_iff.2 fun e => z ((vecMulH b).injective (e.trans (zero_vecMul b.val).symm))
    have : ‖(u ⬝ᵥ l) • ξ ᵥ* b.val‖ < ‖u ᵥ* b.val‖ := by
      have := h1 (u ᵥ* b.val)
      rw [vecMul_vecMul, Units.mul_inv, vecMul_one] at this
      rw [norm_smul]
      calc _ ≤ ‖u ᵥ* b.val‖ * C1 * ‖l‖ * ‖ξ ᵥ* b.val‖ := by gcongr; exact (dot_le u l).trans (by gcongr)
        _ = ‖u ᵥ* b.val‖ * (C1 * ‖l‖ * ‖ξ ᵥ* b.val‖) := by ring
        _ < _ := mul_lt_of_lt_one_right u0 lt
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le],
    inter_eq_right.2 sub] at this
  exact mul_left_cancel₀ (vol_pos (normClosedBall_mem_nhds hρ.1) (vec_ball_compact ρ)) (by simpa using this)
omit S T in
def Der (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ G V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (x : (Fin d → Fv F v) → G) (ξ : Fin d → Fv F v) (B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ b y y', ∀ᶠ R in atTop, B' y y' = FormFourierCoefficient ψ π B x ξ (Lat b R) y y'
theorem SemidefiniteFourierData.der : ∃ B', IsPositiveSemidefiniteForm B' ∧ Der ψ π B x ξ B' := by
  have : ∀ y y', ∃ c, ∀ b, ∀ᶠ R in atTop, c = FormFourierCoefficient ψ π B x ξ (Lat b R) y y' := fun y y' => by
    obtain ⟨ρ, h⟩ := (S.stab T 1 y y').exists
    refine ⟨FormFourierCoefficient ψ π B x ξ (perp ψ d ρ) y y', fun b => ?_⟩
    obtain ⟨ρ', a, a'⟩ := ((S.stab T 1 y y').and (S.stab T b y y')).exists
    filter_upwards [h, a, a'] with R x y z
    rw [← x, y, z]
  choose f hf using this
  have h1 : ∀ y y', ∀ᶠ R in atTop, f y y' = FormFourierCoefficient ψ π B x ξ (NormClosedBall v d R) y y' := fun y y' => by
    simpa only [Lat_one] using hf y y' 1
  have sy : ∀ y y', f y' y = starRingEnd ℂ (f y y') := fun y y' => by
    obtain ⟨R, a, b⟩ := ((h1 y y').and (h1 y' y)).exists
    rw [a, b, S.symm]
  have ad : ∀ w y y', f w (y + y') = f w y + f w y' := fun w y y' => by
    obtain ⟨R, a, b, c⟩ := ((h1 w y).and ((h1 w y').and (h1 w (y + y')))).exists
    rw [a, b, c]; exact (S.L (vec_ball_compact R) ξ w).map_add _ _
  have sm : ∀ (c : ℂ) w y, f w (c • y) = c • f w y := fun c w y => by
    obtain ⟨R, a, b⟩ := ((h1 w y).and (h1 w (c • y))).exists
    rw [a, b]; exact (S.L (vec_ball_compact R) ξ w).map_smul _ _
  refine ⟨LinearMap.mk₂'ₛₗ _ _ f (fun a b c => by rw [sy, ad, map_add, ← sy, ← sy])
    (fun c a b => by rw [sy, sm, smul_eq_mul, map_mul, ← sy, smul_eq_mul]) ad sm, ⟨sy, fun y => ?_⟩,
    fun b y y' => hf y y' b⟩
  obtain ⟨R, a, b⟩ := ((h1 y y).and (eventually_gt_atTop 0)).exists
  obtain ⟨z, -, e⟩ := S.sq (ξ := ξ) R y
  have := S.psd.pos z
  rw [e, ← a, Complex.re_ofReal_mul] at this
  exact nonneg_of_mul_nonneg_right this (lt_of_le_of_ne measureReal_nonneg
    (by exact_mod_cast (vol_pos (normClosedBall_mem_nhds b) (vec_ball_compact R)).symm))
omit T
variable (H : Der ψ π B x ξ B')
include H
theorem SemidefiniteFourierData.der_conj {g a θ} (h : IsScalingConjugation₂ π B x g a θ) (e : a.val *ᵥ ξ = ξ) (y y') :
    B' (π g y) (π g y') = (θ * ‖a.val.det‖ : ℝ) * B' y y' := by
  obtain ⟨R, p, q⟩ := ((H 1 (π g y) (π g y')).and (H a y y')).exists
  rw [p, q, Lat_one, S.conj (D := NormClosedBall v d R) h (meas_ball R), e]; simp [Lat]
theorem SemidefiniteFourierData.der_tr (u w y) : B' w (π (x u) y) = ψ (u ⬝ᵥ ξ) * B' w y := by
  obtain ⟨R, p, q, r⟩ := ((H 1 w (π (x u) y)).and ((H 1 w y).and (eventually_ge_atTop ‖u‖))).exists
  rw [p, q, Lat_one, S.tr r]
theorem SemidefiniteFourierData.der_eq {h : G} {κ : ℂ} (e : ∀ w y, B w (π h y) = κ * B w y) (w y) : B' w (π h y) = κ * B' w y := by
  obtain ⟨R, p, q⟩ := ((H 1 w (π h y)).and (H 1 w y)).exists
  rw [p, q, FormFourierCoefficient, FormFourierCoefficient, ← integral_const_mul]
  congr 1; funext u
  rw [← neg_neg u, ← S.adj, ← S.adj, e]; ring
theorem SemidefiniteFourierData.der_zero (h0 : B' = 0) (tr : ∀ η ≠ 0, ∃ g a θ, θ ≠ 0 ∧ IsScalingConjugation₂ π B x g a θ ∧ a.val *ᵥ ξ = η) (u0 w y) :
    B w (π (x u0) y) = B w y := by
  rw [← sub_eq_zero, ← map_sub]
  generalize hz : π (x u0) y - y = z
  have pt : ∀ η, ∃ D, IsCompact D ∧ D ∈ 𝓝 0 ∧ ∀ w, FormFourierCoefficient ψ π B x η D w z = 0 := fun η => by
    by_cases e : η = 0
    · refine ⟨NormClosedBall v d (‖u0‖ + 1), vec_ball_compact _, normClosedBall_mem_nhds (by positivity), fun w => ?_⟩
      have := (S.L (vec_ball_compact (‖u0‖ + 1)) η w).map_sub (π (x u0) y) y
      rw [hz, show S.L (vec_ball_compact _) η w (π (x u0) y) = _ from S.tr (by simp) w y, e] at this
      rw [e]; exact this.trans (by simp; exact sub_self _)
    obtain ⟨g, a, θ, t0, cj, rfl⟩ := tr η e
    obtain ⟨R, p, q⟩ := ((H 1 (π g z) (π g z)).and (eventually_gt_atTop 0)).exists
    obtain ⟨z', e1, e2⟩ := S.sq (ξ := ξ) R (π g z)
    rw [Lat_one] at p
    rw [← p, h0] at e2
    refine ⟨Lat a R, Lat_cpt a R, Lat_nhds a q, fun w => ?_⟩
    have := S.conj (ξ := ξ) (D := NormClosedBall v d R) cj (meas_ball R) w z
    rw [show FormFourierCoefficient ψ π B x ξ _ _ _ = _ from (e1 _).symm, S.psd.rad (by simpa using e2)] at this
    simpa [t0, a.det_ne_zero, Lat] using this
  obtain ⟨C, hC⟩ := S.perp_bd
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (((S.lc z).isOpen_fiber (π (x 0) z)).mem_nhds rfl)
  obtain ⟨ρ, r0, r1⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_const_nhds (x := C).div_atTop tendsto_id).eventually_lt_const e0)).exists
  obtain ⟨R0, hR⟩ : ∃ R0, ∀ R ≥ R0, ∀ η ∈ NormClosedBall v d ρ, FormFourierCoefficient ψ π B x η (NormClosedBall v d R) w z = 0 := by
    refine (vec_ball_compact ρ).induction_on (p := fun A => ∃ R0, ∀ R ≥ R0, ∀ η ∈ A, FormFourierCoefficient ψ π B x η (NormClosedBall v d R) w z = 0)
      ⟨0, by simp⟩ (fun _ _ t ⟨R, h⟩ => ⟨R, fun R' a η b => h R' a η (t b)⟩)
      (fun _ _ ⟨R, h⟩ ⟨R', h'⟩ => ⟨max R R', fun Q a η b =>
        b.elim (h Q (le_of_max_le_left a) η) (h' Q (le_of_max_le_right a) η)⟩) fun η _ => ?_
    obtain ⟨D, a, b, c⟩ := pt η
    obtain ⟨R1, d1⟩ := a.isBounded.subset_closedBall_lt 0 0
    have n := S.perp_nhds d1.1
    refine ⟨(· - η) ⁻¹' perp ψ d R1, mem_nhdsWithin_of_mem_nhds
      ((continuous_sub_right η).continuousAt.preimage_mem_nhds (by simpa using n)), R1, fun R hR η' h' => ?_⟩
    refine S.mono a b c (fun u hu => le_trans (by simpa using d1.2 hu) hR) (fun u hu => ?_) w
    have := h' u (by simpa using d1.2 hu)
    rw [show η' = η + (η' - η) by simp, dotProduct_add, AddChar.map_add_eq_mul, dotProduct_comm u (η' - η), this,
      mul_one]
  have sub : perp ψ d ρ ⊆ NormClosedBall v d (max R0 (C / ρ)) := fun u hu => (hC ρ r0 u hu).trans (le_max_right _ _)
  have := S.four (ξ := 0) (D := NormClosedBall v d (max R0 (C / ρ))) (vec_ball_compact (max R0 (C / ρ))) ρ w z
  rw [setIntegral_congr_fun (s := NormClosedBall v d ρ) (meas_ball ρ) (g := fun _ => 0) fun l hl => by
      rw [zero_add]; exact hR _ (le_max_left _ _) l hl, integral_zero,
    show _ ∩ perp ψ d ρ = _ from inter_eq_right.2 sub, FormFourierCoefficient,
    setIntegral_congr_fun (S.perp_closed ρ).measurableSet (g := fun _ => B w z) fun u hu => by
      have : π (x u) z = π (x 0) z := hε (by simpa using (hC ρ r0 u hu).trans_lt r1)
      simp [this, S.x0]] at this
  have p1 := vol_pos (normClosedBall_mem_nhds (v := v) (d := d) r0) (vec_ball_compact ρ)
  have p2 := vol_pos (S.perp_nhds r0) ((vec_ball_compact _).of_isClosed_subset (S.perp_closed ρ) sub)
  simpa [p1, p2] using this
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
