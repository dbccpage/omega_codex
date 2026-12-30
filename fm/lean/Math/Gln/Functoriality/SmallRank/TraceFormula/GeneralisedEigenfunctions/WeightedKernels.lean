import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PeriodicExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
section
open scoped InnerProductSpace
open MeasureTheory Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S

def WeightedKernelGeneralisedEigenfunction : Prop := ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ] (r m : ℕ)
  (𝒞 : Submodule ℂ (L2 Y μ r)) (K : Fin m → L2 Y μ r →L[ℂ] L2 Y μ r)
  (a : Fin m → Y → Y → Fin r → Fin r → ℂ) (i₀ : Fin m) (w : Y → ℝ), IsClosed (𝒞 : Set (L2 Y μ r)) → IsCommutingNormalFamily K →
  (∀ i c, c ∈ 𝒞 → K i c ∈ 𝒞) → (∀ i c, c ∈ 𝒞 → star (K i) c ∈ 𝒞) →
  (∀ i, HasKer (K i) (a i)) → (∀ i, Measurable fun p : Y × Y => a i p.1 p.2) → Measurable w → (∀ y, 0 < w y) →
  Integrable (fun p : Y × Y => w p.1 ^ 2 * ∑ k, ∑ l, ‖a i₀ p.1 p.2 k l‖ ^ 2) (μ.prod μ) →
  (∀ i, ∃ B : L2 Y μ r →L[ℂ] L2 Y μ r, HasKer B (fun y y' p q => (w y / w y') * a i y y' p q)) →
  ∀ x ∈ JSs 𝒞 K, x i₀ ≠ 0 → ∀ ε > 0, ∃ x' ∈ JSs 𝒞 K, ‖x' - x‖ < ε ∧
    ∃ F : Y → Fin r → ℂ, Measurable F ∧ ¬ (F =ᵐ[μ] 0) ∧ Integrable (fun y => w y ^ 2 * ∑ k, ‖F y k‖ ^ 2) μ ∧
      (∀ i, ∀ᵐ y ∂μ, ∀ p, ∫ y', ∑ q, a i y y' p q * F y' q ∂μ = x' i * F y p) ∧
      ∀ g : L2 Y μ r, g ∈ 𝒞ᗮ → Integrable (fun y => (∑ k, ‖(g : Y → EuclideanSpace ℂ (Fin r)) y k‖ ^ 2) / w y ^ 2) μ →
        ∫ y, ∑ k, (starRingEnd ℂ) ((g : Y → EuclideanSpace ℂ (Fin r)) y k) * F y k ∂μ = 0

namespace OrthogonalRestriction
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {m : ℕ}

def rs (U : Submodule ℂ V) (T : V →L[ℂ] V) (h : ∀ v ∈ U, T v ∈ U) : U →L[ℂ] U :=
  (T.comp U.subtypeL).codRestrict U (fun v => h v v.2)

@[simp] theorem coe_restrict_apply₂ (U : Submodule ℂ V) (T : V →L[ℂ] V) (h : ∀ v ∈ U, T v ∈ U) (v : U) :
    ((rs U T h v : U) : V) = T v := rfl

theorem orth_inv (U : Submodule ℂ V) (T : V →L[ℂ] V) (h : ∀ v ∈ U, star T v ∈ U) :
    ∀ v ∈ Uᗮ, T v ∈ Uᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  exact hv _ (h u hu)

theorem star_restrict (U : Submodule ℂ V) [CompleteSpace U] (T : V →L[ℂ] V) (h : ∀ v ∈ U, T v ∈ U)
    (h' : ∀ v ∈ U, star T v ∈ U) : star (rs U T h) = rs U (star T) h' := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [Submodule.coe_inner, coe_restrict_apply₂]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem commutingNormal_restrict (U : Submodule ℂ V) [CompleteSpace U] (K : Fin m → V →L[ℂ] V) (hK : IsCommutingNormalFamily K)
    (h : ∀ i, ∀ v ∈ U, K i v ∈ U) (h' : ∀ i, ∀ v ∈ U, star (K i) v ∈ U) :
    IsCommutingNormalFamily (fun i => rs U (K i) (h i)) := by
  intro i j
  rw [star_restrict U (K j) (h j) (h' j)]
  constructor
  · ext1 v; apply Subtype.ext
    have := congrArg (fun T : V →L[ℂ] V => T v) (hK i j).1
    simpa using this
  · ext1 v; apply Subtype.ext
    have := congrArg (fun T : V →L[ℂ] V => T v) (hK i j).2
    simpa using this

theorem jointApproxPointSpectrum_restrict_subset (𝒞 U : Submodule ℂ V) (hU : U ≤ 𝒞) (K : Fin m → V →L[ℂ] V) (h : ∀ i, ∀ v ∈ U, K i v ∈ U) :
    JointApproxPointSpectrum₂ (fun i => rs U (K i) (h i)) ⊆ JSs 𝒞 K := by
  intro x hx ε hε
  obtain ⟨u, hu1, hu⟩ := hx ε hε
  exact ⟨u, hU u.2, by simpa using hu1, by simpa using hu⟩

theorem star_ker (T : V →L[ℂ] V) (hn : T * star T = star T * T) (k : V) (hk : T k = 0) :
    star T k = 0 := by
  have h1 : ⟪star T k, star T k⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_apply, hn,
      ContinuousLinearMap.mul_apply, hk, map_zero, inner_zero_right]
  exact inner_self_eq_zero.mp h1

theorem range_orth (T : V →L[ℂ] V) (hn : T * star T = star T * T) (u : V) :
    T u ∈ (LinearMap.ker (T : V →ₗ[ℂ] V))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro k hk
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    star_ker T hn k hk, inner_zero_left]

theorem mem_jointApproxPointSpectrum_restrict_of_ne_zero (𝒞 : Submodule ℂ V) (K : Fin m → V →L[ℂ] V) (hK : IsCommutingNormalFamily K)
    (hinv : ∀ i c, c ∈ 𝒞 → K i c ∈ 𝒞) (i₀ : Fin m) (H : Submodule ℂ V)
    (hH : H = 𝒞 ⊓ (LinearMap.ker (K i₀ : V →ₗ[ℂ] V))ᗮ) (h : ∀ i, ∀ v ∈ H, K i v ∈ H)
    (x : Fin m → ℂ) (hx : x ∈ JSs 𝒞 K) (hx0 : x i₀ ≠ 0) : x ∈ JointApproxPointSpectrum₂ (fun i => rs H (K i) (h i)) := by
  intro ε hε
  set c := ‖x i₀‖ with hc_def
  have hc : 0 < c := norm_pos_iff.mpr hx0
  set L := ‖K i₀‖ + 1 with hL_def
  have hL : 0 < L := by positivity
  set δ := min (c / 2) (ε * c / (2 * L)) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨u, huC, hu1, hu⟩ := hx δ hδ
  set v := K i₀ u with hv_def
  have hvH : v ∈ H := by rw [hH]; exact ⟨hinv i₀ u huC, range_orth _ (hK i₀ i₀).2 u⟩
  have hcomm : ∀ i, K i v - x i • v = K i₀ (K i u - x i • u) := by
    intro i
    have := congrArg (fun T : V →L[ℂ] V => T u) (hK i₀ i).1
    simp at this
    simp [v, map_sub, map_smul, this]
  have hS : ∑ i, ‖K i v - x i • v‖ ≤ ‖K i₀‖ * ∑ i, ‖K i u - x i • u‖ := by
    rw [Finset.mul_sum]; gcongr with i; rw [hcomm]; exact (K i₀).le_opNorm _
  have hv : c / 2 ≤ ‖v‖ := by
    have h1 : ‖v - x i₀ • u‖ < c / 2 := lt_of_le_of_lt (Finset.single_le_sum
      (f := fun i => ‖K i u - x i • u‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i₀))
      (lt_of_lt_of_le hu (min_le_left _ _))
    have h2 : ‖x i₀ • u‖ = c := by rw [norm_smul, hu1, mul_one]
    have h3 := norm_sub_norm_le (x i₀ • u) v
    rw [norm_sub_rev] at h3; linarith
  have hvpos : 0 < ‖v‖ := by linarith
  set t : ℂ := ((‖v‖ : ℂ))⁻¹ with ht_def
  have htn : ‖t‖ = ‖v‖⁻¹ := by simp [t]
  refine ⟨⟨t • v, H.smul_mem _ hvH⟩, ?_, ?_⟩
  · show ‖t • v‖ = 1
    rw [norm_smul, htn, inv_mul_cancel₀ hvpos.ne']
  · show ∑ i, ‖K i (t • v) - x i • (t • v)‖ < ε
    have e1 : ∀ i, ‖K i (t • v) - x i • (t • v)‖ = ‖v‖⁻¹ * ‖K i v - x i • v‖ := by
      intro i; rw [map_smul, smul_comm, ← smul_sub, norm_smul, htn]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), ← Finset.mul_sum]
    have hinv2 : ‖v‖⁻¹ ≤ 2 / c := by rw [← inv_div]; exact inv_anti₀ (by positivity) hv
    have hsu : 0 ≤ ∑ i, ‖K i u - x i • u‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    calc ‖v‖⁻¹ * ∑ i, ‖K i v - x i • v‖ ≤ (2 / c) * (‖K i₀‖ * ∑ i, ‖K i u - x i • u‖) :=
          mul_le_mul hinv2 hS (Finset.sum_nonneg (fun i _ => norm_nonneg _)) (by positivity)
      _ ≤ (2 / c) * (L * ∑ i, ‖K i u - x i • u‖) := by gcongr; linarith
      _ < (2 / c) * (L * δ) := by gcongr
      _ ≤ (2 / c) * (L * (ε * c / (2 * L))) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp

end OrthogonalRestriction
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace AbstractOperatorStep
set_option linter.unusedSectionVars false
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {m : ℕ}

theorem abs_step (hg : GenEig) (𝒞 : Submodule ℂ V) (h𝒞 : IsClosed (𝒞 : Set V)) (K : Fin m → V →L[ℂ] V)
    (hK : IsCommutingNormalFamily K) (hinv : ∀ i c, c ∈ 𝒞 → K i c ∈ 𝒞) (hinv' : ∀ i c, c ∈ 𝒞 → star (K i) c ∈ 𝒞)
    (i₀ : Fin m) (S : V →L[ℂ] V) (hS : ∀ h, S h = 0 → K i₀ h = 0)
    (hHS : ∀ (ι : Type) (e : ι → V), Orthonormal ℂ e →
      Summable fun j => ‖(ContinuousLinearMap.adjoint S) (e j)‖ ^ 2)
    (B : Fin m → V →L[ℂ] V) (hB : ∀ i h, B i (S h) = S (K i h))
    (x : Fin m → ℂ) (hx : x ∈ JSs 𝒞 K) (hx0 : x i₀ ≠ 0) (ε : ℝ) (hε : ε > 0) :
    ∃ x' ∈ JSs 𝒞 K, ‖x' - x‖ < ε ∧ ∃ F : V, F ≠ 0 ∧ (∀ i, B i F = x' i • F) ∧
      ∀ c, (∀ h ∈ 𝒞, ⟪c, S h⟫_ℂ = 0) → ⟪F, c⟫_ℂ = 0 := by
  set H : Submodule ℂ V := 𝒞 ⊓ (LinearMap.ker (K i₀ : V →ₗ[ℂ] V))ᗮ with hH
  have hHc : IsClosed (H : Set V) := h𝒞.inter (Submodule.isClosed_orthogonal _)
  have : CompleteSpace H := hHc.completeSpace_coe
  have kerinv : ∀ i, ∀ v ∈ LinearMap.ker (K i₀ : V →ₗ[ℂ] V), K i v ∈ LinearMap.ker (K i₀ : V →ₗ[ℂ] V) := by
    intro i v hv
    have := congrArg (fun T : V →L[ℂ] V => T v) (hK i₀ i).1
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this, hv, map_zero]
  have kerinv' : ∀ i, ∀ v ∈ LinearMap.ker (K i₀ : V →ₗ[ℂ] V),
      star (K i) v ∈ LinearMap.ker (K i₀ : V →ₗ[ℂ] V) := by
    intro i v hv
    have := congrArg (fun T : V →L[ℂ] V => T v) (hK i₀ i).2
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this, hv, map_zero]
  have hH1 : ∀ i, ∀ v ∈ H, K i v ∈ H := fun i v hv =>
    ⟨hinv i v hv.1, OrthogonalRestriction.orth_inv _ (K i) (kerinv' i) v hv.2⟩
  have hH2 : ∀ i, ∀ v ∈ H, star (K i) v ∈ H := fun i v hv =>
    ⟨hinv' i v hv.1, OrthogonalRestriction.orth_inv _ (star (K i)) (by intro u hu; rw [star_star]; exact kerinv i u hu) v hv.2⟩
  set N := fun i => OrthogonalRestriction.rs H (K i) (hH1 i) with hN_def
  have hN : IsCommutingNormalFamily N := OrthogonalRestriction.commutingNormal_restrict H K hK hH1 hH2
  set J : V →L[ℂ] H := ContinuousLinearMap.adjoint (S.comp H.subtypeL) with hJ_def
  have hJ : ∀ (h : H) (c : V), ⟪h, J c⟫_ℂ = ⟪S h, c⟫_ℂ := fun h c => by
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  set Kk : Submodule ℂ V := (LinearMap.ker (J : V →ₗ[ℂ] H))ᗮ with hKk
  have : CompleteSpace Kk := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hSK : ∀ h : H, S h ∈ Kk := by
    intro h; rw [Submodule.mem_orthogonal]; intro k hk
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
    rw [← inner_conj_symm, ← hJ, hk, inner_zero_right, map_zero]
  have hint : ∀ i c, J (star (B i) c) = star (N i) (J c) := by
    intro i c; apply ext_inner_left ℂ; intro h
    rw [hJ, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hB,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hJ]
    rfl
  have hBK : ∀ i, ∀ v ∈ Kk, B i v ∈ Kk := by
    intro i
    refine OrthogonalRestriction.orth_inv _ (B i) ?_
    intro k hk
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk ⊢
    rw [hint, hk, map_zero]
  set M := fun i => ContinuousLinearMap.adjoint (OrthogonalRestriction.rs Kk (B i) (hBK i)) with hM_def
  set J' : Kk →L[ℂ] H := J.comp Kk.subtypeL with hJ'_def
  have hint2 : ∀ i, (star (N i)).comp J' = J'.comp (M i) := by
    intro i; ext1 c; apply ext_inner_left ℂ; intro h
    simp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have e1 : ⟪h, J' (M i c)⟫_ℂ = ⟪S (K i h), (c : V)⟫_ℂ := by
      show ⟪h, J ((M i c : Kk) : V)⟫_ℂ = _
      rw [hJ]
      have : ⟪(S h : V), ((M i c : Kk) : V)⟫_ℂ = ⟪(⟨S h, hSK h⟩ : Kk), M i c⟫_ℂ := rfl
      rw [this, ContinuousLinearMap.adjoint_inner_right]
      show ⟪B i (S h), (c : V)⟫_ℂ = _
      rw [hB]
    have e2 : ⟪N i h, J' c⟫_ℂ = ⟪S (K i h), (c : V)⟫_ℂ := by
      show ⟪N i h, J (c : V)⟫_ℂ = _
      rw [hJ]; rfl
    rw [e1, e2]
  have hJle : ∀ c : V, ‖J c‖ ≤ ‖(ContinuousLinearMap.adjoint S) c‖ := by
    intro c
    have e : ((‖J c‖ : ℂ)) ^ 2 = ⟪((J c : H) : V), (ContinuousLinearMap.adjoint S) c⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right, ← hJ, inner_self_eq_norm_sq_to_K]
      rfl
    have h1 : ‖J c‖ ^ 2 ≤ ‖J c‖ * ‖(ContinuousLinearMap.adjoint S) c‖ := by
      have h2 := norm_inner_le_norm (𝕜 := ℂ) ((J c : H) : V) ((ContinuousLinearMap.adjoint S) c)
      rw [← e] at h2
      simpa using h2
    nlinarith [norm_nonneg (J c), norm_nonneg ((ContinuousLinearMap.adjoint S) c)]
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ Kk
  have hon : Orthonormal ℂ (fun j => ((b j : Kk) : V)) := by
    classical
    have := b.orthonormal; rw [orthonormal_iff_ite] at this ⊢; intro i j; rw [← this i j]; rfl
  have hsum : Summable fun j => ‖J' (b j)‖ ^ 2 :=
    (hHS _ _ hon).of_nonneg_of_le (fun _ => by positivity) (fun j => by gcongr; exact hJle _)
  have hIS : IsHilbertSchmidt₂ J' := ⟨w, b, hsum⟩
  have hne : ∀ j, ‖J' (b j)‖ ^ 2 ≠ 0 := by
    intro j h
    have h0 : J' (b j) = 0 := by simpa using h
    have hk : ((b j : Kk) : V) ∈ LinearMap.ker (J : V →ₗ[ℂ] H) := h0
    have h3 : ((b j : Kk) : V) = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hk (b j).2)
    have h1 := b.orthonormal.1 j
    rw [show ‖b j‖ = ‖((b j : Kk) : V)‖ from rfl, h3, norm_zero] at h1
    exact zero_ne_one h1
  have hcount : (Set.univ : Set w).Countable := by
    have := hsum.countable_support
    rwa [show Function.support (fun j => ‖J' (b j)‖ ^ 2) = Set.univ from
      Set.eq_univ_of_forall (fun j => hne j)] at this
  haveI : Countable w := Set.countable_univ_iff.mp hcount
  haveI : TopologicalSpace.SeparableSpace Kk := by
    have h1 : TopologicalSpace.IsSeparable (Submodule.span ℂ (Set.range b) : Set Kk) :=
      (Set.countable_range b).isSeparable.span
    have h2 : TopologicalSpace.IsSeparable (Set.univ : Set Kk) := by
      have := h1.closure
      rwa [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at this
    exact TopologicalSpace.isSeparable_univ_iff.mp h2
  have hden : Dense (Set.range J') := by
    have : (LinearMap.range (J' : Kk →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro h hh
      rw [Submodule.mem_orthogonal] at hh
      have h0 := hh (J' ⟨S h, hSK h⟩) ⟨_, rfl⟩
      have h1 : ⟪h, J (S h)⟫_ℂ = 0 := by
        rw [← inner_conj_symm]; rw [show J (S h) = J' ⟨S h, hSK h⟩ from rfl, h0, map_zero]
      rw [hJ] at h1
      have hk : (h : V) ∈ LinearMap.ker (K i₀ : V →ₗ[ℂ] V) := hS h (inner_self_eq_zero.mp h1)
      have h4 : (h : V) = 0 := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hk h.2.2)
      exact Subtype.ext h4
    have h5 := Submodule.dense_iff_topologicalClosure_eq_top.mpr this
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at h5
  have hxN : x ∈ JointApproxPointSpectrum₂ N := OrthogonalRestriction.mem_jointApproxPointSpectrum_restrict_of_ne_zero 𝒞 K hK hinv i₀ H rfl hH1 x hx hx0
  obtain ⟨x', hx'N, hxx, f, hf0, -, hfM⟩ := hg H Kk m N J' M hN hIS hden hint2 x hxN ε hε
  refine ⟨x', OrthogonalRestriction.jointApproxPointSpectrum_restrict_subset 𝒞 H inf_le_left K hH1 hx'N, hxx, ?_⟩
  set F : Kk := (InnerProductSpace.toDual ℂ Kk).symm f with hF_def
  have hF : ∀ c, ⟪F, c⟫_ℂ = f c := fun c => InnerProductSpace.toDual_symm_apply
  refine ⟨(F : V), ?_, ?_, ?_⟩
  · intro h0
    apply hf0
    have : F = 0 := Subtype.ext h0
    ext1 c; rw [← hF, this, inner_zero_left]; rfl
  · intro i
    have e : OrthogonalRestriction.rs Kk (B i) (hBK i) F = x' i • F := by
      apply ext_inner_right ℂ; intro c
      rw [← ContinuousLinearMap.adjoint_inner_right, hF]
      rw [show (ContinuousLinearMap.adjoint (OrthogonalRestriction.rs Kk (B i) (hBK i))) c = M i c from rfl, hfM,
        inner_smul_left, hF]
      rfl
    have := congrArg Subtype.val e
    simpa using this
  · intro c hc
    have hJc : J c = 0 := by
      apply ext_inner_left ℂ; intro h
      rw [hJ, inner_zero_right, ← inner_conj_symm, hc h h.2.1, map_zero]
    exact Submodule.inner_left_of_mem_orthogonal (K := LinearMap.ker (J : V →ₗ[ℂ] H)) hJc F.2

end AbstractOperatorStep
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace KernelRowNorms
set_option linter.unusedSectionVars false
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {r : ℕ}

theorem l2norm_sq (f : L2 Y μ r) : ‖f‖ ^ 2 = ∫ y, ‖(f : Y → EuclideanSpace ℂ (Fin r)) y‖ ^ 2 ∂μ := by
  have h1 : ((‖f‖ : ℂ)) ^ 2 = ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq_to_K f).symm
  rw [L2.inner_def] at h1
  have h2 : ∫ y, ⟪(f : Y → EuclideanSpace ℂ (Fin r)) y, (f : Y → EuclideanSpace ℂ (Fin r)) y⟫_ℂ ∂μ =
      ∫ y, ((‖(f : Y → EuclideanSpace ℂ (Fin r)) y‖ ^ 2 : ℝ) : ℂ) ∂μ :=
    integral_congr_ae (ae_of_all _ fun y => by beta_reduce; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
  rw [h2, integral_complex_ofReal] at h1
  exact_mod_cast h1

def row (a0 : Y → Y → Fin r → Fin r → ℂ) (y : Y) (p : Fin r) : Y → EuclideanSpace ℂ (Fin r) :=
  fun y' => WithLp.toLp 2 (fun q => (starRingEnd ℂ) (a0 y y' p q))

theorem row_norm_sq (a0 : Y → Y → Fin r → Fin r → ℂ) (y y' : Y) (p : Fin r) :
    ‖row a0 y p y'‖ ^ 2 = ∑ q, ‖a0 y y' p q‖ ^ 2 := by
  simp [row, EuclideanSpace.norm_sq_eq]

def Gd (a0 : Y → Y → Fin r → Fin r → ℂ) (μ : Measure Y) (y : Y) : Prop :=
  Integrable (fun y' => ∑ k, ∑ l, ‖a0 y y' k l‖ ^ 2) μ

theorem aestronglyMeasurable_kernelRow (a0 : Y → Y → Fin r → Fin r → ℂ) (ha : Measurable fun p : Y × Y => a0 p.1 p.2)
    (y : Y) (p : Fin r) : AEStronglyMeasurable (row a0 y p) μ := by
  have h0 : Measurable fun y' => a0 y y' := ha.comp measurable_prodMk_left
  have hm : Measurable (fun y' => (fun q => (starRingEnd ℂ) (a0 y y' p q))) :=
    CompatibilityTheory.measurable_pi_lambda _ (fun q => Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply q).comp ((measurable_pi_apply p).comp h0)))
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hm.aestronglyMeasurable

theorem integrable_sum_norm_sq_kernelRow (a0 : Y → Y → Fin r → Fin r → ℂ) (ha : Measurable fun p : Y × Y => a0 p.1 p.2)
    (y : Y) (hy : Gd a0 μ y) (p : Fin r) : Integrable (fun y' => ∑ q, ‖a0 y y' p q‖ ^ 2) μ := by
  have h0 : Measurable fun y' => a0 y y' := ha.comp measurable_prodMk_left
  refine hy.mono' ?_ (ae_of_all _ fun y' => ?_)
  · exact (Finset.measurable_sum _ (fun q _ => (((measurable_pi_apply q).comp
      ((measurable_pi_apply p).comp h0)).norm.pow_const 2))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun q _ => by positivity))]
    exact Finset.single_le_sum (f := fun k => ∑ l, ‖a0 y y' k l‖ ^ 2)
      (fun k _ => Finset.sum_nonneg (fun l _ => by positivity)) (Finset.mem_univ p)

theorem row_memLp (a0 : Y → Y → Fin r → Fin r → ℂ) (ha : Measurable fun p : Y × Y => a0 p.1 p.2)
    (y : Y) (hy : Gd a0 μ y) (p : Fin r) : MemLp (row a0 y p) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_kernelRow a0 ha y p)).mpr ?_
  refine (integrable_sum_norm_sq_kernelRow a0 ha y hy p).congr (ae_of_all _ fun y' => ?_)
  simp only [row_norm_sq]

def kernelRowL2 (a0 : Y → Y → Fin r → Fin r → ℂ) (μ : Measure Y) (y : Y) (p : Fin r) : L2 Y μ r := by
  classical
  exact if h : (Measurable fun p : Y × Y => a0 p.1 p.2) ∧ Gd a0 μ y then
    (row_memLp a0 h.1 y h.2 p).toLp _ else 0

theorem kernelRowL2_ae_eq (a0 : Y → Y → Fin r → Fin r → ℂ) (ha : Measurable fun p : Y × Y => a0 p.1 p.2)
    (y : Y) (hy : Gd a0 μ y) (p : Fin r) :
    (kernelRowL2 a0 μ y p : Y → EuclideanSpace ℂ (Fin r)) =ᵐ[μ] row a0 y p := by
  unfold kernelRowL2
  rw [dif_pos ⟨ha, hy⟩]
  exact MemLp.coeFn_toLp _

theorem inner_kernelRowL2 (a0 : Y → Y → Fin r → Fin r → ℂ) (ha : Measurable fun p : Y × Y => a0 p.1 p.2)
    (y : Y) (hy : Gd a0 μ y) (p : Fin r) (h : L2 Y μ r) :
    ⟪kernelRowL2 a0 μ y p, h⟫_ℂ = ∫ y', ∑ q, a0 y y' p q * (h : Y → EuclideanSpace ℂ (Fin r)) y' q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelRowL2_ae_eq a0 ha y hy p] with y' hy'
  rw [hy']
  simp [row, PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

theorem norm_sq_kernelRowL2 (a0 : Y → Y → Fin r → Fin r → ℂ) (ha : Measurable fun p : Y × Y => a0 p.1 p.2)
    (y : Y) (hy : Gd a0 μ y) (p : Fin r) :
    ‖kernelRowL2 a0 μ y p‖ ^ 2 = ∫ y', ∑ q, ‖a0 y y' p q‖ ^ 2 ∂μ := by
  rw [l2norm_sq]
  apply integral_congr_ae
  filter_upwards [kernelRowL2_ae_eq a0 ha y hy p] with y' hy'
  rw [hy', row_norm_sq]

theorem sum_norm_sq_kernelRowL2_le (a0 : Y → Y → Fin r → Fin r → ℂ) (ha : Measurable fun p : Y × Y => a0 p.1 p.2)
    (y : Y) : ∑ p, ‖kernelRowL2 a0 μ y p‖ ^ 2 ≤ ∫ y', ∑ k, ∑ l, ‖a0 y y' k l‖ ^ 2 ∂μ := by
  by_cases hy : Gd a0 μ y
  · rw [integral_finset_sum _ (fun k _ => integrable_sum_norm_sq_kernelRow a0 ha y hy k)]
    exact le_of_eq (Finset.sum_congr rfl (fun p _ => norm_sq_kernelRowL2 a0 ha y hy p))
  · have h0 : ∀ p, kernelRowL2 a0 μ y p = 0 := by
      intro p; unfold kernelRowL2; rw [dif_neg (fun h => hy h.2)]
    simp only [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact integral_nonneg (fun y' => Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => by positivity)))

end KernelRowNorms
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter Topology
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace WeightedKernelExistence
set_option linter.unusedSectionVars false

theorem swap {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : V →L[ℂ] V) (C : ℝ)
    (hC : ∀ (κ : Type) (g : κ → V), Orthonormal ℂ g → ∀ t : Finset κ, ∑ j ∈ t, ‖S (g j)‖ ^ 2 ≤ C)
    (ι : Type) (e : ι → V) (he : Orthonormal ℂ e) :
    Summable fun i => ‖(ContinuousLinearMap.adjoint S) (e i)‖ ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ V
  have hpars : ∀ v : V, HasSum (fun j => ‖⟪b j, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
    intro v
    have := lp.hasSum_norm (p := 2) (by norm_num) (b.repr v)
    simp only [b.repr_apply_apply, LinearIsometryEquiv.norm_map] at this
    norm_num at this
    exact this
  have hbs : Summable fun j => ‖S (b j)‖ ^ 2 :=
    summable_of_sum_le (fun j => by positivity) (hC _ _ b.orthonormal)
  refine summable_of_sum_le (c := ∑' j, ‖S (b j)‖ ^ 2) (fun i => by positivity) ?_
  intro s
  calc ∑ i ∈ s, ‖(ContinuousLinearMap.adjoint S) (e i)‖ ^ 2
        = ∑ i ∈ s, ∑' j, ‖⟪b j, (ContinuousLinearMap.adjoint S) (e i)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl (fun i _ => (hpars _).tsum_eq.symm)
    _ = ∑' j, ∑ i ∈ s, ‖⟪b j, (ContinuousLinearMap.adjoint S) (e i)⟫_ℂ‖ ^ 2 :=
          (Summable.tsum_finsetSum (fun i _ => (hpars _).summable)).symm
    _ ≤ ∑' j, ‖S (b j)‖ ^ 2 := by
        refine (summable_sum (fun i _ => (hpars _).summable)).tsum_le_tsum (fun j => ?_) hbs
        calc ∑ i ∈ s, ‖⟪b j, (ContinuousLinearMap.adjoint S) (e i)⟫_ℂ‖ ^ 2
              = ∑ i ∈ s, ‖⟪e i, S (b j)⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl (fun i _ => by
                rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm])
          _ ≤ ‖S (b j)‖ ^ 2 := he.sum_inner_products_le _

theorem exists_S {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {r : ℕ}
    (K0 : L2 Y μ r →L[ℂ] L2 Y μ r) (a0 : Y → Y → Fin r → Fin r → ℂ) (w : Y → ℝ) (hK : HasKer K0 a0)
    (ha : Measurable fun p : Y × Y => a0 p.1 p.2) (hwm : Measurable w) (hw : ∀ y, 0 < w y)
    (hI : Integrable (fun p : Y × Y => w p.1 ^ 2 * ∑ k, ∑ l, ‖a0 p.1 p.2 k l‖ ^ 2) (μ.prod μ)) :
    ∃ S : L2 Y μ r →L[ℂ] L2 Y μ r,
      (∀ h, (S h : Y → EuclideanSpace ℂ (Fin r)) =ᵐ[μ]
        fun y => ((w y : ℂ)) • (K0 h : Y → EuclideanSpace ℂ (Fin r)) y) ∧
      (∀ h, S h = 0 → K0 h = 0) ∧
      (∀ (ι : Type) (e : ι → L2 Y μ r), Orthonormal ℂ e →
        Summable fun j => ‖(ContinuousLinearMap.adjoint S) (e j)‖ ^ 2) := by
  have hG : ∀ᵐ y ∂μ, KernelRowNorms.Gd a0 μ y := by
    filter_upwards [hI.prod_right_ae] with y hy
    have h1 := hy.const_mul ((w y ^ 2)⁻¹)
    refine h1.congr (ae_of_all _ fun y' => ?_)
    have : w y ≠ 0 := (hw y).ne'
    simp only; field_simp
  set Ψ : Y → ℝ := fun y => w y ^ 2 * ∫ y', ∑ k, ∑ l, ‖a0 y y' k l‖ ^ 2 ∂μ with hΨ_def
  have hΨ : Integrable Ψ μ := by
    refine hI.integral_prod_left.congr (ae_of_all _ fun y => ?_)
    simp only [Ψ]
    exact integral_const_mul _ _
  have hΨ0 : ∀ y, 0 ≤ Ψ y := fun y => mul_nonneg (by positivity) (integral_nonneg (fun y' => by positivity))
  have hin : ∀ h : L2 Y μ r, ∀ᵐ y ∂μ, ∀ p,
      (K0 h : Y → EuclideanSpace ℂ (Fin r)) y p = ⟪KernelRowNorms.kernelRowL2 a0 μ y p, h⟫_ℂ := by
    intro h; filter_upwards [hK h, hG] with y h1 h2 p; rw [h1 p, KernelRowNorms.inner_kernelRowL2 a0 ha y h2 p h]
  set Sf : L2 Y μ r → Y → EuclideanSpace ℂ (Fin r) :=
    fun h y => ((w y : ℂ)) • (K0 h : Y → EuclideanSpace ℂ (Fin r)) y with hSf_def
  have hSn : ∀ h, ∀ᵐ y ∂μ, ‖Sf h y‖ ^ 2 = w y ^ 2 * ∑ p, ‖⟪KernelRowNorms.kernelRowL2 a0 μ y p, h⟫_ℂ‖ ^ 2 := by
    intro h; filter_upwards [hin h] with y hy
    simp only [Sf, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, hy, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hSb : ∀ h, ∀ᵐ y ∂μ, ‖Sf h y‖ ^ 2 ≤ Ψ y * ‖h‖ ^ 2 := by
    intro h; filter_upwards [hSn h] with y hy
    rw [hy]
    have h1 : ∑ p, ‖⟪KernelRowNorms.kernelRowL2 a0 μ y p, h⟫_ℂ‖ ^ 2 ≤ (∑ p, ‖KernelRowNorms.kernelRowL2 a0 μ y p‖ ^ 2) * ‖h‖ ^ 2 := by
      rw [Finset.sum_mul]; gcongr with p; rw [← mul_pow]; gcongr; exact norm_inner_le_norm _ _
    have h2 := KernelRowNorms.sum_norm_sq_kernelRowL2_le a0 ha y (μ := μ)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
      (sq_nonneg (w y))
    refine h3.trans (le_of_eq ?_)
    simp only [Ψ]; ring
  have hSa : ∀ h, AEStronglyMeasurable (Sf h) μ := fun h =>
    (Complex.continuous_ofReal.measurable.comp hwm).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hSm : ∀ h, MemLp (Sf h) 2 μ := fun h =>
    (memLp_two_iff_integrable_sq_norm (hSa h)).mpr ((hΨ.mul_const (‖h‖ ^ 2)).mono' ((hSa h).norm.pow 2)
      (by filter_upwards [hSb h] with y hy; rw [Real.norm_of_nonneg (by positivity)]; exact hy))
  set I := ∫ y, Ψ y ∂μ with hI_def
  have hSl : ∀ h, ‖(hSm h).toLp (Sf h)‖ ≤ Real.sqrt I * ‖h‖ := by
    intro h
    have h1 : ‖(hSm h).toLp (Sf h)‖ ^ 2 ≤ I * ‖h‖ ^ 2 := by
      rw [KernelRowNorms.l2norm_sq, ← integral_mul_const]
      refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp _)) (hΨ.mul_const _) ?_
      filter_upwards [MemLp.coeFn_toLp (hSm h), hSb h] with y h1 h2
      rw [h1]; exact h2
    calc ‖(hSm h).toLp (Sf h)‖ = Real.sqrt (‖(hSm h).toLp (Sf h)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (I * ‖h‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt I * ‖h‖ := by rw [Real.sqrt_mul (integral_nonneg hΨ0), Real.sqrt_sq (norm_nonneg _)]
  let Sl : L2 Y μ r →ₗ[ℂ] L2 Y μ r :=
    { toFun := fun h => (hSm h).toLp (Sf h)
      map_add' := by
        intro h h'
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hSm (h + h')), MemLp.coeFn_toLp (hSm h),
          MemLp.coeFn_toLp (hSm h'), Lp.coeFn_add ((hSm h).toLp (Sf h)) ((hSm h').toLp (Sf h')),
          Lp.coeFn_add (K0 h) (K0 h')] with y h1 h2 h3 h4 h5
        rw [h4, Pi.add_apply, h1, h2, h3]
        simp only [Sf]
        rw [map_add, h5, Pi.add_apply, smul_add]
      map_smul' := by
        intro c h
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hSm (c • h)), MemLp.coeFn_toLp (hSm h),
          Lp.coeFn_smul c ((hSm h).toLp (Sf h)), Lp.coeFn_smul c (K0 h)] with y h1 h2 h3 h4
        rw [RingHom.id_apply, h3, Pi.smul_apply, h1, h2]
        simp only [Sf]
        rw [map_smul, h4, Pi.smul_apply, smul_comm] }
  let S := Sl.mkContinuous (Real.sqrt I) hSl
  have hSae : ∀ h, (S h : Y → EuclideanSpace ℂ (Fin r)) =ᵐ[μ] Sf h := fun h => MemLp.coeFn_toLp (hSm h)
  refine ⟨S, hSae, ?_, ?_⟩
  · intro h h0
    have h1 := hSae h
    rw [h0] at h1
    apply Lp.ext
    filter_upwards [h1, Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin r)) (p := 2) (μ := μ)] with y hy hz
    rw [hz] at hy ⊢
    have : w y ≠ 0 := (hw y).ne'
    have h2 : ((w y : ℂ)) • (K0 h : Y → EuclideanSpace ℂ (Fin r)) y = 0 := hy.symm
    rw [smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact absurd (by exact_mod_cast h2) this
    · exact h2
  · refine swap S I ?_
    intro κ g hg t
    have e1 : ∀ j, ‖S (g j)‖ ^ 2 = ∫ y, ‖Sf (g j) y‖ ^ 2 ∂μ := fun j => by
      rw [KernelRowNorms.l2norm_sq]; exact integral_congr_ae (by filter_upwards [hSae (g j)] with y hy; rw [hy])
    have hint : ∀ j, Integrable (fun y => ‖Sf (g j) y‖ ^ 2) μ := fun j =>
      (memLp_two_iff_integrable_sq_norm (hSa _)).mp (hSm _)
    rw [Finset.sum_congr rfl (fun j _ => e1 j), ← integral_finset_sum _ (fun j _ => hint j)]
    refine integral_mono_ae (integrable_finset_sum _ (fun j _ => hint j)) hΨ ?_
    have hall : ∀ᵐ y ∂μ, ∀ j ∈ t, ‖Sf (g j) y‖ ^ 2 = w y ^ 2 * ∑ p, ‖⟪KernelRowNorms.kernelRowL2 a0 μ y p, g j⟫_ℂ‖ ^ 2 :=
      (Filter.eventually_all_finset t).mpr (fun j _ => hSn (g j))
    filter_upwards [hall] with y hy
    rw [Finset.sum_congr rfl hy, ← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (w y))).trans
      (mul_le_mul_of_nonneg_left (KernelRowNorms.sum_norm_sq_kernelRowL2_le a0 ha y) (sq_nonneg _))
    gcongr with p
    exact (Finset.sum_congr rfl (fun j _ => by rw [norm_inner_symm])).trans_le
      (hg.sum_inner_products_le _)

end WeightedKernelExistence
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace ProjectionCommutation
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {m : ℕ}
theorem proj_comm (U : Submodule ℂ V) [U.HasOrthogonalProjection] (T : V →L[ℂ] V) (h : ∀ c ∈ U, T c ∈ U)
    (h' : ∀ c ∈ U, star T c ∈ U) (v : V) : U.starProjection (T v) = T (U.starProjection v) := by
  have e : v = U.starProjection v + (v - U.starProjection v) := by abel
  have h1 : T (v - U.starProjection v) ∈ Uᗮ := OrthogonalRestriction.orth_inv U T h' _ (U.sub_starProjection_mem_orthogonal v)
  have h2 : T v = T (U.starProjection v) + T (v - U.starProjection v) := by rw [← map_add, ← e]
  rw [h2, map_add, Submodule.starProjection_eq_self_iff.2 (h _ (U.starProjection_apply_mem v)),
    (Submodule.starProjection_apply_eq_zero_iff U).2 h1, add_zero]
theorem star_mul_starProjection_apply (U : Submodule ℂ V) [U.HasOrthogonalProjection] (T : V →L[ℂ] V) (h : ∀ c ∈ U, T c ∈ U)
    (h' : ∀ c ∈ U, star T c ∈ U) (v : V) :
    star (T * U.starProjection) v = star T (U.starProjection v) := by
  rw [star_mul, (isSelfAdjoint_starProjection U).star_eq, ContinuousLinearMap.mul_apply]
  exact proj_comm U (star T) h' (by simpa using h) v
theorem exists_joint_eigenvector_near_spectrum (hg : GenEig) (𝒞 : Submodule ℂ V) (h𝒞 : IsClosed (𝒞 : Set V)) (K : Fin m → V →L[ℂ] V)
    (hK : ∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c))
    (hinv : ∀ i c, c ∈ 𝒞 → K i c ∈ 𝒞) (hinv' : ∀ i c, c ∈ 𝒞 → star (K i) c ∈ 𝒞)
    (i₀ : Fin m) (S : V →L[ℂ] V) (hS : ∀ h ∈ 𝒞, S h = 0 → K i₀ h = 0)
    (hHS : ∀ (ι : Type) (e : ι → V), Orthonormal ℂ e →
      Summable fun j => ‖(ContinuousLinearMap.adjoint S) (e j)‖ ^ 2)
    (B : Fin m → V →L[ℂ] V) (hB : ∀ i, ∀ h ∈ 𝒞, B i (S h) = S (K i h))
    (x : Fin m → ℂ) (hx : x ∈ JSs 𝒞 K) (hx0 : x i₀ ≠ 0) (ε : ℝ) (hε : ε > 0) :
    ∃ x' ∈ JSs 𝒞 K, ‖x' - x‖ < ε ∧ ∃ F : V, F ≠ 0 ∧ (∀ i, B i F = x' i • F) ∧
      ∀ c, (∀ h ∈ 𝒞, ⟪c, S h⟫_ℂ = 0) → ⟪F, c⟫_ℂ = 0 := by
  have : CompleteSpace 𝒞 := h𝒞.completeSpace_coe
  set P : V →L[ℂ] V := 𝒞.starProjection with hP
  have hPm : ∀ v, P v ∈ 𝒞 := fun v => 𝒞.starProjection_apply_mem v
  have hPf : ∀ c ∈ 𝒞, P c = c := fun c hc => Submodule.starProjection_eq_self_iff.2 hc
  have hst : ∀ j v, star (K j * P) v = star (K j) (P v) := fun j v =>
    star_mul_starProjection_apply 𝒞 (K j) (fun c hc => hinv j c hc) (fun c hc => hinv' j c hc) v
  have hCN : IsCommutingNormalFamily (fun i => K i * P) := by
    intro i j
    constructor
    · ext1 v
      simp only [ContinuousLinearMap.mul_apply]
      rw [hPf _ (hinv j _ (hPm v)), hPf _ (hinv i _ (hPm v))]
      exact (hK i j _ (hPm v)).1
    · ext1 v
      simp only [ContinuousLinearMap.mul_apply]
      rw [hst j, hst j, hPf _ (hinv' j _ (hPm v)), hPf _ (hinv i _ (hPm v))]
      exact (hK i j _ (hPm v)).2
  have hJS : JSs 𝒞 (fun i => K i * P) = JSs 𝒞 K := by
    ext y
    refine forall₂_congr fun δ hδ => exists_congr fun u => and_congr_right fun hu => and_congr_right fun _ => ?_
    simp only [ContinuousLinearMap.mul_apply, hPf u hu]
  obtain ⟨x', hx', hxx, F, hF0, hFe, hFo⟩ := AbstractOperatorStep.abs_step hg 𝒞 h𝒞 (fun i => K i * P) hCN
    (fun i c hc => by simpa [hPf c hc] using hinv i c hc)
    (fun i c hc => by rw [hst i, hPf c hc]; exact hinv' i c hc) i₀ (S * P)
    (fun h h0 => by simpa using hS _ (hPm h) (by simpa using h0))
    (fun ι e he => by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) (hHS ι e he)
      have : ContinuousLinearMap.adjoint (S * P) (e j) = P (ContinuousLinearMap.adjoint S (e j)) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, (isSelfAdjoint_starProjection 𝒞).star_eq,
          ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint]
      rw [this]
      gcongr
      exact (𝒞.norm_starProjection_apply_le _))
    B (fun i h => by
      simp only [ContinuousLinearMap.mul_apply]
      rw [hPf _ (hinv i _ (hPm h))]
      exact hB i _ (hPm h))
    x (hJS ▸ hx) hx0 ε hε
  refine ⟨x', hJS ▸ hx', hxx, F, hF0, hFe, fun c hc => hFo c fun h hh => ?_⟩
  simpa [hPf h hh] using hc h hh
end ProjectionCommutation
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace AbstractIntegralOperator
open E4 PeriodicExtensionCongruence E8
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H} {r m : ℕ}
theorem abstract_integral_operator (hg : GenEig) [SigmaFinite (μ.restrict D)] (hD : IsFundamentalDomain Γ D μ)
    (𝒞 : Submodule ℂ (L2 H (μ.restrict D) r)) (h𝒞 : IsClosed (𝒞 : Set (L2 H (μ.restrict D) r)))
    (K : Fin m → L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r)
    (hK : ∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c))
    (hinv : ∀ i c, c ∈ 𝒞 → K i c ∈ 𝒞) (hinv' : ∀ i c, c ∈ 𝒞 → star (K i) c ∈ 𝒞)
    {w : H → ℝ} (hw : ∀ y, 0 < w y) (hwm : Measurable w) (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a)
    (T : Fin m → (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r))
    (hTc : ∀ i G G', G =ᵐ[μ] G' → T i G =ᵐ[μ.restrict D] T i G')
    (hKT : ∀ i, ∀ v ∈ 𝒞, (K i v : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] T i (per Γ D v))
    (hB : ∀ i, ∃ B : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r, ∀ u,
      (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • T i (gu Γ D w u) y)
    (i₀ : Fin m) (K0 : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r) (a₀ : H → H → Fin r → Fin r → ℂ)
    (hk0 : HasKer K0 a₀) (hK0 : ∀ h ∈ 𝒞, K0 h = K i₀ h) (ha : Measurable fun p : H × H => a₀ p.1 p.2)
    (hI : Integrable (fun p : H × H => w p.1 ^ 2 * ∑ k, ∑ l, ‖a₀ p.1 p.2 k l‖ ^ 2)
      ((μ.restrict D).prod (μ.restrict D)))
    (x : Fin m → ℂ) (hx : x ∈ JSs 𝒞 K) (hx0 : x i₀ ≠ 0) (ε : ℝ) (hε : ε > 0) :
    ∃ x' ∈ JSs 𝒞 K, ‖x' - x‖ < ε ∧ ∃ G : H → EuclideanSpace ℂ (Fin r), AEStronglyMeasurable G μ ∧
      (∀ γ ∈ Γ, ∀ a, G (γ * a) = G a) ∧ ¬ (G =ᵐ[μ.restrict D] 0) ∧
      ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ ≠ ⊤ ∧ (∀ i, T i G =ᵐ[μ.restrict D] fun y => x' i • G y) ∧
      ∀ g : L2 H (μ.restrict D) r, g ∈ 𝒞ᗮ →
        MemLp (fun y => (w y)⁻¹ • (g : H → EuclideanSpace ℂ (Fin r)) y) 2 (μ.restrict D) →
        ∫ y in D, ⟪G y, (g : H → EuclideanSpace ℂ (Fin r)) y⟫_ℂ ∂μ = 0 := by
  obtain ⟨S, hSae, hSk, hHS⟩ := WeightedKernelExistence.exists_S K0 a₀ w hk0 ha hwm hw hI
  choose B hBf using hB
  have hw0 : ∀ y, w y ≠ 0 := fun y => (hw y).ne'
  have hcs : ∀ (c : ℝ) (v : EuclideanSpace ℂ (Fin r)), ((c : ℂ)) • v = c • v := fun c v => by
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c v).symm
  have hin : ∀ (c : ℝ), c ≠ 0 → ∀ u v : EuclideanSpace ℂ (Fin r), ⟪c⁻¹ • u, c • v⟫_ℂ = ⟪u, v⟫_ℂ := by
    intro c hc u v
    rw [← hcs, ← hcs, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hc]
    simp
  have hBS : ∀ i, ∀ h ∈ 𝒞, B i (S h) = S (K i h) := by
    intro i h hh
    have e1 : gu Γ D w (S h) =ᵐ[μ] per Γ D (K0 h) := by
      filter_upwards [ae_per (F := EuclideanSpace ℂ (Fin r)) hD (hSae h)] with a ⟨γ, _, hp, hf⟩
      rw [gu, hf, hf, hp, hcs, hwp _ γ.2, inv_smul_smul₀ (hw0 a)]
    have hm : K0 h ∈ 𝒞 := (hK0 h hh).symm ▸ hinv i₀ h hh
    have hc : K i (K0 h) = K0 (K i h) := by
      rw [hK0 h hh, hK0 _ (hinv i h hh)]
      exact (hK i i₀ h hh).1
    refine Lp.ext ?_
    filter_upwards [hBf i (S h), hTc i _ _ e1, hKT i _ hm, hSae (K i h)] with y h1 h2 h3 h4
    rw [h1, h2, ← h3, h4, hc, hcs]
  obtain ⟨x', hx', hxx, F, hF0, hFe, hFo⟩ := ProjectionCommutation.exists_joint_eigenvector_near_spectrum hg 𝒞 h𝒞 K hK hinv hinv' i₀ S
    (fun h hh h0 => by rw [← hK0 h hh]; exact hSk h h0) hHS B hBS x hx hx0 ε hε
  have hFa : ∀ᵐ y ∂μ.restrict D, w y • gu Γ D w F y = F y := smul_gu_ae_eq hD hw hwm hwp _
  refine ⟨x', hx', hxx, gu Γ D w F, aestronglyMeasurable_gu hD hw hwm hwp (Lp.aestronglyMeasurable F),
    gu_mul_left_of_mem hD hw hwm hwp _, fun h0 => hF0 ?_, ?_, fun i => ?_, fun g hg hm => ?_⟩
  · refine Lp.ext ?_
    filter_upwards [h0, hFa, Lp.coeFn_zero (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D)] with y h1 h2 h3
    rw [h3, ← h2, h1]
    simp
  · rw [lintegral_smul_gu_eq_eLpNorm_sq hD hw hwm hwp]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top F)
  · have e : (B i F : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => x' i • F y := by
      rw [hFe i]
      exact Lp.coeFn_smul _ _
    filter_upwards [hBf i F, e, hFa] with y h1 h2 h3
    rw [h1] at h2
    rw [← h3, smul_comm] at h2
    exact smul_right_injective _ (hw0 y) h2
  · set c := hm.toLp _ with hc
    have hca : (c : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => (w y)⁻¹ • g y := hm.coeFn_toLp
    have h1 : ∀ h ∈ 𝒞, ⟪c, S h⟫_ℂ = 0 := by
      intro h hh
      have e : ⟪c, S h⟫_ℂ = ⟪g, K0 h⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hca, hSae h] with y h1 h2
        rw [h1, h2, hcs]
        exact hin _ (hw0 y) _ _
      rw [e, hK0 h hh]
      exact Submodule.inner_left_of_mem_orthogonal (hinv i₀ h hh) hg
    have h0 := hFo c h1
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hca, hFa] with y h1 h2
    rw [h1, ← h2]
    have := hin _ (inv_ne_zero (hw0 y)) (gu Γ D w F y) (g y)
    rw [inv_inv] at this
    exact this.symm
end AbstractIntegralOperator
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace RightTranslationOnDomain
open E4 E5 E6 PeriodicExtensionCongruence EisensteinContinuation.N SymplecticTransfer
section gen
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem lintegral_periodicExtension_mul_right_sq (hD : IsFundamentalDomain Γ D μ) (u : H → F) (h : H) :
    ∫⁻ y in D, ‖per Γ D u (y * h)‖ₑ ^ 2 ∂μ = ∫⁻ y in D, ‖u y‖ₑ ^ 2 ∂μ := by
  rw [setLIntegral_mul_right_of_invariant hD (f := fun a => ‖per Γ D u a‖ₑ ^ 2) (fun γ hγ a => by simp only [per_inv u hγ]) h]
  exact lintegral_congr_ae ((per_ae hD u).mono fun y hy => by simp only [hy])
theorem aestronglyMeasurable_per_mul_right (hD : IsFundamentalDomain Γ D μ) {u : H → F} (hu : AEStronglyMeasurable u (μ.restrict D))
    (h : H) : AEStronglyMeasurable (fun y => per Γ D u (y * h)) (μ.restrict D) :=
  ((aestronglyMeasurable_periodicExtension hD hu).comp_quasiMeasurePreserving
    (measurePreserving_mul_right μ h).quasiMeasurePreserving).mono_measure Measure.restrict_le_self
theorem eLpNorm_periodicExtension_mul_right (hD : IsFundamentalDomain Γ D μ) (u : H → F) (h : H) :
    eLpNorm (fun y => per Γ D u (y * h)) 2 (μ.restrict D) = eLpNorm u 2 (μ.restrict D) := by
  have hm : AEStronglyMeasurable (fun y => per Γ D u (y * h)) (μ.restrict D) ↔
      AEStronglyMeasurable u (μ.restrict D) :=
    ((((measurePreserving_mul_right μ h).restrict_image_emb (MeasurableEquiv.mulRight h).measurableEmbedding
      D).aestronglyMeasurable_comp_iff (g := per Γ D u) (MeasurableEquiv.mulRight h).measurableEmbedding).trans
      ((isFundamentalDomain_image_mul_right hD h).aestronglyMeasurable_on_iff hD fun g x => per_inv u g.2 x)).trans
      (aestronglyMeasurable_congr (per_ae hD u))
  by_cases hu : AEStronglyMeasurable u (μ.restrict D)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hu, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 hu)]
  have h2 : ∀ f : H → F, AEStronglyMeasurable f (μ.restrict D) →
      ∫⁻ y in D, ‖f y‖ₑ ^ 2 ∂μ = eLpNorm f 2 (μ.restrict D) ^ 2 := fun f hf => by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ.restrict D) (p := 2) (by norm_num) hf
    simpa [ENNReal.rpow_two] using this.symm
  have h3 := lintegral_periodicExtension_mul_right_sq hD u h
  rw [h2 u hu, h2 (fun y => per Γ D u (y * h)) (hm.2 hu)] at h3
  have h1 := (ENNReal.pow_le_pow_left_iff (a := eLpNorm (fun y => per Γ D u (y * h)) 2 (μ.restrict D))
    (b := eLpNorm u 2 (μ.restrict D)) two_ne_zero).1 h3.le
  have h' := (ENNReal.pow_le_pow_left_iff (b := eLpNorm (fun y => per Γ D u (y * h)) 2 (μ.restrict D))
    (a := eLpNorm u 2 (μ.restrict D)) two_ne_zero).1 h3.ge
  exact le_antisymm h1 h'
theorem memLp_periodicExtension_mul_right (hD : IsFundamentalDomain Γ D μ) {u : H → F} (hu : MemLp u 2 (μ.restrict D)) (h : H) :
    MemLp (fun y => per Γ D u (y * h)) 2 (μ.restrict D) :=
  memLp_iff.2 (by rw [eLpNorm_periodicExtension_mul_right hD]; exact memLp_iff.1 hu)
def RightTranslateL2₂ (hD : IsFundamentalDomain Γ D μ) (h : H) (u : Lp F 2 (μ.restrict D)) : Lp F 2 (μ.restrict D) :=
  (memLp_periodicExtension_mul_right hD (Lp.memLp u) h).toLp _
theorem Rl_ae_eq_per_mul_right (hD : IsFundamentalDomain Γ D μ) (h : H) (u : Lp F 2 (μ.restrict D)) :
    (RightTranslateL2₂ hD h u : H → F) =ᵐ[μ.restrict D] fun y => per Γ D u (y * h) := MemLp.coeFn_toLp _
theorem norm_Rl_sub_Rl (hD : IsFundamentalDomain Γ D μ) (h : H) (u u' : Lp F 2 (μ.restrict D)) :
    ‖RightTranslateL2₂ hD h u - RightTranslateL2₂ hD h u'‖ = ‖u - u'‖ := by
  have e0 : ∀ᵐ y ∂μ.restrict D, (u - u' : Lp F 2 (μ.restrict D)) y = (-1 : ℂ) • u' y + u y := by
    filter_upwards [Lp.coeFn_sub u u'] with y hy
    rw [hy, Pi.sub_apply]
    simp [sub_eq_add_neg, add_comm]
  have e1 := (measurePreserving_mul_right μ h).quasiMeasurePreserving.ae (per_lin hD (-1 : ℂ) e0)
  have e : (RightTranslateL2₂ hD h u - RightTranslateL2₂ hD h u' : Lp F 2 (μ.restrict D)) =ᵐ[μ.restrict D]
      fun y => per Γ D (u - u' : Lp F 2 (μ.restrict D)) (y * h) := by
    filter_upwards [Lp.coeFn_sub (RightTranslateL2₂ hD h u) (RightTranslateL2₂ hD h u'), Rl_ae_eq_per_mul_right hD h u, Rl_ae_eq_per_mul_right hD h u', ae_restrict_of_ae e1]
      with y h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    simp [sub_eq_add_neg, add_comm]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae e, eLpNorm_periodicExtension_mul_right hD]
end gen
section hs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
include hD
theorem per_phi (φ : σ) : per Γ D ((jH hσ φ).1 : H → ℂ) =ᵐ[μ] φ.1 := by
  filter_upwards [ae_per (F := ℂ) hD (jH_ae_eq_restrict hσ φ)] with a ⟨γ, _, hp, hf⟩
  rw [hf, hp]
  exact (hσ.1 φ.2).2.1 γ γ.2 a
theorem pi0_val_eq_rightTranslateL2 (g : H) (v : HS hσ) : (π0 hσ g v).1 = RightTranslateL2₂ hD g v.1 := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (norm_nonneg _)
  obtain ⟨φ, hφ⟩ := exists_norm_sub_jH_lt hσ v (δ / 2) (by positivity)
  have e0 : (π0 hσ g (jH hσ φ)).1 = RightTranslateL2₂ hD g (jH hσ φ).1 := by
    rw [π0_j hσ hD]
    refine Lp.ext ?_
    filter_upwards [jH_ae_eq_restrict hσ (rtL hσ g φ), Rl_ae_eq_per_mul_right hD g (jH hσ φ).1,
      ae_restrict_of_ae ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae (per_phi hσ hD φ))]
      with y h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have e1 : ‖(π0 hσ g v).1 - (π0 hσ g (jH hσ φ)).1‖ = ‖v - jH hσ φ‖ := by
    have := π0_norm hσ hD g (v - jH hσ φ)
    rw [map_sub] at this
    exact this
  have e2 : ‖RightTranslateL2₂ hD g (jH hσ φ).1 - RightTranslateL2₂ hD g v.1‖ = ‖v - jH hσ φ‖ := by
    rw [norm_Rl_sub_Rl, norm_sub_rev]
    rfl
  calc ‖(π0 hσ g v).1 - RightTranslateL2₂ hD g v.1‖
      = ‖((π0 hσ g v).1 - (π0 hσ g (jH hσ φ)).1) + (RightTranslateL2₂ hD g (jH hσ φ).1 - RightTranslateL2₂ hD g v.1)‖ := by
        rw [e0]; congr 1; abel
    _ ≤ ‖v - jH hσ φ‖ + ‖v - jH hσ φ‖ := by
        exact (norm_add_le _ _).trans (le_of_eq (by rw [e1, e2]))
    _ ≤ 0 + δ := by linarith
theorem pi0_per (g : H) (v : HS hσ) :
    ((π0 hσ g v).1 : H → ℂ) =ᵐ[μ.restrict D] fun y => per Γ D (v.1 : H → ℂ) (y * g) := by
  rw [pi0_val_eq_rightTranslateL2 hσ hD]
  exact Rl_ae_eq_per_mul_right hD g v.1
end hs
end RightTranslationOnDomain
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace LevelIntegrals
open E4 E5 E6 PeriodicExtensionCongruence RightTranslationOnDomain EisensteinContinuation.N SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
  [IsFiniteMeasure (μ.restrict D)] {X : Type} [MeasurableSpace X] {l : Measure X} [SFinite l]
include hD
theorem int_J {U : H → ℂ} (hU : MemLp U 2 (μ.restrict D)) {g : X → H} (hg : Measurable g) {β : X → ℂ}
    (hβ : Integrable β l) :
    Integrable (fun p : H × X => β p.2 * per Γ D U (p.1 * g p.2)) ((μ.restrict D).prod l) := by
  have hP := aestronglyMeasurable_periodicExtension hD hU.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun p : H × X => per Γ D U (p.1 * g p.2)) ((μ.restrict D).prod l) :=
    (hP.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_measurable hg)).mono_ac
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod Measure.AbsolutelyContinuous.rfl)
  have hJ : AEStronglyMeasurable (fun p : H × X => β p.2 * per Γ D U (p.1 * g p.2)) ((μ.restrict D).prod l) :=
    hβ.1.comp_snd.mul hm
  refine ⟨hJ, ?_⟩
  set Cc : ℝ≥0∞ := eLpNorm U 2 (μ.restrict D) * (μ.restrict D) Set.univ ^ (1 / 2 : ℝ) with hCc
  have hC : Cc ≠ ⊤ := ENNReal.mul_ne_top hU.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hin : ∀ x, ∫⁻ y, ‖per Γ D U (y * g x)‖ₑ ∂μ.restrict D ≤ Cc := fun x => by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict D) (p := 1) (q := 2) (by norm_num)
      (aestronglyMeasurable_per_mul_right hD hU.aestronglyMeasurable (g x))
    rw [eLpNorm_one_eq_lintegral_enorm (aestronglyMeasurable_per_mul_right hD hU.aestronglyMeasurable (g x)), eLpNorm_periodicExtension_mul_right hD] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hCc]
    norm_num
  rw [HasFiniteIntegral, lintegral_prod_symm _ hJ.enorm]
  calc ∫⁻ x, ∫⁻ y, ‖β x * per Γ D U (y * g x)‖ₑ ∂μ.restrict D ∂l
      ≤ ∫⁻ x, ‖β x‖ₑ * Cc ∂l := lintegral_mono fun x => by
        simp only [enorm_mul]
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        gcongr
        exact hin x
    _ < ⊤ := by
        rw [lintegral_mul_const' _ _ hC]
        exact ENNReal.mul_lt_top hβ.2 (lt_top_iff_ne_top.2 hC)
theorem int_pt (v : HS hσ) {g : X → H} (hg : Measurable g) {β : X → ℂ} (hβ : Integrable β l)
    (hi : Integrable (fun x => β x • π0 hσ (g x) v) l) :
    ((∫ x, β x • π0 hσ (g x) v ∂l : HS hσ).1 : H → ℂ) =ᵐ[μ.restrict D]
      fun y => ∫ x, β x * per Γ D (v.1 : H → ℂ) (y * g x) ∂l := by
  set W : HS hσ := ∫ x, β x • π0 hσ (g x) v ∂l with hW
  have hJ := int_J hD (Lp.memLp v.1) hg hβ
  have hT := hJ.integral_prod_left
  have hWi : Integrable (W.1 : H → ℂ) (μ.restrict D) := (Lp.memLp W.1).integrable one_le_two
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hWi hT fun s hs hfin => ?_
  let ιL : HS hσ →L[ℂ] Lp ℂ 2 (μ.restrict D) := Submodule.subtypeL _
  let Λ : HS hσ →L[ℂ] ℂ := (innerSL ℂ (indicatorConstLp 2 hs hfin.ne (1 : ℂ))).comp ιL
  have hΛ : ∀ u : HS hσ, Λ u = ∫ y in s, (u.1 : H → ℂ) y ∂μ.restrict D := fun u =>
    L2.inner_indicatorConstLp_one hs hfin.ne u.1
  rw [← hΛ, hW, ← ContinuousLinearMap.integral_comp_comm Λ hi]
  have hsw := integral_integral_swap (μ := (μ.restrict D).restrict s) (ν := l)
    (f := fun y x => β x * per Γ D (v.1 : H → ℂ) (y * g x))
    (hJ.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
  rw [hsw]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_smul, smul_eq_mul]
  rw [hΛ, ← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [pi0_per hσ hD (g x) v] with y hy
  rw [hy]
end LevelIntegrals
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace VectorValuedFunctions
open E4 E5 E6 PeriodicExtensionCongruence RightTranslationOnDomain EisensteinContinuation.N SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ)
  {ι : Type} [Fintype ι] {r : ℕ} (e : ι ≃ Fin r)
def vf (c : PiLp 2 (fun _ : ι => HS hσ)) (y : H) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 fun k => ((c.ofLp (e.symm k)).1 : H → ℂ) y
theorem enorm_vf_sq (c : PiLp 2 (fun _ : ι => HS hσ)) (y : H) :
    ‖vf hσ e c y‖ₑ ^ 2 = ∑ p, ‖((c.ofLp p).1 : H → ℂ) y‖ₑ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (vf hσ e c y)
  have h2 : ‖vf hσ e c y‖ₑ ^ 2 = ENNReal.ofReal (‖vf hσ e c y‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  rw [h2, h, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  simp [vf]
theorem aestronglyMeasurable_vf (c : PiLp 2 (fun _ : ι => HS hσ)) : AEStronglyMeasurable (vf hσ e c) (μ.restrict D) := by
  have h1 : AEStronglyMeasurable (fun y (k : Fin r) => ((c.ofLp (e.symm k)).1 : H → ℂ) y) (μ.restrict D) :=
    (CompatibilityTheory.aemeasurable_pi_lambda _ fun k => (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable h1
theorem eLpNorm_vf_sq (c : PiLp 2 (fun _ : ι => HS hσ)) : eLpNorm (vf hσ e c) 2 (μ.restrict D) ^ 2 = ENNReal.ofReal (‖c‖ ^ 2) := by
  have h2 : ∀ {F : Type} [NormedAddCommGroup F] (f : H → F), AEStronglyMeasurable f (μ.restrict D) → ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ.restrict D = eLpNorm f 2 (μ.restrict D) ^ 2 := fun f hf => by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ.restrict D) (p := 2) (by norm_num) hf
    simpa [ENNReal.rpow_two] using this.symm
  rw [← h2 _ (aestronglyMeasurable_vf hσ e c)]
  simp only [enorm_vf_sq]
  rw [lintegral_finsetSum' _ fun p _ => (Lp.aestronglyMeasurable _).enorm.pow_const 2, PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h2 _ (Lp.aestronglyMeasurable _), ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  have : ‖c.ofLp p‖ = ‖(c.ofLp p).1‖ := rfl
  rw [this, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
theorem memLp_vectorFunction (c : PiLp 2 (fun _ : ι => HS hσ)) : MemLp (vf hσ e c) 2 (μ.restrict D) := by
  refine memLp_iff.2 ?_
  have h := eLpNorm_vf_sq hσ e c
  by_contra hn
  rw [not_lt, top_le_iff] at hn
  rw [hn, ENNReal.top_pow two_ne_zero] at h
  exact ENNReal.ofReal_ne_top h.symm
theorem vf_smul_add_ae_eq (t : ℂ) (a b : PiLp 2 (fun _ : ι => HS hσ)) :
    vf hσ e (t • a + b) =ᵐ[μ.restrict D] fun y => t • vf hσ e a y + vf hσ e b y := by
  have hk : ∀ k, ∀ᵐ y ∂μ.restrict D, (((t • a + b).ofLp (e.symm k)).1 : H → ℂ) y =
      t * ((a.ofLp (e.symm k)).1 : H → ℂ) y + ((b.ofLp (e.symm k)).1 : H → ℂ) y := fun k => by
    have e1 : ((t • a + b).ofLp (e.symm k)).1 = t • (a.ofLp (e.symm k)).1 + (b.ofLp (e.symm k)).1 := rfl
    rw [e1]
    filter_upwards [Lp.coeFn_add (t • (a.ofLp (e.symm k)).1) (b.ofLp (e.symm k)).1,
      Lp.coeFn_smul t (a.ofLp (e.symm k)).1] with y h1 h2
    rw [h1, Pi.add_apply, h2]
    simp
  filter_upwards [ae_all_iff.2 hk] with y hy
  ext k
  show (((t • a + b).ofLp (e.symm k)).1 : H → ℂ) y = _
  rw [hy k]
  simp [vf]
def VectorFunctionClass (c : PiLp 2 (fun _ : ι => HS hσ)) : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D) := (memLp_vectorFunction hσ e c).toLp _
theorem vectorFunctionClass_ae_eq (c : PiLp 2 (fun _ : ι => HS hσ)) : (VectorFunctionClass hσ e c : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] vf hσ e c :=
  MemLp.coeFn_toLp _
theorem vectorFunctionClass_smul_add (t : ℂ) (a b : PiLp 2 (fun _ : ι => HS hσ)) :
    VectorFunctionClass hσ e (t • a + b) = t • VectorFunctionClass hσ e a + VectorFunctionClass hσ e b := by
  refine Lp.ext ?_
  filter_upwards [vectorFunctionClass_ae_eq hσ e (t • a + b), vf_smul_add_ae_eq hσ e t a b, Lp.coeFn_add (t • VectorFunctionClass hσ e a) (VectorFunctionClass hσ e b),
    Lp.coeFn_smul t (VectorFunctionClass hσ e a), vectorFunctionClass_ae_eq hσ e a, vectorFunctionClass_ae_eq hσ e b] with y h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6]
theorem vectorFunctionClass_zero : VectorFunctionClass hσ e (0 : PiLp 2 (fun _ : ι => HS hσ)) = (0 : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D)) := by
  simpa using vectorFunctionClass_smul_add hσ e (1 : ℂ) (0 : PiLp 2 (fun _ : ι => HS hσ)) 0
def Phi : PiLp 2 (fun _ : ι => HS hσ) →ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D) where
  toFun := VectorFunctionClass hσ e
  map_add' a b := by simpa using vectorFunctionClass_smul_add hσ e (1 : ℂ) a b
  map_smul' t a := by simpa [vectorFunctionClass_zero] using vectorFunctionClass_smul_add hσ e t a 0
  norm_map' c := by
    have h1 : eLpNorm (VectorFunctionClass hσ e c) 2 (μ.restrict D) = eLpNorm (vf hσ e c) 2 (μ.restrict D) :=
      eLpNorm_congr_ae (vectorFunctionClass_ae_eq hσ e c)
    have h2 := eLpNorm_vf_sq hσ e c
    show ‖VectorFunctionClass hσ e c‖ = ‖c‖
    rw [Lp.norm_def, h1]
    have h3 : (eLpNorm (vf hσ e c) 2 (μ.restrict D)).toReal ^ 2 = ‖c‖ ^ 2 := by
      rw [← ENNReal.toReal_pow, h2, ENNReal.toReal_ofReal (by positivity)]
    exact (pow_left_inj₀ ENNReal.toReal_nonneg (norm_nonneg _) two_ne_zero).1 h3
theorem Phi_ae (c : PiLp 2 (fun _ : ι => HS hσ)) :
    (Phi hσ e c : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] vf hσ e c := vectorFunctionClass_ae_eq hσ e c
end VectorValuedFunctions
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace ProjectionAdjoints
open E4 E8 VectorValuedFunctions EisensteinContinuation.N SymplecticTransfer
section abs
variable {C V : Type} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (P : C →ₗᵢ[ℂ] V) {m : ℕ}
def cj (K : C →L[ℂ] C) : V →L[ℂ] V :=
  P.toContinuousLinearMap ∘L K ∘L ContinuousLinearMap.adjoint P.toContinuousLinearMap
theorem adj_P (c : C) : ContinuousLinearMap.adjoint P.toContinuousLinearMap (P c) = c := by
  refine ext_inner_right ℂ fun c' => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact P.inner_map_map c c'
theorem conjugate_apply_map (K : C →L[ℂ] C) (c : C) : cj P K (P c) = P (K c) := by
  simp [cj, adj_P]
theorem star_conjugate (K : C →L[ℂ] C) : star (cj P K) = cj P (star K) := by
  simp only [cj, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl
theorem mem_jointSpectrum_map_conjugate_iff (𝒞 : Submodule ℂ C) (K : Fin m → C →L[ℂ] C) (x : Fin m → ℂ) :
    x ∈ JSs (𝒞.map P.toLinearMap) (fun i => cj P (K i)) ↔ x ∈ JSs 𝒞 K := by
  have key : ∀ u (i : Fin m), ‖cj P (K i) (P u) - x i • P u‖ = ‖K i u - x i • u‖ := fun u i => by
    rw [conjugate_apply_map, ← map_smul, ← map_sub, P.norm_map]
  constructor
  · intro h ε hε
    obtain ⟨u, ⟨c, hc, rfl⟩, h1, h2⟩ := h ε hε
    refine ⟨c, hc, by simpa using h1, ?_⟩
    simpa [key] using h2
  · intro h ε hε
    obtain ⟨c, hc, h1, h2⟩ := h ε hε
    refine ⟨P c, ⟨c, hc, rfl⟩, by simpa using h1, ?_⟩
    simpa [key] using h2
end abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ)
  {ι : Type} [Fintype ι] {r m : ℕ} (e : ι ≃ Fin r)
theorem absC2 (hg : GenEig) [IsFiniteMeasure (μ.restrict D)] (hD : IsFundamentalDomain Γ D μ)
    (𝒞 : Submodule ℂ (PiLp 2 (fun _ : ι => HS hσ))) (h𝒞 : IsClosed (𝒞 : Set (PiLp 2 (fun _ : ι => HS hσ))))
    (K : Fin m → PiLp 2 (fun _ : ι => HS hσ) →L[ℂ] PiLp 2 (fun _ : ι => HS hσ))
    (hK : ∀ i j, ∀ c ∈ 𝒞, K i (K j c) = K j (K i c) ∧ K i (star (K j) c) = star (K j) (K i c))
    (hinv : ∀ i c, c ∈ 𝒞 → K i c ∈ 𝒞) (hinv' : ∀ i c, c ∈ 𝒞 → star (K i) c ∈ 𝒞)
    {w : H → ℝ} (hw : ∀ y, 0 < w y) (hwm : Measurable w) (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a)
    (T : Fin m → (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r))
    (hTc : ∀ i G G', G =ᵐ[μ] G' → T i G =ᵐ[μ.restrict D] T i G')
    (hKT : ∀ i, ∀ c ∈ 𝒞, (Phi hσ e (K i c) : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D]
      T i (per Γ D (Phi hσ e c)))
    (hB : ∀ i, ∃ B : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r, ∀ u,
      (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • T i (gu Γ D w u) y)
    (i₀ : Fin m) (K0 : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r) (a₀ : H → H → Fin r → Fin r → ℂ)
    (hk0 : HasKer K0 a₀) (hK0 : ∀ c ∈ 𝒞, K0 (Phi hσ e c) = Phi hσ e (K i₀ c))
    (ha : Measurable fun p : H × H => a₀ p.1 p.2)
    (hI : Integrable (fun p : H × H => w p.1 ^ 2 * ∑ k, ∑ l, ‖a₀ p.1 p.2 k l‖ ^ 2)
      ((μ.restrict D).prod (μ.restrict D)))
    (x : Fin m → ℂ) (hx : x ∈ JSs 𝒞 K) (hx0 : x i₀ ≠ 0) (ε : ℝ) (hε : ε > 0) :
    ∃ x' ∈ JSs 𝒞 K, ‖x' - x‖ < ε ∧ ∃ G : H → EuclideanSpace ℂ (Fin r), AEStronglyMeasurable G μ ∧
      (∀ γ ∈ Γ, ∀ a, G (γ * a) = G a) ∧ ¬ (G =ᵐ[μ.restrict D] 0) ∧
      ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ ≠ ⊤ ∧ (∀ i, T i G =ᵐ[μ.restrict D] fun y => x' i • G y) ∧
      ∀ g : L2 H (μ.restrict D) r, (∀ c ∈ 𝒞, ⟪Phi hσ e c, g⟫_ℂ = 0) →
        MemLp (fun y => (w y)⁻¹ • (g : H → EuclideanSpace ℂ (Fin r)) y) 2 (μ.restrict D) →
        ∫ y in D, ⟪G y, (g : H → EuclideanSpace ℂ (Fin r)) y⟫_ℂ ∂μ = 0 := by
  set P := Phi hσ e with hP
  have hcl : IsClosed ((𝒞.map P.toLinearMap : Submodule ℂ (L2 H (μ.restrict D) r)) : Set (L2 H (μ.restrict D) r)) := by
    have := P.isometry.isClosedEmbedding.isClosedMap _ h𝒞
    simpa using this
  obtain ⟨x', hx', hxx, G, h1, h2, h3, h4, h5, h6⟩ := AbstractIntegralOperator.abstract_integral_operator hg hD (𝒞.map P.toLinearMap) hcl
    (fun i => cj P (K i))
    (fun i j c hc => by
      obtain ⟨c, hc, rfl⟩ := hc
      have a1 : cj P (K i) (cj P (K j) (P c)) = cj P (K j) (cj P (K i) (P c)) := by
        simp only [conjugate_apply_map]
        exact congrArg P (hK i j c hc).1
      have a2 : cj P (K i) (star (cj P (K j)) (P c)) = star (cj P (K j)) (cj P (K i) (P c)) := by
        simp only [star_conjugate, conjugate_apply_map]
        exact congrArg P (hK i j c hc).2
      exact ⟨a1, a2⟩)
    (fun i c hc => by
      obtain ⟨c, hc, rfl⟩ := hc
      exact ⟨K i c, hinv i c hc, (conjugate_apply_map P (K i) c).symm⟩)
    (fun i c hc => by
      obtain ⟨c, hc, rfl⟩ := hc
      refine ⟨star (K i) c, hinv' i c hc, ?_⟩
      rw [star_conjugate]
      exact (conjugate_apply_map P _ c).symm)
    hw hwm hwp T hTc
    (fun i v hv => by
      obtain ⟨c, hc, rfl⟩ := hv
      show ((cj P (K i) (P c) : L2 H (μ.restrict D) r) : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] _
      rw [conjugate_apply_map]
      exact hKT i c hc)
    hB i₀ K0 a₀ hk0
    (fun h hh => by
      obtain ⟨c, hc, rfl⟩ := hh
      show K0 (P c) = cj P (K i₀) (P c)
      rw [conjugate_apply_map]
      exact hK0 c hc)
    ha hI x ((mem_jointSpectrum_map_conjugate_iff P 𝒞 K x).2 hx) hx0 ε hε
  refine ⟨x', (mem_jointSpectrum_map_conjugate_iff P 𝒞 K x').1 hx', hxx, G, h1, h2, h3, h4, h5, fun g hg hm => h6 g ?_ hm⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨c, hc, rfl⟩
  exact hg c hc
end ProjectionAdjoints
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace PeriodicVectorFunctions
open E4 E6 PeriodicExtensionCongruence E8 RightTranslationOnDomain LevelIntegrals VectorValuedFunctions EisensteinContinuation.N SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ)
  {ι : Type} [Fintype ι] {r : ℕ} (e : ι ≃ Fin r)
  {X : Type} [MeasurableSpace X] {l : Measure X} [SFinite l]
theorem ae_per' (hD : IsFundamentalDomain Γ D μ) {p : H → Prop} (hp : ∀ᵐ y ∂μ.restrict D, p y) :
    ∀ᵐ a ∂μ, ∃ γ : Γ, (γ : H) * a ∈ D ∧ p ((γ : H) * a) ∧ ∀ γ' : Γ, (γ' : H) * a ∈ D → γ' = γ := by
  have h1 := (ae_restrict_iff'₀ hD.nullMeasurableSet).1 hp
  have h2 : ∀ᵐ a ∂μ, ∀ γ : Γ, (γ : H) * a ∈ D → p ((γ : H) * a) :=
    ae_all_iff.2 fun γ => (measurePreserving_mul_left μ (γ : H)).quasiMeasurePreserving.ae h1
  filter_upwards [ae_one hD, h2] with a ⟨γ, h, hu⟩ h2
  exact ⟨γ, h, h2 γ h, hu⟩
theorem periodicExtension_Phi_apply_ae (hD : IsFundamentalDomain Γ D μ) (c : PiLp 2 (fun _ : ι => HS hσ)) :
    ∀ᵐ a ∂μ, ∀ k, per Γ D (Phi hσ e c : H → EuclideanSpace ℂ (Fin r)) a k =
      per Γ D ((c.ofLp (e.symm k)).1 : H → ℂ) a := by
  filter_upwards [ae_per' hD (Phi_ae hσ e c)] with a ⟨γ, h, hp, hu⟩ k
  rw [per_of h hu, per_of h hu, hp]
  rfl
theorem Phi_ae_eq_translationIntegral [IsFiniteMeasure (μ.restrict D)] (hD : IsFundamentalDomain Γ D μ)
    {g : X → H} {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {b : X → ℝ≥0∞} {Cw : ℝ≥0}
    (hKD : IntegralOperatorBounds l g A b Cw (fun _ => 1)) (β : Fin r → Fin r → X → ℂ)
    (hA : ∀ x v k, (A x v) k = ∑ m, β k m x * v m) (hβ : ∀ k m, Integrable (β k m) l)
    (c c' : PiLp 2 (fun _ : ι => HS hσ))
    (hi : ∀ k m, Integrable (fun x => β k m x • π0 hσ (g x) (c.ofLp (e.symm m))) l)
    (hc : ∀ k, c'.ofLp (e.symm k) = ∑ m, ∫ x, β k m x • π0 hσ (g x) (c.ofLp (e.symm m)) ∂l) :
    (Phi hσ e c' : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] TranslationIntegralOperator l g A (per Γ D (Phi hσ e c)) := by
  set G : H → EuclideanSpace ℂ (Fin r) := per Γ D (Phi hσ e c) with hG
  have hGm : AEStronglyMeasurable G μ := aestronglyMeasurable_periodicExtension hD (Lp.aestronglyMeasurable _)
  have hGp : ∀ γ ∈ Γ, ∀ a, G (γ * a) = G a := fun γ hγ a => per_inv _ hγ a
  have hfin : ∫⁻ y in D, ‖(1 : ℝ) • G y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have : ∫⁻ y in D, ‖(1 : ℝ) • G y‖ₑ ^ 2 ∂μ = eLpNorm (Phi hσ e c) 2 (μ.restrict D) ^ 2 := by
      rw [← sq2 _ (Lp.aestronglyMeasurable _)]
      exact lintegral_congr_ae ((per_ae hD (Phi hσ e c : H → EuclideanSpace ℂ (Fin r))).mono fun y hy => by
        simp only [one_smul]; exact congrArg (fun v => ‖v‖ₑ ^ 2) hy)
    rw [this]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _)
  have hint := to_int hD hKD (fun _ => one_pos) measurable_const (fun _ _ _ => rfl) hGm hGp hfin
  have hco : ∀ᵐ y ∂μ, ∀ᵐ x ∂l, ∀ k, G (y * g x) k = per Γ D ((c.ofLp (e.symm k)).1 : H → ℂ) (y * g x) :=
    Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_mul_measurable (l := l) hKD.gm).ae (periodicExtension_Phi_apply_ae hσ e hD c))
  have hsc : ∀ k m, ((∫ x, β k m x • π0 hσ (g x) (c.ofLp (e.symm m)) ∂l : HS hσ).1 : H → ℂ) =ᵐ[μ.restrict D]
      fun y => ∫ x, β k m x * per Γ D ((c.ofLp (e.symm m)).1 : H → ℂ) (y * g x) ∂l := fun k m =>
    int_pt hσ hD _ hKD.gm (hβ k m) (hi k m)
  have hJ : ∀ k m, ∀ᵐ y ∂μ.restrict D, Integrable
      (fun x => β k m x * per Γ D ((c.ofLp (e.symm m)).1 : H → ℂ) (y * g x)) l := fun k m =>
    (int_J hD (Lp.memLp (c.ofLp (e.symm m)).1) hKD.gm (hβ k m)).prod_right_ae
  have hsum : ∀ k, (((c'.ofLp (e.symm k)).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) =ᵐ[μ.restrict D]
      fun y => ∑ m, (((∫ x, β k m x • π0 hσ (g x) (c.ofLp (e.symm m)) ∂l : HS hσ).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) y := by
    intro k
    rw [hc k]
    let ιL : HS hσ →ₗ[ℂ] Lp ℂ 2 (μ.restrict D) := Submodule.subtype _
    have e1 : (∑ m, ∫ x, β k m x • π0 hσ (g x) (c.ofLp (e.symm m)) ∂l : HS hσ).1 =
        ∑ m, (∫ x, β k m x • π0 hσ (g x) (c.ofLp (e.symm m)) ∂l : HS hσ).1 := map_sum ιL _ _
    rw [e1]
    have e2 := Lp.coeFn_finsetSum Finset.univ
      (fun m => (∫ x, β k m x • π0 hσ (g x) (c.ofLp (e.symm m)) ∂l : HS hσ).1)
    filter_upwards [e2] with y hy
    rw [hy, Finset.sum_apply]
  filter_upwards [Phi_ae hσ e c', ae_all_iff.2 hsum, ae_all_iff.2 (fun k => ae_all_iff.2 (hsc k)),
    ae_all_iff.2 (fun k => ae_all_iff.2 (hJ k)), hint, ae_restrict_of_ae hco] with y h1 h2 h3 h4 h5 h6
  ext k
  rw [h1]
  show (((c'.ofLp (e.symm k)).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) y = _
  rw [h2 k]
  have e2 : (TranslationIntegralOperator l g A G y) k = ∫ x, (A x (G (y * g x))) k ∂l :=
    ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).integral_comp_comm h5).symm
  rw [e2]
  simp only [h3 k]
  rw [← integral_finsetSum _ fun m _ => h4 k m]
  refine integral_congr_ae ?_
  filter_upwards [h6] with x hx
  rw [hA]
  exact Finset.sum_congr rfl fun m _ => by rw [hx m]
end PeriodicVectorFunctions
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace WeightedKernelBound
open E4 E8 VectorValuedFunctions EisensteinContinuation.N SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ)
  {ι : Type} [Fintype ι] {r : ℕ} (e : ι ≃ Fin r) {ι₃ : Type} [Fintype ι₃]
theorem absOpt (hg : GenEig) [IsFiniteMeasure (μ.restrict D)] (hD : IsFundamentalDomain Γ D μ)
    (𝒞 : Submodule ℂ (PiLp 2 (fun _ : ι => HS hσ))) (h𝒞 : IsClosed (𝒞 : Set (PiLp 2 (fun _ : ι => HS hσ))))
    (F3 : ι₃ → PiLp 2 (fun _ : ι => HS hσ) →L[ℂ] PiLp 2 (fun _ : ι => HS hσ))
    (Pq : PiLp 2 (fun _ : ι => HS hσ) →L[ℂ] PiLp 2 (fun _ : ι => HS hσ))
    (hcm : ∀ i j, ∀ c ∈ 𝒞, F3 i (F3 j c) = F3 j (F3 i c) ∧ F3 i (star (F3 j) c) = star (F3 j) (F3 i c))
    (hinv : ∀ i, ∀ c ∈ 𝒞, F3 i c ∈ 𝒞) (hinv' : ∀ i, ∀ c ∈ 𝒞, star (F3 i) c ∈ 𝒞)
    (p1 : ∀ c ∈ 𝒞, Pq c ∈ 𝒞 ∧ star Pq c ∈ 𝒞 ∧ Pq (star Pq c) = star Pq (Pq c))
    (p2 : ∀ j, ∀ c ∈ 𝒞, F3 j (Pq c) = Pq (F3 j c) ∧ F3 j (star Pq c) = star Pq (F3 j c) ∧
      Pq (star (F3 j) c) = star (F3 j) (Pq c))
    {w : H → ℝ} (hw : ∀ y, 0 < w y) (hwm : Measurable w) (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a)
    (T3 : ι₃ → (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r))
    (T₀ : (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r))
    (hTc : ∀ i G G', G =ᵐ[μ] G' → T3 i G =ᵐ[μ.restrict D] T3 i G')
    (hTc₀ : ∀ G G', G =ᵐ[μ] G' → T₀ G =ᵐ[μ.restrict D] T₀ G')
    (hKT : ∀ i, ∀ c, (Phi hσ e (F3 i c) : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D]
      T3 i (per Γ D (Phi hσ e c)))
    (hKT₀ : ∀ c ∈ 𝒞, (Phi hσ e (Pq c) : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D]
      T₀ (per Γ D (Phi hσ e c)))
    (hB : ∀ i, ∃ B : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r, ∀ u,
      (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • T3 i (gu Γ D w u) y)
    (hB₀ : ∃ B : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r, ∀ u,
      (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • T₀ (gu Γ D w u) y)
    (K0 : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r) (a₀ : H → H → Fin r → Fin r → ℂ)
    (hk0 : HasKer K0 a₀) (hK0 : ∀ c ∈ 𝒞, K0 (Phi hσ e c) = Phi hσ e (Pq c))
    (ha : Measurable fun p : H × H => a₀ p.1 p.2)
    (hI : Integrable (fun p : H × H => w p.1 ^ 2 * ∑ k, ∑ l, ‖a₀ p.1 p.2 k l‖ ^ 2)
      ((μ.restrict D).prod (μ.restrict D)))
    (x : ι₃ → ℂ) (x₀ : ℂ)
    (hx : ∀ ε > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖F3 j v - x j • v‖ < ε ∧ ‖Pq v - x₀ • v‖ < ε)
    (hx0 : x₀ ≠ 0) (ε : ℝ) (hε : ε > 0) :
    ∃ x' : ι₃ → ℂ, (∀ δ > 0, ∃ v ∈ 𝒞, ‖v‖ = 1 ∧ ∑ j, ‖F3 j v - x' j • v‖ < δ) ∧ (∀ j, ‖x' j - x j‖ < ε) ∧
      ∃ G : H → EuclideanSpace ℂ (Fin r), AEStronglyMeasurable G μ ∧
      (∀ γ ∈ Γ, ∀ a, G (γ * a) = G a) ∧ ¬ (G =ᵐ[μ.restrict D] 0) ∧
      ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ ≠ ⊤ ∧ (∀ i, T3 i G =ᵐ[μ.restrict D] fun y => x' i • G y) ∧
      ∀ g : L2 H (μ.restrict D) r, (∀ c ∈ 𝒞, ⟪Phi hσ e c, g⟫_ℂ = 0) →
        MemLp (fun y => (w y)⁻¹ • (g : H → EuclideanSpace ℂ (Fin r)) y) 2 (μ.restrict D) →
        ∫ y in D, ⟪G y, (g : H → EuclideanSpace ℂ (Fin r)) y⟫_ℂ ∂μ = 0 := by
  let eF := Fintype.equivFin (Option ι₃)
  let Ko : Option ι₃ → PiLp 2 (fun _ : ι => HS hσ) →L[ℂ] PiLp 2 (fun _ : ι => HS hσ) := fun o => o.elim Pq F3
  let To : Option ι₃ → (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r) := fun o => o.elim T₀ T3
  let xo : Option ι₃ → ℂ := fun o => o.elim x₀ x
  have hKo : ∀ a b, ∀ c ∈ 𝒞, Ko a (Ko b c) = Ko b (Ko a c) ∧ Ko a (star (Ko b) c) = star (Ko b) (Ko a c) := by
    intro a b c hc
    rcases a with _ | a <;> rcases b with _ | b
    · exact ⟨rfl, (p1 c hc).2.2⟩
    · exact ⟨((p2 b c hc).1).symm, (p2 b c hc).2.2⟩
    · exact ⟨(p2 a c hc).1, (p2 a c hc).2.1⟩
    · exact hcm a b c hc
  have hio : ∀ a, ∀ c ∈ 𝒞, Ko a c ∈ 𝒞 := fun a c hc => by
    rcases a with _ | a
    · exact (p1 c hc).1
    · exact hinv a c hc
  have hio' : ∀ a, ∀ c ∈ 𝒞, star (Ko a) c ∈ 𝒞 := fun a c hc => by
    rcases a with _ | a
    · exact (p1 c hc).2.1
    · exact hinv' a c hc
  have hsum : ∀ (u : PiLp 2 (fun _ : ι => HS hσ)) (z : Option ι₃ → ℂ),
      ∑ t, ‖Ko (eF.symm t) u - z (eF.symm t) • u‖ =
        ‖Pq u - z none • u‖ + ∑ j, ‖F3 j u - z (some j) • u‖ := fun u z => by
    rw [eF.symm.sum_comp (fun o => ‖Ko o u - z o • u‖), Fintype.sum_option]
    rfl
  have hxJ : (fun t => xo (eF.symm t)) ∈ JSs 𝒞 (fun t => Ko (eF.symm t)) := by
    intro δ hδ
    obtain ⟨v, hv, h1, h2, h3'⟩ := hx (δ / 2) (by positivity)
    refine ⟨v, hv, h1, ?_⟩
    rw [hsum v xo]
    show ‖Pq v - x₀ • v‖ + ∑ j, ‖F3 j v - x j • v‖ < δ
    linarith
  obtain ⟨y', hy', hyy, G, g1, g2, g3, g4, g5, g6⟩ := ProjectionAdjoints.absC2 hσ e hg hD 𝒞 h𝒞
    (fun t => Ko (eF.symm t)) (fun i j c hc => hKo _ _ c hc) (fun i c hc => hio _ c hc) (fun i c hc => hio' _ c hc)
    hw hwm hwp (fun t => To (eF.symm t))
    (fun t G G' h => by
      rcases eF.symm t with _ | j
      · exact hTc₀ G G' h
      · exact hTc j G G' h)
    (fun t c hc => by
      rcases eF.symm t with _ | j
      · exact hKT₀ c hc
      · exact hKT j c)
    (fun t => by
      rcases eF.symm t with _ | j
      · exact hB₀
      · exact hB j)
    (eF none) K0 a₀ hk0
    (fun c hc => by
      have : eF.symm (eF none) = none := eF.symm_apply_apply none
      simp only [this]
      exact hK0 c hc)
    ha hI (fun t => xo (eF.symm t)) hxJ (by simpa [xo] using hx0) ε hε
  have hco : ∀ j, ‖y' (eF (some j)) - x j‖ < ε := fun j => by
    have h1 := (norm_le_pi_norm (y' - fun t => xo (eF.symm t)) (eF (some j))).trans_lt hyy
    simpa [xo] using h1
  refine ⟨fun j => y' (eF (some j)), fun δ hδ => ?_, hco, G, g1, g2, g3, g4, fun j => ?_, g6⟩
  · obtain ⟨u, hu, h1, h2⟩ := hy' δ hδ
    refine ⟨u, hu, h1, lt_of_le_of_lt ?_ h2⟩
    have h3' := hsum u (fun o => y' (eF o))
    simp only [Equiv.apply_symm_apply] at h3'
    rw [h3']
    exact le_add_of_nonneg_left (norm_nonneg _)
  · have := g5 (eF (some j))
    simpa [To] using this
end WeightedKernelBound
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace MatrixUnitOperators
open E4 E6 PeriodicExtensionCongruence E8 RightTranslationOnDomain LevelIntegrals VectorValuedFunctions PeriodicVectorFunctions EisensteinContinuation.N SymplecticTransfer
section mat
variable {r : ℕ} {X : Type}
def MatrixUnitOperator (k m : Fin r) : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  (EuclideanSpace.proj m : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).smulRight (EuclideanSpace.single k (1 : ℂ))
def MatrixValuedOperator (β : Fin r → Fin r → X → ℂ) (x : X) : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  ∑ k, ∑ m, β k m x • MatrixUnitOperator k m
theorem proj_matrixUnitOperator_apply (k m k' : Fin r) (v : EuclideanSpace ℂ (Fin r)) :
    (EuclideanSpace.proj k' : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ) (MatrixUnitOperator k m v) = if k' = k then v m else 0 := by
  show (((EuclideanSpace.proj m : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ) v) • (EuclideanSpace.single k (1 : ℂ))) k' = _
  by_cases h : k' = k
  · subst h; simp
  · simp [h]
theorem Am_apply (β : Fin r → Fin r → X → ℂ) (x : X) (v : EuclideanSpace ℂ (Fin r)) (k : Fin r) :
    (MatrixValuedOperator β x v) k = ∑ m, β k m x * v m := by
  show (EuclideanSpace.proj k : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ) (MatrixValuedOperator β x v) = _
  simp only [MatrixValuedOperator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul, proj_matrixUnitOperator_apply,
    smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp
variable [MeasurableSpace X]
theorem stronglyMeasurable_matrixValuedOperator {β : Fin r → Fin r → X → ℂ} (hβ : ∀ k m, Measurable (β k m)) : StronglyMeasurable (MatrixValuedOperator β) := by
  have : MatrixValuedOperator β = fun x => ∑ k, ∑ m, β k m x • MatrixUnitOperator k m := rfl
  rw [this]
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => Finset.stronglyMeasurable_fun_sum _ fun m _ => ?_
  exact (hβ k m).stronglyMeasurable.smul_const _
def bA (β : Fin r → Fin r → X → ℂ) (x : X) : ℝ≥0∞ := ∑ k, ∑ m, ‖β k m x‖ₑ * ‖MatrixUnitOperator k m‖ₑ
theorem measurable_bA {β : Fin r → Fin r → X → ℂ} (hβ : ∀ k m, Measurable (β k m)) : Measurable (bA β) :=
  Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun m _ => (hβ k m).enorm.mul_const _
theorem Am_bd (β : Fin r → Fin r → X → ℂ) (x : X) : ‖MatrixValuedOperator β x‖ₑ ≤ bA β x := by
  have e1 : ∀ (s : Finset (Fin r)) (f : Fin r → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)),
      ‖∑ k ∈ s, f k‖ₑ ≤ ∑ k ∈ s, ‖f k‖ₑ := fun s f => enorm_sum_le s f
  have e2 : ∀ (c : ℂ) (T : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)), ‖c • T‖ₑ ≤ ‖c‖ₑ * ‖T‖ₑ :=
    fun c T => by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, enorm_eq_nnnorm]
      exact_mod_cast nnnorm_smul_le c T
  calc ‖MatrixValuedOperator β x‖ₑ ≤ ∑ k, ‖∑ m, β k m x • MatrixUnitOperator k m‖ₑ := e1 _ _
    _ ≤ ∑ k, ∑ m, ‖β k m x • MatrixUnitOperator k m‖ₑ := Finset.sum_le_sum fun k _ => e1 _ _
    _ ≤ bA β x := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => e2 _ _
theorem lintegral_bA_ne_top {l : Measure X} {β : Fin r → Fin r → X → ℂ} (hβ : ∀ k m, Measurable (β k m))
    (hi : ∀ k m, Integrable (β k m) l) : ∫⁻ x, bA β x ∂l ≠ ⊤ := by
  unfold bA
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun m _ => (hβ k m).enorm.mul_const _]
  refine (ENNReal.sum_lt_top.2 fun k _ => ?_).ne
  rw [lintegral_finsetSum _ fun m _ => (hβ k m).enorm.mul_const _]
  refine ENNReal.sum_lt_top.2 fun m _ => ?_
  rw [lintegral_mul_const _ (hβ k m).enorm]
  exact ENNReal.mul_lt_top (hi k m).2 enorm_lt_top
theorem Am_ne {β : Fin r → Fin r → X → ℂ} {x : X} (h : MatrixValuedOperator β x ≠ 0) : ∃ k m, β k m x ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => ?_)
  rw [hn k m]
  exact zero_smul ℂ (MatrixUnitOperator k m)
end mat
section pack
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ)
  {ι : Type} [Fintype ι] {r : ℕ} (e : ι ≃ Fin r)
  {X : Type} [MeasurableSpace X] {l : Measure X} [SFinite l]
theorem KD_Am_bA {g : X → H} (hg : Measurable g) {β : Fin r → Fin r → X → ℂ} (hβm : ∀ k m, Measurable (β k m))
    (hβ : ∀ k m, Integrable (β k m) l) {Ω : Set H} (hΩ : ∀ x k m, β k m x ≠ 0 → g x ∈ Ω) {Cw : ℝ≥0} {w : H → ℝ}
    (hwΩ : ∀ z ∈ Ω, ∀ y, w y ≤ Cw * w (y * z)) : IntegralOperatorBounds l g (MatrixValuedOperator β) (bA β) Cw w :=
  ⟨hg, stronglyMeasurable_matrixValuedOperator hβm, measurable_bA hβm, Am_bd β, lintegral_bA_ne_top hβm hβ, fun x hx y => by
    obtain ⟨k, m, h⟩ := Am_ne hx
    exact hwΩ _ (hΩ x k m h) y⟩
theorem ae_eq_translationIntegral_matrixValuedOperator (hD : IsFundamentalDomain Γ D μ) {g : X → H} {β : Fin r → Fin r → X → ℂ} {Cw : ℝ≥0} {w : H → ℝ}
    (h : IntegralOperatorBounds l g (MatrixValuedOperator β) (bA β) Cw w) (hw : ∀ y, 0 < w y) (hwm : Measurable w) (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a)
    (T : (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r))
    (hT : ∀ G y k, T G y k = ∫ x, ∑ m, β k m x * G (y * g x) m ∂l) {G : H → EuclideanSpace ℂ (Fin r)}
    (hG : AEStronglyMeasurable G μ) (hp : ∀ γ ∈ Γ, ∀ a, G (γ * a) = G a)
    (hfin : ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ ≠ ⊤) : T G =ᵐ[μ.restrict D] TranslationIntegralOperator l g (MatrixValuedOperator β) G := by
  filter_upwards [to_int hD h hw hwm hwp hG hp hfin] with y hy
  ext k
  rw [hT]
  have e2 : (TranslationIntegralOperator l g (MatrixValuedOperator β) G y) k = ∫ x, (MatrixValuedOperator β x (G (y * g x))) k ∂l :=
    ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ).integral_comp_comm hy).symm
  rw [e2]
  simp only [Am_apply]
theorem pack [IsFiniteMeasure (μ.restrict D)] (hD : IsFundamentalDomain Γ D μ) {g : X → H} (hg : Measurable g)
    {β : Fin r → Fin r → X → ℂ} (hβm : ∀ k m, Measurable (β k m)) (hβ : ∀ k m, Integrable (β k m) l)
    {Ω : Set H} (hΩ : ∀ x k m, β k m x ≠ 0 → g x ∈ Ω) {Cw : ℝ≥0} {w : H → ℝ}
    (hw : ∀ y, 0 < w y) (hwm : Measurable w) (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a)
    (hwΩ : ∀ z ∈ Ω, ∀ y, w y ≤ Cw * w (y * z))
    (T : (H → EuclideanSpace ℂ (Fin r)) → H → EuclideanSpace ℂ (Fin r))
    (hT : ∀ G y k, T G y k = ∫ x, ∑ m, β k m x * G (y * g x) m ∂l)
    (K : PiLp 2 (fun _ : ι => HS hσ) →L[ℂ] PiLp 2 (fun _ : ι => HS hσ))
    (hi : ∀ (c : PiLp 2 (fun _ : ι => HS hσ)) k m, Integrable (fun x => β k m x • π0 hσ (g x) (c.ofLp (e.symm m))) l)
    (hc : ∀ (c : PiLp 2 (fun _ : ι => HS hσ)) k, (K c).ofLp (e.symm k) = ∑ m, ∫ x, β k m x • π0 hσ (g x) (c.ofLp (e.symm m)) ∂l) :
    (∀ G G', G =ᵐ[μ] G' → T G =ᵐ[μ.restrict D] T G') ∧
    (∀ c, (Phi hσ e (K c) : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] T (per Γ D (Phi hσ e c))) ∧
    ∃ B : L2 H (μ.restrict D) r →L[ℂ] L2 H (μ.restrict D) r, ∀ u,
      (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • T (gu Γ D w u) y := by
  have h1 : IntegralOperatorBounds l g (MatrixValuedOperator β) (bA β) 1 (fun _ : H => (1 : ℝ)) :=
    KD_Am_bA hg hβm hβ hΩ fun z _ y => by simp
  have hw' : IntegralOperatorBounds l g (MatrixValuedOperator β) (bA β) Cw w := KD_Am_bA hg hβm hβ hΩ hwΩ
  refine ⟨fun G G' h => ?_, fun c => ?_, ?_⟩
  · refine ae_restrict_of_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_mul_measurable (l := l) hg).ae h)] with y hy
    ext k
    rw [hT, hT]
    exact integral_congr_ae (hy.mono fun x hx => by simp only [hx])
  · have hG : AEStronglyMeasurable (per Γ D (Phi hσ e c : H → EuclideanSpace ℂ (Fin r))) μ :=
      aestronglyMeasurable_periodicExtension hD (Lp.aestronglyMeasurable _)
    have hfin : ∫⁻ y in D, ‖(1 : ℝ) • per Γ D (Phi hσ e c : H → EuclideanSpace ℂ (Fin r)) y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
      have : ∫⁻ y in D, ‖(1 : ℝ) • per Γ D (Phi hσ e c : H → EuclideanSpace ℂ (Fin r)) y‖ₑ ^ 2 ∂μ =
          eLpNorm (Phi hσ e c) 2 (μ.restrict D) ^ 2 := by
        rw [← sq2 _ (Lp.aestronglyMeasurable _)]
        exact lintegral_congr_ae ((per_ae hD (Phi hσ e c : H → EuclideanSpace ℂ (Fin r))).mono fun y hy => by
          simp only [one_smul]; exact congrArg (fun v => ‖v‖ₑ ^ 2) hy)
      rw [this]
      exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _)
    have a1 := Phi_ae_eq_translationIntegral hσ e hD h1 β (Am_apply β) hβ c (K c) (hi c) (hc c)
    have a2 := ae_eq_translationIntegral_matrixValuedOperator hD h1 (fun _ => one_pos) measurable_const (fun _ _ _ => rfl) T hT hG
      (fun γ hγ a => per_inv _ hγ a) hfin
    exact a1.trans a2.symm
  · obtain ⟨B, hB⟩ := exists_B hD hw' hw hwm hwp
    refine ⟨B, fun u => (hB u).trans ?_⟩
    have hfin : ∫⁻ y in D, ‖w y • gu Γ D w u y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
      rw [lintegral_smul_gu_eq_eLpNorm_sq hD hw hwm hwp]
      exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)
    have a2 := ae_eq_translationIntegral_matrixValuedOperator hD hw' hw hwm hwp T hT (aestronglyMeasurable_gu hD hw hwm hwp (Lp.aestronglyMeasurable u))
      (gu_mul_left_of_mem hD hw hwm hwp _) hfin
    filter_upwards [a2] with y hy
    rw [hy]
end pack
end MatrixUnitOperators
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace EigenCochainInvariance
open E4 E5 E6 E8 PeriodicVectorFunctions
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {r : ℕ}
abbrev CoefficientSpace (r : ℕ) : Type := EuclideanSpace ℂ (Fin r)
theorem setIntegral_mul_right_of_invariant (hD : IsFundamentalDomain Γ D μ) {B : H → ℂ} (hB : ∀ γ ∈ Γ, ∀ a, B (γ * a) = B a) (h : H) :
    ∫ y in D, B (y * h) ∂μ = ∫ y in D, B y ∂μ := by
  have e := (measurePreserving_mul_right μ h).setIntegral_image_emb
    (MeasurableEquiv.mulRight h).measurableEmbedding B D
  rw [← e]
  exact (isFundamentalDomain_image_mul_right hD h).setIntegral_eq hD fun g x => hB g g.2 x
theorem inner_int {ν : Measure H} {a b : H → CoefficientSpace r} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    Integrable (fun y => ⟪a y, b y⟫_ℂ) ν := by
  refine (L2.integrable_inner (𝕜 := ℂ) (ha.toLp a) (hb.toLp b)).congr ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y h1 h2
  rw [h1, h2]
theorem mem_fin {ν : Measure H} {P : H → CoefficientSpace r} (hm : AEStronglyMeasurable P ν) (hf : ∫⁻ y, ‖P y‖ₑ ^ 2 ∂ν ≠ ⊤) :
    MemLp P 2 ν :=
  memLp_iff.2 (lt_top_iff_ne_top.2 fun e => hf (by rw [sq2 _ hm, e]; simp))
theorem fin_mem {ν : Measure H} {P : H → CoefficientSpace r} (hP : MemLp P 2 ν) : ∫⁻ y, ‖P y‖ₑ ^ 2 ∂ν ≠ ⊤ := by
  rw [sq2 _ hP.aestronglyMeasurable]
  exact ENNReal.pow_ne_top hP.eLpNorm_ne_top
theorem memLp_mul_right_of_periodic (hD : IsFundamentalDomain Γ D μ) {P : H → CoefficientSpace r} (hm : AEStronglyMeasurable P μ)
    (hp : ∀ γ ∈ Γ, ∀ a, P (γ * a) = P a) (hf : ∫⁻ y in D, ‖P y‖ₑ ^ 2 ∂μ ≠ ⊤) (h : H) :
    MemLp (fun y => P (y * h)) 2 (μ.restrict D) := by
  refine mem_fin (hm.comp_quasiMeasurePreserving
    (measurePreserving_mul_right μ h).quasiMeasurePreserving).restrict ?_
  rw [setLIntegral_mul_right_of_invariant hD (f := fun a => ‖P a‖ₑ ^ 2) (fun γ hγ a => by simp only [hp γ hγ a]) h]
  exact hf
theorem inner_w {t : ℝ} (ht : t ≠ 0) (a b : CoefficientSpace r) : ⟪t • a, t⁻¹ • b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [← Complex.coe_smul t a, ← Complex.coe_smul t⁻¹ b, inner_smul_left, inner_smul_right]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  simp only [Complex.conj_ofReal, Complex.ofReal_inv]
  field_simp
theorem fix_lem (hD : IsFundamentalDomain Γ D μ) {w : H → ℝ} (hw : ∀ y, 0 < w y) (hw1 : ∀ y, w y ≤ 1)
    (hwm : Measurable w) (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a) {c : ℝ} (hc : 0 ≤ c) (h : H)
    (hwr : ∀ y, w y ≤ c * w (y * h)) (hwr' : ∀ y, w (y * h) ≤ c * w y)
    {G : H → CoefficientSpace r} (hGm : AEStronglyMeasurable G μ) (hGp : ∀ γ ∈ Γ, ∀ a, G (γ * a) = G a)
    (hfin : ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ ≠ ⊤) (A : CoefficientSpace r →L[ℂ] CoefficientSpace r)
    (S : Set (Lp (CoefficientSpace r) 2 (μ.restrict D)))
    (hS : ∀ u ∈ S, ∀ᵐ y ∂μ.restrict D, A (per Γ D (u : H → CoefficientSpace r) (y * h)) = (u : H → CoefficientSpace r) y)
    (horth : ∀ g : Lp (CoefficientSpace r) 2 (μ.restrict D), (∀ u ∈ S, ⟪u, g⟫_ℂ = 0) →
      MemLp (fun y => (w y)⁻¹ • (g : H → CoefficientSpace r) y) 2 (μ.restrict D) →
      ∫ y in D, ⟪G y, (g : H → CoefficientSpace r) y⟫_ℂ ∂μ = 0) :
    ∀ᵐ y ∂μ, A (G (y * h)) = G y := by
  have hwa : AEStronglyMeasurable w μ := hwm.aestronglyMeasurable
  have hGh : AEStronglyMeasurable (fun y => G (y * h)) μ :=
    hGm.comp_quasiMeasurePreserving (measurePreserving_mul_right μ h).quasiMeasurePreserving
  set f : H → CoefficientSpace r := fun y => A (G (y * h)) - G y with hf
  have hfm : AEStronglyMeasurable f μ := (A.continuous.comp_aestronglyMeasurable hGh).sub hGm
  have hfp : ∀ γ ∈ Γ, ∀ a, f (γ * a) = f a := fun γ hγ a => by
    simp only [hf, mul_assoc, hGp γ hγ]
  set P : H → CoefficientSpace r := fun y => w y • G y with hPd
  have hPa : AEStronglyMeasurable P μ := hwa.smul hGm
  have hPp : ∀ γ ∈ Γ, ∀ a, P (γ * a) = P a := fun γ hγ a => by simp only [hPd, hwp γ hγ, hGp γ hγ]
  have hPm : MemLp P 2 (μ.restrict D) := mem_fin hPa.restrict hfin
  have hPh := memLp_mul_right_of_periodic hD hPa hPp hfin h
  have hwG : MemLp (fun y => w y • A (G (y * h))) 2 (μ.restrict D) := by
    refine MemLp.of_le_mul (c := c * ‖A‖) hPh (hwa.smul (A.continuous.comp_aestronglyMeasurable hGh)).restrict
      (ae_of_all _ fun y => ?_)
    simp only [hPd, norm_smul, Real.norm_eq_abs, abs_of_pos (hw y), abs_of_pos (hw (y * h))]
    calc w y * ‖A (G (y * h))‖ ≤ (c * w (y * h)) * (‖A‖ * ‖G (y * h)‖) :=
          mul_le_mul (hwr y) (A.le_opNorm _) (norm_nonneg _) (mul_nonneg hc (hw _).le)
      _ = _ := by ring
  set Q : H → CoefficientSpace r := fun y => w y • f y with hQd
  have hQa : AEStronglyMeasurable Q μ := hwa.smul hfm
  have hQp : ∀ γ ∈ Γ, ∀ a, Q (γ * a) = Q a := fun γ hγ a => by simp only [hQd, hwp γ hγ, hfp γ hγ]
  have hQ : MemLp Q 2 (μ.restrict D) := (hwG.sub hPm).ae_eq (ae_of_all _ fun y => by
    simp only [hQd, hf, hPd, Pi.sub_apply, smul_sub])
  set ψ0 : H → CoefficientSpace r := fun y => w y • Q y with hψd
  have hψa : AEStronglyMeasurable ψ0 μ := hwa.smul hQa
  have hψp : ∀ γ ∈ Γ, ∀ a, ψ0 (γ * a) = ψ0 a := fun γ hγ a => by simp only [hψd, hwp γ hγ, hQp γ hγ]
  have hψ : MemLp ψ0 2 (μ.restrict D) := by
    refine MemLp.of_le_mul (c := 1) hQ hψa.restrict (ae_of_all _ fun y => ?_)
    simp only [hψd, norm_smul, Real.norm_eq_abs, abs_of_pos (hw y)]
    exact mul_le_mul_of_nonneg_right (hw1 y) (norm_nonneg _)
  have hQi : ∀ y, (w y)⁻¹ • ψ0 y = Q y := fun y => inv_smul_smul₀ (hw y).ne' _
  set As : CoefficientSpace r →L[ℂ] CoefficientSpace r := ContinuousLinearMap.adjoint A with hAs
  have hψh := memLp_mul_right_of_periodic hD hψa hψp (fin_mem hψ) h⁻¹
  have hQh := memLp_mul_right_of_periodic hD hQa hQp (fin_mem hQ) h⁻¹
  set g1f : H → CoefficientSpace r := fun y => As (ψ0 (y * h⁻¹)) with hg1d
  have hg1 : MemLp g1f 2 (μ.restrict D) := As.comp_memLp' hψh
  set g1 : Lp (CoefficientSpace r) 2 (μ.restrict D) := hg1.toLp _ with hg1L
  set ψ : Lp (CoefficientSpace r) 2 (μ.restrict D) := hψ.toLp _ with hψL
  have cg1 : (g1 : H → CoefficientSpace r) =ᵐ[μ.restrict D] g1f := hg1.coeFn_toLp
  have cψ : (ψ : H → CoefficientSpace r) =ᵐ[μ.restrict D] ψ0 := hψ.coeFn_toLp
  have cg : ((g1 - ψ : Lp (CoefficientSpace r) 2 (μ.restrict D)) : H → CoefficientSpace r) =ᵐ[μ.restrict D] fun y => g1f y - ψ0 y := by
    filter_upwards [Lp.coeFn_sub g1 ψ, cg1, cψ] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have ho : ∀ u ∈ S, ⟪u, g1 - ψ⟫_ℂ = 0 := fun u hu => by
    rw [inner_sub_right, sub_eq_zero, L2.inner_def, L2.inner_def]
    set U : H → CoefficientSpace r := per Γ D (u : H → CoefficientSpace r) with hU
    set B : H → ℂ := fun y => ⟪A (U y), ψ0 (y * h⁻¹)⟫_ℂ with hB
    have hBp : ∀ γ ∈ Γ, ∀ a, B (γ * a) = B a := fun γ hγ a => by
      simp only [hB, hU, per_inv _ hγ, mul_assoc, hψp γ hγ]
    calc ∫ y in D, ⟪(u : H → CoefficientSpace r) y, (g1 : H → CoefficientSpace r) y⟫_ℂ ∂μ = ∫ y in D, B y ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [cg1, per_ae hD (u : H → CoefficientSpace r)] with y h1 h2
          simp only [hB, h1, hg1d, hU, h2, hAs, ContinuousLinearMap.adjoint_inner_right]
      _ = ∫ y in D, B (y * h) ∂μ := (setIntegral_mul_right_of_invariant hD hBp h).symm
      _ = ∫ y in D, ⟪(u : H → CoefficientSpace r) y, (ψ : H → CoefficientSpace r) y⟫_ℂ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [cψ, hS u hu] with y h1 h2
          simp only [hB, hU, h1, h2, mul_inv_cancel_right]
  have m1 : MemLp (fun y => (w y)⁻¹ • g1f y) 2 (μ.restrict D) := by
    refine MemLp.of_le_mul (c := c * ‖As‖) hQh ((hwm.inv.aestronglyMeasurable.restrict).smul hg1.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    have e1 : ‖ψ0 (y * h⁻¹)‖ = w (y * h⁻¹) * ‖Q (y * h⁻¹)‖ := by
      simp only [hψd, norm_smul, Real.norm_eq_abs, abs_of_pos (hw _)]
    have e2 : w (y * h⁻¹) ≤ c * w y := by simpa using hwr (y * h⁻¹)
    simp only [hg1d, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hw y)]
    have e3 : ‖As (ψ0 (y * h⁻¹))‖ ≤ ‖As‖ * (c * w y * ‖Q (y * h⁻¹)‖) :=
      (As.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by
        rw [e1]; exact mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _))
    calc (w y)⁻¹ * ‖As (ψ0 (y * h⁻¹))‖ ≤ (w y)⁻¹ * (‖As‖ * (c * w y * ‖Q (y * h⁻¹)‖)) :=
          mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 (hw y).le)
      _ = _ := by
          have := (hw y).ne'
          field_simp
  have hgw : MemLp (fun y => (w y)⁻¹ • ((g1 - ψ : Lp (CoefficientSpace r) 2 (μ.restrict D)) : H → CoefficientSpace r) y) 2 (μ.restrict D) := by
    refine (m1.sub hQ).ae_eq ?_
    filter_upwards [cg] with y h1
    rw [h1, Pi.sub_apply, smul_sub, hQi]
  have z := horth _ ho hgw
  have i1 : Integrable (fun y => ⟪G y, g1f y⟫_ℂ) (μ.restrict D) :=
    (inner_int hPm m1).congr (ae_of_all _ fun y => inner_w (hw y).ne' _ _)
  have i2 : Integrable (fun y => ⟪G y, ψ0 y⟫_ℂ) (μ.restrict D) :=
    (inner_int hPm hQ).congr (ae_of_all _ fun y => by
      simp only [hPd]; rw [← hQi y]; exact inner_w (hw y).ne' _ _)
  have i3 : Integrable (fun y => ⟪A (G (y * h)), ψ0 y⟫_ℂ) (μ.restrict D) :=
    (inner_int hwG hQ).congr (ae_of_all _ fun y => by
      simp only []; rw [← hQi y]; exact inner_w (hw y).ne' _ _)
  set B2 : H → ℂ := fun y => ⟪A (G y), ψ0 (y * h⁻¹)⟫_ℂ with hB2
  have hB2p : ∀ γ ∈ Γ, ∀ a, B2 (γ * a) = B2 a := fun γ hγ a => by
    simp only [hB2, hGp γ hγ, mul_assoc, hψp γ hγ]
  have e1 : ∫ y in D, ⟪G y, g1f y⟫_ℂ ∂μ = ∫ y in D, ⟪A (G (y * h)), ψ0 y⟫_ℂ ∂μ := by
    have := setIntegral_mul_right_of_invariant hD hB2p h
    simp only [hB2, mul_inv_cancel_right] at this
    rw [this]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [hg1d, hAs, ContinuousLinearMap.adjoint_inner_right])
  have e0 : ∫ y in D, ⟪G y, ((g1 - ψ : Lp (CoefficientSpace r) 2 (μ.restrict D)) : H → CoefficientSpace r) y⟫_ℂ ∂μ =
      ∫ y in D, ⟪G y, g1f y⟫_ℂ ∂μ - ∫ y in D, ⟪G y, ψ0 y⟫_ℂ ∂μ := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [cg] with y h1
    rw [h1, inner_sub_right]
  rw [e0, e1, ← integral_sub i3 i2] at z
  have e4 : ∀ y, ⟪A (G (y * h)), ψ0 y⟫_ℂ - ⟪G y, ψ0 y⟫_ℂ = ((‖Q y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [← inner_sub_left]
    have := inner_w (hw y).ne' (f y) (ψ0 y)
    rw [hQi y] at this
    show ⟪f y, ψ0 y⟫_ℂ = _
    refine this.symm.trans ?_
    show ⟪Q y, Q y⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [e4] at z
  rw [integral_complex_ofReal] at z
  have z2 : ∫ y in D, ‖Q y‖ ^ 2 ∂μ = 0 := by exact_mod_cast z
  have z3 := (integral_eq_zero_iff_of_nonneg (fun y => by positivity)
    (hQ.integrable_norm_pow two_ne_zero)).1 z2
  have z4 : ∀ᵐ y ∂μ.restrict D, A (G (y * h)) = G y := by
    filter_upwards [z3] with y hy
    have : ‖Q y‖ ^ 2 = 0 := hy
    have q0 : Q y = 0 := by simpa using this
    have : f y = 0 := (smul_eq_zero.1 q0).resolve_left (hw y).ne'
    exact sub_eq_zero.1 this
  filter_upwards [ae_per' hD z4] with a ⟨γ, _, hp, _⟩
  have := hGp γ γ.2 a
  rw [mul_assoc, hGp γ γ.2, this] at hp
  exact hp
end EigenCochainInvariance
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace EigenCochainInvariance
open E4 E5 E6 E8 RightTranslationOnDomain PeriodicVectorFunctions EisensteinContinuation.N SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ)
  {ι : Type} [Fintype ι] {r : ℕ} (e : ι ≃ Fin r)
theorem coe_sum {Q : Type} [Fintype Q] (a : Q → ℂ) (v : Q → HS hσ) :
    (((∑ q, a q • v q : HS hσ).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) =ᵐ[μ.restrict D]
      fun y => ∑ q, a q * (((v q).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) y := by
  let ιL : HS hσ →ₗ[ℂ] Lp ℂ 2 (μ.restrict D) := Submodule.subtype _
  have e1 : (∑ q, a q • v q : HS hσ).1 = ∑ q, a q • (v q).1 := by
    have : ιL (∑ q, a q • v q) = ∑ q, a q • ιL (v q) := by simp only [map_sum, map_smul]
    exact this
  rw [e1]
  have e2 := Lp.coeFn_finsetSum Finset.univ (fun q => a q • (v q).1)
  have e3 : ∀ q, ((a q • (v q).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) =ᵐ[μ.restrict D]
      fun y => a q * (((v q).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) y := fun q => Lp.coeFn_smul _ _
  filter_upwards [e2, ae_all_iff.2 e3] with y h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun q _ => h2 q
theorem ae_periodicExtension_mul_right_eq_of_fixed (hD : IsFundamentalDomain Γ D μ) (c : PiLp 2 (fun _ : ι => HS hσ)) (h : H)
    (A : CoefficientSpace r →L[ℂ] CoefficientSpace r) {Q : Type} [Fintype Q] (a : ι → Q → ℂ) (s : ι → Q → ι)
    (hA : ∀ v p, A v (e p) = ∑ q, a p q * v (e (s p q)))
    (hc : ∀ p, ∑ q, a p q • π0 hσ h (c.ofLp (s p q)) = c.ofLp p) :
    ∀ᵐ y ∂μ.restrict D, A (per Γ D (VectorValuedFunctions.Phi hσ e c : H → CoefficientSpace r) (y * h)) = (VectorValuedFunctions.Phi hσ e c : H → CoefficientSpace r) y := by
  have h1 := VectorValuedFunctions.Phi_ae hσ e c
  have h2 : ∀ p, (((π0 hσ h (c.ofLp p)).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) =ᵐ[μ.restrict D]
      fun y => per Γ D (((c.ofLp p).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) (y * h) := fun p => pi0_per hσ hD h _
  have h3 := fun p => coe_sum hσ (μ := μ) (D := D) (a p) (fun q => π0 hσ h (c.ofLp (s p q)))
  have h4 := ae_restrict_of_ae (s := D)
    ((measurePreserving_mul_right μ h).quasiMeasurePreserving.ae (periodicExtension_Phi_apply_ae hσ e hD c))
  filter_upwards [h1, ae_all_iff.2 h2, ae_all_iff.2 h3, h4] with y e1 e2 e3 e4
  ext k
  obtain ⟨p, rfl⟩ := e.surjective k
  rw [e1, hA]
  have e5 := e3 p
  rw [hc p] at e5
  show _ = (((c.ofLp (e.symm (e p))).1 : Lp ℂ 2 (μ.restrict D)) : H → ℂ) y
  rw [e.symm_apply_apply, e5]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [e4 (e (s p q)), e.symm_apply_apply, e2 (s p q)]
theorem test_lem {w : H → ℝ} (hw : ∀ y, 0 < w y) (hwm : Measurable w) (k : Fin r) {G : H → CoefficientSpace r}
    (S : Set (Lp (CoefficientSpace r) 2 (μ.restrict D)))
    (hor : ∀ g : Lp (CoefficientSpace r) 2 (μ.restrict D), (∀ u ∈ S, ⟪u, g⟫_ℂ = 0) →
      MemLp (fun y => (w y)⁻¹ • (g : H → CoefficientSpace r) y) 2 (μ.restrict D) →
      ∫ y in D, ⟪G y, (g : H → CoefficientSpace r) y⟫_ℂ ∂μ = 0)
    {φ : H → ℂ} (hm : MemLp φ 2 (μ.restrict D))
    (hint : Integrable (fun a => ‖φ a‖ ^ 2 * ((w a)⁻¹) ^ 2) (μ.restrict D))
    (hS : ∀ u ∈ S, ∫ y in D, φ y * (starRingEnd ℂ) ((u : H → CoefficientSpace r) y k) ∂μ = 0) :
    ∫ y in D, G y k * (starRingEnd ℂ) (φ y) ∂μ = 0 := by
  let b : CoefficientSpace r := EuclideanSpace.single k 1
  let L : ℂ →L[ℂ] CoefficientSpace r := (ContinuousLinearMap.id ℂ ℂ).smulRight b
  have hLa : ∀ z, L z = z • b := fun z => rfl
  have hg : MemLp (fun y => L (φ y)) 2 (μ.restrict D) := L.comp_memLp' hm
  have cg : ((hg.toLp _ : Lp (CoefficientSpace r) 2 (μ.restrict D)) : H → CoefficientSpace r) =ᵐ[μ.restrict D] fun y => L (φ y) := hg.coeFn_toLp
  have hin : ∀ (v : CoefficientSpace r) (z : ℂ), ⟪v, L z⟫_ℂ = z * (starRingEnd ℂ) (v k) := fun v z => by
    rw [hLa, inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  have ho : ∀ u ∈ S, ⟪u, (hg.toLp _ : Lp (CoefficientSpace r) 2 (μ.restrict D))⟫_ℂ = 0 := fun u hu => by
    rw [L2.inner_def, ← hS u hu]
    refine integral_congr_ae ?_
    filter_upwards [cg] with y h1
    rw [h1, hin]
  have hgw : MemLp (fun y => (w y)⁻¹ • ((hg.toLp _ : Lp (CoefficientSpace r) 2 (μ.restrict D)) : H → CoefficientSpace r) y) 2 (μ.restrict D) := by
    have m1 : AEStronglyMeasurable (fun y => (w y)⁻¹ • L (φ y)) (μ.restrict D) :=
      (hwm.inv.aestronglyMeasurable).smul hg.aestronglyMeasurable
    have m2 : MemLp (fun y => (w y)⁻¹ • L (φ y)) 2 (μ.restrict D) := by
      refine (memLp_two_iff_integrable_sq_norm m1).2 (hint.congr (ae_of_all _ fun y => ?_))
      have hb1 : ‖b‖ = 1 := by simp [b]
      simp only [hLa, norm_smul, hb1, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos (hw y)]
      ring
    refine m2.ae_eq ?_
    filter_upwards [cg] with y hy
    rw [hy]
  have z := hor _ ho hgw
  have e3 : ∫ y in D, ⟪G y, ((hg.toLp _ : Lp (CoefficientSpace r) 2 (μ.restrict D)) : H → CoefficientSpace r) y⟫_ℂ ∂μ =
      ∫ y in D, φ y * (starRingEnd ℂ) (G y k) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [cg] with y h1
    rw [h1, hin]
  rw [e3] at z
  have e4 : ∀ y, G y k * (starRingEnd ℂ) (φ y) = (starRingEnd ℂ) (φ y * (starRingEnd ℂ) (G y k)) := fun y => by
    simp [mul_comm]
  simp only [e4]
  rw [integral_conj, z]
  simp
end EigenCochainInvariance
end S
end TwistedTraceFormula
end
end
