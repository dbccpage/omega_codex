import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.NelsonBoundAbstract
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.CentralResolvent
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Centrality
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Convolution
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerData
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.VectorField
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.NelsonBoundSmoothVectors
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.FunctionalCalculus
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.FrobeniusNorm
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.LeftDifferential
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerHomotopy
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.NelsonBound
open Sum
variable {ι κ : Type} [Fintype ι] [Fintype κ] {J : Type} [Fintype J]
theorem firstQ (f : κ → ι ⊕ κ → ι ⊕ κ → ℂ) (τ : ℂ) (A : κ → Matrix J J ℂ) : ∃ (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧ ∀ (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (O : Op f τ U) (e : J → U), Cl O A e → (∀ a p, ‖O.Z (inr a) (e p)‖ ≤ M * q e) ∧
      ∀ p, ∑ i, ‖O.Z (inl i) (e p)‖ ^ 2 ≤ RCLike.re ⟪e p, O.T (e p)⟫_ℂ + C * q e ^ 2 := by
  set M : ℝ := ∑ a, ∑ p, ∑ q, ‖A a p q‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : ∀ a p, ∑ q, ‖A a p q‖ ≤ M := fun a p =>
    (Finset.single_le_sum (f := fun p => ∑ q, ‖A a p q‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun a => ∑ p, ∑ q, ‖A a p q‖) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  set B : ℝ := ‖τ‖ + Fintype.card κ * (M * M) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨M, B, hM0, hB0, fun U _ _ O e he => ?_⟩
  have hq := q_nn e
  have hx : ∀ a p, ‖O.Z (inr a) (e p)‖ ≤ M * q e := fun a p => by
    rw [he a p]; exact norm_sum_smul_le_mul_of_sum_norm_le _ _ (hA a p) (le_q e) hq
  have hxx : ∀ a p, ‖O.Z (inr a) (O.Z (inr a) (e p))‖ ≤ M * (M * q e) := fun a p => by
    rw [he a p, map_sum]
    simp only [map_smul]
    exact norm_sum_smul_le_mul_of_sum_norm_le _ _ (hA a p) (fun q => hx a q) (by positivity)
  refine ⟨hx, fun p => ?_⟩
  have e1 : ∑ i, O.Z (inl i) (O.Z (inl i) (e p)) =
      τ • e p - O.T (e p) + ∑ a, O.Z (inr a) (O.Z (inr a) (e p)) := by rw [O.cas]; abel
  have e2 : ⟪e p, ∑ i, O.Z (inl i) (O.Z (inl i) (e p))⟫_ℂ = -∑ i, ((‖O.Z (inl i) (e p)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ⟪e p, O.Z (inl i) (O.Z (inl i) (e p))⟫_ℂ = -⟪O.Z (inl i) (e p), O.Z (inl i) (e p)⟫_ℂ := by
      rw [O.skew]; simp
    rw [this, inner_self_eq_norm_sq_to_K]
    simp
  rw [e1, inner_add_right, inner_sub_right] at e2
  have e3 := congrArg RCLike.re e2
  simp only [map_add, map_sub, map_neg, map_sum] at e3
  have n1 : ‖∑ a, O.Z (inr a) (O.Z (inr a) (e p))‖ ≤ Fintype.card κ * (M * (M * q e)) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => hxx a p
  have n2 := le_q e p
  have b1 : |RCLike.re ⟪e p, ∑ a, O.Z (inr a) (O.Z (inr a) (e p))⟫_ℂ| ≤ q e * (Fintype.card κ * (M * (M * q e))) :=
    (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul n2 n1 (norm_nonneg _) hq))
  have b2 : |RCLike.re ⟪e p, τ • e p⟫_ℂ| ≤ q e * (‖τ‖ * q e) :=
    (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul n2 (by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left n2 (norm_nonneg _)) (norm_nonneg _) hq))
  have e4 : ∑ i, RCLike.re (((‖O.Z (inl i) (e p)‖ ^ 2 : ℝ) : ℂ)) = ∑ i, ‖O.Z (inl i) (e p)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [e4] at e3
  rw [hB]
  have := abs_le.1 b1
  have := abs_le.1 b2
  nlinarith
end TwistedTraceFormula.NelsonBound
namespace UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
theorem mv {v : π.E} (h : v ∈ SmoothVectors₄ S π) (Z : S.g) : ‖π.ρ (S.ex Z 1) v - v‖ ≤ ‖S.DL π Z v‖ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => π.ρ (S.ex Z t) v) (π.ρ (S.ex Z t) (S.DL π Z v)) t := fun t => by
    have h1 := hD h Z (S.ex Z t)
    have h1' : HasDerivAt (fun s : ℝ => π.ρ (S.ex Z t * S.ex Z s) v) (π.ρ (S.ex Z t) (S.DL π Z v)) (t - t) := by
      rw [sub_self]; exact h1
    have h2 : HasDerivAt (fun s : ℝ => π.ρ (S.ex Z t * S.ex Z (s - t)) v) (π.ρ (S.ex Z t) (S.DL π Z v)) t :=
      HasDerivAt.comp_sub_const t t h1'
    refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [← S.toLG.ex_add]
    simp
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => π.ρ (S.ex Z t) v) (C := ‖S.DL π Z v‖)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => by simp)
  simpa [S.toLG.ex_zero, π.one] using this
theorem near_gen (η : ℝ) (hη : 0 < η) : ∃ U ∈ 𝓝 (1 : G), ∀ y ∈ U, ∀ (π : UnitaryContinuousRep G) (v : π.E), v ∈ SmoothVectors₄ S π →
    ‖π.ρ y v - v‖ ≤ η * (∑ i, ‖S.DL π (S.Y i) v‖ + ∑ a, ‖S.DL π (S.X a) v‖) := by
  let L : ((ι → ℝ) × (κ → ℝ)) →ₗ[ℝ] S.g :=
    (∑ i, (LinearMap.toSpanSingleton ℝ S.g (S.Y i)) ∘ₗ (LinearMap.proj i) ∘ₗ (LinearMap.fst ℝ _ _)) +
    (∑ a, (LinearMap.toSpanSingleton ℝ S.g (S.X a)) ∘ₗ (LinearMap.proj a) ∘ₗ (LinearMap.snd ℝ _ _))
  have hL : ∀ z, (L z).1 = ∑ i, z.1 i • (S.Y i).1 + ∑ a, z.2 a • (S.X a).1 := fun z => by
    simp [L, LinearMap.add_apply, LinearMap.sum_apply]
  have hs : Function.Surjective L := fun Z => by
    obtain ⟨y, x, e⟩ := S.span Z.1 Z.2
    exact ⟨(y, x), Subtype.ext (by rw [hL, e])⟩
  have ho := LinearMap.isOpenMap_of_finiteDimensional L hs
  have hV : L '' Metric.ball 0 η ∈ 𝓝 (0 : S.g) := by
    have := ho.image_mem_nhds (Metric.ball_mem_nhds (0 : (ι → ℝ) × (κ → ℝ)) hη)
    simpa using this
  refine ⟨_, S.loc _ hV, fun y hy π v hv => ?_⟩
  obtain ⟨Z, ⟨z, hz, rfl⟩, rfl⟩ := hy
  refine (mv hv _).trans ?_
  obtain ⟨D', B, h1, h2, h3⟩ := jet hv
  have hz' : ‖z‖ < η := by simpa using hz
  have c1 : ∀ i, |z.1 i| ≤ η := fun i => ((norm_le_pi_norm z.1 i).trans (norm_fst_le z)).trans hz'.le
  have c2 : ∀ a, |z.2 a| ≤ η := fun a => ((norm_le_pi_norm z.2 a).trans (norm_snd_le z)).trans hz'.le
  rw [h2, hL, map_add, map_sum, map_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)))
  · rw [map_smul, norm_smul, ← h2]; exact mul_le_mul_of_nonneg_right (c1 i) (norm_nonneg _)
  · rw [map_smul, norm_smul, ← h2]; exact mul_le_mul_of_nonneg_right (c2 a) (norm_nonneg _)
end UnitaryBaseChange.SmoothVectorEstimates
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.CompactAveragingDensity
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
abbrev MaximalCompactType (N : ℕ) := ↥(SymmetricComplexGL N).K
instance : CompactSpace (MaximalCompactType N) := isCompact_iff_compactSpace.1 (SymmetricComplexGL N).cpt
def nu (N : ℕ) : Measure (MaximalCompactType N) := Measure.haarMeasure ⊤
instance : (nu N).IsHaarMeasure := by unfold nu; infer_instance
instance : IsProbabilityMeasure (nu N) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
instance : (nu N).IsMulRightInvariant := ⟨fun g => by
  have h1 : (Measure.map (· * g) (nu N)).IsHaarMeasure := inferInstance
  have h2 : IsProbabilityMeasure (Measure.map (· * g) (nu N)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
abbrev MaximalCompactSquare (N : ℕ) := MaximalCompactType N × MaximalCompactType N
def n2 (N : ℕ) : Measure (MaximalCompactSquare N) := (nu N).prod (nu N)
instance : (n2 N).IsHaarMeasure := by unfold n2; infer_instance
instance : IsProbabilityMeasure (n2 N) := by unfold n2; infer_instance
instance : (n2 N).IsMulRightInvariant := by unfold n2; infer_instance
theorem continuous_kA : Continuous fun k : MaximalCompactType N => kA w (k : GC N) :=
  continuous_matrix fun P Q => tau_cont w P Q
def c2 (h : MaximalCompactSquare N) : CochainMatrix N δ := kA w (((h.1 * h.2 : MaximalCompactType N)) : GC N)
theorem c2_cont : Continuous (c2 w (N := N)) := (continuous_kA w).comp (by fun_prop)
def T2 (ψ : GC N → ℂ) (x : GC N) : CochainMatrix N δ := ∫ h : MaximalCompactSquare N, ψ ((h.1 : GC N)⁻¹ * x * (h.2 : GC N)⁻¹) • c2 w h ∂(n2 N)
variable {ψ : GC N → ℂ}
theorem T2_int (hψ : Continuous ψ) (x : GC N) : IsIntegrableFunction (fun h : MaximalCompactSquare N => ψ ((h.1 : GC N)⁻¹ * x * (h.2 : GC N)⁻¹) • c2 w h) (n2 N) :=
  c_int ((hψ.comp (by fun_prop)).smul (c2_cont w)) (HasCompactSupport.of_compactSpace _)
theorem smooth_T2 (hs : IsLocallySmoothRestriction (LL N) ψ) : IsLocallySmoothRestriction (LL N) (T2 w ψ) := by
  have hB : Continuous fun h : MaximalCompactSquare N => (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] CochainMatrix N δ →L[ℝ] CochainMatrix N δ).flip (c2 w h) :=
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] CochainMatrix N δ →L[ℝ] CochainMatrix N δ).flip.continuous.comp (c2_cont w)
  exact hs.par (n2 N) hB (HasCompactSupport.of_compactSpace _) (g := fun h => (h.1 : GC N)⁻¹) (g' := fun h => (h.2 : GC N)⁻¹)
    (by fun_prop) (by fun_prop)
def BiSaturatedSupport (ψ : GC N → ℂ) : Set (GC N) := (fun p : MaximalCompactSquare N × GC N => (p.1.1 : GC N) * p.2 * (p.1.2 : GC N)) '' ((univ : Set (MaximalCompactSquare N)) ×ˢ tsupport ψ)
theorem isCompact_KC (hc : HasCompactSupport ψ) : IsCompact (BiSaturatedSupport ψ) :=
  (isCompact_univ.prod hc).image (by fun_prop)
theorem T2_cs (hc : HasCompactSupport ψ) : HasCompactSupport (T2 w ψ) := by
  refine HasCompactSupport.intro (isCompact_KC hc) fun x hx => ?_
  refine integral_eq_zero_of_ae (.of_forall fun h => ?_)
  have : ψ ((h.1 : GC N)⁻¹ * x * (h.2 : GC N)⁻¹) = 0 := by
    by_contra e
    exact hx ⟨(h, _), ⟨trivial, subset_tsupport _ e⟩, by simp [mul_assoc]⟩
  simp [this]
theorem T2_eqL (hψ : Continuous ψ) : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, T2 w ψ (g * x) = kA w g * T2 w ψ x := fun g hg x => by
  rw [T2, T2, ← int_cm (T2_int w hψ x), ← integral_mul_left_eq_self _ ((⟨g, hg⟩, 1) : MaximalCompactSquare N)]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have : (((⟨g, hg⟩ : MaximalCompactType N) * h.1 : MaximalCompactType N) : GC N)⁻¹ * (g * x) = (h.1 : GC N)⁻¹ * x := by simp [mul_assoc]
  simp only [Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, one_mul, this, c2, mul_assoc, Subgroup.coe_mul, mul_smul_comm]
  rw [kA_mul_of_mem_K w hg (mul_mem h.1.2 h.2.2)]
  simp [mul_assoc]
theorem T2_eqR (hψ : Continuous ψ) : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, T2 w ψ (x * g) = T2 w ψ x * kA w g := fun g hg x => by
  rw [T2, T2, ← int_mc (T2_int w hψ x), ← integral_mul_right_eq_self _ ((1, ⟨g, hg⟩) : MaximalCompactSquare N)]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have : (h.1 : GC N)⁻¹ * (x * g) * ((h.2 * ⟨g, hg⟩ : MaximalCompactType N) : GC N)⁻¹ = (h.1 : GC N)⁻¹ * x * (h.2 : GC N)⁻¹ := by simp [mul_assoc]
  simp only [Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, mul_one, this, c2, smul_mul_assoc]
  rw [← kA_mul_of_mem_K w (h.1 * h.2).2 hg]
  simp [mul_assoc]
theorem T2_ker (hs : IsLocallySmoothRestriction (LL N) ψ) (hc : HasCompactSupport ψ) : Ker w (T2 w ψ) :=
  ⟨smK (smooth_T2 w hs), T2_cs w hc, T2_eqL w hs.cont, T2_eqR w hs.cont⟩
end TwistedTraceFormula.CompactAveragingDensity
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.CompactAveragingDensity
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {ψ : GC N → ℂ}
theorem conjTranspose_kA {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) : (kA w k)ᴴ = kA w k⁻¹ := by
  show (LC (SymmetricComplexGL N) k ⊗ₖ w.W k)ᴴ = LC (SymmetricComplexGL N) k⁻¹ ⊗ₖ w.W k⁻¹
  rw [conjTranspose_kronecker, LC_conjTranspose hk, W_inv w hk]
theorem T2_ent (hψ : Continuous ψ) (x : GC N) (P Q) :
    T2 w ψ x P Q = ∫ h : MaximalCompactSquare N, ψ ((h.1 : GC N)⁻¹ * x * (h.2 : GC N)⁻¹) * c2 w h P Q ∂(n2 N) :=
  ((enC P Q).integral_comp_comm (T2_int w hψ x)).symm
theorem T2_star {a : GC N → ℝ} (hc : Continuous a) (ha : ∀ x, a x⁻¹ = a x) (x : GC N) :
    T2 w (fun x => (a x : ℂ)) x⁻¹ = (T2 w (fun x => (a x : ℂ)) x)ᴴ := by
  have hψ : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp hc
  have := SymplecticTransfer.haar_inv_of_right (n2 N)
  ext P Q
  rw [conjTranspose_apply, T2_ent w hψ, T2_ent w hψ, Complex.star_def, ← integral_conj,
    ← integral_inv_eq_self _ (n2 N)]
  refine (integral_prod_swap (μ := nu N) (ν := nu N) _).symm.trans (integral_congr_ae (.of_forall fun h => ?_))
  have e : c2 w (Prod.swap h)⁻¹ = (c2 w h)ᴴ := by
    rw [c2, c2, conjTranspose_kA w (h.1 * h.2).2]
    congr 1
  have e' : ((((Prod.swap h)⁻¹ : MaximalCompactSquare N).1 : GC N))⁻¹ * x⁻¹ * ((((Prod.swap h)⁻¹ : MaximalCompactSquare N).2 : GC N))⁻¹ =
      ((h.1 : GC N)⁻¹ * x * (h.2 : GC N)⁻¹)⁻¹ := by simp [mul_assoc]
  simp only [e, e', ha, conjTranspose_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
variable (π : UnitaryContinuousRep (GC N)) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem T2_integral_fubini (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hi : Integrable ψ μ) (p q) (v : π.E) :
    Integrable (fun h : MaximalCompactSquare N => c2 w h p q • π.ρ h.1 (π.op μ hi (π.ρ h.2 v))) (n2 N) ∧
    ∫ x, T2 w ψ x p q • π.ρ x v ∂μ = ∫ h : MaximalCompactSquare N, c2 w h p q • π.ρ h.1 (π.op μ hi (π.ρ h.2 v)) ∂(n2 N) := by
  set F : GC N → MaximalCompactSquare N → π.E := fun x h => (ψ ((h.1 : GC N)⁻¹ * x * (h.2 : GC N)⁻¹) * c2 w h p q) • π.ρ x v with hFd
  have ce : Continuous fun h : MaximalCompactSquare N => c2 w h p q := (continuous_id.matrix_elem p q).comp (c2_cont w)
  have hF : Integrable (Function.uncurry F) (μ.prod (n2 N)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine Continuous.smul ((hψ.comp (by fun_prop)).mul (ce.comp continuous_snd)) ((π.cont v).comp continuous_fst)
    · refine HasCompactSupport.intro ((isCompact_KC hc).prod isCompact_univ) fun z hz => ?_
      have : ψ ((z.2.1 : GC N)⁻¹ * z.1 * (z.2.2 : GC N)⁻¹) = 0 := by
        by_contra e
        exact hz ⟨⟨(z.2, _), ⟨trivial, subset_tsupport _ e⟩, by simp [mul_assoc]⟩, trivial⟩
      simp [Function.uncurry, hFd, this]
  have e1 : ∀ x, T2 w ψ x p q • π.ρ x v = ∫ h, F x h ∂(n2 N) := fun x => by
    rw [T2_ent w hψ, integral_smul_const]
  have e2 : ∀ h : MaximalCompactSquare N, ∫ x, F x h ∂μ = c2 w h p q • π.ρ h.1 (π.op μ hi (π.ρ h.2 v)) := fun h => by
    rw [← integral_mul_left_eq_self _ (h.1 : GC N), ← integral_mul_right_eq_self _ (h.2 : GC N)]
    show _ = c2 w h p q • π.L h.1 (∫ x, ψ x • π.ρ x (π.ρ h.2 v) ∂μ)
    rw [← (π.L h.1).integral_comp_comm (π.op_int hi _), ← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hFd, map_smul, UnitaryContinuousRep.L_apply, ← π.mul]
    have e5 : (h.1 : GC N)⁻¹ * (h.1 * (x * h.2)) * (h.2 : GC N)⁻¹ = x := by group
    rw [e5, smul_smul, mul_comm]
  refine ⟨?_, ?_⟩
  · have := hF.integral_prod_right
    simp only [Function.uncurry_apply_pair] at this
    rwa [funext e2] at this
  · simp only [e1]
    rw [integral_integral_swap hF]
    exact integral_congr_ae (.of_forall e2)
theorem opF_T2_eq_of_op_eq (hs : IsLocallySmoothRestriction (LL N) ψ) (hc : HasCompactSupport ψ) (hi : Integrable ψ μ) {c e : CH π δ} (hcK : c ∈ CoK w π)
    (he : ∀ r, π.op μ hi (c r) = e r) (heK : e ∈ CoK w π) : opF μ π (T2 w ψ) c = e := by
  have hk := T2_ker w hs hc
  ext p
  show ∫ x, ∑ q, T2 w ψ x p q • π.ρ x (c q) ∂μ = e p
  rw [integral_finsetSum _ fun q _ => π.op_int (TwistedTraceFormula.BumpSmoothing.ker_int μ hk p q) (c q)]
  simp only [(T2_integral_fubini w π μ hs.cont hc hi p _ _).2]
  rw [← integral_finsetSum _ fun q _ => (T2_integral_fubini w π μ hs.cont hc hi p q _).1]
  have key : ∀ h : MaximalCompactSquare N, ∑ q, c2 w h p q • π.ρ h.1 (π.op μ hi (π.ρ h.2 (c q))) = e p := fun h => by
    have e0 : c2 w h = kA w h.1 * kA w h.2 := kA_mul_of_mem_K w h.1.2 h.2.2
    have e3 : ∀ r, ∑ q, kA w h.2 r q • π.op μ hi (π.ρ h.2 (c q)) = e r := fun r => by
      rw [← he r, ← hcK h.2 h.2.2 r, map_sum]
      simp only [map_smul]
    have e4 : ∑ r, kA w h.1 p r • π.ρ h.1 (e r) = e p := heK h.1 h.1.2 p
    rw [← e4]
    simp only [e0, Matrix.mul_apply, Finset.sum_smul, ← e3, map_sum, Finset.smul_sum, map_smul, smul_smul]
    exact Finset.sum_comm
  simp [key]
end TwistedTraceFormula.CompactAveragingDensity
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.CompactAveragingDensity
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem re_inner_zQ_nonneg (π : UnitaryContinuousRep (GC N)) (a : ℂ) (h : Bool) (k : ℕ) (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : 0 ≤ RCLike.re ⟪v, shiftedGelfandNormSquare π a h k v⟫_ℂ := by
  have e : ⟪v, shiftedGelfandNormSquare π a h k v⟫_ℂ = ⟪(shiftedGelfandOperator π a h k v).1, (shiftedGelfandOperator π a h k v).1⟫_ℂ :=
    (inner_zP_eq_inner_zD π a h k v (shiftedGelfandOperator π a h k v)).symm
  rw [e]
  exact inner_self_nonneg (𝕜 := ℂ)
theorem re_inner_tv_le_re_inner_tY (π : UnitaryContinuousRep (GC N)) (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : RCLike.re ⟪v, tv w π v⟫_ℂ ≤ RCLike.re ⟪v, tY w π v⟫_ℂ := by
  have e : ⟪v, tY w π v⟫_ℂ = ⟪v, tv w π v⟫_ℂ + ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), ⟪v, shiftedGelfandNormSquare π (cW w h false k) h k v⟫_ℂ := by
    simp only [tY, LinearMap.add_apply, LinearMap.sum_apply, inner_add_right, inner_sum]
  rw [e, map_add, map_sum]
  have : 0 ≤ ∑ h : Bool, RCLike.re (∑ k ∈ Finset.range (N + 1), ⟪v, shiftedGelfandNormSquare π (cW w h false k) h k v⟫_ℂ) :=
    Finset.sum_nonneg fun h _ => by
      rw [map_sum]
      exact Finset.sum_nonneg fun k _ => re_inner_zQ_nonneg π _ h k v
  linarith
theorem c_le_t {π : UnitaryContinuousRep (GC N)} (c : DD w π) : ‖(c : CH π δ)‖ ≤ ‖TT w π (tY w π) c‖ := by
  have h := TT_pos w (sum_norm_sq_le_re_ip_tY w π) c
  have h2 := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (c : CH π δ) (TT w π (tY w π) c))
  have h3 := h.trans h2
  by_cases e : ‖(c : CH π δ)‖ = 0
  · rw [e]; exact norm_nonneg _
  · have : 0 < ‖(c : CH π δ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm e)
    rw [sq] at h3
    exact le_of_mul_le_mul_left h3 this
theorem grad : ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : UnitaryContinuousRep (GC N)) (c : DD w π) (p : CochainIndex N δ),
    ∑ i, ‖(SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (c.1 p)‖ + ∑ a, ‖(SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) (c.1 p)‖ ≤ C * ‖TT w π (tY w π) c‖ := by
  obtain ⟨M, C, hM, hC, H⟩ := firstQ (fS (N := N)) (((1 + w.cas : ℝ) : ℂ)) (AA w)
  set n : ℝ := ((Fintype.card (CochainIndex N δ) : ℕ) : ℝ) with hn
  have n0 : 0 ≤ n := by positivity
  set B : ℝ := 1 + C * (n * n) with hB
  have B1 : 1 ≤ B := by have : 0 ≤ C * (n * n) := by positivity
                        linarith
  refine ⟨Fintype.card (Sy.ιP N) * B + Fintype.card (Sy.ιK N) * (M * n), by positivity, fun π c p => ?_⟩
  set e : CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := fun p => ⟨c.1 p, c.2.2 p⟩ with he
  set t := TT w π (tY w π) c with ht
  have t0 : 0 ≤ ‖t‖ := norm_nonneg _
  have ct : ‖(c : CH π δ)‖ ≤ ‖t‖ := c_le_t w c
  have hcp : ∀ p, ‖c.1 p‖ ≤ ‖(c : CH π δ)‖ := fun p => PiLp.norm_apply_le (c : CH π δ) p
  have hq : q e ≤ n * ‖t‖ := by
    have : q e ≤ ∑ p : CochainIndex N δ, ‖t‖ := Finset.sum_le_sum fun p _ => (hcp p).trans ct
    simpa [hn] using this
  have q0 := q_nn e
  obtain ⟨hX, hY⟩ := H _ (SmoothVectorOperators π (((1 + w.cas : ℝ) : ℂ))) e (Cl_Cs w _ (DD_coe_mem_Cs w c))
  have h1 : RCLike.re ⟪e p, (SmoothVectorOperators π (((1 + w.cas : ℝ) : ℂ))).T (e p)⟫_ℂ ≤ ‖t‖ * ‖t‖ := by
    refine (re_inner_tv_le_re_inner_tY w π (e p)).trans ((RCLike.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_))
    have : ‖tY w π (e p)‖ ≤ ‖t‖ := PiLp.norm_apply_le t p
    exact mul_le_mul ((hcp p).trans ct) this (norm_nonneg _) t0
  have h2 := hY p
  have h3 : q e ^ 2 ≤ (n * ‖t‖) ^ 2 := pow_le_pow_left₀ q0 hq 2
  have h4 : ∑ i, ‖(SmoothVectorOperators π (((1 + w.cas : ℝ) : ℂ))).Z (Sum.inl i) (e p)‖ ^ 2 ≤ (B * ‖t‖) ^ 2 := by
    have : C * q e ^ 2 ≤ C * (n * ‖t‖) ^ 2 := mul_le_mul_of_nonneg_left h3 hC
    have h5 : 0 ≤ ‖t‖ * ‖t‖ := mul_nonneg t0 t0
    have : (1 + C * (n * n)) * (‖t‖ * ‖t‖) ≤ (B * B) * (‖t‖ * ‖t‖) := mul_le_mul_of_nonneg_right (by nlinarith) h5
    nlinarith
  have hYi : ∀ i, ‖(SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (c.1 p)‖ ≤ B * ‖t‖ := fun i => by
    have h6 := (Finset.single_le_sum (f := fun i => ‖(SmoothVectorOperators π (((1 + w.cas : ℝ) : ℂ))).Z (Sum.inl i) (e p)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)).trans h4
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6
  have hXa : ∀ a, ‖(SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) (c.1 p)‖ ≤ M * (n * ‖t‖) := fun a =>
    (hX a p).trans (mul_le_mul_of_nonneg_left hq hM)
  have s1 : ∑ i, ‖(SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (c.1 p)‖ ≤ ∑ i : Sy.ιP N, B * ‖t‖ := Finset.sum_le_sum fun i _ => hYi i
  have s2 : ∑ a, ‖(SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) (c.1 p)‖ ≤ ∑ a : Sy.ιK N, M * (n * ‖t‖) := Finset.sum_le_sum fun a _ => hXa a
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s1 s2
  nlinarith
end TwistedTraceFormula.CompactAveragingDensity
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.CompactAveragingDensity
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound
variable {N : ℕ} (π : UnitaryContinuousRep (GC N)) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
def rL : GC N →* π.E →L[ℂ] π.E where
  toFun := π.L
  map_one' := ContinuousLinearMap.ext fun v => by simp [UnitaryContinuousRep.L_apply, π.one]
  map_mul' g h := ContinuousLinearMap.ext fun v => by simp [UnitaryContinuousRep.L_apply, π.mul]
theorem rep_isometric : Iso (rL π) := ⟨fun g x => (π.ρ g).norm_map x, π.cont⟩
abbrev testFunctionAction (t : SquareComplexMatrix N → ℂ) (v : π.E) : π.E := op (LL N) μ (rL π) t v
variable {t t' : SquareComplexMatrix N → ℂ}
abbrev IsMatrixTestFunction (t : SquareComplexMatrix N → ℂ) : Prop := (LL N).Test t
theorem IsMatrixTestFunction.add (h : IsMatrixTestFunction t) (h' : IsMatrixTestFunction t') : IsMatrixTestFunction (t + t') := ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem IsMatrixTestFunction.smul (c : ℂ) (h : IsMatrixTestFunction t) : IsMatrixTestFunction (c • t) := ⟨contDiff_const.smul h.1, h.2.smul_left (f := fun _ => c)⟩
theorem IsMatrixTestFunction.zero : IsMatrixTestFunction (0 : SquareComplexMatrix N → ℂ) := ⟨contDiff_const, HasCompactSupport.zero⟩
theorem integrable_smul_rep_of_Tt (h : IsMatrixTestFunction t) (v : π.E) : Integrable (fun g : GC N => t ((LL N).r g) • π.ρ g v) μ :=
  int_t μ h (π.cont v)
theorem oT_add_apply (h : IsMatrixTestFunction t) (h' : IsMatrixTestFunction t') (v : π.E) : testFunctionAction π μ (t + t') v = testFunctionAction π μ t v + testFunctionAction π μ t' v := by
  show ∫ g, (t + t') ((LL N).r g) • π.ρ g v ∂μ = ∫ g, t ((LL N).r g) • π.ρ g v ∂μ + ∫ g, t' ((LL N).r g) • π.ρ g v ∂μ
  rw [← integral_add (integrable_smul_rep_of_Tt π μ h v) (integrable_smul_rep_of_Tt π μ h' v)]
  simp only [Pi.add_apply, add_smul]
theorem oT_smul_apply (c : ℂ) (v : π.E) : testFunctionAction π μ (c • t) v = c • testFunctionAction π μ t v := by
  show ∫ g, (c • t) ((LL N).r g) • π.ρ g v ∂μ = c • ∫ g, t ((LL N).r g) • π.ρ g v ∂μ
  rw [← integral_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
theorem oT_zero_apply (v : π.E) : testFunctionAction π μ (0 : SquareComplexMatrix N → ℂ) v = 0 := by
  show ∫ g, (0 : SquareComplexMatrix N → ℂ) ((LL N).r g) • π.ρ g v ∂μ = 0
  simp
def NegLeftDeriv₂ (Z : SquareComplexMatrix N) (t : SquareComplexMatrix N → ℂ) : SquareComplexMatrix N → ℂ := fun M => -(LL N).dv ⟨Z, Submodule.mem_top⟩ 0 t M
theorem Tt_Dm (Z : SquareComplexMatrix N) (h : IsMatrixTestFunction t) : IsMatrixTestFunction (NegLeftDeriv₂ Z t) := by
  have := (IsMatrixTestFunction.smul (-1) (h.dv (⟨Z, Submodule.mem_top⟩ : (LL N).g) 0))
  convert this using 1
  ext M; simp [NegLeftDeriv₂]
theorem DLp_oT_eq_oT_Dm (h : IsMatrixTestFunction t) (Z : SquareComplexMatrix N) (v : π.E) : DLp π Z (testFunctionAction π μ t v) = testFunctionAction π μ (NegLeftDeriv₂ Z t) v := by
  set Z' : (LL N).g := ⟨Z, Submodule.mem_top⟩ with hZ
  have h1 := der_int (L := LL N) μ (ρ := rL π) (rep_isometric π) h Z' 0 v 0
  simp only [LG.ex_z, mul_one, LG.ex_zero, one_mul] at h1
  have h1' : HasDerivAt (fun s => ∫ g, t ((LL N).r ((LL N).ex Z' s * g)) • (rL π) g v ∂μ)
      (∫ g, (LL N).dv Z' 0 t ((LL N).r g) • (rL π) g v ∂μ) (-(0 : ℝ)) := by simpa using h1
  have h2 := h1'.scomp (0 : ℝ) (hasDerivAt_neg 0)
  have e : (fun s : ℝ => π.ρ ((LL N).ex Z' s) (testFunctionAction π μ t v)) =
      (fun s => ∫ g, t ((LL N).r ((LL N).ex Z' s * g)) • (rL π) g v ∂μ) ∘ Neg.neg := funext fun s => by
    show π.L ((LL N).ex Z' s) (∫ g, t ((LL N).r g) • π.ρ g v ∂μ) = ∫ g, t ((LL N).r ((LL N).ex Z' (-s) * g)) • π.ρ g v ∂μ
    rw [← (π.L _).integral_comp_comm (integrable_smul_rep_of_Tt π μ h v), ← integral_mul_left_eq_self (fun g => t ((LL N).r ((LL N).ex Z' (-s) * g)) • π.ρ g v) ((LL N).ex Z' s)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : (LL N).ex Z' (-s) * ((LL N).ex Z' s * g) = g := by
      rw [← mul_assoc, ← LG.ex_add]; simp [LG.ex_zero]
    simp only [this, map_smul, UnitaryContinuousRep.L_apply, π.mul]
  have h3 : (SymmetricComplexGL N).DL π Z' (testFunctionAction π μ t v) = _ := (e ▸ h2).deriv
  refine h3.trans ?_
  show _ = ∫ g, NegLeftDeriv₂ Z t ((LL N).r g) • π.ρ g v ∂μ
  simp only [NegLeftDeriv₂, neg_smul, one_smul, integral_neg]
  rfl
variable (h : Bool) (a b : Fin N)
theorem hp_test (ht : IsMatrixTestFunction t) : IsMatrixTestFunction (hp NegLeftDeriv₂ h a b t) := by
  refine IsMatrixTestFunction.smul _ (IsMatrixTestFunction.add (Tt_Dm _ ht) (IsMatrixTestFunction.smul _ (Tt_Dm _ ht)))
theorem hp_op (ht : IsMatrixTestFunction t) (v : π.E) : hp (DLp π) h a b (testFunctionAction π μ t v) = testFunctionAction π μ (hp NegLeftDeriv₂ h a b t) v := by
  simp only [hp, DLp_oT_eq_oT_Dm π μ ht]
  rw [oT_smul_apply, oT_add_apply π μ (Tt_Dm _ ht) (IsMatrixTestFunction.smul _ (Tt_Dm _ ht)), oT_smul_apply]
theorem fold_t (l : List (Fin N × Fin N)) (ht : IsMatrixTestFunction t) : IsMatrixTestFunction (l.foldr (fun p u => hp NegLeftDeriv₂ h p.1 p.2 u) t) := by
  induction l with
  | nil => exact ht
  | cons p l ih => exact hp_test h _ _ ih
theorem fold_op (l : List (Fin N × Fin N)) (ht : IsMatrixTestFunction t) (v : π.E) :
    l.foldr (fun p u => hp (DLp π) h p.1 p.2 u) (testFunctionAction π μ t v) = testFunctionAction π μ (l.foldr (fun p u => hp NegLeftDeriv₂ h p.1 p.2 u) t) v := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    exact hp_op π μ h _ _ (fold_t h l ht) v
def gT (r : Bool) (k : ℕ) (t : SquareComplexMatrix N → ℂ) : SquareComplexMatrix N → ℂ := gelfandInvariant₂ NegLeftDeriv₂ h r k t
theorem sum_t {I : Type} (s : Finset I) {f : I → SquareComplexMatrix N → ℂ} (hf : ∀ i ∈ s, IsMatrixTestFunction (f i)) : IsMatrixTestFunction (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsMatrixTestFunction.zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem sum_op {I : Type} (s : Finset I) {f : I → SquareComplexMatrix N → ℂ} (hf : ∀ i ∈ s, IsMatrixTestFunction (f i)) (v : π.E) :
    testFunctionAction π μ (∑ i ∈ s, f i) v = ∑ i ∈ s, testFunctionAction π μ (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using oT_zero_apply π μ v
  | insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ s, IsMatrixTestFunction (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, oT_add_apply π μ h1 (sum_t s h2), ih h2, Finset.sum_insert hx]
theorem isMatrixTestFunction_gT (r : Bool) (k : ℕ) (ht : IsMatrixTestFunction t) : IsMatrixTestFunction (gT h r k t) :=
  sum_t _ fun i _ => fold_t h _ ht
theorem gelfandInvariant_oT (r : Bool) (k : ℕ) (ht : IsMatrixTestFunction t) (v : π.E) : gelfandInvariant₂ (DLp π) h r k (testFunctionAction π μ t v) = testFunctionAction π μ (gT h r k t) v := by
  rw [gT, gelfandInvariant₂, gelfandInvariant₂, sum_op π μ _ fun i _ => fold_t h _ ht]
  exact Finset.sum_congr rfl fun i _ => fold_op π μ h _ ht v
end TwistedTraceFormula.CompactAveragingDensity
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.CompactAveragingDensity
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {π : UnitaryContinuousRep (GC N)}
  (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {a : GC N → ℝ} (h : IsSymmetricBump (SymmetricComplexGL N) a) (h1 : ∫ x, a x ∂μ = 1)
include h1
theorem op_le (v : π.E) : ‖h.op μ π v‖ ≤ ‖v‖ := by
  have ia : Integrable a μ := by simpa using (h.int μ).re
  rw [IsSymmetricBump.op_ap]
  refine (norm_integral_le_of_norm_le (ia.mul_const ‖v‖) (.of_forall fun g => ?_)).trans_eq (by
    rw [integral_mul_const, h1, one_mul])
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h.nn _), LinearIsometryEquiv.norm_map]
theorem norm_bc_le (c : CH π δ) : ‖bc μ h c‖ ≤ ‖c‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (op_le μ h h1 (c p)) 2
theorem norm_sub_bc_le (c : CH π δ) {D : ℝ} (hD : 0 ≤ D) (hp : ∀ p x, a x ≠ 0 → ‖π.ρ x (c p) - c p‖ ≤ D) :
    ‖c - bc μ h c‖ ≤ (((Fintype.card (CochainIndex N δ) : ℕ) : ℝ) + 1) * D := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have e : ∀ p, ‖(c - bc μ h c) p‖ ^ 2 ≤ D ^ 2 := fun p => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have e0 : (c - bc μ h c) p = c p - h.op μ π (c p) := rfl
    rw [e0, norm_sub_rev]
    exact h.op_near μ (c p) h1 (hp p)
  refine (Finset.sum_le_sum fun p _ => e p).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have n0 : (0 : ℝ) ≤ ((Fintype.card (CochainIndex N δ) : ℕ) : ℝ) := by positivity
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
omit h1
theorem zC_mem_CoK (hr : Bool) (r : Bool) (k : ℕ) {e : CH π δ} (hK : e ∈ CoK w π) (hs : e ∈ smD δ π) : zC π hr r k e ∈ CoK w π :=
  fun g hg p => by
    set v : CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := fun q => ⟨e q, hs q⟩ with hv
    have e1 : ∀ q, zC π hr r k e q = (gE π hr r k (v q)).1 := fun q => (gE_coe π hr r k (v q)).symm
    have e2 : ∀ q, π.ρ g (gE π hr r k (v q)).1 = (gE π hr r k (smoothVectorAction (SymmetricComplexGL N) π g (v q))).1 := fun q =>
      congrArg Subtype.val (LinearMap.congr_fun (gE_U π hr r k g) (v q)).symm
    have e3 : v p = ∑ q, kA w g p q • smoothVectorAction (SymmetricComplexGL N) π g (v q) := Subtype.ext (by
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact (hK g hg p).symm)
    simp only [e1, e2]
    rw [e3, map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
end TwistedTraceFormula.CompactAveragingDensity
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates RingValuedConvolution GelfandInvariantAction₂ BumpSmoothing NelsonBound CompactAveragingDensity
theorem spQ : ∀ N, TwistedTraceFormula.SpQ (N := N) := fun N δ _ _ w μ hμ => by
  have := gc_right μ
  obtain ⟨C, C0, hC⟩ := grad w
  set n : ℝ := ((Fintype.card (CochainIndex N δ) : ℕ) : ℝ) with hn
  have n0 : 0 ≤ n := by positivity
  set η : ℝ := 1 / 4 / (n + 1) / (C + 1) with hηd
  have hη : 0 < η := by positivity
  obtain ⟨U, hU, hnear⟩ := near_gen (S := SymmetricComplexGL N) η hη
  obtain ⟨a, a1, a2, a3, a4⟩ := bump μ hU
  have cs : HasCompactSupport fun x => (a x : ℂ) := a1.cs.comp_left (g := Complex.ofReal) rfl
  obtain ⟨t, t1, t2⟩ := IsLocallySmooth.test a1.sm cs
  have hsm : IsLocallySmoothRestriction (LL N) fun x => (a x : ℂ) := a1.sm
  have hQ := T2_ker w hsm cs
  have opQ : ∀ (π : UnitaryContinuousRep (GC N)) (c : CH π δ), c ∈ CoK w π → opF μ π (T2 w fun x => (a x : ℂ)) c = bc μ a1 c := fun π c hc =>
    opF_T2_eq_of_op_eq w π μ hsm cs (a1.int μ) hc (fun r => rfl) (bc_mem_CoK w μ a1 a2 hc)
  refine ⟨T2 w fun x => (a x : ℂ), 1 / 2, hQ, T2_star w a1.cont a1.sym, by norm_num, fun π R hR x hx => ⟨?_, fun g hg hs hxg => ?_⟩, fun hb r k => ?_⟩
  · rw [opQ π x hx]; exact norm_bc_le μ a1 a3 x
  · have key := near_abs (CoK w π) (LinearMap.range (TT w π (tY w π))) (isClosed_CoK w)
      (fun d ⟨c, e⟩ => e ▸ TT_mem w (CZ_tY w π) c)
      (fun v hv ho => hR.dn v hv fun c hc hs' => by
        have e := TT_Y w π (⟨c, hc, hs' 0 (Nat.zero_le _)⟩ : DD w π)
        simp only at e
        rw [← e]
        exact ho _ ⟨_, rfl⟩)
      (A := TwistedTraceFormula.BumpSmoothing.opA π μ hQ) hR.sa hR.perp (ε := 1 / 4) (r₀ := 1 / 2) (by norm_num) (by norm_num) ?_ hg hs hxg
    · rw [TwistedTraceFormula.BumpSmoothing.opA_eq_opF] at key
      refine key.trans_eq (by ring)
    · rintro d ⟨c, rfl⟩
      have e : R (TT w π (tY w π) c) = c.1 := by
        rw [TT_Y]; exact hR.res c.1 c.2.1 fun j _ => (Yop_iterate_mem_DD w π c j).2
      rw [e, TwistedTraceFormula.BumpSmoothing.opA_eq_opF, opQ π c.1 c.2.1]
      set T := ‖TT w π (tY w π) c‖ with hT
      have T0 : 0 ≤ T := norm_nonneg _
      have := norm_sub_bc_le μ a1 a3 c.1 (D := η * (C * T)) (by positivity) fun p y hy =>
        (hnear y (a4 y hy) π (c.1 p) (c.2.2 p)).trans (mul_le_mul_of_nonneg_left (hC π c p) hη.le)
      refine this.trans ?_
      have e2 : (n + 1) * (η * (C * T)) = 1 / 4 * (C / (C + 1)) * T := by
        rw [hηd]; field_simp
      rw [e2]
      have e3 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) T0
  · have ht : IsMatrixTestFunction (gT hb r k t) := isMatrixTestFunction_gT hb r k t1
    have hsz : IsLocallySmoothRestriction (LL N) fun x : GC N => gT hb r k t ((LL N).r x) := fun x => ⟨_, ht.1, .of_forall fun _ => rfl⟩
    have hiz : Integrable (fun x : GC N => gT hb r k t ((LL N).r x)) μ := ht.cont.integrable_of_hasCompactSupport ht.2
    refine ⟨T2 w fun x => gT hb r k t ((LL N).r x), T2_ker w hsz ht.2, fun π x hx => ?_⟩
    rw [opQ π x hx]
    refine opF_T2_eq_of_op_eq w π μ hsz ht.2 hiz hx (fun q => ?_) (zC_mem_CoK w hb r k (bc_mem_CoK w μ a1 a2 hx) (bc_mem_smD μ a1 x))
    have e : a1.op μ π (x q) = testFunctionAction π μ t (x q) := by
      show ∫ y, (a y : ℂ) • π.ρ y (x q) ∂μ = ∫ y, t ((LL N).r y) • π.ρ y (x q) ∂μ
      exact integral_congr_ae (.of_forall fun y => by
        have : (a y : ℂ) = t ((LL N).r y) := congrFun t2 y
        beta_reduce
        rw [this])
    show testFunctionAction π μ (gT hb r k t) (x q) = gelfandInvariant₂ (DLp π) hb r k (a1.op μ π (x q))
    rw [e, gelfandInvariant_oT π μ hb r k t1]
end TwistedTraceFormula
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
theorem continuous_ac_comp {Z : Type} [TopologicalSpace Z] {k : Z → CochainMatrix N δ} {g : Z → GC N} (hk : Continuous k) (hg : Continuous g) (c : CH π δ) :
    Continuous fun z => ac (k z) (g z) c := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_finsetSum _ fun q _ => ?_)
  exact ((enC p q).continuous.comp hk).smul ((π.cont (c q)).comp hg)
theorem ac_adj (M : CochainMatrix N δ) (g : GC N) (u v : CH π δ) : ⟪ac M g u, v⟫_ℂ = ⟪u, ac Mᴴ g⁻¹ v⟫_ℂ := by
  have r : ∀ a b : π.E, ⟪π.ρ g a, b⟫_ℂ = ⟪a, π.ρ g⁻¹ b⟫_ℂ := fun a b => by
    have : b = π.ρ g (π.ρ g⁻¹ b) := by
      rw [← π.mul, mul_inv_cancel]; simp
    conv_lhs => rw [this]
    exact LinearIsometryEquiv.inner_map_map _ _ _
  simp only [PiLp.inner_apply, ac_ap, sum_inner, inner_sum, inner_smul_left, inner_smul_right, r, conjTranspose_apply]
  rw [Finset.sum_comm]
  simp
theorem _root_.TwistedTraceFormula.RingValuedConvolution.conjTranspose_kA_inv {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : (kA w g⁻¹)ᴴ = kA w g := by
  rw [CompactAveragingDensity.conjTranspose_kA w (inv_mem hg), inv_inv]
def kS (k : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := (k x⁻¹)ᴴ
theorem Ker_kS {k : GC N → CochainMatrix N δ} (h : Ker w k) : Ker w (kS k) := by
  refine ⟨fun P Q x => ?_, ?_, fun g hg x => ?_, fun g hg x => ?_⟩
  · have a : IsLocallySmoothRestriction (LL N) fun x => k x⁻¹ Q P := (h.s.inv).comp (enC Q P).contDiff
    exact (a.comp (f := fun z : ℂ => star z) Complex.conjCLE.toContinuousLinearMap.contDiff) x
  · have a : HasCompactSupport fun x => k x⁻¹ := h.cs.comp_homeomorph (Homeomorph.inv _)
    exact a.comp_left (g := fun M : CochainMatrix N δ => Mᴴ) (by simp)
  · simp only [kS, _root_.mul_inv_rev, h.eqR _ (inv_mem hg), conjTranspose_mul, RingValuedConvolution.conjTranspose_kA_inv hg]
  · simp only [kS, _root_.mul_inv_rev, h.eqL _ (inv_mem hg), conjTranspose_mul, RingValuedConvolution.conjTranspose_kA_inv hg]
theorem inner_opF_left_eq_inner_opF_kS (μ : Measure (GC N)) [μ.IsHaarMeasure] {k : GC N → CochainMatrix N δ} (h : Ker w k) (u v : CH π δ) :
    ⟪opF μ π k u, v⟫_ℂ = ⟪u, opF μ π (kS k) v⟫_ℂ := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  have : μ.IsInvInvariant := SymplecticTransfer.haar_inv_of_right μ
  have hS := Ker_kS h
  have i1 : Integrable (fun x => ac (k x) x u) μ :=
    (ac_cont h.s.cont u).integrable_of_hasCompactSupport (HasCompactSupport.intro h.cs.isCompact fun x hx => by
      have : k x = 0 := image_eq_zero_of_notMem_tsupport hx
      ext p; simp [ac_ap, this])
  have i2 : Integrable (fun x => ac (kS k x) x v) μ :=
    (ac_cont hS.s.cont v).integrable_of_hasCompactSupport (HasCompactSupport.intro hS.cs.isCompact fun x hx => by
      have : kS k x = 0 := image_eq_zero_of_notMem_tsupport hx
      ext p; simp [ac_ap, this])
  rw [opF_eq_integral_of_ker μ h, opF_eq_integral_of_ker μ hS, ← integral_inner i2]
  have e : ∀ x, ⟪u, ac (kS k x) x v⟫_ℂ = ⟪ac (k x⁻¹) x⁻¹ u, v⟫_ℂ := fun x => by
    rw [ac_adj, inv_inv]; rfl
  simp only [e]
  rw [integral_inv_eq_self (fun x => ⟪ac (k x) x u, v⟫_ℂ) μ, ← inner_conj_symm, ← integral_inner i1, ← integral_conj]
  simp only [inner_conj_symm]
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem sq2 {R ι κ : Type} [Ring R] [Algebra ℂ R] [Fintype ι] [Fintype κ] (e a : ι → R) (u : κ → R) (c : κ → ι → ι → ℂ)
    (he : ∀ i j, e i * e j = -(e j * e i)) (h1 : ∀ i j, a i * e j = e j * a i)
    (hb : ∀ i j, a i * a j - a j * a i = ∑ x, c x i j • u x) :
    (∑ i, e i * a i) * (∑ j, e j * a j) + (∑ i, e i * a i) * (∑ j, e j * a j) = ∑ i, ∑ j, e i * e j * ∑ x, c x i j • u x := by
  have e1 : (∑ i, e i * a i) * (∑ j, e j * a j) = ∑ i, ∑ j, e i * e j * (a i * a j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← mul_assoc (a i), h1]; simp only [mul_assoc]
  have sw : ∑ i, ∑ j, e i * e j * (a j * a i) = -∑ i, ∑ j, e i * e j * (a i * a j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [he, neg_mul]
  have r : ∑ i, ∑ j, e i * e j * ∑ x, c x i j • u x = ∑ i, ∑ j, e i * e j * (a i * a j) - ∑ i, ∑ j, e i * e j * (a j * a i) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub, hb]
  rw [e1, r, sw, sub_neg_eq_add]
theorem leftMul_mL_add (A B : CochainMatrix N δ) : mL (A + B) = mL A + mL B := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by
  simp [kernelMulLeft_apply, add_mul]
theorem leftMul_mL_neg (A : CochainMatrix N δ) : mL (-A) = -mL A := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulLeft_apply]
theorem kernelMulLeft_sub (A B : CochainMatrix N δ) : mL (A - B) = mL A - mL B := by
  rw [sub_eq_add_neg, leftMul_mL_add, leftMul_mL_neg]; exact (sub_eq_add_neg (mL A) (mL B)).symm
theorem leftMul_mL_smul (c : ℂ) (A : CochainMatrix N δ) : mL (c • A) = c • mL A := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulLeft_apply]
theorem kernelMulLeft_one : mL (1 : CochainMatrix N δ) = 1 := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulLeft_apply]
theorem leftMul_mL_zero : mL (0 : CochainMatrix N δ) = 0 := LinearMap.ext fun k => smoothCompactKernels_ext fun x => by simp [kernelMulLeft_apply]
theorem kernelMulLeft_sum {J : Type} (s : Finset J) (f : J → CochainMatrix N δ) : mL (∑ j ∈ s, f j) = ∑ j ∈ s, mL (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftMul_mL_zero]
  | insert j s hj ih => simp [Finset.sum_insert hj, leftMul_mL_add, ih]
theorem dLo_commute_mL (Z) (M : CochainMatrix N δ) : dLo Z * mL M = mL M * dLo Z := LinearMap.ext fun k => smoothCompactKernels_ext fun x =>
  dLm_eq ((hdL k.2.1 Z x).mulL M)
def ev (x : GC N) (P Q : CochainIndex N δ) : SmoothCompactKernels N δ →ₗ[ℂ] ℂ where
  toFun k := k.1 x P Q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem kernel_ext {a b : SmoothCompactKernels N δ} (h : ∀ x P Q, ev x P Q a = ev x P Q b) : a = b :=
  smoothCompactKernels_ext fun x => Matrix.ext fun P Q => h x P Q
theorem leftDeriv_commutator_Y (i j : ιP N) : dLo ((SymmetricComplexGL N).Y i) * dLo ((SymmetricComplexGL N).Y j) - dLo ((SymmetricComplexGL N).Y j) * (dLo ((SymmetricComplexGL N).Y i) : Module.End ℂ (SmoothCompactKernels N δ)) =
    -∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • dLo ((SymmetricComplexGL N).X a) := LinearMap.ext fun k => kernel_ext fun x P Q => by
  have h : ev x P Q (dLo ((SymmetricComplexGL N).Y i) (dLo ((SymmetricComplexGL N).Y j) k)) - ev x P Q (dLo ((SymmetricComplexGL N).Y j) (dLo ((SymmetricComplexGL N).Y i) k)) =
      -∑ a, (SymmetricComplexGL N).c a i j • ev x P Q (dLo ((SymmetricComplexGL N).X a) k) := (smE k.2.1 P Q).dL_commutator₂ ((SymmetricComplexGL N).brYY i j) x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sub, map_neg, map_sum, Complex.coe_smul]
  exact h
theorem eps_ac (i j : ιP N) : eps ℂ i * eps ℂ j = -(eps ℂ j * eps ℂ i) := eq_neg_of_add_eq_zero_left (eps_eps i j)
theorem dLam_commute_sum_eps_mul_eps {ι : Type} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) (hA : ∀ i j, A j i = -A i j) :
    dLam A * ∑ i, ∑ j, A i j • (eps ℂ i * eps ℂ j) = (∑ i, ∑ j, A i j • (eps ℂ i * eps ℂ j)) * dLam A := by
  have d : ∀ i, dLam A * eps ℂ i = eps ℂ i * dLam A + ∑ l, A l i • eps ℂ l := fun i => by
    rw [← dLam_eps]; abel
  have t : ∀ i j, dLam A * (eps ℂ i * eps ℂ j) = eps ℂ i * eps ℂ j * dLam A +
      ((∑ l, A l i • (eps ℂ l * eps ℂ j)) + ∑ l, A l j • (eps ℂ i * eps ℂ l)) := fun i j => by
    rw [← mul_assoc, d, add_mul, mul_assoc, d, mul_add, ← mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm]
    abel
  have z : ∑ i, ∑ j, A i j • ((∑ l, A l i • (eps ℂ l * eps ℂ j)) + ∑ l, A l j • (eps ℂ i * eps ℂ l)) = 0 := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have e1 : ∑ i, ∑ j, ∑ l, (A i j * A l i) • (eps ℂ l * eps ℂ j) = ∑ l, ∑ i, ∑ j, (A i j * A l i) • (eps ℂ l * eps ℂ j) :=
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hA m n, mul_neg, neg_smul, mul_comm, add_neg_cancel]
  have l : dLam A * ∑ i, ∑ j, A i j • (eps ℂ i * eps ℂ j) = ∑ i, ∑ j, A i j • (dLam A * (eps ℂ i * eps ℂ j)) := by
    simp only [Finset.mul_sum, mul_smul_comm]
  have r : (∑ i, ∑ j, A i j • (eps ℂ i * eps ℂ j)) * dLam A = ∑ i, ∑ j, A i j • (eps ℂ i * eps ℂ j * dLam A) := by
    simp only [Finset.sum_mul, smul_mul_assoc]
  rw [l, r]
  calc ∑ i, ∑ j, A i j • (dLam A * (eps ℂ i * eps ℂ j)) = ∑ i, ∑ j, (A i j • (eps ℂ i * eps ℂ j * dLam A) +
        A i j • ((∑ l, A l i • (eps ℂ l * eps ℂ j)) + ∑ l, A l j • (eps ℂ i * eps ℂ l))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [t, smul_add]
    _ = _ := by
        rw [show ∀ f g : ι → ι → Matrix (Finset ι) (Finset ι) ℂ, ∑ i, ∑ j, (f i j + g i j) = ∑ i, ∑ j, f i j + ∑ i, ∑ j, g i j from
          fun f g => by simp only [Finset.sum_add_distrib], z, add_zero]
theorem dLam_ofReal {ι : Type} [Fintype ι] [LinearOrder ι] (a : Matrix ι ι ℝ) :
    (dLam a).map Complex.ofReal = dLam (a.map Complex.ofReal) := by
  have h : ∀ (M : Matrix (Finset ι) (Finset ι) ℝ) (r : ℝ), (r • M).map Complex.ofReal = (r : ℂ) • M.map Complex.ofReal :=
    fun M r => by ext; simp
  show Complex.ofRealHom.mapMatrix (dLam a) = _
  simp only [dLam, map_sum, RingHom.mapMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show (a i j • (eps ℝ i * (eps ℝ j)ᵀ)).map Complex.ofReal = _
  rw [h]
  have : (eps ℝ i * (eps ℝ j)ᵀ).map Complex.ofReal = eps ℂ i * (eps ℂ j)ᵀ := by
    have := Matrix.map_mul (L := eps ℝ i) (M := (eps ℝ j)ᵀ) (f := Complex.ofRealHom)
    rw [← eps_map Complex.ofRealHom i, ← eps_map Complex.ofRealHom j, ← transpose_map]
    exact this
  rw [this]; rfl
end TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem neg_kronecker {X Y Z U : Type} (A : Matrix X Y ℂ) (B : Matrix Z U ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext p q; simp [kroneckerMap_apply]
theorem kronecker_finset_sum {X Y Z U T : Type} (s : Finset T) (A : Matrix X Y ℂ) (f : T → Matrix Z U ℂ) :
    A ⊗ₖ (∑ t ∈ s, f t) = ∑ t ∈ s, A ⊗ₖ f t := by
  ext p q; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
abbrev ExteriorDerivationOfCompact (a : ιK N) : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ := dLam (((SymmetricComplexGL N).c a).map Complex.ofReal)
abbrev compactTwoFormWedge (a : ιK N) : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ := ∑ i, ∑ j, ((SymmetricComplexGL N).c a i j : ℂ) • (eps ℂ i * eps ℂ j)
theorem om0 : ∑ a, ExteriorDerivationOfCompact a * compactTwoFormWedge (N := N) a = 0 := by
  have h := congrArg (Complex.ofRealHom.mapMatrix) (EulerPoincareKernelHomotopy.dLam_omega (S := SymmetricComplexGL N))
  have f1 : ∀ (r : ℝ) (M : Matrix (Finset (ιP N)) (Finset (ιP N)) ℝ),
      Complex.ofRealHom.mapMatrix (r • M) = (r : ℂ) • Complex.ofRealHom.mapMatrix M := fun r M => by ext; simp
  have f2 : ∀ i : ιP N, Complex.ofRealHom.mapMatrix (eps ℝ i) = eps ℂ i := fun i => eps_map Complex.ofRealHom i
  have f3 : ∀ a : Matrix (ιP N) (ιP N) ℝ, Complex.ofRealHom.mapMatrix (dLam a) = dLam (a.map Complex.ofReal) := dLam_ofReal
  simp only [map_sum, map_mul, f1, f2, f3, map_zero] at h
  exact h
theorem om1 : ∑ a, compactTwoFormWedge (N := N) a * ExteriorDerivationOfCompact a = 0 := by
  rw [← om0]
  refine Finset.sum_congr rfl fun a _ => (dLam_commute_sum_eps_mul_eps _ fun i j => ?_).symm
  have := congrFun (congrFun ((SymmetricComplexGL N).c_anti a) i) j
  simp only [transpose_apply, Matrix.neg_apply] at this
  simp [this]
theorem mzL : ∑ i, ∑ j, (e1 i * e1 j : CochainMatrix N δ) * ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) = 0 := by
  have t : ∀ i j, (e1 i * e1 j : CochainMatrix N δ) * ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) =
      (∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • (eps ℂ i * eps ℂ j * ExteriorDerivationOfCompact a)) ⊗ₖ (1 : Matrix δ δ ℂ) := fun i j => by
    simp only [Finset.mul_sum, mul_smul_comm, e1, kronecker_one_mul_kronecker_one, RingValuedConvolution.finset_sum_kronecker, smul_kronecker]
  simp only [t, ← RingValuedConvolution.finset_sum_kronecker]
  have : ∑ i, ∑ j, ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • (eps ℂ i * eps ℂ j * ExteriorDerivationOfCompact a) = ∑ a, compactTwoFormWedge (N := N) a * ExteriorDerivationOfCompact a := by
    simp only [compactTwoFormWedge, Finset.sum_mul, smul_mul_assoc]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  rw [this, om1]; simp
theorem mzR : ∑ i, ∑ j, ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • ((ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) * (e1 j * e1 i : CochainMatrix N δ)) = 0 := by
  have t : ∀ i j a, ((SymmetricComplexGL N).c a i j : ℂ) • ((ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) * (e1 j * e1 i : CochainMatrix N δ)) =
      -((((SymmetricComplexGL N).c a i j : ℂ) • (ExteriorDerivationOfCompact a * (eps ℂ i * eps ℂ j))) ⊗ₖ (1 : Matrix δ δ ℂ)) := fun i j a => by
    simp only [e1, kronecker_one_mul_kronecker_one]
    rw [eps_ac j i, mul_neg, neg_kronecker, smul_neg, smul_kronecker]
  simp only [t, Finset.sum_neg_distrib, ← RingValuedConvolution.finset_sum_kronecker]
  have : ∑ i, ∑ j, ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • (ExteriorDerivationOfCompact a * (eps ℂ i * eps ℂ j)) = ∑ a, ExteriorDerivationOfCompact a * compactTwoFormWedge (N := N) a := by
    simp only [compactTwoFormWedge, Finset.mul_sum, mul_smul_comm]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  rw [this, om0]; simp
theorem brA {R κ : Type} [Ring R] [Algebra ℂ R] [Fintype κ] (wi wj Di Dj : R) (wa Da : κ → R) (c : κ → ℂ)
    (c1 : Di * wj = wj * Di) (c2 : Dj * wi = wi * Dj) (hw : wi * wj - wj * wi = ∑ a, c a • wa a)
    (hD : Di * Dj - Dj * Di = -∑ a, c a • Da a) :
    (wi - Di) * (wj - Dj) - (wj - Dj) * (wi - Di) = ∑ a, c a • (wa a - Da a) := by
  have e : ∑ a, c a • Da a = -(Di * Dj - Dj * Di) := by rw [hD, neg_neg]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [← hw, e]
  simp only [sub_mul, mul_sub, c1, c2]
  abel
theorem brB {R κ : Type} [Ring R] [Algebra ℂ R] [Fintype κ] (wi wj Di Dj : R) (wa Da : κ → R) (c : κ → ℂ)
    (c1 : Di * wj = wj * Di) (c2 : Dj * wi = wi * Dj) (hw : wi * wj - wj * wi = ∑ a, c a • wa a)
    (hD : Di * Dj - Dj * Di = -∑ a, c a • Da a) :
    (wi - Di) * (wj + Dj) - (wj + Dj) * (wi - Di) = ∑ a, c a • (wa a + Da a) := by
  have e : ∑ a, c a • Da a = -(Di * Dj - Dj * Di) := by rw [hD, neg_neg]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [← hw, e]
  simp only [sub_mul, mul_sub, add_mul, mul_add, c1, c2]
  abel
theorem lp {R : Type} [Ring R] (e D v u : R) (h : e * v = u) : -(e * D) + u = e * (v - D) := by
  rw [mul_sub, h]; abel
theorem cm_s {R : Type} [Ring R] (a b c : R) (h1 : a * c = c * a) (h2 : b * c = c * b) : (a - b) * c = c * (a - b) := by
  rw [sub_mul, mul_sub, h1, h2]
theorem cm_a {R : Type} [Ring R] (a b c : R) (h1 : a * c = c * a) (h2 : b * c = c * b) : (a + b) * c = c * (a + b) := by
  rw [add_mul, mul_add, h1, h2]
def leftCoeffOperator (Z : (SymmetricComplexGL N).g) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ) := mL (oK (w.dW Z))
def aL (Z : (SymmetricComplexGL N).g) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ) := leftCoeffOperator w Z - dLo Z
def bL (Z : (SymmetricComplexGL N).g) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ) := leftCoeffOperator w Z + dLo Z
def dS : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ) := ∑ i, mL (TwistedTraceFormula.ChainKernelAnalysis.io i) * bL w ((SymmetricComplexGL N).Y i)
theorem Lop_eq : Lop w = ∑ i, mL (e1 i) * aL w ((SymmetricComplexGL N).Y i) := by
  have e : ∀ i, (e1 i * oK (w.dW ((SymmetricComplexGL N).Y i)) : CochainMatrix N δ) = eW w i := fun i => by
    simp only [oK, e1, eW, ← mul_kronecker_mul, one_mul, mul_one]
  exact Finset.sum_congr rfl fun i _ => lp (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (mL (e1 i)) (dLo ((SymmetricComplexGL N).Y i)) (leftCoeffOperator w ((SymmetricComplexGL N).Y i)) (mL (eW w i)) (by
    show mL _ * mL _ = _
    rw [kernelMulLeft_mul, e])
theorem oK_finset_sum {J : Type} (s : Finset J) (f : J → Matrix δ δ ℂ) : (oK (∑ j ∈ s, f j) : CochainMatrix N δ) = ∑ j ∈ s, oK (f j) := kronecker_finset_sum _ _ _
theorem oK_complex_smul (c : ℂ) (M : Matrix δ δ ℂ) : (oK (c • M) : CochainMatrix N δ) = c • oK M := kronecker_smul _ _ _
theorem wL_commutator_Y (i j : ιP N) : leftCoeffOperator w ((SymmetricComplexGL N).Y i) * leftCoeffOperator w ((SymmetricComplexGL N).Y j) - leftCoeffOperator w ((SymmetricComplexGL N).Y j) * leftCoeffOperator w ((SymmetricComplexGL N).Y i) =
    ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • leftCoeffOperator w ((SymmetricComplexGL N).X a) := by
  simp only [leftCoeffOperator, kernelMulLeft_mul, oK_mul_oK, ← kernelMulLeft_sub, ← oK_map_sub, SmoothVectorEstimates.dW_Y_commutator, oK_finset_sum, kernelMulLeft_sum, oK_complex_smul, leftMul_mL_smul]
theorem d_w (Z Z' : (SymmetricComplexGL N).g) : dLo Z' * leftCoeffOperator w Z = leftCoeffOperator w Z * dLo Z' := dLo_commute_mL _ _
theorem aL_commutator_Y (i j : ιP N) : aL w ((SymmetricComplexGL N).Y i) * aL w ((SymmetricComplexGL N).Y j) - aL w ((SymmetricComplexGL N).Y j) * aL w ((SymmetricComplexGL N).Y i) =
    ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • aL w ((SymmetricComplexGL N).X a) :=
  brA (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (leftCoeffOperator w ((SymmetricComplexGL N).Y i)) (leftCoeffOperator w ((SymmetricComplexGL N).Y j)) (dLo ((SymmetricComplexGL N).Y i)) (dLo ((SymmetricComplexGL N).Y j)) (fun a => leftCoeffOperator w ((SymmetricComplexGL N).X a))
    (fun a => dLo ((SymmetricComplexGL N).X a)) (fun a => ((SymmetricComplexGL N).c a i j : ℂ)) (d_w w _ _) (d_w w _ _) (wL_commutator_Y w i j) (leftDeriv_commutator_Y i j)
theorem aL_bL_commutator_Y (i j : ιP N) : aL w ((SymmetricComplexGL N).Y i) * bL w ((SymmetricComplexGL N).Y j) - bL w ((SymmetricComplexGL N).Y j) * aL w ((SymmetricComplexGL N).Y i) =
    ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • bL w ((SymmetricComplexGL N).X a) :=
  brB (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (leftCoeffOperator w ((SymmetricComplexGL N).Y i)) (leftCoeffOperator w ((SymmetricComplexGL N).Y j)) (dLo ((SymmetricComplexGL N).Y i)) (dLo ((SymmetricComplexGL N).Y j)) (fun a => leftCoeffOperator w ((SymmetricComplexGL N).X a))
    (fun a => dLo ((SymmetricComplexGL N).X a)) (fun a => ((SymmetricComplexGL N).c a i j : ℂ)) (d_w w _ _) (d_w w _ _) (wL_commutator_Y w i j) (leftDeriv_commutator_Y i j)
theorem w_m (Z) (A : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) :
    leftCoeffOperator w Z * mL (A ⊗ₖ (1 : Matrix δ δ ℂ)) = mL (A ⊗ₖ (1 : Matrix δ δ ℂ)) * leftCoeffOperator w Z := by
  simp only [leftCoeffOperator, kernelMulLeft_mul, oK_commute_kronecker_one]
theorem a_m (Z) (A : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) :
    aL w Z * mL (A ⊗ₖ (1 : Matrix δ δ ℂ)) = mL (A ⊗ₖ (1 : Matrix δ δ ℂ)) * aL w Z :=
  cm_s (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (leftCoeffOperator w Z) (dLo Z) _ (w_m w Z A) (dLo_commute_mL _ _)
theorem b_m (Z) (A : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) :
    bL w Z * mL (A ⊗ₖ (1 : Matrix δ δ ℂ)) = mL (A ⊗ₖ (1 : Matrix δ δ ℂ)) * bL w Z :=
  cm_a (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (leftCoeffOperator w Z) (dLo Z) _ (w_m w Z A) (dLo_commute_mL _ _)
theorem X_eq (k : SmoothCompactKernels N δ) (hk : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, k.1 (g * x) = kA w g * k.1 x) (a) :
    aL w ((SymmetricComplexGL N).X a) k = -mL (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) k := by
  have hZ : ((SymmetricComplexGL N).X a).1 = ∑ b, (Pi.single a 1 : ιK N → ℝ) b • ((SymmetricComplexGL N).X b).1 := by
    simp [Pi.single_apply, ite_smul]
  have e2 : ∑ b, (Pi.single a 1 : ιK N → ℝ) b • (SymmetricComplexGL N).c b = (SymmetricComplexGL N).c a := by
    simp [Pi.single_apply, ite_smul]
  refine smoothCompactKernels_ext fun x => ?_
  have e : entrywiseLeftDeriv ((SymmetricComplexGL N).X a) k.1 x = CompactActionDeriv w ((SymmetricComplexGL N).X a) (Pi.single a 1) * k.1 x := dLm_eq fun P Q => by
    have := (hkA w hZ).mulR (k.1 x) P Q
    simpa only [← hk _ (hX hZ _)] using this
  show oK (w.dW ((SymmetricComplexGL N).X a)) * k.1 x - entrywiseLeftDeriv ((SymmetricComplexGL N).X a) k.1 x = -((ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) * k.1 x)
  rw [e]; simp only [CompactActionDeriv, e2, add_mul]; abel
theorem ee1 (i j : ιP N) : mL (e1 i) * mL (e1 j) = -(mL (e1 j) * mL (e1 i) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) := by
  simp only [kernelMulLeft_mul, e1, kronecker_one_mul_kronecker_one, ← leftMul_mL_neg, ← neg_kronecker]
  rw [eps_ac]
theorem Lop_sq (k : SmoothCompactKernels N δ) (hk : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, k.1 (g * x) = kA w g * k.1 x) : Lop w (Lop w k) = 0 := by
  have h := sq2 (fun i => mL (e1 i : CochainMatrix N δ)) (fun i => aL w ((SymmetricComplexGL N).Y i)) (fun a => aL w ((SymmetricComplexGL N).X a))
    (fun a i j => ((SymmetricComplexGL N).c a i j : ℂ)) ee1 (fun i j => a_m w _ _) (aL_commutator_Y w)
  rw [← Lop_eq w] at h
  have h' := LinearMap.congr_fun h k
  simp only [LinearMap.add_apply, Module.End.mul_apply] at h'
  refine ChevalleyEilenbergAlgebra.half (h'.trans (Eq.trans ?_ (add_zero 0).symm))
  have q : ∀ i j, (∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • aL w ((SymmetricComplexGL N).X a)) k =
      -(mL (∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ))) k) := fun i j => by
    rw [kernelMulLeft_sum, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, X_eq w k hk, leftMul_mL_smul, LinearMap.smul_apply, smul_neg]
  have u : ∀ (A B C : CochainMatrix N δ), mL A (mL B (mL C k)) = mL (A * B * C) k := fun A B C => by
    rw [← kernelMulLeft_mul, ← kernelMulLeft_mul]; rfl
  simp only [LinearMap.sum_apply, Module.End.mul_apply, q, map_neg, u, Finset.sum_neg_distrib]
  simp only [← LinearMap.sum_apply, ← kernelMulLeft_sum, mzL, leftMul_mL_zero]
  simp
end TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem lie_add {R : Type} [Ring R] (a b c d x y : R) (hx : x = a * c - c * a) (hy : y = b * d - d * b) (h1 : a * d = d * a)
    (h2 : c * b = b * c) : x + y = (a + b) * (c + d) - (c + d) * (a + b) := by
  subst hx hy
  simp only [add_mul, mul_add, h1, h2]
  abel
theorem lieO_th : ChevalleyEilenbergAlgebra.LiePreservesCommutator (th w) := fun Z A =>
  (th_eq w _).trans (lie_add (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (Lo Z) (ColumnIndexAction w Z) (Lo A) (ColumnIndexAction w A) _ _ (lieO_Lo Z A) (lieO_columnIndexAction w Z A) (hLQ w Z A) (hLQ w A Z))
theorem th_commutator_Y (i j : ιP N) : th w ((GeneralLinearCartanBasis N).Y i) * th w ((GeneralLinearCartanBasis N).Y j) - th w ((GeneralLinearCartanBasis N).Y j) * th w ((GeneralLinearCartanBasis N).Y i) =
    ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • th w ((GeneralLinearCartanBasis N).X a) := by
  rw [← lieO_th w]
  have h : (GeneralLinearCartanBasis N).Y i * (GeneralLinearCartanBasis N).Y j - (GeneralLinearCartanBasis N).Y j * (GeneralLinearCartanBasis N).Y i = ∑ a, (SymmetricComplexGL N).c a i j • (GeneralLinearCartanBasis N).X a := (SymmetricComplexGL N).brYY i j
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans (LinearMap.ext fun k => rfl)
theorem t_xy (a : ιK N) (i : ιP N) : th w ((GeneralLinearCartanBasis N).X a) * th w ((GeneralLinearCartanBasis N).Y i) - th w ((GeneralLinearCartanBasis N).Y i) * th w ((GeneralLinearCartanBasis N).X a) =
    ∑ l, ((SymmetricComplexGL N).c a l i : ℂ) • th w ((GeneralLinearCartanBasis N).Y l) := by
  rw [← lieO_th w]
  have h : (GeneralLinearCartanBasis N).X a * (GeneralLinearCartanBasis N).Y i - (GeneralLinearCartanBasis N).Y i * (GeneralLinearCartanBasis N).X a = ∑ l, (SymmetricComplexGL N).c a l i • (GeneralLinearCartanBasis N).Y l := (SymmetricComplexGL N).brXY a i
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans (LinearMap.ext fun k => rfl)
theorem lam_e (a : ιK N) (i : ιP N) : ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a * eE i - eE i * ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) (eE (N := N) (δ := δ)) eI a =
    ∑ l, ((SymmetricComplexGL N).c a l i : ℂ) • eE l := by
  have m : (e1 i * -(ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) - -(ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) * e1 i : CochainMatrix N δ) = ∑ l, ((SymmetricComplexGL N).c a l i : ℂ) • e1 l := by
    rw [mul_neg, neg_mul, sub_neg_eq_add, e1, kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one, neg_add_eq_sub, ← RingValuedConvolution.sub_kronecker₂, dLam_eps, RingValuedConvolution.finset_sum_kronecker]
    exact Finset.sum_congr rfl fun l _ => smul_kronecker _ _ _
  rw [lam_eq]
  show mR _ * mR _ - mR _ * mR _ = _
  rw [mR_mul_mR, mR_mul_mR, ← kernelMulRight_sub]
  have : (e1 i * -(dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) - -(dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) * e1 i : CochainMatrix N δ) =
    ∑ l, ((SymmetricComplexGL N).c a l i : ℂ) • e1 l := m
  show mR (e1 i * -(dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) - -(dLam (((GeneralLinearCartanBasis N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) * e1 i) = _
  rw [this, mR_finset_sum]
  exact Finset.sum_congr rfl fun l _ => mR_map_smul _ _
theorem inv_ring {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι] (e θ : ι → R) (T L : R) (A : Matrix ι ι ℂ)
    (hA : ∀ i j, A j i = -A i j) (h1 : ∀ i, T * e i = e i * T) (h2 : ∀ i, T * θ i - θ i * T = ∑ l, A l i • θ l)
    (h3 : ∀ i, L * e i - e i * L = ∑ l, A l i • e l) (h4 : ∀ i, L * θ i = θ i * L) :
    (T + L) * ∑ i, e i * θ i = (∑ i, e i * θ i) * (T + L) := by
  have t : ∀ i, (T + L) * (e i * θ i) = e i * θ i * (T + L) + (e i * ∑ l, A l i • θ l + (∑ l, A l i • e l) * θ i) := fun i => by
    rw [← h2, ← h3]
    simp only [add_mul, mul_add, sub_mul, mul_sub, ← mul_assoc, h1]
    simp only [mul_assoc, h4]
    abel
  have z : ∑ i, (e i * ∑ l, A l i • θ l + (∑ l, A l i • e l) * θ i) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    have s : ∑ i, ∑ l, A l i • (e l * θ i) = -∑ i, ∑ l, A l i • (e i * θ l) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hA x y, neg_smul]
    rw [s, add_neg_cancel]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [t, Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib (f := fun i => e i * ∑ l, A l i • θ l), z, add_zero]
theorem th_E (Z) (i : ιP N) : th w Z * eE i = eE i * th w Z :=
  cm_a (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (Lo Z) (ColumnIndexAction w Z) (eE i) ((cm_E w i).1 Z) ((cm_E w i).2 Z)
theorem lam_th (a) (Z) : th w Z * ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a = ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a * th w Z :=
  cm_a (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (Lo Z) (ColumnIndexAction w Z) _ ((cm_lam w a).1 Z) ((cm_lam w a).2 Z)
def NegRightDifferential : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ) := ∑ i, eE i * th w ((GeneralLinearCartanBasis N).Y i)
theorem kernelDifferential_eq_negRightDifferential (k : SmoothCompactKernels N δ) : GelfandInvariantAction₂.dd w k = NegRightDifferential w k := by
  simp only [GelfandInvariantAction₂.dd, ChevalleyEilenbergAlgebra.ceDifferential, NegRightDifferential, LinearMap.sum_apply, Module.End.mul_apply]
theorem c_anti (a : ιK N) (i j : ιP N) : (((SymmetricComplexGL N).c a).map Complex.ofReal) j i = -(((SymmetricComplexGL N).c a).map Complex.ofReal) i j := by
  have := congrFun (congrFun ((SymmetricComplexGL N).c_anti a) i) j
  simp only [transpose_apply, Matrix.neg_apply] at this
  simp [this]
theorem inv_kernelDifferential (k : SmoothCompactKernels N δ) (h : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k) : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI (GelfandInvariantAction₂.dd w k) := fun a => by
  have e : (th w ((GeneralLinearCartanBasis N).X a) + ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a) * NegRightDifferential w = NegRightDifferential w * (th w ((GeneralLinearCartanBasis N).X a) + ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a) :=
    inv_ring (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) eE (fun i => th w ((GeneralLinearCartanBasis N).Y i)) (th w ((GeneralLinearCartanBasis N).X a)) (ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a)
      (((SymmetricComplexGL N).c a).map Complex.ofReal) (c_anti a) (fun i => th_E w _ i) (fun i => t_xy w a i) (fun i => lam_e a i)
      (fun i => (lam_th w a _).symm)
  have c := LinearMap.congr_fun e k
  rw [kernelDifferential_eq_negRightDifferential]
  exact c.trans ((congrArg (NegRightDifferential w) (h a)).trans (map_zero _))
theorem th_X (k : SmoothCompactKernels N δ) (h : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k) (a) : th w ((GeneralLinearCartanBasis N).X a) k = mR (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) k := by
  have := h a
  rw [lam_eq, mR_map_neg, LinearMap.neg_apply] at this
  exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)
theorem kernelDifferential_sq_eq_zero_of_inv (k : SmoothCompactKernels N δ) (hk : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k) : GelfandInvariantAction₂.dd w (GelfandInvariantAction₂.dd w k) = 0 := by
  have h : NegRightDifferential w * NegRightDifferential w + NegRightDifferential w * NegRightDifferential w = ∑ i, ∑ j, eE i * eE j * ∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • th w ((GeneralLinearCartanBasis N).X a) :=
    sq2 (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) eE (fun i => th w ((GeneralLinearCartanBasis N).Y i)) (fun a => th w ((GeneralLinearCartanBasis N).X a)) (fun a i j => ((SymmetricComplexGL N).c a i j : ℂ))
      car.ee (fun i j => th_E w _ j) (th_commutator_Y w)
  have h' := LinearMap.congr_fun h k
  simp only [LinearMap.add_apply, Module.End.mul_apply] at h'
  rw [kernelDifferential_eq_negRightDifferential, kernelDifferential_eq_negRightDifferential]
  refine ChevalleyEilenbergAlgebra.half (h'.trans (Eq.trans ?_ (add_zero 0).symm))
  have q : ∀ i j, (∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • th w ((GeneralLinearCartanBasis N).X a)) k =
      mR (∑ a, ((SymmetricComplexGL N).c a i j : ℂ) • (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ))) k := fun i j => by
    rw [mR_finset_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, th_X w k hk, mR_map_smul, LinearMap.smul_apply]
  have u : ∀ (C : CochainMatrix N δ) i j, eE i (eE j (mR C k)) = mR (C * (e1 j * e1 i)) k := fun C i j => smoothCompactKernels_ext fun x => by
    show k.1 x * C * e1 j * e1 i = k.1 x * (C * (e1 j * e1 i))
    simp only [Matrix.mul_assoc]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, q, u]
  simp only [Finset.sum_mul, smul_mul_assoc]
  simp only [← LinearMap.sum_apply, ← LinearMap.smul_apply, ← mR_map_smul, ← mR_finset_sum]
  rw [mzR, kernelMulRight_zero]; rfl
end TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def RightActionCentralizer : Subalgebra ℂ (ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) := Subalgebra.centralizer ℂ (Set.range rightDerivEnd ∪ Set.range mR)
def LeftActionCentralizer : Subalgebra ℂ (ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) := Subalgebra.centralizer ℂ (Set.range kernelLeftTranslation ∪ Set.range mL)
theorem mem_CR_of_commute {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h1 : ∀ Z, rightDerivEnd Z * T = T * rightDerivEnd Z) (h2 : ∀ M, mR M * T = T * mR M) : T ∈ RightActionCentralizer (N := N) (δ := δ) :=
  Subalgebra.mem_centralizer_iff ℂ |>.2 fun g hg => by
    rcases hg with ⟨Z, rfl⟩ | ⟨M, rfl⟩
    · exact h1 Z
    · exact h2 M
theorem mem_CL_of_commute {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h1 : ∀ g, kernelLeftTranslation g * T = T * kernelLeftTranslation g) (h2 : ∀ M, mL M * T = T * mL M) : T ∈ LeftActionCentralizer (N := N) (δ := δ) :=
  Subalgebra.mem_centralizer_iff ℂ |>.2 fun g hg => by
    rcases hg with ⟨Z, rfl⟩ | ⟨M, rfl⟩
    · exact h1 Z
    · exact h2 M
theorem rightDerivEnd_commute_of_mem_CR {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ RightActionCentralizer (N := N) (δ := δ)) (Z) : rightDerivEnd Z * T = T * rightDerivEnd Z :=
  (Subalgebra.mem_centralizer_iff ℂ).1 h _ (Or.inl ⟨Z, rfl⟩)
theorem mR_commute_of_mem_CR {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ RightActionCentralizer (N := N) (δ := δ)) (M) : mR M * T = T * mR M :=
  (Subalgebra.mem_centralizer_iff ℂ).1 h _ (Or.inr ⟨M, rfl⟩)
theorem CL_t {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ LeftActionCentralizer (N := N) (δ := δ)) (g) : kernelLeftTranslation g * T = T * kernelLeftTranslation g :=
  (Subalgebra.mem_centralizer_iff ℂ).1 h _ (Or.inl ⟨g, rfl⟩)
theorem CL_m {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ LeftActionCentralizer (N := N) (δ := δ)) (M) : mL M * T = T * mL M :=
  (Subalgebra.mem_centralizer_iff ℂ).1 h _ (Or.inr ⟨M, rfl⟩)
theorem mL_mem_CR (M : CochainMatrix N δ) : mL M ∈ RightActionCentralizer (N := N) (δ := δ) := mem_CR_of_commute (fun Z => rightDerivEnd_commute_mL _ _) fun A => (mL_commute_mR _ _).symm
theorem dLo_mem_CR (Z) : dLo Z ∈ RightActionCentralizer (N := N) (δ := δ) := mem_CR_of_commute (fun Z' => (leftDeriv_mul_rightDerivEnd_comm _ _).symm) fun A => (dLo_commute_mR _ _).symm
theorem mR_mem_CL (M : CochainMatrix N δ) : mR M ∈ LeftActionCentralizer (N := N) (δ := δ) := mem_CL_of_commute (fun g => tL_commute_mR _ _) fun A => mL_commute_mR _ _
theorem rightDerivEnd_mem_CL (Z) : rightDerivEnd Z ∈ LeftActionCentralizer (N := N) (δ := δ) := mem_CL_of_commute (fun g => tL_commute_rightDerivEnd _ _) fun A => (rightDerivEnd_commute_mL _ _).symm
theorem wL_mem_CR (Z) : leftCoeffOperator w Z ∈ RightActionCentralizer (N := N) (δ := δ) := mL_mem_CR _
theorem aL_mem_CR (Z) : aL w Z ∈ RightActionCentralizer (N := N) (δ := δ) := mem_CR_of_commute
  (fun Z' => (cm_s (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (leftCoeffOperator w Z) (dLo Z) (rightDerivEnd Z') (rightDerivEnd_commute_of_mem_CR (wL_mem_CR w Z) Z').symm (rightDerivEnd_commute_of_mem_CR (dLo_mem_CR Z) Z').symm).symm)
  (fun M => (cm_s (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (leftCoeffOperator w Z) (dLo Z) (mR M) (mR_commute_of_mem_CR (wL_mem_CR w Z) M).symm (mR_commute_of_mem_CR (dLo_mem_CR Z) M).symm).symm)
theorem bL_mem_CR (Z) : bL w Z ∈ RightActionCentralizer (N := N) (δ := δ) := add_mem (wL_mem_CR w Z) (dLo_mem_CR Z)
theorem Lop_mem_CR : Lop w ∈ RightActionCentralizer (N := N) (δ := δ) := by
  rw [Lop_eq]; exact sum_mem fun i _ => mul_mem (mL_mem_CR _) (aL_mem_CR w _)
theorem dS_mem_CR : dS w ∈ RightActionCentralizer (N := N) (δ := δ) := sum_mem fun i _ => mul_mem (mL_mem_CR _) (bL_mem_CR w _)
theorem th_mem_CL (Z) : th w Z ∈ LeftActionCentralizer (N := N) (δ := δ) := add_mem (rightDerivEnd_mem_CL _) (mR_mem_CL _)
theorem Dd_mem_CL : NegRightDifferential w ∈ LeftActionCentralizer (N := N) (δ := δ) := sum_mem fun i _ => mul_mem (mR_mem_CL _) (th_mem_CL w _)
theorem th_of_mem_CR {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ RightActionCentralizer (N := N) (δ := δ)) (Z) : th w Z * T = T * th w Z :=
  cm_a (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (Lo Z) (ColumnIndexAction w Z) T (rightDerivEnd_commute_of_mem_CR h _) (mR_commute_of_mem_CR h _)
theorem lam_of_mem_CR {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ RightActionCentralizer (N := N) (δ := δ)) (a) : ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a * T = T * ChevalleyEilenbergAlgebra.lam (GeneralLinearCartanBasis N) eE eI a := by
  rw [lam_eq]; exact mR_commute_of_mem_CR h _
theorem Dd_of_mem_CR {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ RightActionCentralizer (N := N) (δ := δ)) : T * NegRightDifferential w = NegRightDifferential w * T := by
  have : NegRightDifferential w ∈ Subalgebra.centralizer ℂ {T} := sum_mem fun i _ => mul_mem
    ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact (mR_commute_of_mem_CR h _).symm)
    ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact (th_of_mem_CR w h _).symm)
  exact (Subalgebra.mem_centralizer_iff ℂ).1 this T rfl
theorem inv_T {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ RightActionCentralizer (N := N) (δ := δ)) {k : SmoothCompactKernels N δ} (hk : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k) :
    ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI (T k) := fun a => by
  rw [ap_c (th_of_mem_CR w h _), ap_c (lam_of_mem_CR h _), ← map_add, hk a, map_zero]
def IsLeftCompactEquivariant (k : SmoothCompactKernels N δ) : Prop := ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, k.1 (g * x) = kA w g * k.1 x
theorem EL_of_mem_CL {T : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)} (h : T ∈ LeftActionCentralizer (N := N) (δ := δ)) {k : SmoothCompactKernels N δ} (hk : IsLeftCompactEquivariant w k) : IsLeftCompactEquivariant w (T k) :=
  fun g hg x => eqL_of (T k) (fun g hg => by
    rw [ap_c (CL_t h g), eqL_T k hk g hg, ← ap_c (CL_m h _)]) g hg x
def rg (g : GC N) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ) := mL (kA w g⁻¹) * kernelLeftTranslation g
theorem rg_eq_self_of_EL {k : SmoothCompactKernels N δ} (hk : IsLeftCompactEquivariant w k) {g} (hg : g ∈ (SymmetricComplexGL N).K) : rg w g k = k := smoothCompactKernels_ext fun x => by
  show kA w g⁻¹ * k.1 (g * x) = k.1 x
  rw [hk g hg, ← Matrix.mul_assoc, ← kA_mul_of_mem_K w (inv_mem hg) hg, inv_mul_cancel, kA_one_eq_one, Matrix.one_mul]
theorem EL_of_forall_rg_eq {b : SmoothCompactKernels N δ} (h : ∀ g ∈ (SymmetricComplexGL N).K, rg w g b = b) : IsLeftCompactEquivariant w b := fun g hg x => by
  have e : kA w g⁻¹ * b.1 (g * x) = b.1 x := congrFun (congrArg Subtype.val (h g hg)) x
  rw [← e, ← Matrix.mul_assoc, ← kA_mul_of_mem_K w hg (inv_mem hg), mul_inv_cancel, kA_one_eq_one, Matrix.one_mul]
abbrev ag (g : GC N) : Matrix (ιP N) (ιP N) ℝ := (SymmetricComplexGL N).adp g⁻¹
theorem kA_mul_e1 (g : GC N) (j : ιP N) : kA w g * e1 j = (∑ i, ((SymmetricComplexGL N).adp g i j : ℂ) • e1 i) * kA w g := by
  have a : (Lam ((SymmetricComplexGL N).adp g)).map Complex.ofReal = Lam (((SymmetricComplexGL N).adp g).map Complex.ofReal) := SmoothVectorEstimates.LC_eq_Lam_adp g
  simp only [kA, e1, a, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Lam_eps, Finset.sum_mul, RingValuedConvolution.finset_sum_kronecker, smul_mul_assoc,
    smul_kronecker, map_apply]
theorem kA_mul_oK_dW₂ {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : ιP N) : kA w g * oK (w.dW ((SymmetricComplexGL N).Y j)) =
    (∑ i, ((SymmetricComplexGL N).adp g i j : ℂ) • oK (w.dW ((SymmetricComplexGL N).Y i))) * kA w g := by
  simp only [kA, oK, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, SmoothVectorEstimates.W_K w hg j, Finset.sum_mul, smul_mul_assoc, kronecker_finset_sum,
    kronecker_smul]
theorem Lam_mul_eps_transpose_of_orthogonal {ι : Type} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℂ) (h : Aᵀ * A = 1) (l : ι) :
    Lam A * (eps ℂ l)ᵀ = (∑ j, A j l • (eps ℂ j)ᵀ) * Lam A := by
  have t : ∀ j, (eps ℂ j)ᵀ * Lam A = Lam A * ∑ i, A j i • (eps ℂ i)ᵀ := fun j => by
    have := congrArg transpose (Lam_eps Aᵀ j)
    simp only [transpose_mul, ← Lam_transpose, transpose_transpose, transpose_sum, transpose_smul, transpose_apply] at this
    exact this
  simp only [Finset.sum_mul, smul_mul_assoc, t, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have o : ∀ y, ∑ x, A x l * A x y = if l = y then 1 else 0 := fun y => by
    simpa [mul_apply, one_apply] using congrFun (congrFun h l) y
  simp [o]
theorem kA_mul_io {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : ιP N) : kA w g * TwistedTraceFormula.ChainKernelAnalysis.io j = (∑ i, ((SymmetricComplexGL N).adp g i j : ℂ) • TwistedTraceFormula.ChainKernelAnalysis.io i) * kA w g := by
  have a : (Lam ((SymmetricComplexGL N).adp g)).map Complex.ofReal = Lam (((SymmetricComplexGL N).adp g).map Complex.ofReal) := SmoothVectorEstimates.LC_eq_Lam_adp g
  have o : (((SymmetricComplexGL N).adp g).map Complex.ofReal)ᵀ * ((SymmetricComplexGL N).adp g).map Complex.ofReal = 1 := by
    have := congrArg (Complex.ofRealHom.mapMatrix) ((SymmetricComplexGL N).adjointP_orthogonal g hg)
    have h2 : (((SymmetricComplexGL N).adp g).map Complex.ofRealHom)ᵀ * ((SymmetricComplexGL N).adp g).map Complex.ofRealHom = 1 := by
      simpa [Matrix.map_mul, transpose_map] using this
    exact h2
  simp only [kA, TwistedTraceFormula.ChainKernelAnalysis.io, a, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Lam_mul_eps_transpose_of_orthogonal _ o, Finset.sum_mul, RingValuedConvolution.finset_sum_kronecker, smul_mul_assoc,
    smul_kronecker, map_apply]
end TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem rg_mul_mL (g : GC N) (E : ιP N → CochainMatrix N δ) (hE : ∀ j, kA w g⁻¹ * E j = (∑ i, (ag g i j : ℂ) • E i) * kA w g⁻¹) (j) :
    rg w g * mL (E j) = (∑ i, (ag g i j : ℂ) • mL (E i)) * rg w g := by
  have e : ∑ i, (ag g i j : ℂ) • mL (E i) = mL (∑ i, (ag g i j : ℂ) • E i) := by
    rw [kernelMulLeft_sum]; exact Finset.sum_congr rfl fun i _ => (leftMul_mL_smul _ _).symm
  rw [e, rg, mul_assoc, tL_commute_mL, ← mul_assoc, kernelMulLeft_mul, hE, ← kernelMulLeft_mul, mul_assoc]
theorem tL_mul_dLo {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : ιP N) :
    kernelLeftTranslation g * dLo ((SymmetricComplexGL N).Y j) = (∑ i, (ag g i j : ℂ) • dLo ((SymmetricComplexGL N).Y i)) * (kernelLeftTranslation g : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) :=
  LinearMap.ext fun k => kernel_ext fun x P Q => by
    have q : ((SymmetricComplexGL N).Y j).1 * (SymmetricComplexGL N).r g = (SymmetricComplexGL N).r g * ∑ i, ag g i j • ((SymmetricComplexGL N).Y i).1 := by
      have h := (SymmetricComplexGL N).adjointNoncompactEq g⁻¹ (inv_mem hg) j
      calc _ = (SymmetricComplexGL N).r g * ((SymmetricComplexGL N).r g⁻¹ * ((SymmetricComplexGL N).Y j).1) * (SymmetricComplexGL N).r g := by rw [← mul_assoc, (SymmetricComplexGL N).rr', one_mul]
        _ = _ := by rw [h, mul_assoc, mul_assoc, (SymmetricComplexGL N).rr, mul_one]
    have h : ev x P Q (kernelLeftTranslation g (dLo ((SymmetricComplexGL N).Y j) k)) = ∑ i, ag g i j • ev x P Q (dLo ((SymmetricComplexGL N).Y i) (kernelLeftTranslation g k)) :=
      (smE k.2.1 P Q).dL_mul_left_eq_sum g q x
    simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, Complex.coe_smul]
    exact h
theorem mul_sum_smul_comm_of_commute {R κ : Type} [Ring R] [Algebra ℂ R] [Fintype κ] (m : R) (u : κ → R) (c : κ → ℂ) (h : ∀ i, u i * m = m * u i) :
    m * ∑ i, c i • u i = (∑ i, c i • u i) * m := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem comb_s {R κ : Type} [Ring R] [Algebra ℂ R] [Fintype κ] (r wj Dj : R) (wi Di : κ → R) (a : κ → ℂ)
    (h1 : r * wj = (∑ i, a i • wi i) * r) (h2 : r * Dj = (∑ i, a i • Di i) * r) : r * (wj - Dj) = (∑ i, a i • (wi i - Di i)) * r := by
  simp only [mul_sub, h1, h2, smul_sub, Finset.sum_sub_distrib, sub_mul]
theorem comb_a {R κ : Type} [Ring R] [Algebra ℂ R] [Fintype κ] (r wj Dj : R) (wi Di : κ → R) (a : κ → ℂ)
    (h1 : r * wj = (∑ i, a i • wi i) * r) (h2 : r * Dj = (∑ i, a i • Di i) * r) : r * (wj + Dj) = (∑ i, a i • (wi i + Di i)) * r := by
  simp only [mul_add, h1, h2, smul_add, Finset.sum_add_distrib, add_mul]
theorem rg_mul_dLo {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : ιP N) :
    rg w g * dLo ((SymmetricComplexGL N).Y j) = (∑ i, (ag g i j : ℂ) • dLo ((SymmetricComplexGL N).Y i)) * rg w g := by
  have c := mul_sum_smul_comm_of_commute (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (mL (kA w g⁻¹)) (fun i => dLo ((SymmetricComplexGL N).Y i)) (fun i => (ag g i j : ℂ)) fun i => dLo_commute_mL _ _
  rw [rg, mul_assoc, tL_mul_dLo hg, ← mul_assoc, c, mul_assoc]
theorem rg_mul_wL {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (j : ιP N) :
    rg w g * leftCoeffOperator w ((SymmetricComplexGL N).Y j) = (∑ i, (ag g i j : ℂ) • leftCoeffOperator w ((SymmetricComplexGL N).Y i)) * rg w g :=
  rg_mul_mL w g (fun i => oK (w.dW ((SymmetricComplexGL N).Y i))) (fun j => kA_mul_oK_dW₂ w (inv_mem hg) j) j
theorem rg_commute_Lop {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : rg w g * Lop w = Lop w * rg w g := by
  rw [Lop_eq]
  exact SmoothVectorEstimates.eqv_ring (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (fun i => mL (e1 i)) (fun i => aL w ((SymmetricComplexGL N).Y i)) (rg w g) (ag g)
    ((SymmetricComplexGL N).adjointP_orthogonal _ (inv_mem hg)) (fun j => rg_mul_mL w g e1 (fun j => kA_mul_e1 w g⁻¹ j) j) fun j =>
    comb_s (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (rg w g) (leftCoeffOperator w ((SymmetricComplexGL N).Y j)) (dLo ((SymmetricComplexGL N).Y j)) (fun i => leftCoeffOperator w ((SymmetricComplexGL N).Y i)) (fun i => dLo ((SymmetricComplexGL N).Y i))
      (fun i => (ag g i j : ℂ)) (rg_mul_wL w hg j) (rg_mul_dLo w hg j)
theorem rg_commute_dS {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : rg w g * dS w = dS w * rg w g :=
  SmoothVectorEstimates.eqv_ring (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (fun i => mL (TwistedTraceFormula.ChainKernelAnalysis.io i)) (fun i => bL w ((SymmetricComplexGL N).Y i)) (rg w g) (ag g)
    ((SymmetricComplexGL N).adjointP_orthogonal _ (inv_mem hg)) (fun j => rg_mul_mL w g TwistedTraceFormula.ChainKernelAnalysis.io (fun j => kA_mul_io w (inv_mem hg) j) j) fun j =>
    comb_a (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (rg w g) (leftCoeffOperator w ((SymmetricComplexGL N).Y j)) (dLo ((SymmetricComplexGL N).Y j)) (fun i => leftCoeffOperator w ((SymmetricComplexGL N).Y i)) (fun i => dLo ((SymmetricComplexGL N).Y i))
      (fun i => (ag g i j : ℂ)) (rg_mul_wL w hg j) (rg_mul_dLo w hg j)
theorem EL_Lop_of_EL {k : SmoothCompactKernels N δ} (hk : IsLeftCompactEquivariant w k) : IsLeftCompactEquivariant w (Lop w k) := EL_of_forall_rg_eq w fun g hg =>
  (LinearMap.congr_fun (rg_commute_Lop w hg) k).trans (congrArg (Lop w) (rg_eq_self_of_EL w hk hg))
theorem EL_dS_of_EL {k : SmoothCompactKernels N δ} (hk : IsLeftCompactEquivariant w k) : IsLeftCompactEquivariant w (dS w k) := EL_of_forall_rg_eq w fun g hg =>
  (LinearMap.congr_fun (rg_commute_dS w hg) k).trans (congrArg (dS w) (rg_eq_self_of_EL w hk hg))
def LeftKernelLaplacian : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ) := (w.cas : ℂ) • 1 -
  (∑ i, dLo ((SymmetricComplexGL N).Y i) * dLo ((SymmetricComplexGL N).Y i) - ∑ a, dLo ((SymmetricComplexGL N).X a) * dLo ((SymmetricComplexGL N).X a))
theorem lapR {R ι κ : Type} [Ring R] [Fintype ι] [Fintype κ] (wi Di : ι → R) (wa Da : κ → R) (C : R)
    (c1 : ∀ i, Di i * wi i = wi i * Di i) (c2 : ∀ a, Da a * wa a = wa a * Da a)
    (hC : ∑ i, wi i * wi i - ∑ a, wa a * wa a = C) :
    ∑ i, (wi i + Di i) * (wi i - Di i) - ∑ a, (wa a + Da a) * (wa a - Da a) =
      C - (∑ i, Di i * Di i - ∑ a, Da a * Da a) := by
  have t1 : ∀ i, (wi i + Di i) * (wi i - Di i) = wi i * wi i - Di i * Di i := fun i => by
    simp only [add_mul, mul_sub, c1]; abel
  have t2 : ∀ a, (wa a + Da a) * (wa a - Da a) = wa a * wa a - Da a * Da a := fun a => by
    simp only [add_mul, mul_sub, c2]; abel
  simp only [t1, t2, Finset.sum_sub_distrib]
  rw [← hC]; abel
theorem casimir_coefficient_eq_smul_one : ∑ i, leftCoeffOperator w ((SymmetricComplexGL N).Y i) * leftCoeffOperator w ((SymmetricComplexGL N).Y i) - ∑ a, leftCoeffOperator w ((SymmetricComplexGL N).X a) * leftCoeffOperator w ((SymmetricComplexGL N).X a) =
    (w.cas : ℂ) • (1 : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) := by
  simp only [leftCoeffOperator, kernelMulLeft_mul, oK_mul_oK, ← kernelMulLeft_sum, ← oK_finset_sum]
  rw [← kernelMulLeft_sub, ← oK_map_sub, w.casimirEq, oK_complex_smul, leftMul_mL_smul]
  congr 1
  rw [oK, one_kronecker_one, kernelMulLeft_one]
end TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem sum_kernelMulLeft_e1_io_eq_exteriorDerivation (a : ιK N) : ∑ i, ∑ j, ((SymmetricComplexGL N).c a i j : ℂ) • (mL (e1 i) * mL (TwistedTraceFormula.ChainKernelAnalysis.io j) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) =
    mL (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) := by
  have m : (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ) : CochainMatrix N δ) = ∑ i, ∑ j, ((SymmetricComplexGL N).c a i j : ℂ) • (e1 i * TwistedTraceFormula.ChainKernelAnalysis.io j) := by
    simp only [ExteriorDerivationOfCompact, dLam, RingValuedConvolution.finset_sum_kronecker, smul_kronecker, e1, TwistedTraceFormula.ChainKernelAnalysis.io, kronecker_one_mul_kronecker_one, map_apply]
  rw [m, kernelMulLeft_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kernelMulLeft_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [leftMul_mL_smul, kernelMulLeft_mul]
theorem kuga (k : SmoothCompactKernels N δ) (hk : IsLeftCompactEquivariant w k) : Lop w (dS w k) + dS w (Lop w k) = LeftKernelLaplacian w k := by
  have h : Lop w * dS w + dS w * Lop w = ∑ i, bL w ((SymmetricComplexGL N).Y i) * aL w ((SymmetricComplexGL N).Y i) +
      ∑ a, bL w ((SymmetricComplexGL N).X a) * ∑ i, ∑ j, ((SymmetricComplexGL N).c a i j : ℂ) • (mL (e1 i) * mL (TwistedTraceFormula.ChainKernelAnalysis.io j)) := by
    rw [Lop_eq]
    exact SmoothVectorEstimates.kuga_ring (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (fun i => mL (e1 i)) (fun i => mL (TwistedTraceFormula.ChainKernelAnalysis.io i)) (fun i => aL w ((SymmetricComplexGL N).Y i))
      (fun i => bL w ((SymmetricComplexGL N).Y i)) (fun a => bL w ((SymmetricComplexGL N).X a)) (fun a i j => ((SymmetricComplexGL N).c a i j : ℂ))
      (fun i j => a_m w _ _) (fun i j => b_m w _ _)
      (fun i j => by
        show mL _ * mL _ + mL _ * mL _ = _
        rw [kernelMulLeft_mul, kernelMulLeft_mul, ← leftMul_mL_add, TwistedTraceFormula.ChainKernelAnalysis.contraction_wedge_relation]
        split_ifs
        · exact kernelMulLeft_one
        · exact leftMul_mL_zero)
      (aL_bL_commutator_Y w)
      (fun a i j => by
        show mL _ * mL _ * _ = _ * (mL _ * mL _)
        rw [kernelMulLeft_mul, e1, TwistedTraceFormula.ChainKernelAnalysis.io, kronecker_one_mul_kronecker_one]
        exact (b_m w _ _).symm)
  have x : ∀ a, mL (ExteriorDerivationOfCompact a ⊗ₖ (1 : Matrix δ δ ℂ)) k = -aL w ((SymmetricComplexGL N).X a) k := fun a => by rw [X_eq w k hk, neg_neg]
  have e2 : (∑ a, bL w ((SymmetricComplexGL N).X a) * ∑ i, ∑ j, ((SymmetricComplexGL N).c a i j : ℂ) • (mL (e1 i) * mL (TwistedTraceFormula.ChainKernelAnalysis.io j))) k =
      -(∑ a, bL w ((SymmetricComplexGL N).X a) * aL w ((SymmetricComplexGL N).X a)) k := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_kernelMulLeft_e1_io_eq_exteriorDerivation, Module.End.mul_apply, Module.End.mul_apply, x, map_neg]
  have e3 : ∑ i, bL w ((SymmetricComplexGL N).Y i) * aL w ((SymmetricComplexGL N).Y i) - ∑ a, bL w ((SymmetricComplexGL N).X a) * aL w ((SymmetricComplexGL N).X a) = LeftKernelLaplacian w :=
    lapR (R := ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) (fun i => leftCoeffOperator w ((SymmetricComplexGL N).Y i)) (fun i => dLo ((SymmetricComplexGL N).Y i)) (fun a => leftCoeffOperator w ((SymmetricComplexGL N).X a))
      (fun a => dLo ((SymmetricComplexGL N).X a)) _ (fun i => d_w w _ _) (fun a => d_w w _ _) (casimir_coefficient_eq_smul_one w)
  have e4 := LinearMap.congr_fun h k
  have e5 := LinearMap.congr_fun e3 k
  calc Lop w (dS w k) + dS w (Lop w k) = (∑ i, bL w ((SymmetricComplexGL N).Y i) * aL w ((SymmetricComplexGL N).Y i)) k +
        (∑ a, bL w ((SymmetricComplexGL N).X a) * ∑ i, ∑ j, ((SymmetricComplexGL N).c a i j : ℂ) • (mL (e1 i) * mL (TwistedTraceFormula.ChainKernelAnalysis.io j))) k := e4
    _ = (∑ i, bL w ((SymmetricComplexGL N).Y i) * aL w ((SymmetricComplexGL N).Y i)) k + -(∑ a, bL w ((SymmetricComplexGL N).X a) * aL w ((SymmetricComplexGL N).X a)) k := by rw [e2]
    _ = _ := (sub_eq_add_neg _ _).symm.trans e5
def DegreeShiftMatrices (n : ℤ) : Submodule ℂ (CochainMatrix N δ) where
  carrier := {A | ∀ P Q, A P Q ≠ 0 → (Q.1.card : ℤ) = P.1.card + n}
  add_mem' {a b} ha hb P Q h := by
    by_cases e : a P Q = 0
    · exact hb P Q fun c => h (by simp [e, c])
    · exact ha P Q e
  zero_mem' P Q h := absurd rfl h
  smul_mem' c a ha P Q h := ha P Q fun e => h (by simp [e])
theorem mul_mem_DS {m n l : ℤ} {A B : CochainMatrix N δ} (a : A ∈ DegreeShiftMatrices (N := N) (δ := δ) m) (b : B ∈ DegreeShiftMatrices (N := N) (δ := δ) n) (e : m + n = l) :
    A * B ∈ DegreeShiftMatrices (N := N) (δ := δ) l := fun P Q h => by
  obtain ⟨R, -, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := a _ _ (left_ne_zero_of_mul hR)
  have h2 := b _ _ (right_ne_zero_of_mul hR)
  omega
theorem e1_mem_DS (i : ιP N) : (e1 i : CochainMatrix N δ) ∈ DegreeShiftMatrices (N := N) (δ := δ) (-1) := fun P Q h => by
  have h1 : eps ℂ i P.1 Q.1 ≠ 0 := left_ne_zero_of_mul h
  have := eps_deg i _ _ h1
  omega
theorem io_mem_DS (i : ιP N) : (TwistedTraceFormula.ChainKernelAnalysis.io i : CochainMatrix N δ) ∈ DegreeShiftMatrices (N := N) (δ := δ) 1 := fun P Q h => by
  have h1 : eps ℂ i Q.1 P.1 ≠ 0 := left_ne_zero_of_mul h
  have := eps_deg i _ _ h1
  omega
theorem oK_mem_DS (M : Matrix δ δ ℂ) : (oK M : CochainMatrix N δ) ∈ DegreeShiftMatrices (N := N) (δ := δ) 0 := fun P Q h => by
  have h1 : (1 : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) P.1 Q.1 ≠ 0 := left_ne_zero_of_mul h
  have : P.1 = Q.1 := by
    by_contra c
    exact h1 (one_apply_ne c)
  simp [this]
theorem eW_mem_DS (i : ιP N) : (eW w i : CochainMatrix N δ) ∈ DegreeShiftMatrices (N := N) (δ := δ) (-1) := by
  rw [← oK_dW_mul_e1_eq_eW]; exact mul_mem_DS (oK_mem_DS _) (e1_mem_DS i) (by norm_num)
theorem entrywiseLeftDeriv_mem_DS {n : ℤ} {k : GC N → CochainMatrix N δ} (h : ∀ x, k x ∈ DegreeShiftMatrices (N := N) (δ := δ) n) (Z x) : entrywiseLeftDeriv Z k x ∈ DegreeShiftMatrices (N := N) (δ := δ) n := fun P Q e => by
  by_contra c
  refine e ?_
  have : (fun t => k ((SymmetricComplexGL N).ex Z t * x) P Q) = fun _ => 0 := funext fun t => by
    by_contra d
    exact c (h _ P Q d)
  show deriv (fun t => k ((SymmetricComplexGL N).ex Z t * x) P Q) 0 = 0
  rw [this]; simp
theorem entrywiseRightDeriv_mem_DS {n : ℤ} {k : GC N → CochainMatrix N δ} (h : ∀ x, k x ∈ DegreeShiftMatrices (N := N) (δ := δ) n) (Z x) : dRm Z k x ∈ DegreeShiftMatrices (N := N) (δ := δ) n := fun P Q e => by
  by_contra c
  refine e ?_
  have : (fun t => k (x * (SymmetricComplexGL N).ex Z t) P Q) = fun _ => 0 := funext fun t => by
    by_contra d
    exact c (h _ P Q d)
  show deriv (fun t => k (x * (SymmetricComplexGL N).ex Z t) P Q) 0 = 0
  rw [this]; simp
theorem dK_one_mem_DS {h : GC N → CochainMatrix N δ} (hd : LowersDegreeByOne h) (x) : dK w 1 h x ∈ DegreeShiftMatrices (N := N) (δ := δ) 0 := by
  have h1 : ∀ x, h x ∈ DegreeShiftMatrices (N := N) (δ := δ) 1 := fun x P Q e => by
    have := hd x P Q e
    omega
  refine sum_mem fun i _ => ?_
  refine sub_mem (add_mem (neg_mem (mul_mem_DS (e1_mem_DS i) (entrywiseLeftDeriv_mem_DS h1 _ x) (by norm_num))) (mul_mem_DS (eW_mem_DS w i) (h1 x) (by norm_num)))
    (Submodule.smul_mem _ _ (add_mem (neg_mem (mul_mem_DS (entrywiseRightDeriv_mem_DS h1 _ x) (e1_mem_DS i) (by norm_num))) (mul_mem_DS (h1 x) (eW_mem_DS w i) (by norm_num))))
theorem dS_apply_mem_DS {k : SmoothCompactKernels N δ} (hd : Deg0 k.1) (x) : (dS w k).1 x ∈ DegreeShiftMatrices (N := N) (δ := δ) 1 := by
  have h0 : ∀ x, k.1 x ∈ DegreeShiftMatrices (N := N) (δ := δ) 0 := fun x P Q e => by
    have := hd x P Q e
    omega
  have e : (dS w k).1 x = ∑ i, TwistedTraceFormula.ChainKernelAnalysis.io i * (oK (w.dW ((SymmetricComplexGL N).Y i)) * k.1 x + entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k.1 x) := by
    simp only [dS, LinearMap.sum_apply, coe_sum']
    rfl
  rw [e]
  exact sum_mem fun i _ => mul_mem_DS (io_mem_DS i) (add_mem (mul_mem_DS (oK_mem_DS _) (h0 x) (by norm_num)) (entrywiseLeftDeriv_mem_DS h0 _ x)) (by norm_num)
theorem EL_sub_of_EL {a b : SmoothCompactKernels N δ} (ha : IsLeftCompactEquivariant w a) (hb : IsLeftCompactEquivariant w b) : IsLeftCompactEquivariant w (a - b) := fun g hg x => by
  show a.1 (g * x) - b.1 (g * x) = kA w g * (a.1 x - b.1 x)
  rw [ha g hg, hb g hg, Matrix.mul_sub]
theorem inv_sub {a b : SmoothCompactKernels N δ} (ha : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI a) (hb : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI b) :
    ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI (a - b) := fun c => by
  have h1 := ha c
  have h2 := hb c
  rw [map_sub, map_sub, sub_add_sub_comm, h1, h2, sub_zero]
theorem chainK {h : GC N → CochainMatrix N δ} (hk : Ker w h) (hd : LowersDegreeByOne h) : Chain w (dK w 1 h) := by
  let k : SmoothCompactKernels N δ := ⟨h, hk.sm, hk.cs⟩
  have hI : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k := inv_of_eqR w k hk.eqR
  have hL : IsLeftCompactEquivariant w k := hk.eqL
  have eA : dK w 1 h = (Lop w k - NegRightDifferential w k).1 := funext fun x => by rw [← kernelDifferential_eq_negRightDifferential]; exact GelfandInvariantAction₂.dK1 w k x
  have hA : Ker w (Lop w k - NegRightDifferential w k).1 := ⟨(Lop w k - NegRightDifferential w k).2.1, (Lop w k - NegRightDifferential w k).2.2,
    EL_sub_of_EL w (EL_Lop_of_EL w hL) (EL_of_mem_CL w (Dd_mem_CL w) hL),
    eqR_of_inv w _ (inv_sub w (inv_T w (Lop_mem_CR w) hI) (by rw [← kernelDifferential_eq_negRightDifferential]; exact inv_kernelDifferential w k hI))⟩
  refine ⟨eA ▸ hA, fun x P Q e => ?_, fun x => ?_⟩
  · have := dK_one_mem_DS w hd x P Q e
    omega
  · rw [eA, GelfandInvariantAction₂.dK0, kernelDifferential_eq_negRightDifferential]
    have s1 := Lop_sq w k hL
    have s2 := kernelDifferential_sq_eq_zero_of_inv w k hI
    rw [kernelDifferential_eq_negRightDifferential, kernelDifferential_eq_negRightDifferential] at s2
    have c : Lop w (NegRightDifferential w k) = NegRightDifferential w (Lop w k) := LinearMap.congr_fun (Dd_of_mem_CR w (Lop_mem_CR w)) k
    rw [map_sub, map_sub, s1, s2, c]
    simp
theorem leftKernelLaplacian_apply (k : SmoothCompactKernels N δ) (x) : (LeftKernelLaplacian w k).1 x = kernelLaplacian w k.1 x := by
  have d1 : ∀ Z (k : SmoothCompactKernels N δ), (dLo Z k).1 = dL (RingValuedConvolution.LL N) Z k.1 := fun Z k => funext (RingValuedConvolution.dLm_eq (RingValuedConvolution.smM k.2.1) Z)
  show (w.cas : ℂ) • k.1 x - (((∑ i, dLo ((SymmetricComplexGL N).Y i) * dLo ((SymmetricComplexGL N).Y i) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) k).1 x -
    ((∑ a, dLo ((SymmetricComplexGL N).X a) * dLo ((SymmetricComplexGL N).X a) : ChevalleyEilenbergAlgebra.RR (SmoothCompactKernels N δ)) k).1 x) = _
  rw [LinearMap.sum_apply, LinearMap.sum_apply, coe_sum', coe_sum']
  simp only [Module.End.mul_apply, d1, kernelLaplacian]
theorem exists_homotopy_dK_eq_lapK {C : GC N → CochainMatrix N δ} (hC : Chain w C) : ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, dK w 1 h x = kernelLaplacian w C x := by
  let k : SmoothCompactKernels N δ := ⟨C, hC.1.sm, hC.1.cs⟩
  have hI : ChevalleyEilenbergAlgebra.Inv (GeneralLinearCartanBasis N) (th w) eE eI k := inv_of_eqR w k hC.1.eqR
  have hL : IsLeftCompactEquivariant w k := hC.1.eqL
  have hk : Chain w k.1 := hC
  refine ⟨(dS w k).1, ⟨(dS w k).2.1, (dS w k).2.2, EL_dS_of_EL w hL, eqR_of_inv w _ (inv_T w (dS_mem_CR w) hI)⟩, fun x P Q e => ?_, fun x => ?_⟩
  · have := dS_apply_mem_DS w hC.2.1 x P Q e
    omega
  · have a : Lop w k + NegRightDifferential w k = 0 := by rw [← kernelDifferential_eq_negRightDifferential]; exact chain_a hk
    have c : NegRightDifferential w (dS w k) = dS w (NegRightDifferential w k) := (LinearMap.congr_fun (Dd_of_mem_CR w (dS_mem_CR w)) k).symm
    have b : NegRightDifferential w k = -Lop w k := eq_neg_of_add_eq_zero_right a
    have e : Lop w (dS w k) - GelfandInvariantAction₂.dd w (dS w k) = LeftKernelLaplacian w k := by
      rw [kernelDifferential_eq_negRightDifferential, c, b, map_neg, sub_neg_eq_add]; exact kuga w k hL
    rw [GelfandInvariantAction₂.dK1 w (dS w k) x, e]
    exact leftKernelLaplacian_apply w k x
end TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂ LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
  (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : UnitaryContinuousRep (GC N))
theorem gv {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) (v : π.E) :
    ∫ x, φ x • π.ρ x v ∂μ ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := by
  have := SymplecticTransfer.haar_inv_of_right μ
  obtain ⟨t, t1, t2⟩ := SmoothVectorEstimates.IsLocallySmooth.test (L := (SymmetricComplexGL N).toLG) (f := fun y => φ y⁻¹) hs.inv (RingValuedConvolution.ci hc)
  have e : ∫ x, φ x • π.ρ x v ∂μ = SmoothVectorEstimates.gardingVector (SymmetricComplexGL N) π μ t v := by
    rw [SmoothVectorEstimates.gardingVector, ← integral_inv_eq_self]
    refine integral_congr_ae (.of_forall fun g => ?_)
    show φ g⁻¹ • _ = t _ • _
    rw [show φ g⁻¹ = t ((SymmetricComplexGL N).r g) from congrFun t2 g]
  rw [e]; exact SmoothVectorEstimates.garding_mem_smooth μ t1 v
theorem gd {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) (v : π.E) (Z : (SymmetricComplexGL N).g) :
    (SymmetricComplexGL N).DL π Z (∫ x, φ x • π.ρ x v ∂μ) = -∫ x, dL (SymmetricComplexGL N).toLG Z φ x • π.ρ x v ∂μ := by
  obtain ⟨t, t1, t2⟩ := SmoothVectorEstimates.IsLocallySmooth.test (L := (SymmetricComplexGL N).toLG) (f := φ) hs hc
  have e1 : ∫ x, φ x • π.ρ x v ∂μ = CompactAveragingDensity.testFunctionAction π μ t v := by
    show _ = ∫ g, t ((SymmetricComplexGL N).r g) • π.ρ g v ∂μ
    rw [t2]
  have h := CompactAveragingDensity.DLp_oT_eq_oT_Dm π μ t1 Z.1 v
  rw [e1]
  refine h.trans ?_
  show ∫ g, CompactAveragingDensity.NegLeftDeriv₂ Z.1 t ((SymmetricComplexGL N).r g) • π.ρ g v ∂μ = _
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have d : dL (SymmetricComplexGL N).toLG Z φ g = fderiv ℝ t ((SymmetricComplexGL N).r g) (Z.1 * (SymmetricComplexGL N).r g) :=
    (cv t1.1 (.of_forall fun z => congrFun t2 z) (by simp [LG.ex_zero]) (cL Z g)).deriv
  simp only [CompactAveragingDensity.NegLeftDeriv₂, LG.dv, d, neg_smul]
  simp
  rfl
theorem JJ_mem_smooth (k : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) : KernelActionEntry μ π k c p ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := by
  rw [kernelActionEntry_eq_sum_integral]; exact sum_mem fun q _ => gv μ π (smE k.2.1 p q) (ent_cs k p q) (c q)
theorem DL_JJ_eq_neg (k : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) (Z : (SymmetricComplexGL N).g) :
    (SymmetricComplexGL N).DL π Z (KernelActionEntry μ π k c p) = -KernelActionEntry μ π (dLo Z k) c p := by
  have m := fun q => gv μ π (smE k.2.1 p q) (ent_cs k p q) (c q)
  have e : (⟨KernelActionEntry μ π k c p, JJ_mem_smooth μ π k c p⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) = ∑ q, ⟨_, m q⟩ := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]; exact kernelActionEntry_eq_sum_integral μ π k c p)
  calc (SymmetricComplexGL N).DL π Z (KernelActionEntry μ π k c p) = (SmoothVectorEstimates.D (SymmetricComplexGL N) π Z ⟨KernelActionEntry μ π k c p, JJ_mem_smooth μ π k c p⟩).1 := rfl
    _ = ∑ q, (SmoothVectorEstimates.D (SymmetricComplexGL N) π Z ⟨_, m q⟩).1 := by rw [e, map_sum, AddSubmonoidClass.coe_finsetSum]
    _ = _ := by
      rw [kernelActionEntry_eq_sum_integral, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => gd μ π (smE k.2.1 p q) (ent_cs k p q) (c q) Z
theorem DL_neg_of_smooth {v : π.E} (h : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (Z : (SymmetricComplexGL N).g) : (SymmetricComplexGL N).DL π Z (-v) = -(SymmetricComplexGL N).DL π Z v :=
  congrArg Subtype.val (map_neg (SmoothVectorEstimates.D (SymmetricComplexGL N) π Z) (⟨v, h⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π))
theorem JJ_sub_kernel (k k' : SmoothCompactKernels N δ) (c : CochainIndex N δ → π.E) (p) : KernelActionEntry μ π (k - k') c p = KernelActionEntry μ π k c p - KernelActionEntry μ π k' c p := by
  rw [KernelActionEntry, KernelActionEntry, KernelActionEntry, ← integral_sub (sum_int μ π k c p) (sum_int μ π k' c p)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [sub_smul, Finset.sum_sub_distrib]
theorem DL_opF_eq_neg_opF_leftDeriv (k : SmoothCompactKernels N δ) (c : CH π δ) (p) (Z : (SymmetricComplexGL N).g) :
    (SymmetricComplexGL N).DL π Z (opF μ π k.1 c p) = -opF μ π (dLo Z k).1 c p := DL_JJ_eq_neg μ π k (fun q => c q) p Z
theorem lapOp (k : SmoothCompactKernels N δ) (c : CH π δ) : Lap w π (opF μ π k.1 c) = opF μ π (kernelLaplacian w k.1) c := by
  have d2 : ∀ Z p, (SymmetricComplexGL N).DL π Z ((SymmetricComplexGL N).DL π Z (KernelActionEntry μ π k (fun q => c q) p)) = KernelActionEntry μ π (dLo Z (dLo Z k)) (fun q => c q) p := fun Z p => by
    rw [DL_JJ_eq_neg, DL_neg_of_smooth π (JJ_mem_smooth μ π _ _ p), DL_JJ_eq_neg, neg_neg]
  have e : kernelLaplacian w k.1 = (LeftKernelLaplacian w k).1 := funext fun x => (leftKernelLaplacian_apply w k x).symm
  have e2 : LeftKernelLaplacian w k = (w.cas : ℂ) • k - (∑ i, dLo ((SymmetricComplexGL N).Y i) (dLo ((SymmetricComplexGL N).Y i) k) - ∑ a, dLo ((SymmetricComplexGL N).X a) (dLo ((SymmetricComplexGL N).X a) k)) := by
    simp only [LeftKernelLaplacian, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, Module.End.one_apply]
  rw [e]
  ext p
  show (w.cas : ℂ) • KernelActionEntry μ π k (fun q => c q) p - (∑ i, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (KernelActionEntry μ π k (fun q => c q) p)) -
    ∑ a, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) (KernelActionEntry μ π k (fun q => c q) p))) = KernelActionEntry μ π (LeftKernelLaplacian w k) (fun q => c q) p
  rw [e2, JJ_sub_kernel, JJ_sub_kernel, JJ_smul_kernel, JJ_sum_kernel, JJ_sum_kernel]
  simp only [d2]
end TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
end
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
theorem kugaK_holds : ∀ N, KugaLemmaForKernels N := fun N δ _ _ w => by
  refine ⟨fun h hk hd => FirstDerivativeQuadraticForm.chainK w hk hd, fun C hC => FirstDerivativeQuadraticForm.exists_homotopy_dK_eq_lapK w hC, fun μ hμ π k hk c => ?_⟩
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  let k' : GelfandInvariantAction₂.SmoothCompactKernels N δ := ⟨k, hk.sm, hk.cs⟩
  exact ⟨fun p => FirstDerivativeQuadraticForm.JJ_mem_smooth μ π k' _ p, FirstDerivativeQuadraticForm.lapOp w μ π k' c⟩
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.KernelIntegralOperator
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.GelfandInvariantAction₂ LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.ChainKernelAnalysis.FirstDerivativeQuadraticForm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
  (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : UnitaryContinuousRep (GC N))
def J : SmoothCompactKernels N δ →ₗ[ℂ] Module.End ℂ (CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) := LinearMap.mk₂ ℂ
  (fun k x p => ⟨KernelActionEntry μ π k (fun q => (x q).1) p, JJ_mem_smooth μ π k _ p⟩)
  (fun k k' x => funext fun p => Subtype.ext (JJ_add_kernel μ π k k' _ p))
  (fun z k x => funext fun p => Subtype.ext (JJ_smul_kernel μ π z k _ p))
  (fun k x x' => funext fun p => Subtype.ext (JJ_add_vector μ π k _ _ p))
  (fun z k x => funext fun p => Subtype.ext (JJ_smul_vector μ π z k _ p))
theorem J_ap (k : SmoothCompactKernels N δ) (x p) : (J μ π k x p).1 = KernelActionEntry μ π k (fun q => (x q).1) p := rfl
theorem J_kernelMulLeft (M : CochainMatrix N δ) (k : SmoothCompactKernels N δ) (x) : J μ π (mL M k) x = matrixTensorOperator M 1 (J μ π k x) := funext fun p => Subtype.ext (by
  simp only [J_ap, matrixTensorOperator_apply, Submodule.coe_sum, Submodule.coe_smul, Module.End.one_apply, KernelActionEntry, ← integral_smul]
  refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_))
    (integral_finsetSum _ fun r _ => (sum_int μ π k (fun q => (x q).1) r).smul (M p r))
  simp only [kernelMulLeft_apply, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, Pi.smul_apply]
  exact Finset.sum_comm)
theorem J_kernelMulRight (M : CochainMatrix N δ) (k : SmoothCompactKernels N δ) (x) : J μ π (mR M k) x = J μ π k (matrixTensorOperator M 1 x) := funext fun p => Subtype.ext (by
  simp only [J_ap, matrixTensorOperator_apply, Submodule.coe_sum, Submodule.coe_smul, Module.End.one_apply, KernelActionEntry]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [kernelMulRight_apply, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, map_sum, map_smul]
  exact Finset.sum_comm)
theorem J_leftDeriv (Z) (k : SmoothCompactKernels N δ) (x) : J μ π (dLo Z k) x = -PP _ _ (D (SymmetricComplexGL N) π Z) (J μ π k x) := funext fun p => Subtype.ext (by
  rw [Pi.neg_apply, PP_apply₂, Submodule.coe_neg, D_coe, J_ap, J_ap, DL_JJ_eq_neg, neg_neg])
theorem J_rightDerivEnd (Z) (k : SmoothCompactKernels N δ) (x) : J μ π (rightDerivEnd Z k) x = -J μ π k (PP _ _ (D (SymmetricComplexGL N) π Z) x) := funext fun p => Subtype.ext (by
  rw [Pi.neg_apply, Submodule.coe_neg, J_ap, J_ap, JJ_rightDerivEnd_eq_neg μ π Z k fun q => (x q).2]
  simp only [PP_apply₂, D_coe])
theorem J_Lop (k : SmoothCompactKernels N δ) (x) : J μ π (Lop w k) x = SmoothVectorEstimates.dd π w (J μ π k x) := by
  simp only [Lop, SmoothVectorEstimates.dd, LinearMap.sum_apply, map_sum, LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg,
    Module.End.mul_apply, J_kernelMulLeft, J_leftDeriv, aa, neg_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [leftKroneckerOperator_eq, rightKroneckerOperator_eq, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, mul_one, one_mul, mul_one]; rfl
theorem kernelDifferential_eq_sum_rightDerivEnd (k : SmoothCompactKernels N δ) : GelfandInvariantAction₂.dd w k = ∑ i, (mR (e1 i) (rightDerivEnd ((SymmetricComplexGL N).Y i) k) - mR (eW w i) k) := smoothCompactKernels_ext fun g => by
  rw [GelfandInvariantAction₂.kernelDifferential_apply, coe_sum']
  exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_sub, Pi.sub_apply, kernelMulRight_apply, kernelMulRight_apply, dRo_ap]
theorem t_W (i) (x : CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    matrixTensorOperator (eW w i) 1 x = WW _ _ (w.dW ((SymmetricComplexGL N).Y i)) (LeftKroneckerOperator _ _ (eps ℂ i) x) := by
  rw [leftKroneckerOperator_eq, rightKroneckerOperator_eq, matrixTensorOperator_mul_apply, ← mul_kronecker_mul, mul_one, one_mul, mul_one, eW]
theorem t_E (i) (x : CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : matrixTensorOperator (e1 i : CochainMatrix N δ) 1 x = LeftKroneckerOperator _ _ (eps ℂ i) x := by rw [leftKroneckerOperator_eq, e1]
theorem J_kernelDifferential_summand (k : SmoothCompactKernels N δ) (x) (i) : J μ π (mR (e1 i) (rightDerivEnd ((SymmetricComplexGL N).Y i) k) - mR (eW w i) k) x =
    -J μ π k (aa π w ((SymmetricComplexGL N).Y i) (LeftKroneckerOperator _ _ (eps ℂ i) x)) := by
  have a := J_kernelMulRight μ π (e1 i) (rightDerivEnd ((SymmetricComplexGL N).Y i) k) x
  have b := J_kernelMulRight μ π (eW w i) k x
  rw [J_rightDerivEnd, t_E] at a
  rw [t_W] at b
  rw [map_sub (J μ π), LinearMap.sub_apply, a, b]
  exact (neg_add' _ _).symm.trans (congrArg Neg.neg (map_add (J μ π k) _ _).symm)
theorem J_kernelDifferential (k : SmoothCompactKernels N δ) (x) : J μ π (GelfandInvariantAction₂.dd w k) x = -J μ π k (SmoothVectorEstimates.dd π w x) := by
  rw [kernelDifferential_eq_sum_rightDerivEnd, SmoothVectorEstimates.dd_eq_sum_aa, map_sum, LinearMap.sum_apply, map_sum (J μ π k), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => J_kernelDifferential_summand w μ π k x i
theorem J_eq_anticommutator_of_eq_dK (k k' : SmoothCompactKernels N δ) (h : ∀ g, k'.1 g = dK w 1 k.1 g) (x) :
    J μ π k' x = SmoothVectorEstimates.dd π w (J μ π k x) + J μ π k (SmoothVectorEstimates.dd π w x) := by
  rw [show k' = Lop w k - GelfandInvariantAction₂.dd w k from smoothCompactKernels_ext fun g => (h g).trans (dK1 w k g), map_sub, LinearMap.sub_apply, J_Lop, J_kernelDifferential,
    sub_neg_eq_add]
theorem ip_J_eq_integral (k : SmoothCompactKernels N δ) (y x : CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    ip y (J μ π k x) = ∫ g, ∑ p, ∑ q, k.1 g p q * ⟪(y p).1, π.ρ g (x q)⟫_ℂ ∂μ := by
  have e : ∀ p, ⟪(y p).1, KernelActionEntry μ π k (fun q => (x q).1) p⟫_ℂ = ∫ g, ⟪(y p).1, ∑ q, k.1 g p q • π.ρ g (x q)⟫_ℂ ∂μ :=
    fun p => (integral_inner (sum_int μ π k _ p) _).symm
  rw [ip_eq_sum_inner]
  show ∑ p, ⟪(y p).1, KernelActionEntry μ π k (fun q => (x q).1) p⟫_ℂ = _
  simp only [e]
  rw [← integral_finsetSum _ fun p _ => (sum_int μ π k (fun q => (x q).1) p).const_inner _]
  simp only [inner_sum, inner_smul_right]
theorem ip_PP_Cas_symm (y x : CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : ip y (PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) x) = ip (PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) y) x := by
  simp only [ip_eq_sum_inner, PP_apply₂, Cas_sym]
theorem J_Cas (k : SmoothCompactKernels N δ) (x) : PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) (J μ π k x) = J μ π k (PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) x) := by
  have : ∀ u, ip u (PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) (J μ π k x)) = ip u (J μ π k (PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) x)) := fun u => by
    rw [ip_PP_Cas_symm, ip_J_eq_integral, ip_J_eq_integral]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [PP_apply₂, ← Cas_rho]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg _ ?_
    exact Cas_sym (u p) ⟨π.ρ g (x q), rho_mem (x q).2 g⟩
  exact sub_eq_zero.1 (eq_zero_of_ip_self_eq_zero (by rw [map_sub, this, sub_self]))
theorem J_mem {k : SmoothCompactKernels N δ} (hk : Ker w k.1) (x) : J μ π k x ∈ SmoothInvariantCochains π w := by
  refine (mem_Co w).2 fun g hg => funext fun p => ?_
  exact BumpSmoothing.opF_mem_CoK π μ hk (WithLp.toLp 2 fun q => (x q).1) g hg p
theorem J_conv {a b c : SmoothCompactKernels N δ} (ha : Ker w a.1) (hb : Ker w b.1) (hc : c.1 = kernelConvolution₂ μ a.1 b.1) (x) :
    J μ π c x = J μ π a (J μ π b x) := funext fun p => Subtype.ext (by
  have := congrArg (fun z : CH π δ => z p) (RingValuedConvolution.opF_convK μ π ha hb (WithLp.toLp 2 fun q => (x q).1))
  rw [← hc] at this
  exact this)
end TwistedTraceFormula.KernelIntegralOperator
end
end
