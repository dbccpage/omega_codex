import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UniquenessOfSolutions
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.WeierstrassFactorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.BoundedFunctionals
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CharacteristicPolynomial
section
open Filter Topology
noncomputable section
namespace EisensteinContinuation
theorem finite_type {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (𝓗 : Submodule ℂ E) (hcl : IsClosed (𝓗 : Set E)) (A : ℂ → E →L[ℂ] E) (s₀ : ℂ) (hA : AnalyticAt ℂ A s₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (lam : ι → E →L[ℂ] ℂ)
    (small : ∀ φ ∈ 𝓗, (∀ i, lam i φ = 0) → ‖A s₀ φ‖ ≤ 1 / 2 * ‖φ‖)
    (θ : κ → ℂ → E) (hθ : ∀ k, AnalyticAt ℂ (θ k) s₀) :
    ∃ (k : ℕ) (v : Fin k → ℂ → E), (∀ j, AnalyticAt ℂ (v j) s₀) ∧ ∀ᶠ s in 𝓝 s₀, ∀ ψ, A s ψ = ψ →
      (∃ t ∈ Submodule.span ℂ (Set.range fun k => θ k s), ψ - t ∈ 𝓗) →
      ψ ∈ Submodule.span ℂ (Set.range fun j => v j s) := by
  set Λ : E →L[ℂ] (ι → ℂ) := ContinuousLinearMap.pi lam with hΛ
  set N : Submodule ℂ E := 𝓗 ⊓ LinearMap.ker Λ.toLinearMap with hN
  have Ncl : IsClosed (N : Set E) := hcl.inter (ContinuousLinearMap.isClosed_ker Λ)
  have : CompleteSpace N := Ncl.completeSpace_coe
  set π : E →L[ℂ] E := N.starProjection with hπ
  set Fd : Submodule ℂ E := 𝓗 ⊓ Nᗮ with hFd
  have fd : FiniteDimensional ℂ Fd := by
    refine FiniteDimensional.of_injective (Λ.toLinearMap ∘ₗ Fd.subtype) ?_
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : x.1 ∈ N := ⟨x.2.1, hx⟩
    exact Subtype.ext (inner_self_eq_zero.1 (x.2.2 x.1 h1))
  set b := Module.finBasis ℂ Fd
  have nA : ‖π * A s₀ * π‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := 1 / 2) (by norm_num) fun x => ?_)
      (by norm_num)
    have m : π x ∈ N := N.starProjection_apply_mem x
    have h1 := small _ m.1 fun i => congrFun (show Λ (π x) = 0 from m.2) i
    have h2 : ‖π x‖ ≤ ‖x‖ := N.norm_starProjection_apply_le x
    have h3 : ‖π (A s₀ (π x))‖ ≤ ‖A s₀ (π x)‖ := N.norm_starProjection_apply_le _
    change ‖π (A s₀ (π x))‖ ≤ _
    linarith
  set Bs : ℂ → E →L[ℂ] E := fun s => 1 - π * A s * π with hB
  have aB : AnalyticAt ℂ Bs s₀ := analyticAt_const.sub ((analyticAt_const.mul hA).mul analyticAt_const)
  have u0 : IsUnit (Bs s₀) := (Units.oneSub _ nA).isUnit
  have aI : AnalyticAt ℂ (fun s => Ring.inverse (Bs s)) s₀ := by
    obtain ⟨u, hu⟩ := u0
    exact AnalyticAt.comp (g := Ring.inverse) (by rw [← hu]; exact analyticAt_inverse u) aB
  have ev : ∀ᶠ s in 𝓝 s₀, IsUnit (Bs s) := aB.continuousAt.eventually (Units.isOpen.mem_nhds u0)
  set T₁ : ℂ → E →L[ℂ] E := fun s => 1 + Ring.inverse (Bs s) * π * (A s - 1) with hT₁
  set T₂ : ℂ → E →L[ℂ] E := fun s => 1 + Ring.inverse (Bs s) * π * A s with hT₂
  have a₁ : AnalyticAt ℂ T₁ s₀ := analyticAt_const.add ((aI.mul analyticAt_const).mul (hA.sub analyticAt_const))
  have a₂ : AnalyticAt ℂ T₂ s₀ := analyticAt_const.add ((aI.mul analyticAt_const).mul hA)
  have app : ∀ (T : ℂ → E →L[ℂ] E) (x : ℂ → E), AnalyticAt ℂ T s₀ → AnalyticAt ℂ x s₀ →
      AnalyticAt ℂ (fun s => T s (x s)) s₀ := fun T x hT hx =>
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear (T s₀, x s₀)).comp₂ hT hx
  set w : κ ⊕ Fin (Module.finrank ℂ Fd) → ℂ → E :=
    Sum.elim (fun k s => T₁ s (θ k s)) (fun l s => T₂ s (b l).1) with hw
  set e := (Fintype.equivFin (κ ⊕ Fin (Module.finrank ℂ Fd))).symm
  refine ⟨_, fun j => w (e j), fun j => ?_, ?_⟩
  · change AnalyticAt ℂ (w (e j)) s₀
    rcases e j with k | l
    · exact app _ _ a₁ (hθ k)
    · exact app _ _ a₂ analyticAt_const
  filter_upwards [ev] with s hs ψ hψ ⟨t, ht, h0⟩
  have rg : (Set.range fun j => w (e j) s) = Set.range fun i => w i s :=
    e.surjective.range_comp fun i => w i s
  rw [rg]
  set φ := ψ - t with hφ
  have m : π φ ∈ N := N.starProjection_apply_mem φ
  have mp : φ - π φ ∈ Fd := ⟨𝓗.sub_mem h0 m.1, N.sub_starProjection_mem_orthogonal φ⟩
  have pp : π (π φ) = π φ := N.starProjection_eq_self_iff.2 m
  have k1 : Bs s (π φ) = π ((A s - 1) t) + π (A s (φ - π φ)) := by
    have : A s φ = φ - (A s - 1) t := by simp [hφ, hψ]
    simp only [hB, sub_apply, one_apply_eq_self,
      mul_apply_eq_comp, pp, map_sub, this]
    abel
  have k2 : π φ = Ring.inverse (Bs s) (Bs s (π φ)) := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hs]; rfl
  have k3 : ψ = T₁ s t + T₂ s (φ - π φ) := by
    simp only [hT₁, hT₂, add_apply, one_apply_eq_self,
      mul_apply_eq_comp]
    rw [k1, map_add] at k2
    have : ψ = t + (φ - π φ) + π φ := by rw [add_assoc, sub_add_cancel, hφ, add_sub_cancel]
    refine this.trans ?_
    nth_rewrite 2 [k2]
    abel
  rw [k3]
  refine Submodule.add_mem _ ?_ ?_
  · have := Submodule.mem_map_of_mem (f := (T₁ s).toLinearMap) ht
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨Sum.inl k, rfl⟩
  · have e2 : φ - π φ = ∑ l, b.repr ⟨_, mp⟩ l • (b l).1 := by
      have := congrArg Subtype.val (b.sum_repr ⟨_, mp⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [e2, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr l, rfl⟩)
end EisensteinContinuation
end
end
section
open MeasureTheory Filter Topology Metric
noncomputable section
namespace EisensteinContinuation
variable {X : Type} {d : Data X}
def EmbeddingRangeClosure (d : Data X) (r : ℝ) : Type := (LinearMap.range (d.weightedToLp r)).topologicalClosure
instance (r : ℝ) : NormedAddCommGroup (EmbeddingRangeClosure d r) :=
  inferInstanceAs (NormedAddCommGroup (LinearMap.range (d.weightedToLp r)).topologicalClosure)
instance (r : ℝ) : InnerProductSpace ℂ (EmbeddingRangeClosure d r) :=
  inferInstanceAs (InnerProductSpace ℂ (LinearMap.range (d.weightedToLp r)).topologicalClosure)
instance (r : ℝ) : CompleteSpace (EmbeddingRangeClosure d r) :=
  inferInstanceAs (CompleteSpace (LinearMap.range (d.weightedToLp r)).topologicalClosure)
def jE (d : Data X) (r : ℝ) : d.WeightedFunctionSubmodule r →ₗ[ℂ] EmbeddingRangeClosure d r :=
  (d.weightedToLp r).codRestrict _ fun φ => Submodule.le_topologicalClosure _ ⟨φ, rfl⟩
theorem norm_weightedEmbedding (r) (φ : d.WeightedFunctionSubmodule r) : ‖jE d r φ‖ = d.weightedL2Norm r φ.1 := Data.norm_weightedL2Embedding r φ
theorem exists_norm_sub_jE_lt (r) (ψ : EmbeddingRangeClosure d r) : ∀ δ > (0 : ℝ), ∃ φ, ‖ψ - jE d r φ‖ < δ := fun δ hδ => by
  obtain ⟨_, ⟨φ, rfl⟩, h⟩ := Metric.mem_closure_iff.1 ψ.2 δ hδ
  exact ⟨φ, by rwa [dist_eq_norm] at h⟩
theorem denseRange_jE (r) : DenseRange (jE d r) := Metric.denseRange_iff.2 fun ψ δ hδ => by
  simpa [dist_eq_norm] using exists_norm_sub_jE_lt r ψ δ hδ
theorem jE_injective (hb : d.Basic) (r) : Function.Injective (jE d r) := fun _ _ h =>
  hb.weightedL2Embedding_injective r (congrArg Subtype.val h)
variable (hf : d.Facts) (r : ℝ)
def RC (h : d.ℋ) : d.WeightedFunctionSubmodule r →ₗ[ℂ] d.WeightedFunctionSubmodule r where
  toFun φ := ⟨d.R h φ.1, ((hf.hecke.bdd h r).choose_spec _ φ.2).1⟩
  map_add' a b := Subtype.ext (hf.hecke.add h _ (hf.basic.C_le a.2.1) _ (hf.basic.C_le b.2.1))
  map_smul' c a := Subtype.ext (hf.hecke.smul h c a.1)
def ExtendedHecke (h : d.ℋ) : EmbeddingRangeClosure d r →L[ℂ] EmbeddingRangeClosure d r := (jE d r ∘ₗ RC hf r h).extendOfNorm (jE d r)
theorem extendedHecke_weightedEmbedding (h φ) : ExtendedHecke hf r h (jE d r φ) = jE d r (RC hf r h φ) :=
  LinearMap.extendOfNorm_eq (denseRange_jE r) ⟨(hf.hecke.bdd h r).choose, fun φ => by
    rw [LinearMap.comp_apply, norm_weightedEmbedding, norm_weightedEmbedding]; exact ((hf.hecke.bdd h r).choose_spec _ φ.2).2⟩ φ
def evL (h : d.ℋ) (x : X) : d.WeightedFunctionSubmodule r →ₗ[ℂ] ℂ := LinearMap.proj x ∘ₗ (d.WeightedFunctionSubmodule r).subtype ∘ₗ RC hf r h
def ev (h : d.ℋ) (x : X) : EmbeddingRangeClosure d r →L[ℂ] ℂ := (evL hf r h x).extendOfNorm (jE d r)
def ConvolutionFunctionMap (h : d.ℋ) : EmbeddingRangeClosure d r →ₗ[ℂ] X → ℂ := LinearMap.pi fun x => (ev hf r h x).toLinearMap
theorem Rf_jE_and_bound (h) : (∀ φ, ConvolutionFunctionMap hf r h (jE d r φ) = d.R h φ.1) ∧
    ∃ C r', 0 ≤ C ∧ ∀ ψ, d.Bd r' (C * ‖ψ‖) (ConvolutionFunctionMap hf r h ψ) := by
  obtain ⟨C, r', hC⟩ := hf.hecke.pt h r
  have b : ∀ x φ, ‖evL hf r h x φ‖ ≤ |C| * d.nrm x ^ r' * ‖jE d r φ‖ := fun x φ => by
    rw [norm_weightedEmbedding, mul_right_comm]
    exact (hC φ.1 φ.2).mono hf.basic le_rfl
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Data.nE_nonneg _ _)) x
  refine ⟨fun φ => funext fun x => LinearMap.extendOfNorm_eq (denseRange_jE r) ⟨_, b x⟩ φ,
    |C|, r', abs_nonneg _, fun ψ x => ?_⟩
  rw [mul_right_comm]
  exact LinearMap.norm_extendOfNorm_apply_le (denseRange_jE r) _ (b x) ψ
theorem Rf_jE_eq_R (h φ) : ConvolutionFunctionMap hf r h (jE d r φ) = d.R h φ.1 := (Rf_jE_and_bound hf r h).1 φ
theorem Rf_mem_functionSpace (h ψ) : ConvolutionFunctionMap hf r h ψ ∈ d.𝒞 := by
  obtain ⟨C, r', h0, hC⟩ := (Rf_jE_and_bound hf r h).2
  refine hf.basic.closed _ r' fun δ hδ => ?_
  obtain ⟨φ, hφ⟩ := exists_norm_sub_jE_lt r ψ (δ / (C + 1)) (by positivity)
  refine ⟨_, hf.hecke.mem_C h φ.1 φ.2.1, ?_⟩
  rw [← Rf_jE_eq_R hf r, ← map_sub]
  refine (hC _).mono hf.basic le_rfl ?_
  rw [lt_div_iff₀ (by positivity)] at hφ
  nlinarith [norm_nonneg (ψ - jE d r φ)]
theorem RE_ae_eq_wt_Rf (h ψ) : ((ExtendedHecke hf r h ψ).1 : d.Y → ℂ) =ᵐ[d.μ] d.wt r (ConvolutionFunctionMap hf r h ψ) := by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 (denseRange_jE r ψ)
  choose φ hφ using hu
  have h1 : Tendsto (fun n => (ExtendedHecke hf r h (u n)).1) atTop (𝓝 (ExtendedHecke hf r h ψ).1) :=
    (continuous_subtype_val.comp (ExtendedHecke hf r h).continuous).continuousAt.tendsto.comp hl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2 : ∀ᵐ y ∂d.μ, ∀ n, ((ExtendedHecke hf r h (u n)).1 : d.Y → ℂ) y = d.wt r (ConvolutionFunctionMap hf r h (u n)) y :=
    ae_all_iff.2 fun n => by
      rw [← hφ n, extendedHecke_weightedEmbedding, Rf_jE_eq_R]; exact Data.jL_ae_eq_wt r _
  filter_upwards [hae, h2] with y hy h2
  simp only [h2] at hy
  refine tendsto_nhds_unique hy ?_
  exact (((ev hf r h (d.σ y)).continuous.continuousAt.tendsto.comp hl).comp hns.tendsto_atTop).mul_const _
theorem inE_Rf (h ψ) : d.InWeightedL2 r (ConvolutionFunctionMap hf r h ψ) :=
  ⟨Rf_mem_functionSpace hf r h ψ, (memLp_congr_ae (RE_ae_eq_wt_Rf hf r h ψ)).1 (Lp.memLp _)⟩
theorem weightedEmbedding_heckeRepresentative (h ψ) : jE d r ⟨_, inE_Rf hf r h ψ⟩ = ExtendedHecke hf r h ψ :=
  Subtype.ext (Lp.ext ((Data.jL_ae_eq_wt r _).trans (RE_ae_eq_wt_Rf hf r h ψ).symm))
def mkL {ℓ} (hl : Fn d ℓ) (h : d.ℋ) : EmbeddingRangeClosure d r →L[ℂ] ℂ := LinearMap.mkContinuousOfExistsBound
  { toFun := fun ψ => ℓ (ConvolutionFunctionMap hf r h ψ)
    map_add' := fun a b => by
      obtain ⟨C, r', _, hC⟩ := (Rf_jE_and_bound hf r h).2
      rw [map_add, hl.add r' _ _ _ (Rf_mem_functionSpace hf r h a) _ (Rf_mem_functionSpace hf r h b) (hC a) (hC b)]
    map_smul' := fun c a => by rw [map_smul, hl.smul]; rfl } (by
    obtain ⟨C, r', _, hC⟩ := (Rf_jE_and_bound hf r h).2
    obtain ⟨C', h'⟩ := hl.bd r'
    exact ⟨C' * C, fun ψ => by rw [mul_assoc]; exact h' _ (Rf_mem_functionSpace hf r h ψ) _ (hC ψ)⟩)
theorem mkL_apply {ℓ} (hl : Fn d ℓ) (h ψ) : mkL hf r hl h ψ = ℓ (ConvolutionFunctionMap hf r h ψ) := rfl
theorem extendedHecke_pow_weightedEmbedding (h) (i : ℕ) (φ : d.WeightedFunctionSubmodule r) :
    (ExtendedHecke hf r h ^ i) (jE d r φ) = jE d r ⟨_, hf.hecke.iterate_E h i φ.2⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, extendedHecke_weightedEmbedding]
    congr 1; exact Subtype.ext (Function.iterate_succ_apply' _ _ _).symm
theorem Rf_RE_pow_jE_eq_iterate (h) (i : ℕ) (φ : d.WeightedFunctionSubmodule r) :
    ConvolutionFunctionMap hf r h ((ExtendedHecke hf r h ^ i) (jE d r φ)) = (d.R h)^[i + 1] φ.1 := by
  rw [extendedHecke_pow_weightedEmbedding, Rf_jE_eq_R, Function.iterate_succ_apply']
theorem le_dense (L : EmbeddingRangeClosure d r →L[ℂ] ℂ) (K : ℝ) (h : ∀ φ, ‖L (jE d r φ)‖ ≤ K * d.weightedL2Norm r φ.1) (ψ) :
    ‖L ψ‖ ≤ K * ‖ψ‖ :=
  (denseRange_jE r).induction_on ψ (isClosed_le (by fun_prop) (by fun_prop)) fun φ => by rw [norm_weightedEmbedding]; exact h φ
theorem rapidE (h : d.ℋ) (T M : ℝ) (hM : 0 ≤ M) : ∃ C, ∀ ψ,
    (∀ j ≠ d.p, d.constantTerm₂ j (ConvolutionFunctionMap hf r h ψ) = 0) → (∀ y, T < d.H y → d.constantTerm₂ d.p (ConvolutionFunctionMap hf r h ψ) y = 0) →
    d.Bd (-M) (C * ‖ψ‖) (ConvolutionFunctionMap hf r h ψ) := by
  obtain ⟨C, hC⟩ := decay hf h r T M hM
  refine ⟨C, fun ψ hQ hP x => ?_⟩
  obtain ⟨y, hy, h1 | ⟨j, hj, h1⟩⟩ := hC x
  · rw [← hy _ (Rf_mem_functionSpace hf r h ψ), mul_right_comm]
    exact le_dense r (ev hf r h y) _ (fun φ => by
      have := h1 φ.1 φ.2
      rwa [← Rf_jE_eq_R hf r] at this) ψ
  · have : d.constantTerm₂ j (ConvolutionFunctionMap hf r h ψ) y = 0 := by
      by_cases e : j = d.p
      · exact e ▸ hP y (hj e)
      · rw [hQ j e]; rfl
    have h2 := le_dense r (ev hf r h y - mkL hf r (boundedFunctional_constantTerm hf.basic j y) h) _ (fun φ => by
      have := h1 φ.1 φ.2
      rwa [← Rf_jE_eq_R hf r] at this) ψ
    rw [sub_apply, mkL_apply, this, sub_zero] at h2
    rw [← hy _ (Rf_mem_functionSpace hf r h ψ), mul_right_comm]; exact h2
theorem smallE (hr : 0 ≤ r) (h : d.ℋ) (T : ℝ) (δ : ℝ) (hδ : 0 < δ) : ∃ xs : Finset X, ∀ ψ,
    (∀ j ≠ d.p, d.constantTerm₂ j (ConvolutionFunctionMap hf r h ψ) = 0) → (∀ y, T < d.H y → d.constantTerm₂ d.p (ConvolutionFunctionMap hf r h ψ) y = 0) →
    (∀ x ∈ xs, ev hf r h x ψ = 0) → ‖ExtendedHecke hf r h ψ‖ ≤ δ * ‖ψ‖ := by
  obtain ⟨C₀, h0, hC₀⟩ := hf.basic.nE_le r
  obtain ⟨C, hC⟩ := rapidE hf r h T 1 zero_le_one
  set η := δ / (C₀ + 1) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨xs, hxs⟩ := hf.hecke.equi h r (|C| / η) η η0
  refine ⟨xs, fun ψ hQ hP hx => ?_⟩
  have b : d.Bd 0 (η * ‖ψ‖) (ConvolutionFunctionMap hf r h ψ) := fun x => by
    rw [Real.rpow_zero, mul_one]
    by_cases hn : d.nrm x ≤ |C| / η
    · obtain ⟨x', hx', c, hc⟩ := hxs x hn
      have h2 := le_dense r (ev hf r h x - c • ev hf r h x') _ (fun φ => by
        have := hc φ.1 φ.2
        rwa [← Rf_jE_eq_R hf r] at this) ψ
      rwa [sub_apply, smul_apply, hx x' hx', smul_zero, sub_zero] at h2
    · refine (hC ψ hQ hP x).trans ?_
      have n0 : 0 < d.nrm x := one_pos.trans_le (hf.basic.nrm_ge x)
      rw [not_le, div_lt_iff₀ η0] at hn
      rw [Real.rpow_neg_one, mul_right_comm, ← div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ n0]
      linarith [le_abs_self C]
  rw [← weightedEmbedding_heckeRepresentative, norm_weightedEmbedding]
  refine (hC₀ _ _ (by positivity) (b.mono hf.basic hr le_rfl)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hη, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith
open Classical in
def jj (d : Data X) (r : ℝ) (φ : X → ℂ) : EmbeddingRangeClosure d r := if h : d.InWeightedL2 r φ then jE d r ⟨φ, h⟩ else 0
theorem totalEmbedding_eq_weightedEmbedding {r φ} (h : d.InWeightedL2 r φ) : jj d r φ = jE d r ⟨φ, h⟩ := dif_pos h
theorem analyticOnNhd_jj_of_differentiableOn (hb : d.Basic) [Nonempty X] (S : Set ℂ) (G : ℂ → X → ℂ) (B : ℝ) (hS : IsOpen S)
    (hd : ∀ x, DifferentiableOn ℂ (fun s => G s x) S) (hG : ∀ s ∈ S, G s ∈ d.𝒞 ∧ d.Bd r B (G s)) :
    AnalyticOnNhd ℂ (fun s => jj d r (G s)) S := by
  refine DifferentiableOn.analyticOnNhd (stHol X d hb _ r (jj d r) ?_ ?_ S G B hS hd hG) hS
  · intro φ a φ' b B B' h h' c
    have e := hb.inE a h
    have e' := hb.inE b h'
    rw [totalEmbedding_eq_weightedEmbedding e, totalEmbedding_eq_weightedEmbedding e', totalEmbedding_eq_weightedEmbedding ((d.WeightedFunctionSubmodule r).add_mem e ((d.WeightedFunctionSubmodule r).smul_mem c e')), ← map_smul, ← map_add]
    rfl
  · obtain ⟨C, _, hC⟩ := hb.nE_le r
    exact ⟨C, fun φ a B h => by
      rw [totalEmbedding_eq_weightedEmbedding (hb.inE a h), norm_weightedEmbedding]; exact hC φ B (h.nonneg hb (Classical.arbitrary X)) h⟩
end EisensteinContinuation
end
end
section
open MeasureTheory Filter Topology Metric
noncomputable section
namespace EisensteinContinuation
variable {X : Type} {d : Data X} (hf : d.Facts) (r : ℝ) (m : ℕ) (q : d.ℋ → ℕ → ℂ → ℂ) (f : X → ℂ)
def Hom (d : Data X) (ℓ : (X → ℂ) → ℂ) : Prop := (∃ c, d.IsRapidlyDecreasingCusp c ∧ ℓ = fun φ => d.ip φ c) ∨
  (∃ j x, j ≠ d.p ∧ ℓ = fun φ => d.constantTerm₂ j φ x) ∨
  ∃ x, ∃ c ∈ d.𝒵, ℓ = fun φ => d.leviInner (d.res (d.constantTerm₂ d.p φ) x) c
include hf in
theorem Hom.fn {ℓ} (h : Hom d ℓ) : Fn d ℓ := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨j, x, _, rfl⟩ | ⟨x, c, hc, rfl⟩
  exacts [boundedFunctional_peterssonInner hf.basic hc, boundedFunctional_constantTerm hf.basic j x, fn_res hf x hc]
def chi (d : Data X) (s : ℂ) (t : ℝ) : ℂ := Complex.exp ((s + d.ρ) * t)
abbrev Idx (d : Data X) (r : ℝ) : Type :=
  (d.ℋ × (EmbeddingRangeClosure d r →L[ℂ] ℂ)) ⊕ (d.ℋ × ℕ × {ℓ // Hom d ℓ}) ⊕ (d.ℋ × ℕ × ℝ × X)
def e4L (h : d.ℋ) (t : ℝ) (x : X) (s : ℂ) : EmbeddingRangeClosure d r →L[ℂ] ℂ :=
  mkL hf r (boundedFunctional_constantTerm hf.basic d.p (d.z t x)) h - chi d (-s) t • mkL hf r (boundedFunctional_constantTerm hf.basic d.p x) h
def eqL : Idx d r → ℂ → EmbeddingRangeClosure d r →L[ℂ] ℂ
  | .inl (h, lam) => fun s => ∑ i ∈ Finset.range m, q h i s • lam.comp (ExtendedHecke hf r h ^ i)
  | .inr (.inl (h, i, ℓ)) => fun _ => (mkL hf r (ℓ.2.fn hf) h).comp (ExtendedHecke hf r h ^ i)
  | .inr (.inr (h, i, t, x)) => fun s => (e4L hf r h t x s).comp (ExtendedHecke hf r h ^ i)
def eqR : Idx d r → ℂ → ℂ
  | .inl _ => fun _ => 0
  | .inr (.inl _) => fun _ => 0
  | .inr (.inr (h, i, t, x)) => fun s => (chi d s t - chi d (-s) t) * (d.R h)^[i + 1] (d.flatSection s f) x
def Sol (s : ℂ) (ψ : EmbeddingRangeClosure d r) : Prop := ∀ i, eqL hf r m q i s ψ = eqR r f i s
theorem chi_diff (t : ℝ) : Differentiable ℂ fun s => chi d s t := by unfold chi; fun_prop
theorem chi_diff' (t : ℝ) : Differentiable ℂ fun s => chi d (-s) t := by unfold chi; fun_prop
theorem differentiable_equationLhs (hq : ∀ h i, Differentiable ℂ (q h i)) (i) : Differentiable ℂ (eqL hf r m q i) := by
  rcases i with ⟨h, lam⟩ | ⟨h, i, ℓ⟩ | ⟨h, i, t, x⟩
  · unfold eqL
    exact Differentiable.fun_sum fun i _ => (hq h i).smul_const (lam.comp (ExtendedHecke hf r h ^ i))
  · exact differentiable_const _
  · have : Differentiable ℂ (e4L hf r h t x) :=
      (differentiable_const _).fun_sub ((chi_diff' (d := d) t).smul_const _)
    exact this.clm_comp (differentiable_const _)
include hf in
theorem differentiable_equationRhs (hw : f ∈ d.𝒲) (i : Idx d r) : Differentiable ℂ (eqR r f i) := by
  rcases i with ⟨h, lam⟩ | ⟨h, i, ℓ⟩ | ⟨h, i, t, x⟩
  · exact differentiable_const _
  · exact differentiable_const _
  · exact ((chi_diff t).sub (chi_diff' t)).mul (differentiable_hecke_iterate_flatSection hf h _ hw x)
def co (h : d.ℋ) (s : ℂ) (i : ℕ) : ℂ := -(q h (i + 1) s / q h 0 s)
theorem co_sum {V : Type} [AddCommGroup V] [Module ℂ V] (h : d.ℋ) (s : ℂ) (h0 : q h 0 s ≠ 0) (v : ℕ → V)
    (hv : ∑ i ∈ Finset.range (m + 1), q h i s • v i = 0) :
    ∑ i ∈ Finset.range m, co q h s i • v (i + 1) = v 0 := by
  rw [Finset.sum_range_succ', add_eq_zero_iff_eq_neg] at hv
  have : ∑ i ∈ Finset.range m, co q h s i • v (i + 1) =
      -(q h 0 s)⁻¹ • ∑ i ∈ Finset.range m, q h (i + 1) s • v (i + 1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, co]; congr 1; ring
  rw [this, hv, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
def PP (h : d.ℋ) (s : ℂ) : EmbeddingRangeClosure d r →L[ℂ] EmbeddingRangeClosure d r := ∑ i ∈ Finset.range m, co q h s i • ExtendedHecke hf r h ^ i
theorem PP_eq_sum_smul_RE_pow (h s ψ) : PP hf r m q h s ψ = ∑ i ∈ Finset.range m, co q h s i • (ExtendedHecke hf r h ^ i) ψ := by
  simp [PP]
theorem analyticAt_PP (hq : ∀ h i, Differentiable ℂ (q h i)) (h) {s₀} (h0 : q h 0 s₀ ≠ 0) :
    AnalyticAt ℂ (PP hf r m q h) s₀ :=
  Finset.analyticAt_fun_sum _ fun i _ =>
    (((hq h (i + 1)).analyticAt s₀).div ((hq h 0).analyticAt s₀) h0).neg.smul analyticAt_const
variable {hf r m q f}
theorem Sol.fix {s ψ} (hs : Sol hf r (m + 1) q f s ψ) {h} (h0 : q h 0 s ≠ 0) :
    ExtendedHecke hf r h (PP hf r m q h s ψ) = ψ := by
  have e : ∑ i ∈ Finset.range (m + 1), q h i s • (ExtendedHecke hf r h ^ i) ψ = 0 := by
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℂ) _).2 fun lam => ?_
    simpa [eqL, eqR] using hs (.inl (h, lam))
  have := co_sum m q h s h0 (fun i => (ExtendedHecke hf r h ^ i) ψ) e
  rw [PP_eq_sum_smul_RE_pow, map_sum]
  simpa [pow_succ'] using this
theorem Sol.solution_smooth_constantTerm (hw : f ∈ d.𝒲) {s ψ} (hs : Sol hf r (m + 1) q f s ψ) {h} (h0 : q h 0 s ≠ 0)
    (hq : ∑ i ∈ Finset.range (m + 1), q h i s • (d.R h)^[i] (d.flatSection s f) = 0) :
    ∃ χ, d.InWeightedL2 r χ ∧ jj d r (d.R h χ) = ψ ∧ (∀ ℓ, Hom d ℓ → ℓ (d.R h χ) = 0) ∧
      ∃ w ∈ d.𝒲, d.constantTerm₂ d.p (d.R h χ) = d.flatSection s f + d.flatSection (-s) w := by
  set Φ := ConvolutionFunctionMap hf r h (PP hf r m q h s ψ) with hΦ
  have hE : d.InWeightedL2 r Φ := inE_Rf hf r h _
  have j1 : jE d r ⟨Φ, hE⟩ = ψ := (weightedEmbedding_heckeRepresentative hf r h _).trans (hs.fix h0)
  set χ : d.WeightedFunctionSubmodule r := ∑ i ∈ Finset.range m, co q h s i • ⟨_, hf.hecke.iterate_E h i hE⟩ with hχ
  have j2 : jE d r χ = PP hf r m q h s ψ := by
    rw [PP_eq_sum_smul_RE_pow, hχ, map_sum, ← j1]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, extendedHecke_pow_weightedEmbedding]
  have e : d.R h χ.1 = Φ := by rw [← Rf_jE_eq_R hf r, j2]
  have hom : ∀ ℓ, Hom d ℓ → ℓ Φ = 0 := fun ℓ hl => by
    rw [hΦ, ← mkL_apply hf r (hl.fn hf), PP_eq_sum_smul_RE_pow, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : mkL hf r (hl.fn hf) h ((ExtendedHecke hf r h ^ i) ψ) = 0 := hs (.inr (.inl (h, i, ⟨ℓ, hl⟩)))
    rw [map_smul, this, smul_zero]
  refine ⟨χ.1, χ.2, by rw [e, totalEmbedding_eq_weightedEmbedding hE, j1], by rw [e]; exact hom, exists_constantTerm_eq_flatSection_add hf hw χ.2 ?_ ?_ ?_⟩
  · intro j hj; rw [e]; exact funext fun x => hom _ (.inr (.inl ⟨j, x, hj, rfl⟩))
  · intro t x
    rw [e]
    have a : e4L hf r h t x s (PP hf r m q h s ψ) = (chi d s t - chi d (-s) t) * d.flatSection s f x := by
      have a0 : _ = d.flatSection s f x := congrFun (co_sum m q h s h0 (fun i => (d.R h)^[i] (d.flatSection s f)) hq) x
      rw [← a0, PP_eq_sum_smul_RE_pow, map_sum,
        Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : e4L hf r h t x s ((ExtendedHecke hf r h ^ i) ψ) = _ := hs (.inr (.inr (h, i, t, x)))
      rw [map_smul, this]
      simp only [eqR, Pi.smul_apply, smul_eq_mul]; ring
    exact a
  · intro x c hc; rw [e]; exact hom _ (.inr (.inr ⟨x, c, hc, rfl⟩))
theorem Fn.sub {ℓ} (hl : Fn d ℓ) (hb : d.Basic) {r r' B B' φ φ'} (a : φ ∈ d.𝒞) (b : φ' ∈ d.𝒞)
    (h : d.Bd r B φ) (h' : d.Bd r' B' φ') : ℓ (φ - φ') = ℓ φ - ℓ φ' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ', hl.add (max r r') _ _ _ a _ (d.𝒞.smul_mem _ b)
    (h.mono hb (le_max_left _ _) le_rfl) ((h'.mono hb (le_max_right _ _) le_rfl).smul _), hl.smul]
  ring
theorem Sol.unique (hw : f ∈ d.𝒲) {s : ℂ} (hρ : d.ρ < s.re) {ψ ψ'} (hs : Sol hf r (m + 1) q f s ψ)
    (hs' : Sol hf r (m + 1) q f s ψ') {h} (h0 : q h 0 s ≠ 0)
    (hq : ∑ i ∈ Finset.range (m + 1), q h i s • (d.R h)^[i] (d.flatSection s f) = 0) : ψ = ψ' := by
  obtain ⟨χ, hE, hj, hom, w, hwW, hP⟩ := hs.solution_smooth_constantTerm hw h0 hq
  obtain ⟨χ', hE', hj', hom', w', hwW', hP'⟩ := hs'.solution_smooth_constantTerm hw h0 hq
  obtain ⟨C, r', hC⟩ := hf.hecke.pt h r
  have e := hf.hecke.sub h (hf.basic.C_le hE.1) (hf.basic.C_le hE'.1)
  have m1 := hf.hecke.mem_C h χ hE.1
  have m2 := hf.hecke.mem_C h χ' hE'.1
  have hom2 : ∀ ℓ, Hom d ℓ → ℓ (d.R h (χ - χ')) = 0 := fun ℓ hl => by
    rw [e, (hl.fn hf).sub hf.basic m1 m2 (hC χ hE) (hC χ' hE'), hom ℓ hl, hom' ℓ hl, sub_zero]
  have := constantTermVanishingCriterion_holds X d hf (-s) (by simpa using hρ) (w - w') (d.𝒲.sub_mem hwW hwW') h r (χ - χ')
    ((d.WeightedFunctionSubmodule r).sub_mem hE hE') (fun j hj => funext fun x => hom2 _ (.inr (.inl ⟨j, x, hj, rfl⟩)))
    (by
      rw [e, hf.basic.constantTerm_sub _ m1 m2, hP, hP']
      funext x; simp only [Pi.sub_apply, Pi.add_apply, Data.flatSection_apply]; ring)
    (fun c hc => hom2 _ (.inl ⟨c, hc, rfl⟩))
  rw [e, sub_eq_zero] at this
  rw [← hj, ← hj', this]
theorem fl_apply_z_eq_chi_mul (hf : d.Facts) {w} (hw : w ∈ d.𝒲) (s t x) : d.flatSection s w (d.z t x) = chi d s t * d.flatSection s w x := by
  simp only [Data.flatSection_apply, hf.basic.H_z, hf.sec.z w hw, chi, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  ring
theorem sol_eis (hw : f ∈ d.𝒲) {s : ℂ} (hρ : d.ρ < s.re) (hE : d.InWeightedL2 r (d.EisensteinSum (d.flatSection s f)))
    (hq : ∀ h, ∑ i ∈ Finset.range m, q h i s • (d.R h)^[i] (d.flatSection s f) = 0) :
    Sol hf r m q f s (jj d r (d.EisensteinSum (d.flatSection s f))) := by
  have ad := Data.adm_exp hρ
  have W := fun h i => flatSection_hecke_iterate_mem_sectionSpace hf h i s hw
  have e0 : ∀ h i, (d.R h)^[i] (d.flatSection s f) = d.flatSection s (d.flatSection (-s) ((d.R h)^[i] (d.flatSection s f))) := fun h i => by
    rw [Data.flatSection_flatSection, add_neg_cancel, Data.flatSection_zero]
  have e1 : ∀ h i, (d.R h)^[i] (d.EisensteinSum (d.flatSection s f)) = d.EisensteinSum (d.flatSection s (d.flatSection (-s) ((d.R h)^[i] (d.flatSection s f)))) :=
    fun h i => by rw [iterate_eis hf h i hρ hw, ← e0]
  have cP : ∀ w ∈ d.𝒲, ∃ w' ∈ d.𝒲, d.constantTerm₂ d.p (d.EisensteinSum (d.flatSection s w)) = d.flatSection s w + d.flatSection (-s) w' := fun w hw => by
    obtain ⟨w', h1, h2⟩ := Mop_W hf hρ hw
    exact ⟨w', h1, h2 ▸ hf.bruhat.ctP _ ad w hw⟩
  rw [totalEmbedding_eq_weightedEmbedding hE]
  rintro (⟨h, lam⟩ | ⟨h, i, ℓ, hl⟩ | ⟨h, i, t, x⟩)
  · have a : ∑ i ∈ Finset.range m, q h i s • (ExtendedHecke hf r h ^ i) (jE d r ⟨_, hE⟩) = 0 := by
      simp only [extendedHecke_pow_weightedEmbedding, ← map_smul, ← map_sum]
      rw [← (jE d r).map_zero]
      congr 1
      refine Subtype.ext ?_
      have b : ∑ i ∈ Finset.range m, q h i s • (⟨_, W h i⟩ : d.𝒲) = 0 := Subtype.ext (by
        have := congrArg (d.flatSection (-s)) (hq h)
        rw [flatSection_finset_sum] at this
        simp only [Data.flatSection_smul] at this
        rw [Submodule.coe_sum]
        refine this.trans ?_
        funext x; simp [Data.flatSection_apply])
      have := congrArg (EisensteinSeriesLinearMap hf ad) b
      rw [map_sum, map_zero] at this
      rw [Submodule.coe_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
      rw [map_smul, Submodule.coe_smul]
      exact congrArg _ (e1 h i)
    have := congrArg lam a
    simpa [eqL, eqR] using this
  · change ℓ (ConvolutionFunctionMap hf r h ((ExtendedHecke hf r h ^ i) _)) = 0
    rw [Rf_RE_pow_jE_eq_iterate, e1]
    rcases hl with ⟨c, hc, rfl⟩ | ⟨j, x, hj, rfl⟩ | ⟨x, c, hc, rfl⟩
    · exact hf.bruhat.unfoldingOrthogonalCusp s hρ _ (W h _) c hc
    · exact congrFun (hf.bruhat.ctQ _ ad _ (W h _) j hj) x
    · obtain ⟨w', h1, h2⟩ := cP _ (W h (i + 1))
      have i1 := res_W_int hf (W h (i + 1)) s x hc
      have i2 := res_W_int hf h1 (-s) x hc
      beta_reduce
      rw [h2, res_add, leviInner_add_left i1.1 i2.1, i1.2, i2.2, add_zero]
  · change d.constantTerm₂ d.p (ConvolutionFunctionMap hf r h ((ExtendedHecke hf r h ^ i) _)) (d.z t x) -
      chi d (-s) t * d.constantTerm₂ d.p (ConvolutionFunctionMap hf r h ((ExtendedHecke hf r h ^ i) _)) x = (_ - _) * _
    obtain ⟨w', h1, h2⟩ := cP _ (W h (i + 1))
    rw [Rf_RE_pow_jE_eq_iterate, e1, h2, Pi.add_apply, Pi.add_apply, fl_apply_z_eq_chi_mul hf (W h _), fl_apply_z_eq_chi_mul hf h1, ← e0]
    ring
end EisensteinContinuation
end
end
section
open MeasureTheory Filter Topology Metric
noncomputable section
namespace EisensteinContinuation
variable {X : Type} {d : Data X}
def cutoffExponential (s : ℂ) (t : ℝ) : ℂ := (max 0 (min 1 t) : ℝ) * Complex.exp (s * t)
theorem norm_bet_le_exp {s : ℂ} {R : ℝ} (hs : s.re ≤ R) (t : ℝ) : ‖cutoffExponential s t‖ ≤ Real.exp (R * t) := by
  rcases le_total t 0 with h | h
  · have : max 0 (min 1 t) = 0 := max_eq_left ((min_le_right _ _).trans h)
    simp [cutoffExponential, this, (Real.exp_pos _).le]
  · rw [cutoffExponential, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg (le_max_left _ _)]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (max_le zero_le_one (min_le_left _ _))).trans ?_
    simpa using mul_le_mul_of_nonneg_right hs h
theorem adm_bet_apply (s : ℂ) : d.Adm (cutoffExponential s) :=
  ⟨by unfold cutoffExponential; fun_prop, 1, max s.re (d.ρ + 1), lt_max_of_lt_right (lt_add_one _), fun t => by
    rw [one_mul]; exact norm_bet_le_exp (le_max_left _ _) t⟩
theorem theta_P (hf : d.Facts) (s) {w} (hw : w ∈ d.𝒲) (x) (hx : 1 < d.H x) :
    d.constantTerm₂ d.p (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) w)) x = d.flatSection s w x := by
  rw [hf.bruhat.ctP _ (adm_bet_apply s) w hw, Pi.add_apply]
  have : ∀ u, d.mulHeightFunction (cutoffExponential s) w (d.wu u x) = 0 := fun u => by
    have : max 0 (min 1 (d.H (d.wu u x))) = 0 :=
      max_eq_left ((min_le_right _ _).trans ((hf.ineq u x).trans (by linarith)))
    simp [Data.mulHeightFunction, cutoffExponential, this]
  simp only [Data.IntertwiningOperator, this, integral_zero, mul_zero, add_zero]
  simp [Data.mulHeightFunction, cutoffExponential, Data.flatSection_apply, min_eq_left hx.le]
def ConstantTermKernel₂ (hf : d.Facts) (r : ℝ) (h : d.ℋ) (c : ℝ) : Submodule ℂ (EmbeddingRangeClosure d r) :=
  (⨅ (i : ℕ) (j : {j // j ≠ d.p}) (x : X),
    LinearMap.ker ((mkL hf r (boundedFunctional_constantTerm hf.basic j.1 x) h).comp (ExtendedHecke hf r h ^ i)).toLinearMap) ⊓
  ⨅ (i : ℕ) (x : {x // 1 + (i + 1 : ℕ) * c < d.H x}),
    LinearMap.ker ((mkL hf r (boundedFunctional_constantTerm hf.basic d.p x.1) h).comp (ExtendedHecke hf r h ^ i)).toLinearMap
theorem isClosed_constantTermKernel (hf : d.Facts) (r h c) : IsClosed (ConstantTermKernel₂ hf r h c : Set (EmbeddingRangeClosure d r)) := by
  simp only [ConstantTermKernel₂, Submodule.coe_inf, Submodule.coe_iInf]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    ContinuousLinearMap.isClosed_ker _).inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    ContinuousLinearMap.isClosed_ker _)
theorem mem_constantTermKernel_iff {hf : d.Facts} {r h c} {ψ : EmbeddingRangeClosure d r} : ψ ∈ ConstantTermKernel₂ hf r h c ↔
    (∀ (i : ℕ) j, j ≠ d.p → ∀ x, mkL hf r (boundedFunctional_constantTerm hf.basic j x) h ((ExtendedHecke hf r h ^ i) ψ) = 0) ∧
    ∀ (i : ℕ) x, 1 + (i + 1 : ℕ) * c < d.H x → mkL hf r (boundedFunctional_constantTerm hf.basic d.p x) h ((ExtendedHecke hf r h ^ i) ψ) = 0 := by
  simp only [ConstantTermKernel₂, Submodule.mem_inf, Submodule.mem_iInf, Subtype.forall]
  rfl
theorem finType (hf : d.Facts) [Nonempty X] {r R : ℝ} (hr : 0 ≤ r) {m q f} (hw : f ∈ d.𝒲)
    (hq : ∀ h i, Differentiable ℂ (q h i))
    (hq' : ∀ h s, ∑ i ∈ Finset.range (m + 1), q h i s • (d.R h)^[i] (d.flatSection s f) = 0)
    (hθ : ∀ w ∈ d.𝒲, (∀ s : ℂ, |s.re| < R → d.InWeightedL2 r (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) w))) ∧
      AnalyticOnNhd ℂ (fun s => jj d r (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) w))) {s | |s.re| < R})
    {s₀ : ℂ} (hs₀ : |s₀.re| < R) {h} (h0 : q h 0 s₀ ≠ 0) :
    ∃ (k : ℕ) (v : Fin k → ℂ → EmbeddingRangeClosure d r), (∀ j, AnalyticAt ℂ (v j) s₀) ∧ ∀ᶠ s in 𝓝 s₀, ∀ ψ,
      Sol hf r (m + 1) q f s ψ → ψ ∈ Submodule.span ℂ (Set.range fun j => v j s) := by
  have := hf.sec.fd
  obtain ⟨c, hc⟩ := exists_hecke_iterate_eq_zero_of_height_gt hf h
  set b := Module.finBasis ℂ d.𝒲
  set K := ‖PP hf r m q h s₀‖
  obtain ⟨xs, hxs⟩ := smallE hf r hr h (1 + m * |c|) (1 / 2 / (K + 1)) (by positivity)
  obtain ⟨k, v, hv, hev⟩ := finite_type (ConstantTermKernel₂ hf r h c) (isClosed_constantTermKernel hf r h c)
    (fun s => ExtendedHecke hf r h * PP hf r m q h s) s₀ (analyticAt_const.mul (analyticAt_PP hf r m q hq h h0))
    (fun x : xs => (ev hf r h x.1).comp (PP hf r m q h s₀)) (fun φ hφ hl => by
      rw [mem_constantTermKernel_iff] at hφ
      refine (hxs (PP hf r m q h s₀ φ) (fun j hj => funext fun x => ?_) (fun y hy => ?_)
        fun x hx => hl ⟨x, hx⟩).trans ?_
      · rw [← mkL_apply hf r (boundedFunctional_constantTerm hf.basic j x), PP_eq_sum_smul_RE_pow, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hφ.1 i j hj, smul_zero]
      · rw [← mkL_apply hf r (boundedFunctional_constantTerm hf.basic d.p y), PP_eq_sum_smul_RE_pow, map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_smul, hφ.2 i y (lt_of_le_of_lt ?_ hy), smul_zero]
        have : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Finset.mem_range.1 hi
        have := mul_le_mul this (le_abs_self c)
        nlinarith [le_abs_self c, abs_nonneg c, (Nat.cast_nonneg (i + 1) : (0 : ℝ) ≤ _)]
      · have := (PP hf r m q h s₀).le_opNorm φ
        have k0 : 0 ≤ K := norm_nonneg _
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg φ])
    (fun o : Option (Fin (Module.finrank ℂ d.𝒲)) => o.elim (fun s => jj d r (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) f)))
      fun k s => jj d r (d.EisensteinSum (d.mulHeightFunction (cutoffExponential (-s)) (b k).1))) (by
      rintro (_ | k)
      · exact (hθ f hw).2 s₀ hs₀
      · exact AnalyticAt.comp (g := fun s => jj d r (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) (b k).1))) (f := fun s => -s)
          ((hθ _ (b k).2).2 (-s₀) (by simpa using hs₀)) (by fun_prop))
  refine ⟨k, v, hv, ?_⟩
  have o : IsOpen {s : ℂ | |s.re| < R} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hev, (hq h 0).continuous.continuousAt.eventually_ne h0, o.mem_nhds hs₀] with s hs s0 sR ψ hψ
  refine hs ψ (hψ.fix s0) ?_
  obtain ⟨χ, hE, hj, hom, w, hwW, hP⟩ := hψ.solution_smooth_constantTerm hw s0 (hq' h s)
  have sR' : |(-s).re| < R := by simpa using sR
  have E1 := (hθ f hw).1 s sR
  have E2 := (hθ w hwW).1 (-s) sR'
  have E0 : d.InWeightedL2 r (d.R h χ) := hf.hecke.iterate_E h 1 hE
  refine ⟨jE d r ⟨_, E1⟩ + jE d r ⟨_, E2⟩, Submodule.add_mem _
    (Submodule.subset_span ⟨none, totalEmbedding_eq_weightedEmbedding E1⟩) ?_, ?_⟩
  · have e : (⟨_, E2⟩ : d.WeightedFunctionSubmodule r) = ∑ k, b.repr ⟨w, hwW⟩ k • ⟨_, (hθ _ (b k).2).1 (-s) sR'⟩ := by
      refine Subtype.ext ?_
      have := congrArg (EisensteinSeriesLinearMap hf (adm_bet_apply (-s))) (b.sum_repr ⟨w, hwW⟩)
      rw [map_sum] at this
      rw [Submodule.coe_sum]
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl)
    rw [e, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some k, totalEmbedding_eq_weightedEmbedding _⟩)
  · rw [← hj, totalEmbedding_eq_weightedEmbedding E0, ← map_add, ← map_sub, mem_constantTermKernel_iff]
    have mC := d.𝒞.sub_mem E0.1 (d.𝒞.add_mem E1.1 E2.1)
    have ec : ∀ j, d.constantTerm₂ j (d.R h χ - (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) f) + d.EisensteinSum (d.mulHeightFunction (cutoffExponential (-s)) w))) = _ := fun j => by
      rw [hf.basic.constantTerm_sub j E0.1 (d.𝒞.add_mem E1.1 E2.1), hf.basic.constantTerm_add₂ j E1.1 E2.1]
    refine ⟨fun i j hj x => ?_, fun i x hx => ?_⟩
    · rw [mkL_apply, Rf_RE_pow_jE_eq_iterate]
      refine (congrFun (hf.hecke.iterate_constantTerm₂ h _ j mC) x).trans ?_
      rw [ec, hf.bruhat.ctQ _ (adm_bet_apply s) f hw j hj, hf.bruhat.ctQ _ (adm_bet_apply (-s)) w hwW j hj,
        show d.constantTerm₂ j (d.R h χ) = 0 from funext fun x => hom _ (.inr (.inl ⟨j, x, hj, rfl⟩))]
      rw [add_zero, sub_zero, Function.iterate_fixed (hf.hecke.zero h)]; rfl
    · rw [mkL_apply, Rf_RE_pow_jE_eq_iterate]
      refine (congrFun (hf.hecke.iterate_constantTerm₂ h _ _ mC) x).trans ?_
      refine hc (i + 1) 1 _ (fun y hy => ?_) x hx
      rw [ec, Pi.sub_apply, Pi.add_apply, theta_P hf s hw y hy, theta_P hf (-s) hwW y hy, hP]
      simp
theorem stStrip_of (hP : MeromorphicContinuationPrinciple) (hQ : StQ) : StStrip := by
  intro X d hf f hw R hR
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun _ _ _ => Subsingleton.elim _ _, fun s₀ _ => ⟨0, 0, ⟨1, one_pos, fun x => hX.elim x,
      fun _ _ => zero_mem _, 0, 0, fun _ _ x => hX.elim x⟩, by simp⟩⟩
  obtain ⟨m, q, hq, hq', hm, hq0⟩ := hQ X d hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  obtain ⟨r₀, hr₀⟩ := stEis X d hf (d.ρ + 1) (lt_add_one _) R (by linarith)
  set r := max r₀ 0
  have ρ0 := hf.basic.ρ_nonneg
  have oU : IsOpen {s : ℂ | |s.re| < R} := isOpen_lt (by fun_prop) continuous_const
  have oV : IsOpen {s : ℂ | d.ρ + 1 < s.re ∧ s.re < d.ρ + 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hθ : ∀ w ∈ d.𝒲, (∀ s : ℂ, |s.re| < R → d.InWeightedL2 r (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) w))) ∧
      AnalyticOnNhd ℂ (fun s => jj d r (d.EisensteinSum (d.mulHeightFunction (cutoffExponential s) w))) {s | |s.re| < R} := fun w hw => by
    obtain ⟨h1, B, h2⟩ := hr₀ w hw _ cutoffExponential oU (fun t => by unfold cutoffExponential; fun_prop) fun s hs t =>
      (norm_bet_le_exp ((le_abs_self _).trans (le_of_lt hs)) t).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have := fun s hs => And.intro (hf.bruhat.mem _ (adm_bet_apply s) w hw)
      ((h2 s hs).mono hf.basic (le_max_left r₀ 0) le_rfl)
    exact ⟨fun s hs => hf.basic.inE (this s hs).1 (this s hs).2, analyticOnNhd_jj_of_differentiableOn r hf.basic _ _ B oU h1 this⟩
  have hE : ∀ s : ℂ, d.ρ + 1 < s.re ∧ s.re < d.ρ + 2 → d.InWeightedL2 r (d.EisensteinSum (d.flatSection s f)) := fun s hs => by
    obtain ⟨_, B, h2⟩ := hr₀ f hw _ (fun s t => Complex.exp (s * t)) oV (fun t => by fun_prop) fun s hs t => by
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rcases le_total t 0 with h | h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith [hs.1])) (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith [hs.2]))
    exact hf.basic.inE (hf.bruhat.mem _ (Data.adm_exp (by linarith [hs.1])) f hw)
      ((h2 s hs).mono hf.basic (le_max_left r₀ 0) le_rfl)
  have uq : ∀ s : ℂ, d.ρ + 1 < s.re ∧ s.re < d.ρ + 2 → ∀ ψ, Sol hf r (m + 1) q f s ψ →
      ψ = jj d r (d.EisensteinSum (d.flatSection s f)) := fun s hs ψ hψ => by
    obtain ⟨h, h0⟩ := hq0 s
    exact hψ.unique hw (by linarith [hs.1]) (sol_eis hw (by linarith [hs.1]) (hE s hs)
      fun h => (hq' h s f hw).1) h0 (hq' h s f hw).1
  have cU : Convex ℝ {s : ℂ | |s.re| < R} := by
    have : {s : ℂ | |s.re| < R} = {s : ℂ | -R < s.re} ∩ {s : ℂ | s.re < R} := by
      ext s; simp [abs_lt]
    rw [this]; exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  obtain ⟨ψ, hmer, hV, hsol⟩ := hP (EmbeddingRangeClosure d r) (Idx d r) _ _ (eqL hf r (m + 1) q) (eqR r f) oU cU.isPreconnected
    (fun i s _ => (differentiable_equationLhs hf r _ q hq i).analyticAt s) (fun i s _ => (differentiable_equationRhs hf r f hw i).analyticAt s)
    (fun s₀ hs₀ => by
      obtain ⟨h, h0⟩ := hq0 s₀
      exact finType hf (le_max_right _ _) hw hq (fun h s => (hq' h s f hw).1) hθ hs₀ h0) oV
    ⟨(d.ρ + 3 / 2 : ℝ), by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; constructor <;> linarith⟩
    (fun s hs => by
      simp only [Set.mem_ofPred_eq, abs_lt] at hs ⊢; constructor <;> linarith [hs.1, hs.2])
    (fun s hs => ⟨_, sol_eis hw (by linarith [hs.1]) (hE s hs) fun h => (hq' h s f hw).1, uq s hs⟩)
  set e : ℂ → X → ℂ := fun s => Classical.epsilon fun Φ => d.InWeightedL2 r Φ ∧ jj d r Φ = ψ s with he
  have eq : ∀ s Φ, d.InWeightedL2 r Φ → jj d r Φ = ψ s → e s = Φ := fun s Φ h1 h2 => by
    have := Classical.epsilon_spec (p := fun Φ => d.InWeightedL2 r Φ ∧ jj d r Φ = ψ s) ⟨Φ, h1, h2⟩
    have e2 := (totalEmbedding_eq_weightedEmbedding this.1).symm.trans ((this.2.trans h2.symm).trans (totalEmbedding_eq_weightedEmbedding h1))
    exact congrArg Subtype.val (jE_injective hf.basic r e2)
  refine ⟨e, fun s h1 h2 => eq s _ (hE s ⟨h1, h2⟩) (uq s ⟨h1, h2⟩ _ (hV s ⟨h1, h2⟩)).symm, fun s₀ hs₀ => ?_⟩
  obtain ⟨h, h0⟩ := hq0 s₀
  obtain ⟨k, hk⟩ := hmer s₀ hs₀
  set g : ℂ → EmbeddingRangeClosure d r := fun s => PP hf r m q h s ((s - s₀) ^ k • ψ s) with hg
  have ag : AnalyticAt ℂ g s₀ :=
    ((ContinuousLinearMap.id ℂ (EmbeddingRangeClosure d r →L[ℂ] EmbeddingRangeClosure d r)).analyticAt_bilinear (_, _)).comp₂
      (analyticAt_PP hf r m q hq h h0) hk
  refine ⟨k, fun s => ConvolutionFunctionMap hf r h (g s), ?_, ?_⟩
  · obtain ⟨C, r', C0, hC⟩ := (Rf_jE_and_bound hf r h).2
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ag.eventually_analyticAt.and
      (ag.continuousAt.norm.eventually_lt_const (lt_add_one _)))
    refine ⟨δ, hδ, fun x s hs => ((ev hf r h x).differentiableAt.comp s
      (hb s hs).1.differentiableAt).differentiableWithinAt, fun s _ => Rf_mem_functionSpace hf r h _,
      C * (‖g s₀‖ + 1), r', fun s hs => (hC (g s)).mono hf.basic le_rfl ?_⟩
    exact mul_le_mul_of_nonneg_left (hb s hs).2.le C0
  · filter_upwards [hsol s₀ hs₀, mem_nhdsWithin_of_mem_nhds
      ((hq h 0).continuous.continuousAt.eventually_ne h0)] with s hs s0
    rw [eq s _ (inE_Rf hf r h (PP hf r m q h s (ψ s))) (by
      rw [totalEmbedding_eq_weightedEmbedding (inE_Rf hf r h _), weightedEmbedding_heckeRepresentative]; exact Sol.fix hs s0), hg]
    simp only [map_smul]
end EisensteinContinuation
end
end
section
open Filter Topology
noncomputable section
namespace EisensteinContinuation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {ι : Type}
lemma analyticAt_clm_apply {μ : ℂ → E →L[ℂ] ℂ} {g : ℂ → E} {x : ℂ} (hμ : AnalyticAt ℂ μ x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun s => μ s (g s)) x :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear (μ x, g x)).comp₂ hμ hg
lemma meromorphicAt_clm_apply {μ : ℂ → E →L[ℂ] ℂ} {g : ℂ → E} {x : ℂ} (hμ : AnalyticAt ℂ μ x) (hg : MeromorphicAt g x) :
    MeromorphicAt (fun s => μ s (g s)) x := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, ?_⟩
  have := analyticAt_clm_apply hμ hn
  simpa using this
lemma unif {U : Set ℂ} (hU : IsOpen U) {μ : ι → ℂ → E →L[ℂ] ℂ} {c : ι → ℂ → ℂ}
    (hμ : ∀ i, AnalyticOnNhd ℂ (μ i) U) (hc : ∀ i, AnalyticOnNhd ℂ (c i) U) {x : ℂ} (hx : x ∈ U)
    {b : ℂ → E} (hb : MeromorphicAt b x) (h : ∀ i, ∃ᶠ s in 𝓝[≠] x, μ i s (b s) = c i s) :
    ∀ᶠ s in 𝓝[≠] x, ∀ i, μ i s (b s) = c i s := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hn.eventually_analyticAt.and (hU.mem_nhds hx))
  have key : ∀ i, Set.EqOn (fun s => μ i s ((s - x) ^ n • b s) - (s - x) ^ n * c i s) 0 (Metric.ball x δ) := by
    intro i
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (fun s hs => ?_)
      (convex_ball x δ).isPreconnected (Metric.mem_ball_self hδ) ((h i).mono fun s hs => by simp [hs])
    exact (analyticAt_clm_apply (hμ i s (hball s hs).2) (hball s hs).1).sub
      (((analyticAt_id.sub analyticAt_const).pow n).mul (hc i s (hball s hs).2))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with s hs hs' i
  have h1 := key i hs'
  have h2 : (s - x) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs)
  simp only [map_smul, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at h1
  exact mul_left_cancel₀ h2 h1
lemma key_local {U : Set ℂ} (hU : IsOpen U) {μ : ι → ℂ → E →L[ℂ] ℂ} {c : ι → ℂ → ℂ}
    (hμ : ∀ i, AnalyticOnNhd ℂ (μ i) U) (hc : ∀ i, AnalyticOnNhd ℂ (c i) U) {x : ℂ} (hx : x ∈ U)
    (hfr : ∃ᶠ s in 𝓝[≠] x, ∃! ψ, ∀ i, μ i s ψ = c i s) (k : ℕ) :
    ∀ (b : ℂ → E) (lam : Fin k → ℂ → E), MeromorphicAt b x → (∀ j, MeromorphicAt (lam j) x) →
    (∀ᶠ s in 𝓝[≠] x, ∀ ψ, (∀ i, μ i s ψ = c i s) → ∃ t : Fin k → ℂ, ψ = b s + ∑ j, t j • lam j s) →
    ∃ g : ℂ → E, MeromorphicAt g x ∧ ∀ᶠ s in 𝓝[≠] x, ∀ ψ, (∀ i, μ i s ψ = c i s) ↔ ψ = g s := by
  induction k with
  | zero =>
    intro b lam hb _ h
    have h' : ∀ᶠ s in 𝓝[≠] x, ∀ ψ, (∀ i, μ i s ψ = c i s) → ψ = b s :=
      h.mono fun s hs ψ hψ => by simpa using hs ψ hψ
    have h2 := unif hU hμ hc hx hb fun i => (hfr.and_eventually h').mono fun s ⟨⟨ψ, hψ, _⟩, hs⟩ =>
      hs ψ hψ ▸ hψ i
    refine ⟨b, hb, ?_⟩
    filter_upwards [h', h2] with s h1 h2 ψ
    exact ⟨h1 ψ, fun e => e ▸ h2⟩
  | succ k ih =>
    intro b lam hb hl h
    by_cases hA : ∀ i, ∃ᶠ s in 𝓝[≠] x, μ i s (lam 0 s) = 0
    · have h2 := unif hU hμ (c := fun _ _ => 0) (fun _ => analyticOnNhd_const) hx (hl 0) hA
      have h3 : lam 0 =ᶠ[𝓝[≠] x] 0 := by
        rw [← (hl 0).frequently_zero_iff_eventuallyEq_zero]
        refine (hfr.and_eventually h2).mono fun s ⟨⟨ψ, hψ, hu⟩, hs⟩ => ?_
        have := hu (ψ + lam 0 s) fun i => by rw [map_add, hψ i, hs i, add_zero]
        simpa using this
      refine ih b (fun j => lam j.succ) hb (fun j => hl _) ?_
      filter_upwards [h, h3] with s hs h0 ψ hψ
      obtain ⟨t, ht⟩ := hs ψ hψ
      refine ⟨fun j => t j.succ, ?_⟩
      rw [ht, Fin.sum_univ_succ, h0]; simp
    · push Not at hA
      obtain ⟨i, hi⟩ := hA
      have ha := hμ i x hx
      refine ih (fun s => b s + ((c i s - μ i s (b s)) / μ i s (lam 0 s)) • lam 0 s)
        (fun j s => lam j.succ s - (μ i s (lam j.succ s) / μ i s (lam 0 s)) • lam 0 s)
        (hb.add ((((hc i x hx).meromorphicAt.sub (meromorphicAt_clm_apply ha hb)).div (meromorphicAt_clm_apply ha (hl 0))).smul (hl 0)))
        (fun j => (hl _).sub (((meromorphicAt_clm_apply ha (hl _)).div (meromorphicAt_clm_apply ha (hl 0))).smul (hl 0))) ?_
      filter_upwards [h, hi] with s hs h0 ψ hψ
      obtain ⟨t, ht⟩ := hs ψ hψ
      refine ⟨fun j => t j.succ, ?_⟩
      have e := hψ i
      rw [ht, Fin.sum_univ_succ] at e
      simp only [map_add, map_sum, map_smul, smul_eq_mul] at e
      have e0 : t 0 = (c i s - μ i s (b s)) / μ i s (lam 0 s) -
          ∑ j : Fin k, t j.succ * (μ i s (lam j.succ s) / μ i s (lam 0 s)) := by
        simp only [← mul_div_assoc, ← Finset.sum_div]
        field_simp
        linear_combination e
      rw [ht, Fin.sum_univ_succ, e0]
      simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul, smul_smul]
      abel
theorem principleP : MeromorphicContinuationPrinciple := by
  intro E _ _ _ ι U V μ c hU hUc hμ hc hft hV ⟨v, hv⟩ hVU huniq
  set P : ℂ → Prop := fun s => ∃! ψ, ∀ i, μ i s ψ = c i s with hP
  have loc : ∀ x ∈ U, (∃ᶠ s in 𝓝[≠] x, P s) →
      ∃ g : ℂ → E, MeromorphicAt g x ∧ ∀ᶠ s in 𝓝[≠] x, ∀ ψ, (∀ i, μ i s ψ = c i s) ↔ ψ = g s := by
    intro x hx hfr
    obtain ⟨k, lam, hl, h⟩ := hft x hx
    refine key_local hU hμ hc hx hfr k 0 lam (MeromorphicAt.const 0 x) (fun j => (hl j).meromorphicAt) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h] with s hs ψ hψ
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs ψ hψ)
    exact ⟨t, by simp [ht]⟩
  have ev : ∀ x ∈ U, (∃ᶠ s in 𝓝[≠] x, P s) → ∀ᶠ s in 𝓝[≠] x, P s := fun x hx hfr => by
    obtain ⟨g, -, hg⟩ := loc x hx hfr
    exact hg.mono fun s hs => ⟨g s, (hs _).2 rfl, fun ψ hψ => (hs ψ).1 hψ⟩
  have all : U ⊆ {x | ∀ᶠ s in 𝓝[≠] x, P s} := by
    refine hUc.subset_left_of_subset_union (v := {x | ∀ᶠ s in 𝓝[≠] x, ¬ P s})
      isOpen_setOfPred_eventually_nhdsWithin isOpen_setOfPred_eventually_nhdsWithin ?_ ?_ ⟨v, hVU hv, ?_⟩
    · rw [Set.disjoint_left]
      intro x h1 h2
      obtain ⟨s, a, b⟩ := (Eventually.and (f := 𝓝[≠] x) (p := P) (q := fun s => ¬ P s) h1 h2).exists
      exact b a
    · intro x hx
      by_cases h : ∃ᶠ s in 𝓝[≠] x, P s
      · exact Or.inl (ev x hx h)
      · exact Or.inr (not_frequently.1 h)
    · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (hV.mem_nhds hv) fun s hs => huniq s hs)
  replace all : ∀ {x}, x ∈ U → ∀ᶠ s in 𝓝[≠] x, P s := fun hx => all hx
  have hne : Nonempty E := ⟨0⟩
  have sol : ∀ s, P s → ∀ i, μ i s (Classical.epsilon fun ψ => ∀ i, μ i s ψ = c i s) = c i s :=
    fun s hs => Classical.epsilon_spec hs.exists
  refine ⟨fun s => Classical.epsilon fun ψ => ∀ i, μ i s ψ = c i s, fun x hx => ?_,
    fun s hs => sol s (huniq s hs), fun x hx => (all hx).mono fun s hs => sol s hs⟩
  obtain ⟨g, hg, h⟩ := loc x hx (Eventually.frequently (all hx))
  refine hg.congr ?_
  filter_upwards [h, all hx] with s h1 h2
  exact ((h1 _).1 (sol s h2)).symm
end EisensteinContinuation
end
end
section
namespace EisensteinContinuation
theorem stStrip : StStrip := stStrip_of principleP stQ
theorem eisensteinContinuation_holds : EisensteinContinuation₂ := eisensteinContinuation_of_convergence stA stStrip stQ stHol constantTermVanishingCriterion_holds stEis
end EisensteinContinuation
end
