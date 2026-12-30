import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.Capelli.InducedSections
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
open NumberField ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.A12.CapelliOperator
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {γ γ' φ : G → ℂ}
theorem conv_cont (c : Continuous γ) (s : HasCompactSupport γ) (hφ : Continuous φ) :
    Continuous fun g => ∫ h, γ h * φ (g * h) ∂μ := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support s (Continuous.continuousOn (by fun_prop)) fun _ x _ hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]
theorem hasDerivAt_convolution (c : Continuous γ) (s : HasCompactSupport γ) (c' : Continuous γ') (s' : HasCompactSupport γ') (hφ : Continuous φ)
    {x : ℝ → G} (hx : Continuous x) (hd : ∀ g t, HasDerivAt (fun t => γ (g * x t)) (γ' (g * x t)) t) :
    HasDerivAt (fun t => ∫ h, γ h⁻¹ * φ (x t * h) ∂μ) (∫ h, γ' h⁻¹ * φ (x 0 * h) ∂μ) 0 := by
  have e (γ : G → ℂ) (g : G) : ∫ h, γ h⁻¹ * φ (g * h) ∂μ = ∫ h, γ (h⁻¹ * g) * φ h ∂μ := by
    rw [← integral_mul_left_eq_self (fun h => γ (h⁻¹ * g) * φ h) g]; simp
  simp only [e]
  obtain ⟨M, hM⟩ := s'.exists_bound_of_continuous c'
  set K := x '' Metric.closedBall 0 1 * (tsupport γ')⁻¹
  have hK : IsCompact K := ((isCompact_closedBall _ _).image hx).mul s'.isCompact.inv
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t h => γ (h⁻¹ * x t) * φ h)
    (F' := fun t h => γ' (h⁻¹ * x t) * φ h) (bound := K.indicator fun h => M * ‖φ h‖) (Metric.closedBall_mem_nhds 0 one_pos)
    (.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop)) ?_ (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun h t ht => ?_) ?_ (.of_forall fun h t _ => (hd _ t).mul_const _)).2
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (s.comp_homeomorph ((Homeomorph.inv G).trans (Homeomorph.mulRight (x 0)))).mul_right
  · by_cases m : h ∈ K
    · rw [Set.indicator_of_mem m, norm_mul]; gcongr; exact hM _
    · have : γ' (h⁻¹ * x t) = 0 := image_eq_zero_of_notMem_tsupport fun n =>
        m ⟨x t, ⟨t, ht, rfl⟩, _, Set.inv_mem_inv.2 n, by simp⟩
      simp [m, this]
  · exact (integrable_indicator_iff hK.measurableSet).2 ((Continuous.continuousOn (by fun_prop)).integrableOn_compact hK)
end gen
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} {f γ φ : RamanujanSelberg.G k r → ℂ}
theorem map_complexPlaceEmbedding {e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r} (he : RamanujanSelberg.IsAdelicModelComparison e) (w : AutomorphicRepresentationsGL.CP k) (g) : e (complexPlaceInclusion₂ w.1 g) = AutomorphicRepresentationsGL.jC w g :=
  (RamanujanSelberg.isoB k r e he).2.2.2.1 w g
def flow (a : LieAlgebraBasisIndex k r) (t : ℝ) : RamanujanSelberg.G k r := complexPlaceInclusion₂ a.1 (AutomorphicRepresentationsGL.matrixExpGL a.X t)
theorem flow_cont (a : LieAlgebraBasisIndex k r) : Continuous (flow a) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k r
  let w : AutomorphicRepresentationsGL.CP k := ⟨a.1, IsTotallyComplex.isComplex _⟩
  refine (e.symm.continuous.comp ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w).comp (AutomorphicRepresentationsGL.Loc.continuous_expG a.X))).congr fun t => ?_
  exact e.symm_apply_eq.2 (map_complexPlaceEmbedding he w _).symm
theorem flow_add (a : LieAlgebraBasisIndex k r) (s t : ℝ) : flow a (s + t) = flow a s * flow a t := by simp only [flow, AutomorphicRepresentationsGL.Loc.expG_add, map_mul]
theorem flow_zero (a : LieAlgebraBasisIndex k r) : flow a 0 = 1 := by simp only [flow, AutomorphicRepresentationsGL.Loc.expG_zero, map_one]
theorem der_cons (a : LieAlgebraBasisIndex k r) (l) (g) : der (a :: l) f g = deriv (fun t => der l f (g * flow a t)) 0 := rfl
theorem hasDerivAt_der_flow (hf : IsSmoothAtInfinity₃ f) (l) (a : LieAlgebraBasisIndex k r) (g) : HasDerivAt (fun t => der l f (g * flow a t)) (der (a :: l) f g) 0 :=
  ((hf l).2 a g).hasDerivAt
theorem der_cs (s : HasCompactSupport γ) (l) : HasCompactSupport (der l γ) := by
  induction l with
  | nil => exact s
  | cons a l ih =>
    refine ih.mono' fun g hg => by_contra fun n => hg ?_
    have : Tendsto (fun t => g * flow a t) (𝓝 0) (𝓝 g) :=
      (continuous_const.mul (flow_cont a)).tendsto' _ _ (by simp [flow_zero])
    exact ((notMem_tsupport_iff_eventuallyEq.1 n).comp_tendsto this).deriv_eq.trans (deriv_const _ _)
theorem cap_comb (p : InfinitePlace k) (s u e : ℂ) : ∃ c : List (LieAlgebraBasisIndex k r) →₀ ℂ, ∀ f : RamanujanSelberg.G k r → ℂ, IsSmoothAtInfinity₃ f →
    capOp (TwistedTraceFormula.S.eH s (complexPlaceInclusion₂ p)) u f - e • f = ∑ l ∈ c.support, c l • der l f := by
  let D : List (LieAlgebraBasisIndex k r) → {f : RamanujanSelberg.G k r → ℂ // IsSmoothAtInfinity₃ f} → RamanujanSelberg.G k r → ℂ := fun l f => der l f.1
  let U := Submodule.span ℂ (Set.range D)
  have m l : D l ∈ U := Submodule.subset_span ⟨l, rfl⟩
  have h1 (a : LieAlgebraBasisIndex k r) F (hF : F ∈ U) : ∃ F' ∈ U, ∀ f g, HasDerivAt (fun t => F f (g * flow a t)) (F' f g) 0 := by
    induction hF using Submodule.span_induction with
    | mem F hF => obtain ⟨l, rfl⟩ := hF; exact ⟨_, m (a :: l), fun f g => hasDerivAt_der_flow f.2 l a g⟩
    | zero => exact ⟨0, U.zero_mem, fun _ _ => hasDerivAt_const _ _⟩
    | add _ _ _ _ h h' =>
      obtain ⟨A, a1, a2⟩ := h; obtain ⟨B, b1, b2⟩ := h'
      exact ⟨_, U.add_mem a1 b1, fun f g => (a2 f g).add (b2 f g)⟩
    | smul c _ _ h => obtain ⟨A, a1, a2⟩ := h; exact ⟨_, U.smul_mem c a1, fun f g => (a2 f g).const_mul c⟩
  have h2 (a : LieAlgebraBasisIndex k r) F (hF : F ∈ U) : (fun f => AutomorphicRepresentationsGL.lieDerivativeAlong (complexPlaceInclusion₂ a.1) a.X (F f)) ∈ U := by
    obtain ⟨A, a1, a2⟩ := h1 a F hF
    convert a1; funext g; exact (a2 _ g).deriv
  have h3 a b F (hF : F ∈ U) : (fun f => TwistedTraceFormula.S.eH s (complexPlaceInclusion₂ p) a b (F f)) ∈ U := by
    simp only [TwistedTraceFormula.S.eH, Matrix.smul_single, smul_eq_mul, mul_one]
    exact U.smul_mem (1 / 2 : ℂ) (U.add_mem (h2 (p, a, b, false) F hF) (U.smul_mem s (h2 (p, a, b, true) F hF)))
  have h4 : (fun f : {f : RamanujanSelberg.G k r → ℂ // IsSmoothAtInfinity₃ f} => capOp (TwistedTraceFormula.S.eH s (complexPlaceInclusion₂ p)) u f.1) ∈ U := by
    simp only [capOp, ← Finset.sum_fn]
    refine U.sum_mem fun σ _ => U.smul_mem ((σ.sign : ℤ) : ℂ) (?_ : (fun f : {f : RamanujanSelberg.G k r → ℂ // IsSmoothAtInfinity₃ f} => List.foldr _ f.1 _) ∈ U)
    induction List.finRange r with
    | nil => exact m []
    | cons b L ih => exact U.add_mem (h3 (σ b) b _ ih) (U.smul_mem _ ih)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (U.sub_mem h4 (U.smul_mem e (m [])))
  exact ⟨c, fun f hf => (congrFun hc ⟨f, hf⟩).symm.trans (Finset.sum_apply _ _ _)⟩
theorem der_R (Z : Fix k r) (h : IsSmoothAtInfinity₃ γ) (s : HasCompactSupport γ) (hφ : Continuous φ) :
    IsSmoothAtInfinity₃ (Z.R (fun g => γ g⁻¹) φ) ∧ ∀ l, der l (Z.R (fun g => γ g⁻¹) φ) = Z.R (fun g => der l γ g⁻¹) φ := by
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have : T2Space (RamanujanSelberg.G k r) := (RamanujanSelberg.exists_adelicModelComparison k r).choose.toHomeomorph.isEmbedding.t2Space
  have d l a g : HasDerivAt (fun t => Z.R (fun g => der l γ g⁻¹) φ (g * flow a t)) (Z.R (fun g => der (a :: l) γ g⁻¹) φ g) 0 := by
    have := hasDerivAt_convolution Z.μ (h l).1 (der_cs s l) (h (a :: l)).1 (der_cs s _) hφ (x := fun t => g * flow a t)
      (continuous_const.mul (flow_cont a)) fun y t => by
        have := HasDerivAt.comp_sub_const t t ((sub_self t).symm ▸ hasDerivAt_der_flow h l a (y * (g * flow a t)))
        simpa only [mul_assoc, ← flow_add, add_sub_cancel] using this
    rwa [flow_zero, mul_one] at this
  have e l : der l (Z.R (fun g => γ g⁻¹) φ) = Z.R (fun g => der l γ g⁻¹) φ := by
    induction l with
    | nil => rfl
    | cons a l ih => funext g; rw [der_cons, ih]; exact (d l a g).deriv
  refine ⟨fun l => ?_, e⟩
  rw [e]
  exact ⟨conv_cont Z.μ ((h l).1.comp continuous_inv) ((der_cs s l).comp_homeomorph (Homeomorph.inv _)) hφ,
    fun a g => (d l a g).differentiableAt⟩
theorem core (Z : Fix k r) {β : RamanujanSelberg.G k r → ℂ} (hβ : IsSmoothAtInfinity₃ fun g => β g⁻¹) (cs : HasCompactSupport β) (hf : IsSmoothAtInfinity₃ f)
    {p : InfinitePlace k} {s u e τ : ℂ} (hτ : τ ≠ 0) (eq : Z.R β (capOp (TwistedTraceFormula.S.eH s (complexPlaceInclusion₂ p)) u f - e • f) = τ • f)
    (U : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (hU : ∀ l, der l f ∈ U) (T : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] RamanujanSelberg.G k r → ℂ)
    (hc : ∀ φ ∈ U, Continuous (T φ))
    (hT : ∀ φ ∈ U, ∀ β, Continuous β → HasCompactSupport β → Z.R β φ ∈ U → T (Z.R β φ) = Z.R β (T φ)) :
    IsSmoothAtInfinity₃ (T f) ∧ (capOp (TwistedTraceFormula.S.eH s (complexPlaceInclusion₂ p)) u (T f) = e • T f → ∀ l, T (der l f) = 0) := by
  obtain ⟨c, hC⟩ := cap_comb (r := r) p s u e
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = fun g => β g⁻¹ := ⟨_, rfl⟩
  rw [← hγ] at hβ
  have sγ : HasCompactSupport γ := hγ ▸ cs.comp_homeomorph (Homeomorph.inv _)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = τ⁻¹ • ∑ l ∈ c.support, c l • der l f := ⟨_, rfl⟩
  have mφ : φ ∈ U := hφ ▸ U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hU l))
  have cφ : Continuous φ := by
    rw [hφ, Finset.sum_fn]
    exact (continuous_finsetSum _ fun l _ => (hf l).1.const_smul (c l)).const_smul τ⁻¹
  have e0 : Z.R (fun g => γ g⁻¹) φ = f := by
    funext g
    have := congrArg (τ⁻¹ * · g) eq
    simp only [Fix.R, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hτ] at this
    rw [← this, hφ, ← hC f hf, ← integral_const_mul]
    simp only [Fix.R, hγ, inv_inv, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have e1 l : T (der l f) = Z.R (fun g => der l γ g⁻¹) (T φ) := by
    have := (der_R Z hβ sγ cφ).2 l
    rw [e0] at this
    rw [this]
    exact hT φ mφ _ ((hβ l).1.comp continuous_inv) ((der_cs sγ l).comp_homeomorph (Homeomorph.inv _)) (by
      have m := hU l; rw [this] at m; exact m)
  have e2 := der_R Z hβ sγ (hc φ mφ)
  rw [show Z.R (fun g => γ g⁻¹) (T φ) = T f from (e1 []).symm] at e2
  refine ⟨e2.1, fun h l => ?_⟩
  have z : T φ = 0 := by
    have e3 l : T (der l f) = der l (T f) := (e1 l).trans (e2.2 l).symm
    rw [hφ]
    simp only [map_smul, map_sum, e3]
    rw [← hC _ e2.1, h, sub_self, smul_zero]
  rw [e1, z]; funext g; simp [Fix.R]
end ArtinSoluble.X.A12.CapelliOperator
