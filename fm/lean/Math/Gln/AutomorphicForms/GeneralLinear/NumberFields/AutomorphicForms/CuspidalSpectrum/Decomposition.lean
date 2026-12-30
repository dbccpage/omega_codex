import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.HilbertSums
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace CuspidalSpectrumDecomposition
variable {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Γ →* H ≃ₗᵢ[ℂ] H)

def cts : Submodule ℂ H where
  carrier := {ξ | Continuous fun g => U g ξ}
  zero_mem' := by simpa using continuous_const
  add_mem' := fun {a b} ha hb => (Continuous.add ha hb).congr fun g => (map_add _ a b).symm
  smul_mem' := fun c a ha => (Continuous.const_smul ha c).congr fun g => (map_smul (U g) c a).symm

theorem closed : IsClosed (cts U : Set H) := isClosed_of_closure_subset fun ξ m =>
  continuous_of_uniform_approx_of_continuous fun u hu => by
    obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨b, hb, d⟩ := Metric.mem_closure_iff.1 m ε hε
    exact ⟨_, hb, fun g => h (by rwa [LinearIsometryEquiv.dist_map])⟩

theorem weak {ξ : H} (h : ∀ g₀, Continuous fun g => ⟪U g₀ ξ, U g ξ⟫_ℂ) : ξ ∈ cts U := continuous_iff_continuousAt.2 fun g₀ => by
  have c : Continuous fun g => ‖U g₀ ξ - U g ξ‖ := by
    have : Continuous fun g => √(‖ξ‖ ^ 2 - 2 * RCLike.re ⟪U g₀ ξ, U g ξ⟫_ℂ + ‖ξ‖ ^ 2) :=
      ((continuous_const.sub (continuous_const.mul (RCLike.continuous_re.comp (h g₀)))).add continuous_const).sqrt
    refine this.congr fun g => ?_
    rw [← Real.sqrt_sq (norm_nonneg (U g₀ ξ - U g ξ)), norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simpa [norm_sub_rev] using c.tendsto g₀
end CuspidalSpectrumDecomposition

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}
theorem cuspidal_spectrum_decomposition (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (h3 : SquareIntegrableConstantTerms n η) (h4 : CuspSpaceDictionary μ η) (h7 : CuspidalSmoothing n η) (h8 : St_bd n η) (h9 : St_or n η) (h11 : St_abs) (hs : IsCuspidalSpace μ η U J)
    (h10 : St_vec η U J) : St_main η U J := by
  have strong := (MultOne.multiplicityOne k n hn).2.1
  obtain ⟨snd, ll, aa, pr⟩ := h4
  obtain ⟨vec, rep⟩ := h10
  have form : ∀ φ, IsCuspForm φ → Central η φ → IsL2Cusp μ η φ := fun φ c z => ((snd.forms φ).1 ⟨c, z⟩).1
  have inn : ∀ f f', IsL2Cusp μ η f → IsL2Cusp μ η f' → ⟪J f', J f⟫_ℂ = sc f f' := fun f f' h h' =>
    (hs.product f f' h h').trans (pr f f' ((ll f).1 h).1 ((ll f').1 h').1)
  have eig : ∀ π : Reps n η, ∃ e ∈ π.1.1, IsEigenform e := by
    rintro ⟨⟨_, φ, i, rfl⟩, _⟩
    exact (strong φ i.1).2.1
  choose e me he using eig
  have ze : ∀ π, Central η (e π) := fun π => π.2 _ (me π)
  have cu : ∀ π : Reps n η, ∀ φ ∈ π.1.1, IsCuspForm φ := by
    rintro ⟨⟨_, φ, i, rfl⟩, _⟩ ψ m
    exact m.1
  have smooth : ∀ W, IsSubrep U W → ∀ f β, LL η f → IsContinuousCompactSupport₄ β → J f ∈ W → J (rightConvolution₆ β f) ∈ W := fun W h f β hf hβ m => by
    have : CompleteSpace W := h.1.completeSpace_coe
    rw [← W.orthogonal_orthogonal]
    intro ζ hζ
    obtain ⟨f', h', rfl⟩ := hs.onto ζ
    obtain ⟨-, -, l, s⟩ := h7 f β hf hβ
    rw [inn _ _ ((ll _).2 l) h', s f' ((ll _).1 h').1]
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    obtain ⟨a, b⟩ := hs.act f y ((ll _).2 hf)
    change β y * _ = 0
    rw [← inn _ _ a h', ← b, Submodule.inner_left_of_mem_orthogonal (h.2 y _ m) hζ, mul_zero]
  have dec : Decomposes U (space η J) := by
    refine h11 _ H _ U _ (fun π => ?_) (fun π π' ne => ?_) fun W h c => ?_
    · obtain ⟨a, b, c, -⟩ := vec _ (he π).1 (ze π)
      rw [(rep π _ (me π)).2]
      exact ⟨b, (Submodule.ne_bot_iff _).2 ⟨_, (c _ b).1 le_rfl, a⟩⟩
    · change space η J π ≤ (space η J π')ᗮ
      rw [(rep π _ (me π)).2, (rep π' _ (me π')).2]
      refine ((vec _ (he π).1 (ze π)).2.2.1 _ (MultiplicityOneHilbertSums.orth (vec _ (he π').1 (ze π')).2.1)).2 ?_
      have : cyc J (e π') ≤ (ℂ ∙ J (e π))ᗮ := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)) (Submodule.isClosed_orthogonal _)
        rintro _ ⟨_, rfl, y, rfl⟩
        refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
        rw [inn _ _ (hs.act _ y (form _ (he π').1 (ze π'))).1 (form _ (he π).1 (ze π))]
        by_contra c
        have a := (h9 _ y (he π').1).2 _ (he π') (he π) (ze π') (ze π) c
        have b := (((strong _ (he π').1).2.2.2 (he π')).2 _ (he π)).1 a
        exact ne (Subtype.ext (Subtype.ext (by rw [(rep π _ (me π)).1, (rep π' _ (me π')).1, b])))
      exact fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_left.1 (this hw)
    · obtain ⟨ξ, m, hξ⟩ := (Submodule.ne_bot_iff _).1 c
      obtain ⟨f, hf, rfl⟩ := hs.onto ξ
      obtain ⟨Q, hQ⟩ := hs.linear
      have lf := (ll f).1 hf
      obtain ⟨β, β', b, b', c⟩ := h8 f lf fun z => hξ (((hs.same f 0 hf ((hQ 0).1 Q.zero_mem)).2 ((aa _).2 z)).trans (map_zero J))
      have l1 := (h7 f β lf b).2.2.1
      have z := (h7 _ β' l1 b').2.2.1.1.2.2.1
      have m2 := smooth W h _ β' l1 b' (smooth W h f β lf b m)
      obtain ⟨x, mx, hx⟩ := (strong _ c).2.1
      obtain ⟨-, -, p, q⟩ := vec _ c z
      obtain ⟨-, zx, jx⟩ := (q x).1 mx
      obtain ⟨-, -, p', q'⟩ := vec _ hx.1 zx
      let π : Reps n η := ⟨⟨generatedCuspForms x, x, ((strong _ hx.1).2.2.2 hx).1, rfl⟩, fun ψ m => ((q' ψ).1 m).2.1⟩
      exact ⟨π, (rep π x (MultOne.self_mem hx.1)).2.trans_le ((p' W h).2 ((p W h).2 m2 jx))⟩
  refine ⟨fun ξ => ?_, dec, fun π φ c z => ?_⟩
  · have : (⊤ : Submodule ℂ H) ≤ CuspidalSpectrumDecomposition.cts U := by
      rw [← dec.hilbertSum.2]
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun π =>
        Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (CuspidalSpectrumDecomposition.closed U)) (CuspidalSpectrumDecomposition.closed U)
      rintro _ ⟨φ, m, rfl⟩
      have c := cu π φ m
      have a := fun y => hs.act φ y (form φ c (π.2 φ m))
      refine CuspidalSpectrumDecomposition.weak U fun g₀ => ?_
      simp only [fun y => (a y).2, fun y => inn _ _ (a y).1 (a g₀).1, sc]
      obtain ⟨C, hC⟩ := c.bdd
      have := h2.1
      refine continuous_of_dominated (bound := fun _ => C * C) (fun y => Continuous.aestronglyMeasurable ?_)
        (fun y => .of_forall fun g => ?_) (integrable_const _) (.of_forall fun g => ?_)
      · exact (c.cont.comp (continuous_mul_const y)).mul (Complex.continuous_conj.comp (c.cont.comp (continuous_mul_const g₀)))
      · rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC g))
      · exact (c.cont.comp (continuous_const_mul g)).mul continuous_const
    exact this trivial
  · rw [(rep π _ (me π)).2, (rep π _ (me π)).1, (vec _ (he π).1 (ze π)).2.2.2 φ]
    exact ⟨fun h => ⟨c, z, h⟩, fun h => h.2.2⟩
end GeneralLinearForms.Spectrum
