import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ParameterUnitarityTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem exists_gl_with_components (A : UniformInfinitePlaces k 𝕜 ι) (g : ι → GL (Fin n) 𝕜) : ∃ x : GL (Fin n) (EE k), ∀ i, A.gI i x = g i := by
  let M : Matrix (Fin n) (Fin n) (ι → 𝕜) := fun a b i => (g i).val a b
  let M' : Matrix (Fin n) (Fin n) (ι → 𝕜) := fun a b i => (g i).inv a b
  have h1 : M * M' = 1 := by
    ext a b i
    rw [Matrix.mul_apply, Finset.sum_apply]
    have : ((g i).val * (g i).inv) a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by rw [(g i).val_inv]
    rw [Matrix.mul_apply] at this
    simp only [Pi.mul_apply]
    rw [show (∑ c, M a c i * M' c b i) = ∑ c, (g i).val a c * (g i).inv c b from rfl, this]
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  have h2 : M' * M = 1 := by
    ext a b i
    rw [Matrix.mul_apply, Finset.sum_apply]
    have : ((g i).inv * (g i).val) a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by rw [(g i).inv_val]
    rw [Matrix.mul_apply] at this
    simp only [Pi.mul_apply]
    rw [show (∑ c, M' a c i * M c b i) = ∑ c, (g i).inv a c * (g i).val c b from rfl, this]
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  refine ⟨GeneralLinearGroup.map A.E.symm.toRingHom ⟨M, M', h1, h2⟩, fun i => ?_⟩
  apply Units.ext
  ext a b
  show A.E (A.E.symm (M a b)) i = _
  rw [RingEquiv.apply_symm_apply]

theorem coF_zero [AdeleTopologyProperties k] (c : k) (j : ℕ) : coF c (0 : G k n → ℂ) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    show step c _ (coF c 0 j) g = 0
    rw [ih]
    simp [step, avg]

theorem un_of_forall_eq_zero [MeasurableSpace 𝕜] (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (W : GL (Fin n) 𝕜 → ℂ) (h : ∀ g, W g = 0) : ArchimedeanWhittaker.IsWeightedSquareIntegrable μ ν W := by
  refine ⟨1, one_pos, 0, ?_⟩
  unfold INi
  have : (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => inI (fun x => ((‖W x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ 0 : ℝ) : ℂ) * mp x.val.det (1 - ((1 : ℝ) : ℂ))) p.1 p.2) = fun _ => 0 := by
    funext p; unfold inI; split_ifs <;> simp [h]
  rw [this]; exact integrable_zero _ _ _

theorem transposeInv_transposeInv₄ (g : GL (Fin n) 𝕜) : transposeInverse₃ (transposeInverse₃ g) = g := by
  apply Units.ext; show (g.valᵀ)ᵀ = g.val; rw [Matrix.transpose_transpose]
end

theorem main : FactorsSquareIntegrability → DualFactoredVectorExists → WhittakerAtOneNonvanishing → ArchimedeanWhittaker.St_wf → ModelWhittakerSquareIntegrability := by
  intro hunF hduF hnz hwf k _ _ _ _ 𝕜 _ _ _ ι _ A μ hμ f ν M 𝒰 L c hν hCS hc hMdl i φ hφ
  have hc0 : (c : 𝕜) ≠ 0 := by rcases hc with rfl | rfl <;> simp
  by_cases h0 : ∀ g, Wf μ (c : 𝕜) (L i) φ g = 0
  · exact ⟨un_of_forall_eq_zero μ ν _ h0, un_of_forall_eq_zero μ ν _ fun g => h0 _⟩
  push_neg at h0
  obtain ⟨g₀, hg₀⟩ := h0
  choose fj hfj hfj1 using fun j => hnz 𝕜 μ hμ f.n (c : 𝕜) (L j) hc0
  let F : ι → GL (Fin f.n) 𝕜 → ℂ := Function.update fj i φ
  have hF : ∀ j, F j ∈ NormalisedPrincipalSeries (L j) := by
    intro j
    by_cases e : j = i
    · subst e; simp only [F, Function.update_self]; exact hφ
    · simp only [F, Function.update_of_ne e]; exact hfj j
  let W : ι → GL (Fin f.n) 𝕜 → ℂ := fun j => Wf μ (c : 𝕜) (L j) (F j)
  have hWi : W i = Wf μ (c : 𝕜) (L i) φ := by simp only [W, F, Function.update_self]
  have hne : ∀ j, ∃ g, W j g ≠ 0 := by
    intro j
    by_cases e : j = i
    · subst e; rw [hWi]; exact ⟨g₀, hg₀⟩
    · exact ⟨1, by simp only [W, F, Function.update_of_ne e]; exact hfj1 j⟩
  obtain ⟨κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hMdl
  obtain ⟨v, hv𝒰, hSm, _, hco⟩ := hm F hF
  have hFct : WhittakerFactorsAtInfinity A c v κ W := ⟨⟨y₀, hy₀, hκ⟩, hco⟩
  have hv0 : v ≠ 0 := by
    intro e
    choose g hg using hne
    obtain ⟨x, hx⟩ := exists_gl_with_components A g
    have t := hco y₀ x hy₀
    rw [e] at t
    have z : co ((c : k)) 0 (⇑(0 : AdelicBoundedContinuous k f.n)) (y₀ * jE x) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [coF_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [hx w]; exact hg w
  obtain ⟨hcusp, hsame, hlev⟩ := (hCS.2 v hv𝒰).1.resolve_left hv0
  have hFV : FV A c v κ W := ⟨f.pos, hcusp, hsame.mono fun u ⟨a, _, ha⟩ => ⟨a, ha⟩, hlev, hSm, hFct, fun j => (hwf 𝕜 μ f.n (c : 𝕜) hμ hc0 (L j)).1 _ (hF j)⟩
  refine ⟨?_, ?_⟩
  · rw [← hWi]; exact hunF k 𝕜 ι A μ hμ f.n ν c v κ W hν hc hFV hne i
  · obtain ⟨v', κ', hFV'⟩ := hduF k 𝕜 ι A f.n c v κ W hFV
    have := hunF k 𝕜 ι A μ hμ f.n ν (-c) v' κ' _ hν (by rcases hc with rfl | rfl <;> simp) hFV' (fun j => by
      obtain ⟨g, hg⟩ := hne j
      refine ⟨transposeInverse₃ ((wl f.n)⁻¹ * g), ?_⟩
      show W j (wl f.n * transposeInverse₃ (transposeInverse₃ ((wl f.n)⁻¹ * g))) ≠ 0
      rw [transposeInv_transposeInv₄, mul_inv_cancel_left]; exact hg) i
    rw [← hWi]; exact this

end GeneralLinearForms.Proofs₂.ParameterUnitarityTheorem
