import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.LocalAnnihilator
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.IntegralClopen
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealGroupAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open Polynomial

variable {n : ℕ}

theorem cont_emb {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
    (φ : R →ₙ+* S) (h : Continuous φ) : Continuous (emb φ : GL (Fin n) R → GL (Fin n) S) := by
  unfold emb
  refine Continuous.units_map _ ?_
  show Continuous fun g : Matrix (Fin n) (Fin n) R => (1 + (g - 1).map φ : Matrix (Fin n) (Fin n) S)
  exact continuous_const.add ((continuous_id.sub continuous_const).matrix_map h)

theorem continuous_archEmbedding {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (jA A i : GL (Fin n) 𝕜 → G k n) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_apply, h] using continuous_const
  exact (cont_emb infiniteInclusion GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_einf).comp (cont_emb (A.s i) (A.conti.comp h))

theorem transposeInv_matrixEmbedding_of_unitary {S : Type} [CommRing S] (s : ℝ →ₙ+* S) (x : GL (Fin n) ℝ) (hx : IsUnitaryGL x) : transposeInverse₃ (emb s x) = emb s x := by
  have h1 : (x⁻¹).val = x.valᵀ := by
    have : x.val * x.valᵀ = 1 := by simpa [IsUnitaryGL, conjTranspose_eq_transpose_of_trivial] using hx
    exact Units.inv_eq_of_mul_eq_one_right this
  refine Units.ext ?_
  show ((emb s x)⁻¹).valᵀ = (emb s x).val
  rw [← map_inv]
  show (1 + ((x⁻¹).val - 1).map s : Matrix (Fin n) (Fin n) S)ᵀ = 1 + (x.val - 1).map s
  rw [h1]
  ext a b
  simp [Matrix.one_apply, eq_comm]

theorem sd_vol : IsSelfDualMeasure (volume : Measure ℝ) := by
  refine ⟨inferInstance, ?_⟩
  have : dd ℝ = 1 := by simp [dd]
  simp only [this, Nat.cast_one, mul_one, Real.norm_eq_abs, sq_abs]
  have h := integral_gaussian Real.pi
  rw [div_self Real.pi_ne_zero, Real.sqrt_one] at h
  exact h

theorem main : ArchimedeanParameters.TotallyRealArchimedeanIdentification → ArchimedeanParameters.St_cs → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → PrincipalSeriesModelExists → St_rk → PrincipalSeriesIsotypicAnnihilator → BumpCompositionIsKernelOperator → AnnihilatorOfPrincipalSeriesKillsClass → St_adF → InvariantBumpExists → BumpCommutesWithIsotypicMean → BumpOperatorApproximatesScalar → CuspFormAdmissibility := by
  intro harR hcs hnuk hmod hrk hL hK hT hF hB hG hP k _ _ _ _ f M 𝒯 h𝒯 𝒴 hY
  by_cases hne : ∃ v ∈ 𝒴, InCuspidalClass f v
  swap
  · have : 𝒴 = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rcases (hY v hv).1 with h | h
      · exact h
      · exact absurd ⟨v, hv, h⟩ hne
    rw [this]; infer_instance
  obtain ⟨v₀, -, hcu, hsame, -⟩ := hne
  obtain ⟨A, -⟩ := harR k
  obtain ⟨ν, hν⟩ := hnuk ℝ f.n
  have hfin : {v | ¬ ∃ a, Sat v f.φ a ∧ Sat v v₀ a}.Finite := hsame
  have hpar : Par f hfin.toFinset (fun v => if h : ∃ a, Sat v f.φ a ∧ Sat v v₀ a then h.choose else 0) := by
    intro v hv
    have h : ∃ a, Sat v f.φ a ∧ Sat v v₀ a := by
      by_contra h; exact hv (hfin.mem_toFinset.2 h)
    simp only [dif_pos h]
    exact h.choose_spec.1
  obtain ⟨M', 𝒰, -, hCS, hU, -⟩ := hcs k f _ _ hpar
  obtain ⟨L, hIsL, hMdl⟩ := hmod k ℝ volume _ A 1 f M' 𝒰 sd_vol (Or.inl rfl) hCS hU
  have hloc := fun i => loc hrk hL hK hB hG hP (volume : Measure ℝ) ν inferInstance hν (jA A i : GL (Fin f.n) ℝ →* G k f.n) (L i) (hIsL.1 i) (A.infinitePlaceEmbedding₃ i) 𝒯 (𝒴 : Set (G k f.n → ℂ))
    (fun v hv g => by
      rcases (hY v hv).1 with h | h
      · subst h; exact continuous_const
      · obtain ⟨hc, -⟩ := h
        exact hc.cont.comp (continuous_const.mul (continuous_archEmbedding A i)))
    (fun v hv g => by
      obtain ⟨θ, hθ, e⟩ := (hY v hv).2.2 g
      exact ⟨θ, hθ, fun o ho => e _ (transposeInv_matrixEmbedding_of_unitary _ o ho)⟩)
  choose β q h1 h2 h3 using hloc
  refine hF k ℝ volume _ A f M β q inferInstance (fun i => ⟨h1 i, h2 i⟩) 𝒴 (fun v hv => ⟨(hY v hv).1, (hY v hv).2.1, fun i g => ?_⟩)
  refine h3 i v hv (fun F hF1 hF2 g => ?_) g
  rcases (hY v hv).1 with h | h
  · subst h; exact rightConvolution_zero _ _ _ _
  · exact hT k ℝ volume _ A f M' 𝒰 1 L i F sd_vol (Or.inl rfl) hCS hMdl hIsL.1 hF1 hF2 v h g

end GeneralLinearForms.Proofs₂.RealGroupAdmissibility
