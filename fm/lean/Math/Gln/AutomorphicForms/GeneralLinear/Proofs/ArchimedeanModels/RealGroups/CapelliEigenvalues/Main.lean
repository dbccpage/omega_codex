import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.ScalarAction

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

omit [TrivialFieldCondition k] [AdeleTopologyProperties k] in
theorem par_ex {f : Form k} {v : G k f.n → ℂ} (hv : InCuspidalClass f v) : ∃ (S : Finset (Pl k)) (a : Pl k → Multiset ℂ), Par f S a := by
  obtain ⟨h, hs, -⟩ := hv
  have hfin := Filter.eventually_cofinite.1 hs
  refine ⟨hfin.toFinset, fun u => if h : ∃ a, Sat u f.φ a then h.choose else 0, fun u hu => ?_⟩
  have h1 : ∃ a, Sat u f.φ a := by
    by_contra hn
    exact hu (hfin.mem_toFinset.2 fun ⟨a, ha, _⟩ => hn ⟨a, ha⟩)
  simp only [dif_pos h1]
  exact h1.choose_spec

theorem capelli_archEmbedding_eq_capelli_id {n : ℕ} (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (u : ℂ) (v : G k n → ℂ) (g : G k n) :
    capelli (jA A i) u v g = capelli (MonoidHom.id _) u (fun x => v (g * jA A i x)) 1 := by
  have := cap_loc (jA A i) u v g 1
  rwa [map_one, mul_one] at this

variable (A : UniformInfinitePlaces k 𝕜 ι) {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)} (hCS : IsClosedInvariantFormSpace f M 𝒰)
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure]
variable (β : ι → Mx f.n 𝕜 → ℝ) (c : ι → ℂ) (hβ : ∀ i, IsSymmetricBumpKernel (β i) ∧ c i ≠ 0)

include hCS hβ in
theorem place (hU : KernelOperatorPreservesInvariantSpace) (hS : BumpProductMapsToSmoothVectors) (hT : KernelAnnihilationTransfer) (hK : CapelliCommutesWithRightTranslation) (hW : CapelliOperatorTranspose) (hP : CapelliOperatorPolynomial) (i : ι)
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ {v | IsJointEigenvector A μ β c 𝒰 v})) (hne : ∃ v, IsJointEigenvector A μ β c 𝒰 v ∧ v ≠ 0) :
    ∃ p p' : Multiset ℂ, ∀ v, InCuspidalClass f v → SmoothAt (jA A i) v → InfAt (jA A i) v p ∧ ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter (jA A i) v p' := by
  have k1 := fun u => exists_operatorAtPlace_eq_const_mul A hCS μ β c hβ (lo_cap hK hW hP μ u) hU hS hT i hfd hne
  have k2 := fun u => exists_operatorAtPlace_eq_const_mul A hCS μ β c hβ (invariantOperatorWithTranspose_conjCapelli hK hW hP μ u) hU hS hT i hfd hne
  choose l₁ h₁ using k1
  choose l₂ h₂ using k2
  obtain ⟨w, hw, hw0⟩ := hne
  have hcl : InCuspidalClass f w := (hCS.2 w hw.1).1.resolve_left hw0
  have hsm := smoothAt_of_isJointEigenvector A hCS μ β c hβ hS hw i
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, w g₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hw0 (DFunLike.ext _ _ hn)
  set W : GL (Fin f.n) 𝕜 → ℂ := fun x => w (g₀ * jA A i x) with hWd
  have hWs : Sm W := sm_of_smoothAt_jA A i hsm g₀
  have hW1 : W 1 = w g₀ := by simp [hWd]
  obtain ⟨a, ha, hau⟩ := (hP 𝕜 f.n W hWs).2 1
  obtain ⟨a', ha', hau'⟩ := (hP 𝕜 f.n _ (smoothGL_conj hWs)).2 1
  have hc0 : conj (w g₀) ≠ 0 := (map_ne_zero _).2 hg₀
  obtain ⟨p, hp, hpu⟩ := roots_ex f.n l₁ (fun j => a j / w g₀) (by simp only [ha, hW1]; exact div_self hg₀) fun u => by
    have e : capelli (MonoidHom.id _) u W 1 = l₁ u * w g₀ := h₁ u w hcl hsm g₀
    rw [hau u] at e
    rw [eq_div_of_mul_eq hg₀ e.symm, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
  obtain ⟨q, hq, hqu⟩ := roots_ex f.n (fun u => conj (l₂ u)) (fun j => a' j / conj (w g₀)) (by simp only [ha', hW1]; exact div_self hc0) fun u => by
    have e : conj (capelli (MonoidHom.id _) u (fun z => conj (W z)) 1) = l₂ u * w g₀ := h₂ u w hcl hsm g₀
    have e' := congrArg conj e
    rw [conj_conj, hau' u, map_mul] at e'
    show conj (l₂ u) = _
    rw [eq_div_of_mul_eq hc0 e'.symm, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
  refine ⟨p, q.map conj, fun v hv hsv => ⟨⟨hp, hsv, fun u g => ?_⟩, ⟨?_, smoothAt_conj _ hsv, fun u g => ?_⟩⟩⟩
  · rw [capelli_archEmbedding_eq_capelli_id, ← hpu u]
    exact h₁ u v hv hsv g
  · rw [Multiset.card_map, Multiset.card_map, hq]
  · have e : conj (capelli (MonoidHom.id _) u (fun z => conj (v (g * jA A i z))) 1) = l₂ u * v g := h₂ u v hv hsv g
    have e' := congrArg conj e
    rw [conj_conj, map_mul] at e'
    have hm : (q.map conj).map conj = q := by
      rw [Multiset.map_map]
      simp
    rw [capelli_archEmbedding_eq_capelli_id, hm, ← hqu u]
    exact e'

theorem main : ArchimedeanParameters.St_cs → KernelOperatorPreservesInvariantSpace → BumpProductMapsToSmoothVectors → BumpOperatorsJointEigenvector → KernelAnnihilationTransfer → CapelliCommutesWithRightTranslation → CapelliOperatorTranspose → CapelliOperatorPolynomial → ClassInfinitesimalCharacterUnique := by
  intro hcs hU hS hE hT hK hW hP k _ _ _ _ 𝕜 _ _ _ μ ι _ A f hSD
  have hμ : μ.IsAddHaarMeasure := hSD.1
  by_cases hex : ∃ v, InCuspidalClass f v
  · obtain ⟨v₁, hv₁⟩ := hex
    obtain ⟨S, a, hpar⟩ := par_ex hv₁
    obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := hcs k f S a hpar
    obtain ⟨β, c, hβ, ⟨w, hw1, hw0, hw2⟩, hfd⟩ := hE k 𝕜 μ ι A f M 𝒰 hμ hCS hne
    have h := fun i => place A hCS μ β c hβ hU hS hT hK hW hP i hfd ⟨w, ⟨hw1, hw2⟩, hw0⟩
    choose p p' hp using h
    exact ⟨p, p', fun v hv hA i => hp i v hv ((hA []).2.2 i)⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun v hv => absurd ⟨v, hv⟩ hex⟩

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
