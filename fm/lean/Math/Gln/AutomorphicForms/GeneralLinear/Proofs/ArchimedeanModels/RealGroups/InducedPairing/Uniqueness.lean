import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.ConjugateLinearity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingConjugateLinearity
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : ClassAdmissibility.ClassInnerProductProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → JacquetFunctionals.St_k1 → JacquetFunctionals.InducedSpaceStability → SmoothVectorsStableUnderDerivatives → BumpProductMapsToSmoothVectors → ArchimedeanModels.KernelUniformApproximation → PrincipalSeriesPairingBound → BorelFunctionalSmoothCoefficients → PrincipalSeriesMapExistence → ExistsBoundedPrincipalSeriesMap := by
  intro ipT slz k1 k1d topA cjS apx pkb pkM pf k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hU hV hP
  have := (slz k f.n f.pos).1
  obtain ⟨N, C, hp⟩ := pf k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hU hV hP
  obtain ⟨-, hinv⟩ := pkb k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ.1 hν hU hV hP
  obtain ⟨hI, -⟩ := pkM k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ.1 hν hU hV hP
  have hn : ∀ q ∈ 𝒰, ip (q : G k f.n → ℂ) q = 0 → q = 0 := fun q hq h0 => by
    by_contra hne
    have cl := ((hU.2 q hq).1).resolve_left hne
    exact (ipT k f q q cl cl).2.2 h0
  have hd : ∀ q ∈ 𝒰, ∀ ε : ℝ, 0 < ε → ∃ v ∈ 𝒱, ∀ g, ‖v g - q g‖ ≤ ε := fun q hq ε hε => by
    obtain ⟨β, hβ, hb⟩ := apx k 𝕜 μ ι A f M 𝒰 hμ.1 hU q hq ε hε
    obtain ⟨v, hv, he, hs, -⟩ := cjS k 𝕜 μ ι A f M 𝒰 hμ.1 hU β hβ q hq
    exact ⟨v, (hV v).2 ⟨hv, hs⟩, fun g => by rw [he]; exact hb g⟩
  have uq : ∀ p ∈ 𝒰, ∀ p' ∈ 𝒰, (∀ v ∈ 𝒱, ip (v : G k f.n → ℂ) p = ip (v : G k f.n → ℂ) p') → p = p' := fun p hp1 p' hp2 h => by
    have h0 := uq0 𝒱 ((-1 : ℂ) • p' + p) (hn _ (𝒰.add_mem (𝒰.smul_mem _ hp2) hp1)) (hd _ (𝒰.add_mem (𝒰.smul_mem _ hp2) hp1)) fun v hv => by
      rw [innerProduct_smul_add_right, h v hv]; simp
    have : p - p' = 0 := by rw [← h0]; simp [sub_eq_add_neg, add_comm]
    exact sub_eq_zero.1 this
  have adj : ∀ v ∈ 𝒰, ∀ p ∈ 𝒰, ∀ y, ip (RankinSelbergDefinitions.RightTranslationOperator₂ y v : G k f.n → ℂ) p = ip (v : G k f.n → ℂ) (RankinSelbergDefinitions.RightTranslationOperator₂ y⁻¹ p) := fun v hv p hp1 y => by
    rcases (hU.2 v hv).1 with rfl | cv
    · simp [ip]
    rcases (hU.2 p hp1).1 with rfl | cp
    · simp [ip]
    exact (ipT k f v p cv cp).2.1 y
  have okU : ∀ φ : ι → GL (Fin f.n) 𝕜 → ℂ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ i, ∀ w ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i)), ∀ j, Function.update φ i w j ∈ NormalisedPrincipalSeries (mir (x j)) := fun φ h i w hw j => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hw
    · rw [Function.update_of_ne hj]; exact h j
  have ct : ∀ (L : List CharacterEntry), ∀ w ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) L, Continuous w := fun L w hw => (k1 𝕜 f.n w w hw.1 hw.1).1
  choose! P hPP using hp
  refine ⟨P, ⟨N, C, fun φ h => (hPP φ h).2.2⟩, fun φ h => ⟨(hPP φ h).1, (hPP φ h).2.1, fun i g => ?_, fun i φ' hφ' a => ?_⟩⟩
  · have hw : (fun y => φ i (y * g)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i)) := (k1d 𝕜 f.n _ _ _ (h i) (h i)).2.2.2.2 g
    have ho := okU φ h i _ hw
    refine uq _ (hPP _ ho).1 _ ((hU.2 _ (hPP φ h).1).2.2.2 (A.infinitePlaceEmbedding₃ i g)) fun v hv => ?_
    have hv' : RepresentationAtInfinitePlace A i g⁻¹ v ∈ 𝒱 := (topA k 𝕜 μ ι A f M 𝒰 𝒱 hU hV v hv).1 (A.infinitePlaceEmbedding₃ i g⁻¹)
    have e1 := hinv φ h v hv i g⁻¹
    rw [inv_inv] at e1
    rw [← (hPP _ ho).2.1 v hv, ← e1, (hPP φ h).2.1 _ hv']
    have e2 := adj v ((hV v).1 hv).1 (P φ) (hPP φ h).1 (jA A i g⁻¹)
    have e3 : (jA A i g⁻¹ : G k f.n)⁻¹ = jA A i g := by rw [map_inv, inv_inv]
    rw [e3] at e2
    exact e2
  · have hw : a • φ i + φ' ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := f.n) (mir (x i)) := (k1d 𝕜 f.n _ _ _ (h i) hφ').1 a
    have ho := okU φ h i _ hw
    have ho' := okU φ h i _ hφ'
    refine uq _ (hPP _ ho).1 _ (𝒰.add_mem (𝒰.smul_mem _ (hPP φ h).1) (hPP _ ho').1) fun v hv => ?_
    rw [innerProduct_smul_add_right, ← (hPP _ ho).2.1 v hv, ← (hPP _ ho').2.1 v hv, ← (hPP φ h).2.1 v hv]
    exact inducedPairing_update_smul_add ν A τ v (hI v hv) φ (fun j => ct _ _ (h j)) i φ' (ct _ _ hφ') a

end GeneralLinearForms.Proofs₂.InducedPairingConjugateLinearity
