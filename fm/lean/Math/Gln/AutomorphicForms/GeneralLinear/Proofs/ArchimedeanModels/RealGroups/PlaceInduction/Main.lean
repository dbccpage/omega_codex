import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SmoothVectors

open Complex RamanujanSelberg Matrix MeasureTheory Filter
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.PlaceInductionBorelFunctional
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

theorem foldr_complexField_zero (j : GL (Fin n) 𝕜 →* H) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℂ) (l : List (Fin n)) :
    l.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then c b * f x else 0) (fun _ : H => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, ih]
    funext x
    simp [elementaryLieDerivative, lie]

theorem infinitesimalCharacter_zero (j : GL (Fin n) 𝕜 →* H) (l : Multiset ℂ) (h : l.card = n) : InfAt j (fun _ : H => (0 : ℂ)) l := by
  refine ⟨h, fun g => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩, fun u g => ?_⟩
  unfold capelli
  simp only [foldr_complexField_zero j _ (fun b => u + ((n : ℂ) - 1) / 2 - b.val)]
  simp

theorem fe0 [MeasurableSpace 𝕜] (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* H) (kL kR : 𝕜ˣ → ℂ) : FEk μ j kL kR (fun _ : H => (0 : ℂ)) := by
  intro a Ψ g
  simp

theorem main : SmoothVectorsStableUnderDerivatives → St_l0 → GeneralLinearForms.ArchimedeanModels.BorelEquivarianceInductionStep → ClassInfinitesimalCharacterUnique → FunctionalEquationKernelsExist → ExistsBorelEquivariantFunctional := by
  intro topA l0 stp cap0 pr0 k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 hμ hU hne hV
  obtain ⟨p, p', hcap⟩ := cap0 k 𝕜 μ ι A f hμ
  obtain ⟨y₀, ℓ₀, hy, hl, hP0⟩ := l0 k 𝕜 μ ι A f M 𝒰 𝒱 hμ.1 hU hne hV
  obtain ⟨v₁, hv₁, hn₁⟩ := hP0.ne
  have hv0 : v₁ ≠ 0 := fun h => hn₁ (by rw [h, map_zero])
  have hcl : ∀ v ∈ 𝒱, v ≠ 0 → InCuspidalClass f v := fun v hv h0 => ((hU.2 v ((hV v).1 hv).1).1).resolve_left h0
  have hsm : ∀ v ∈ 𝒱, IsSmoothAtInfinity₄ A v := fun v hv => (topA k 𝕜 μ ι A f M 𝒰 𝒱 hU hV v hv).2.1
  have hz : ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = fun _ => 0 := rfl
  have hinf : ∀ i, ∀ v ∈ 𝒱, InfAt (jA A i) v (p i) ∧ ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter (jA A i) v (p' i) := by
    intro i v hv
    by_cases h0 : v = 0
    · have h1 := hcap v₁ (hcl v₁ hv₁ hv0) (hsm v₁ hv₁) i
      subst h0
      refine ⟨by rw [hz]; exact infinitesimalCharacter_zero _ _ h1.1.1, ?_⟩
      have : (fun g => conj ((0 : AdelicBoundedContinuous k f.n) g)) = fun _ : G k f.n => (0 : ℂ) := by funext g; simp
      unfold ArchimedeanParameters.HasAntiholomorphicInfinitesimalCharacter
      rw [this]; exact infinitesimalCharacter_zero _ _ h1.2.1
    · exact hcap v (hcl v hv h0) (hsm v hv) i
  choose kL kR hL hR nL nR hFE using pr0 k 𝕜 μ ι A f hμ
  have hfe : ∀ i, ∀ v ∈ 𝒱, FEk μ (jA A i) (kL i) (kR i) v := by
    intro i v hv
    by_cases h0 : v = 0
    · subst h0; rw [hz]; exact fe0 μ _ _ _
    · exact hFE i v (hcl v hv h0)
  have key : ∀ S : Finset ι, ∃ x τ, IsPartlyBorelEquivariant A 𝒱 ℓ₀ S x τ ∧ ∀ i ∈ S, (x i : Multiset CharacterEntry).map (rA 𝕜) = p i ∧ (x i : Multiset CharacterEntry).map (rB 𝕜) = p' i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => [], ℓ₀, hP0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨x, τ, hP, hx⟩ := ih
      obtain ⟨L, τ', hP', hA, hB⟩ := stp k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ S x τ i (p i) (p' i) (kL i) (kR i) hμ hU hV hP hi (hinf i) (hL i) (hR i) (nL i) (nR i) (hfe i)
      refine ⟨Function.update x i L, τ', hP', fun j hj => ?_⟩
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact ⟨hA, hB⟩
      · rw [Function.update_of_ne h]; exact hx j (Finset.mem_of_mem_insert_of_ne hj h)
  obtain ⟨x, τ, hP, hx⟩ := key Finset.univ
  refine ⟨y₀, ℓ₀, x, τ, hy, hl, hP, fun v hv hs i => ?_⟩
  rw [(hx i (Finset.mem_univ i)).1, (hx i (Finset.mem_univ i)).2]
  exact hcap v hv hs i

end GeneralLinearForms.Proofs₂.PlaceInductionBorelFunctional
