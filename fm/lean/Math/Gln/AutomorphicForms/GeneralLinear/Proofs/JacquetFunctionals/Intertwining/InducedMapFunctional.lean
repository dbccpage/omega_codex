import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BorelEquivariantFunctionals

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedMapFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma II_shl_zero (L : List CharacterEntry) : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L := by
  have h : ∀ i : Fin n, (auxiliaryItem₄ L (0 : Fin n → ℂ)).getD i 0 = L.getD i 0 := by
    intro i
    unfold auxiliaryItem₄
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp
  unfold NormalisedPrincipalSeries
  simp only [h]

lemma wordDeriv_wordDeriv_eq_append (w w' : List (Fin n × Fin n × Bool)) (f : GL (Fin n) 𝕜 → ℂ) : wordDerivative w' (wordDerivative w f) = wordDerivative (w' ++ w) f := by
  unfold wordDerivative
  rw [List.foldr_append]

theorem main : InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → ArchimedeanWhittaker.St_lam → ArchimedeanWhittaker.WhittakerFunctionalUniqueness₄ → BorelFunctionalIntertwiningMap → JacquetFunctionalProportional := by
  intro hk1d hk2 hk3 hlam hunq hind1 𝕜 _ _ _ μ n c L' L ℓ hSD hc hC hBT
  have hl := hlam 𝕜 μ n c hSD hc
  have h1 := hind1 𝕜 n L' L ℓ hC hBT
  let T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (GL (Fin n) 𝕜 → ℂ) := LinearMap.pi fun g => ℓ.comp (LinearMap.funLeft ℂ ℂ fun x => x * g)
  have hT : ∀ f, T f = functionalRightTranslate ℓ f := fun f => rfl
  set Λ := (lam μ c L).comp T with hΛ
  have hΛf : ∀ f, Λ f = lam μ c L (functionalRightTranslate ℓ f) := fun f => rfl
  have hCΛ : Ctk (NormalisedPrincipalSeries (n := n) L') Λ := by
    obtain ⟨N, C, hN⟩ := hl.cts L 0
    obtain ⟨Nl, Cl, hNl⟩ := hC
    obtain ⟨A, r, hA⟩ := hk3 𝕜 n L' 0 Nl
    refine ⟨Nl + N, C * (Cl * (A * 1 ^ r)), fun f hf B hB => ?_⟩
    rw [hΛf, hl.nrm L]
    have := hN 0 (by simp) (functionalRightTranslate ℓ f) (by rw [II_shl_zero]; exact (h1 f hf).1) (Cl * (A * 1 ^ r * B)) (by
      intro w hw x hx
      rw [(h1 f hf).2.1 w]
      have hwf : wordDerivative w f ∈ NormalisedPrincipalSeries (n := n) L' := (hk1d 𝕜 n L' f f hf hf).2.2.2.1 w
      have hP : PBk Nl (wordDerivative w f) B := by
        intro w' hw' x' hx'
        rw [wordDeriv_wordDeriv_eq_append]
        exact hB _ (by rw [List.length_append]; omega) x' hx'
      have h3 := (hA L' (fun i _ => by simp) _ hwf).2 B x 1 le_rfl ((hk2 𝕜 n).2.1 x x hx hx).1 hP
      exact hNl _ ((hk1d 𝕜 n L' _ _ hwf hwf).2.2.2.2 x) _ h3)
    calc _ ≤ C * (Cl * (A * 1 ^ r * B)) := this
      _ = _ := by ring
  have hTp : ∀ f ∈ NormalisedPrincipalSeries (n := n) L', ∀ y, Uni y → Λ (fun x => f (x * y)) = ek (c * sup 0 y) * Λ f := by
    intro f hf y hy
    rw [hΛf, hΛf, (h1 f hf).2.2 y]
    exact hl.typ L _ (h1 f hf).1 y hy
  obtain ⟨a, ha⟩ := hunq 𝕜 μ n c hSD hc L' Λ hCΛ hTp
  refine ⟨a, fun f hf => ⟨ha f hf, ?_⟩⟩
  funext g
  show lam μ c L (fun x => functionalRightTranslate ℓ f (x * g)) = a * lam μ c L' (fun x => f (x * g))
  rw [← (h1 f hf).2.2 g]
  exact ha _ ((hk1d 𝕜 n L' f f hf hf).2.2.2.2 g)

end GeneralLinearForms.Proofs₂.InducedMapFunctional
