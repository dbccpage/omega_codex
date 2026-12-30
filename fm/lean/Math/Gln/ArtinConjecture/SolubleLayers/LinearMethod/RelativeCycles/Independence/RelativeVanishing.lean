import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.CycleVanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.TupleChains
import Gln.ArtinConjecture.GaloisFields.Assembly.LocallySymmetricSpaces.Refinement
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.HomologousChains
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
noncomputable section
namespace ArtinSoluble.L.FE
open NumberField Matrix MeasureTheory ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization
open scoped Classical
namespace Port

theorem relZero : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c c' : ℝ) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < c' → c' < 1 / (2 * N) →
  (∀ σ ∈ D.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
      (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
      ∑ σ ∈ D.support, D σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0) →
  (∀ (D₀ : Set X.Z), X.IsStrictFundamentalDomain D₀ → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
      (∀ g z, f (X.vertexAction₂ g z) = f z) →
      (∀ z, X.Short c z → f z = 0) →
      ∑ σ ∈ D.support, (D σ * X.orient o σ : ℤ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) = 0) →
  ∃ (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
    (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧
      ∀ i, X.Short c' (σ i)) ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ D.support, (D σ : ℂ) * f σ = 0 +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
          (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ := by
  intro K _ _ N X o c c' D std pos lt hN hD hZ hI
  have ok : ∀ σ ∈ D.support, Ok X (.ofFn σ) := fun σ hσ => by
    refine ⟨X.tag σ, fun z hz => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    refine ⟨(hD σ hσ).1 i, ?_⟩
    rw [Setup.tag, dif_pos i.pos]
    exact (hD σ hσ).2.1 _ _
  obtain ⟨D₀, fd⟩ := ArtinGaloisProofs.StabilizerFiniteness.exists_FD X
  obtain ⟨P, R, hP, hR, e⟩ := exists_bound (c := c') std fun A _ f hf =>
    (cyc_of_relCyc std ok hZ).ev_eq_zero (o := o) std pos lt (fun f t => by
      rw [← hI D₀ fd f t.cont t.inv t.short]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral, if_pos ⟨(hD σ hσ).1, (hD σ hσ).2.1⟩, zsmul_eq_mul, Int.cast_mul, mul_assoc]) hf
  exact ArtinGalois.FactorFourRefinement.refine4_holds K N X c' D std (pos.trans lt) hN hD
    (fun e f i b => hZ e f i fun t ht => b t (ArtinGaloisProofs.HomologyChange.boundarySimplex_mono X lt.le _ ht)) P R hP hR e

open ArtinGaloisProofs.HomologyChange in
theorem homChg : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (c₁ : ℝ)
  (ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → 0 < c → c < 1 / (2 * N) → X.IsFund o c ch → (∀ σ ∈ ch.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  0 < c₁ → c₁ ≤ c → X.IsFund o c₁ ch' → (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
  ∃ c' : ℝ, c' < 1 / (2 * N) ∧ ∃ (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    (∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
    (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧
      ∀ i, X.Short c' (σ i)) ∧
    ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ ch.support, (ch σ : ℂ) * f σ = ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
          (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ := by
  intro K _ _ N X o c ch c₁ ch' hs hc hc2 hf hsm _ hle hf₁ hsm'
  have hf' := isFund_mono X o hle ch' hf₁
  have hsupp : ∀ σ ∈ (ch - ch').support, σ ∈ ch.support ∨ σ ∈ ch'.support := by
    intro σ hσ
    have := Finsupp.support_sub hσ
    simpa [Finset.mem_union] using this
  obtain ⟨c', lt, hc'⟩ := exists_between hc2
  obtain ⟨P, R, hP, hR, hPR⟩ := relZero K N X o c c' (ch - ch') hs hc lt hc'
    (by
      intro σ hσ
      rcases hsupp σ hσ with h1 | h1
      · exact ⟨(hf.1 σ h1).1, (hf.1 σ h1).2, hsm σ h1⟩
      · exact ⟨(hf'.1 σ h1).1, (hf'.1 σ h1).2, hsm' σ h1⟩)
    (by
      intro e f hinv hb
      have h1 := hf.2.1 e f hinv hb
      have h2 := hf'.2.1 e f hinv hb
      have := sum_sub (γ := ℤ) ch ch' (fun σ => ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)))
      simp only [Int.cast_id] at this
      rw [this, h1, h2, sub_zero])
    (by
      intro D₀ hD f hcont hinv hsh
      have h1 := hf.2.2 D₀ hD f hcont hinv hsh
      have h2 := hf'.2.2 D₀ hD f hcont hinv hsh
      have := sum_sub (γ := ℂ) ch ch' (fun σ => (X.orient o σ : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)))
      have e1 : ∀ A : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ,
          ∑ σ ∈ A.support, ((A σ * X.orient o σ : ℤ) : ℂ) *
            ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
              f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
          ∑ σ ∈ A.support, (A σ : ℂ) * ((X.orient o σ : ℂ) *
            ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
              f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) := by
        intro A
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        push_cast; ring
      rw [e1, this, ← e1, ← e1, h1, h2, sub_self])
  refine ⟨c', hc', P, R, hP, hR, fun f hinv => ?_⟩
  have h1 := hPR f hinv
  have h2 := sum_sub (γ := ℂ) ch ch' f
  rw [h2] at h1
  linear_combination h1


end Port
end ArtinSoluble.L.FE
