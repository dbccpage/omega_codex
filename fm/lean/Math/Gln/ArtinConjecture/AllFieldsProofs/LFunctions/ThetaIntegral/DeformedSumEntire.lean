import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.SingleIntegralEntire
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.SignedFundamentalDomain
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.ImaginaryQuadraticField
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology
open NumberField.ComplexEmbedding (conjugate)
open ArtinAllFieldsProofs.Z (Φ P FinitePlaceType FiniteAdeles₆)
open scoped Classical
namespace ArtinAllFieldsLemmas.DeformedThetaSumEntire

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
  {K : Type} [Field K] [NumberField K] [Algebra E K]

theorem mem_or (hs : ArtinAllFieldsProofs.Z.Std ι E ιE) (σ : K →+* ℂ) : σ ∈ Φ E ιE K ∨ conjugate σ ∈ Φ E ιE K := by
  have := hs.imag
  rcases (ArtinAllFieldsLemmas.KatzImaginaryQuadraticField.two_emb hs.quad ιE).2 (σ.comp (algebraMap E K)) with e | e
  · exact .inl (by simpa [ArtinAllFieldsProofs.Z.Φ] using e)
  · refine .inr ?_
    simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    have := RingHom.congr_fun e x
    simp only [RingHom.comp_apply] at this ⊢
    simp [ComplexEmbedding.conjugate, this]

theorem exists_places (hs : ArtinAllFieldsProofs.Z.Std ι E ιE) :
    ∃ w₀ ∈ P ι E ιE K, ∃ w₁ ∈ ArtinAllFieldsProofs.Z.ConjugateTypePlaces ι E ιE K, w₁ ∉ P ι E ιE K := by
  have := hs.imag
  obtain ⟨ne, two⟩ := ArtinAllFieldsLemmas.KatzImaginaryQuadraticField.two_emb hs.quad ιE
  obtain ⟨σ, hσ⟩ : ∃ σ : K →+* ℂ, σ ∈ Φ E ιE K :=
    (mem_or (K := K) hs (Classical.arbitrary _)).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have cσ : σ.comp (algebraMap E K) = ιE := by simpa [ArtinAllFieldsProofs.Z.Φ] using hσ
  have hτ : conjugate σ ∉ Φ E ιE K := fun h => ne (by
    have h' : (conjugate σ).comp (algebraMap E K) = ιE := by simpa [ArtinAllFieldsProofs.Z.Φ] using h
    refine Eq.trans ?_ h'
    ext x; simp [ComplexEmbedding.conjugate, ← cσ])
  obtain ⟨w₀, h0, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨w₁, h1, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι (conjugate σ)
  refine ⟨w₀, ⟨σ, hσ, h0⟩, w₁, ⟨_, hτ, h1⟩, ?_⟩
  rintro ⟨ρ, hρ, hi⟩
  have cρ : ρ.comp (algebraMap E K) = ιE := by simpa [ArtinAllFieldsProofs.Z.Φ] using hρ
  obtain ⟨x, lt, le⟩ := hs.split
  have coe : ((algebraMap (𝓞 E) (𝓞 K) x : 𝓞 K) : K) = algebraMap E K x := rfl
  have mem : algebraMap (𝓞 E) (𝓞 K) x ∈ w₁.asIdeal := (hi _).2 (by
    rw [coe, ← RingHom.comp_apply ρ, cρ]; exact lt)
  refine absurd ((h1 _).1 mem) (not_lt.2 ?_)
  rw [coe, ← RingHom.comp_apply (conjugate σ), show (conjugate σ).comp (algebraMap E K) = conjugate ιE from by
    ext z; simp [ComplexEmbedding.conjugate, ← cσ]]
  exact le

theorem steps (hs : ArtinAllFieldsProofs.Z.Std ι E ιE) {n : ℕ} {u : Fin n → Kˣ} {k : (K →+* ℂ) → ℤ}
    {h : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ} (H : ArtinAllFieldsProofs.Z.X.StepHyp ι E ιE K u k h) :
    Differentiable ℂ (ArtinAllFieldsProofs.Z.X.Fst (Φ E ιE K) (P ι E ιE K) u h (ArtinAllFieldsProofs.Z.X.katzMonomialSymbol E ιE K k)) := by
  obtain ⟨w₀, hw₀, w₁, hw₁, hn⟩ := exists_places (K := K) hs
  have s₀ : ∀ y, h y ≠ 0 → ArtinSoluble.Z.K.Ad.val w₀ (y 0 0) = 1 := fun y hy => H.supp y hy w₀ (Or.inl hw₀)
  have s₁ : ∀ y, h y ≠ 0 → ArtinSoluble.Z.K.Ad.val w₁ (y 0 0) = 1 := fun y hy => H.supp y hy w₁ (Or.inr hw₁)
  obtain ⟨M, M0, den⟩ := exists_den (T := P ι E ιE K) H.isLocalSchwartz₂
  obtain ⟨B, bd⟩ := exists_bound (T := P ι E ιE K) H.isLocalSchwartz₂
  have kill := exists_kill H.isLocalSchwartz₂ hw₀ s₀
  have zero : sampleFunction (P ι E ιE K) h 0 = 0 := sample_zero_eq_zero H.isLocalSchwartz₂ hn s₁
  have : Nonempty (Φ E ιE K) :=
    (mem_or (K := K) hs (Classical.arbitrary _)).elim (fun h => ⟨⟨_, h⟩⟩) fun h => ⟨⟨_, h⟩⟩
  refine Differentiable.fun_sum fun π _ => Differentiable.const_mul ?_ _
  have key := differentiable_gaussS (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) (ArtinAllFieldsProofs.Z.X.degOf E ιE K k) (mem_or hs)
    (fun i => (ArtinAllFieldsProofs.Z.X.stdList u π).getD (Fintype.equivFin _ i) 1) (sampleFunction (P ι E ιE K) h) (fun _ => rfl) M0 den zero bd kill
  let v := fun i : CycleCoordinateIndex (Φ E ιE K) => (ArtinAllFieldsProofs.Z.X.stdList u π).getD (Fintype.equivFin _ i) 1
  have em : (fun i : CycleCoordinateIndex (Φ E ιE K) => ArtinSoluble.L.Op.metric (.refl _) (Φ E ιE K)
      ((ArtinAllFieldsProofs.Z.X.pr1 (ArtinAllFieldsProofs.Z.X.stdList u π)).getD (Fintype.equivFin _ i) 1)) =
      fun i => Matrix.diagonal fun j : CycleCoordinateIndex (Φ E ιE K) => (sz v i j.1 : ℂ) := by
    funext i
    rw [getD_unitPairList, metric_eq]
    rfl
  have e : ArtinAllFieldsProofs.Z.X.gaussThetaIntegrandDetPow (ArtinAllFieldsProofs.Z.X.pr1 (ArtinAllFieldsProofs.Z.X.stdList u π))
      (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) (ArtinAllFieldsProofs.Z.X.katzMonomialSymbol E ιE K k)) =
      ArtinAllFieldsProofs.Z.X.gaussS (fun i => Matrix.diagonal fun j : CycleCoordinateIndex (Φ E ιE K) => (sz v i j.1 : ℂ))
        (auxCountIdentity (ArtinSoluble.X.Katz.ft (P ι E ιE K) h) fun σ => MvPolynomial.X (0, 0) ^ ArtinAllFieldsProofs.Z.X.degOf E ιE K k σ) := by
    funext s
    unfold ArtinAllFieldsProofs.Z.X.gaussThetaIntegrandDetPow
    rw [← em]
    rfl
  exact e ▸ key

end ArtinAllFieldsLemmas.DeformedThetaSumEntire

theorem ArtinAllFieldsProofs.Z.X.headSteps1_holds : ArtinAllFieldsProofs.Z.X.HeadSteps1 := by
  unfold ArtinAllFieldsProofs.Z.X.HeadSteps1
  intro p _ ι E _ _ ιE hs K _ _ _ n u k h H
  exact ArtinAllFieldsLemmas.DeformedThetaSumEntire.steps hs H
