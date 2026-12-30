import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.CuspidalSupportOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.PrincipalSeriesJacquet
open LocalCorrespondence (WD)

variable {x : LocalCorrespondence.LF} {n i : ℕ}

theorem exists_ordering {a : LocalCorrespondence.ArtinMapFamily} {r : LocalCorrespondence.Rec} {σ : LocalCorrespondence.Irr x n}
    {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} (h : SuppAB a r σ i A B) :
    ∃ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B ∧
      ∃ U : Fin n → WD x 1, WD.IsSum U 0 (forgetMonodromy (r x n σ)) ∧ ∀ k, ChU a (U k) (C k) := by
  obtain ⟨U, hU, e, hA, hB⟩ := h
  refine ⟨fun j => Sum.elim (fun k => Units.map (A k).toMonoidHom) (fun k => Units.map (B k).toMonoidHom) (e.symm j),
    ⟨e, ?_, ?_⟩, U, hU, ?_⟩
  · intro k z
    simp
  · intro k z
    simp
  · intro j w
    obtain ⟨s, rfl⟩ := e.surjective j
    cases s with
    | inl k => simpa using hA k w
    | inr k => simpa using hB k w

theorem supp {a : LocalCorrespondence.ArtinMapFamily} {r : LocalCorrespondence.Rec} {σ : LocalCorrespondence.Irr x n}
    {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} {C : Fin n → (x.Kˣ →* ℂˣ)} (hC : IsOrderingOfConcatenation C A B)
    (hU : ∃ U : Fin n → WD x 1, WD.IsSum U 0 (forgetMonodromy (r x n σ)) ∧ ∀ k, ChU a (U k) (C k)) :
    SuppAB a r σ i A B := by
  obtain ⟨e, hA, hB⟩ := hC
  obtain ⟨U, hS, hU⟩ := hU
  exact ⟨U, hS, e, fun k w => (hU _ w).trans (hA k _).symm, fun k w => (hU _ w).trans (hB k _).symm⟩

theorem dim_eq (hP : PrincipalSeriesCompositionCount) (hJ : JordanHolderPrincipalSeries) (hI : GenEigenspaceDimIsoInvariant) {c : ℕ} {σ : LocalCorrespondence.Irr x n} {C : Fin n → (x.Kˣ →* ℂˣ)}
    (hσ : Comp C 1 fun _ => σ) (hi : i ≤ n) (hc : 1 ≤ c) {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ)
    {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} (hAB : IsPair χ i A B) :
    Module.finrank ℂ (JacquetGenEigenspace σ ϖ χ i A B) = ShuffleCount C A B := by
  obtain ⟨m, τ, hτ, hsum⟩ := hP x n C
  obtain ⟨p, hp⟩ := (hJ x n C 1 _ hσ).1 m τ hτ
  rw [← hsum i c ϖ χ hi hc hχ A B hAB, ← p.sum_comp, Fin.sum_univ_one]
  exact hI x n i c σ (τ (p 0)) (hp 0) hi hc ϖ χ hχ A B

theorem l4B : ArtinGalois.PrincipalSeriesJacquet.L4B := by
  intro hP hJ hI hSI hSL hF hG hN hO a ε r hr x n i c σ hσ hi hc ϖ χ hχ A B hAB
  have h1 : JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ → SuppAB a r σ i A B := fun h => by
    obtain ⟨C, hC, hCon⟩ := hSI x n i c σ hσ hi hc ϖ χ hχ A B hAB h
    exact supp hC (hSL a ε r hr x n σ C hCon)
  refine ⟨h1, fun hAp => ⟨?_, ?_⟩⟩
  · rintro ⟨hS, h0⟩
    obtain ⟨C, hC, hU⟩ := exists_ordering hS
    rw [dim_eq hP hJ hI (hF a ε r hr x n σ hσ h0 C hU) hi hc hχ hAB]
    exact hO x n i c ϖ χ hi hc hχ A B hAB hAp C hC
  · intro hnot
    by_contra hne
    obtain ⟨C, hC, hCon⟩ := hSI x n i c σ hσ hi hc ϖ χ hχ A B hAB hne
    exact hnot ⟨h1 hne, hN a ε r hr x n σ C (hG x n i c σ hσ hi hc ϖ χ hχ A B hAB hAp C hC hCon hne)⟩

theorem eigenspaceNeZeroOfShuffle_proof : ArtinGalois.PrincipalSeriesJacquet.EigenspaceNeZeroOfShuffle := by
  intro hP hJ hI hF hO a ε r hr x n i c σ hσ hi hc ϖ χ hχ A B hAB hS h0 hbot
  obtain ⟨C, hC, hU⟩ := exists_ordering hS
  have h := dim_eq hP hJ hI (hF a ε r hr x n σ hσ h0 C hU) hi hc hχ hAB
  have h2 := hO x n i A B C hC
  rw [← h, hbot, finrank_bot] at h2
  omega

end ArtinGaloisProofs.CuspidalSupportOrdering

theorem ArtinGalois.PrincipalSeriesJacquet.l4B_holds : ArtinGalois.PrincipalSeriesJacquet.L4B := ArtinGaloisProofs.CuspidalSupportOrdering.l4B

theorem ArtinGalois.PrincipalSeriesJacquet.eigenspaceNeZeroOfShuffle_holds : ArtinGalois.PrincipalSeriesJacquet.EigenspaceNeZeroOfShuffle := ArtinGaloisProofs.CuspidalSupportOrdering.eigenspaceNeZeroOfShuffle_proof
