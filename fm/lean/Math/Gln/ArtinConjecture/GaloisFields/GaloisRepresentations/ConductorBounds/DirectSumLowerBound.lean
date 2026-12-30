import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorOfSums
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.ConductorAdditivity
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.condSumGe
open LocalCorrespondence LocalCorrespondence.LF

theorem conductorExponent_eq_artinConductor {x : LocalCorrespondence.LF} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (D : Ms x) {Φ : x.W}
    (hΦ : deg Φ = -1) (hD : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0)
    {n : ℕ} (W : WD x n) {f : ℕ} (hf : WeilDeligneDictionary.IsCond W f) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε W = f := by
  obtain ⟨f', c, hf', hc, he⟩ := cond_ex hL W D hΦ hD
  obtain rfl := WeilDeligneDictionary.NewVectorWeilDeligne.cond_uniq hf hf'
  have hmem : f ∈ {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, W.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))} := ⟨D, Φ, c, hΦ, hD, he⟩
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨f, hmem⟩ ?_)
  rintro c' ⟨D', Φ', b, hΦ', hD', he'⟩
  obtain ⟨f'', c'', hf'', hc'', he''⟩ := cond_ex hL W D' hΦ' hD'
  obtain rfl := WeilDeligneDictionary.NewVectorWeilDeligne.cond_uniq hf hf''
  exact (exponent_eq_of_monomial_eq hc'' fun s => (he'' s).symm.trans (he' s)).le

end ArtinGaloisProofs.condSumGe

theorem ArtinGalois.ConductorsOfSums.condSumGe_holds : ArtinGalois.ConductorsOfSums.CondSumGe := by
  unfold ArtinGalois.ConductorsOfSums.CondSumGe ArtinGalois.Par.AllL
  intro a ε r hL x ι _ d V s n U hS i
  by_cases hex : ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W), LocalCorrespondence.LF.deg Φ = -1 ∧
      ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0
  · obtain ⟨D, Φ, hΦ, hD⟩ := hex
    obtain ⟨fU, -, hfU, -, -⟩ := ArtinGaloisProofs.condSumGe.cond_ex hL U D hΦ hD
    obtain ⟨fi, -, hfi, -, -⟩ := ArtinGaloisProofs.condSumGe.cond_ex hL (V i) D hΦ hD
    rw [ArtinGaloisProofs.condSumGe.conductorExponent_eq_artinConductor hL D hΦ hD U hfU, ArtinGaloisProofs.condSumGe.conductorExponent_eq_artinConductor hL D hΦ hD (V i) hfi]
    exact ArtinGaloisProofs.condSumGe.cond_sum hL D hΦ hD hS hfU i hfi
  · have h0 : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (V i) = 0 := by
      unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
      convert Nat.sInf_empty
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨D, Φ, b, hΦ, hD, -⟩
      exact hex ⟨D, Φ, hΦ, hD⟩
    rw [h0]
    exact Nat.zero_le _
