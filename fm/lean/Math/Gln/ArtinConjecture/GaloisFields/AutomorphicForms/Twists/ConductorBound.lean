import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepConductor
set_option autoImplicit false
open LocalCorrespondence (WD)

namespace ArtinGaloisProofs.twistB

theorem isTensor_symm₃ {x : LocalCorrespondence.LF} {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) :
    V'.IsTensorProductWD V U := by
  obtain ⟨hl, t, hs, ht⟩ := h
  refine ⟨hl.trans (mul_comm _ _), t.flip, ?_, fun a b => ⟨?_, fun w => (ht b a).2 w⟩⟩
  · rw [← hs]; congr 1; ext c; exact ⟨fun ⟨a, b, h⟩ => ⟨b, a, h⟩, fun ⟨a, b, h⟩ => ⟨b, a, h⟩⟩
  · simp only [LinearMap.flip_apply]
    rw [(ht b a).1, add_comm]

theorem low (hC : ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF}
    {n : ℕ} (χ : WD x 1) : ∀ (l : ℕ) (V : WD x n) (U : WD x l), l = 1 * n → χ.IsTensorProductWD V U →
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U + n * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε χ := by
  intro l V U hl h
  subst hl
  have := (hC a ε r hL x 1 n χ V U h).2.1
  simpa using this

end ArtinGaloisProofs.twistB

theorem ArtinGalois.StepConductorPieces.twistB_holds : ArtinGalois.StepConductorPieces.TwistB := by
  unfold ArtinGalois.StepConductorPieces.TwistB
  intro hC a ε r hL x n χ
  refine ⟨n * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε χ, fun V U h => ?_⟩
  have h1 := (hC a ε r hL x n 1 V χ U h).1
  have h2 := ArtinGaloisProofs.twistB.low hC hL χ (n * 1) V U (by rw [Nat.mul_comm]) (ArtinGaloisProofs.twistB.isTensor_symm₃ h)
  simp only [Nat.one_mul] at h1
  omega
