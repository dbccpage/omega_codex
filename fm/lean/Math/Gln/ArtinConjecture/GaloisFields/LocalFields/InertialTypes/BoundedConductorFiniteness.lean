import Gln.ArtinConjecture.GaloisFields.LocalFields.InertialTypes.CommutativeWeilDeligne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.InertiaFiniteCharacterSum

def InertFin : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n c : ℕ),
  ∃ L : IntermediateField x.K x.Kb, FiniteDimensional x.K L ∧
    ∀ σ : LocalCorrespondence.Irr x n, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (r x n σ) ≤ c → ∀ w : x.W, LocalCorrespondence.LF.deg w = 0 → (∀ z ∈ L, w.1.1 z = z) →
      (r x n σ).ρ w = 1

def GalExt : Prop := ∀ (x y₀ : LocalCorrespondence.LF) (j₀ : LocalCorrespondence.Ext x y₀) (L : IntermediateField x.K x.Kb), FiniteDimensional x.K L →
  ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (i : LocalCorrespondence.Ext y₀ y), ArtinGalois.DeepPlaceCyclicExtension.Compat j₀ i j ∧ ArtinGalois.DeepPlaceCyclicExtension.NormalExt j ∧
    ∀ (w' : y.W) (w : x.W), j.Im w' w → ∀ z ∈ L, w.1.1 z = z

theorem inertiaFiniteCharacterSum_of (h1 : InertFin) (h2 : GalExt) : ArtinGalois.InertialTypeConductor.FiniteInertialTypesBoundedCond := by
  unfold ArtinGalois.InertialTypeConductor.FiniteInertialTypesBoundedCond
  intro a ε r hL x y₀ j₀ n c
  obtain ⟨L, hLf, hT⟩ := h1 a ε r hL x n c
  obtain ⟨y, j, i, hC, hN, hfix⟩ := h2 x y₀ j₀ L hLf
  refine ⟨y, j, i, hC, hN, fun σ hσ => ?_⟩
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex j (r x n σ)
  refine ⟨V, hV, isSumOfCharacters_of_comm V fun w1 w2 => ?_⟩
  obtain ⟨X, -, hX⟩ := hV
  obtain ⟨f, -, him⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex j
  set c' : y.W := w1 * w2 * (w2 * w1)⁻¹ with hc'
  obtain ⟨u, hu, hdeg⟩ := him c'
  have hd : LocalCorrespondence.LF.deg c' = 0 := by
    simp only [c', LocalCorrespondence.LF.deg, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv]
    ring
  have hρu : (r x n σ).ρ u = 1 := hT σ hσ u (by rw [hdeg, hd, mul_zero]) (hfix c' u hu)
  have hVc : V.ρ c' = 1 := by
    have h := hX c' u hu
    rw [hρu, Matrix.mul_one] at h
    calc V.ρ c' = V.ρ c' * X.val * (X⁻¹).val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = 1 := by rw [h, Units.mul_inv]
  have hw : w1 * w2 = c' * (w2 * w1) := by rw [hc', inv_mul_cancel_right]
  rw [← map_mul, ← map_mul, hw, map_mul, hVc, one_mul]

end ArtinGaloisProofs.InertiaFiniteCharacterSum
