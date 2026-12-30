import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopFieldSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.parB

theorem ker_open {x : LocalCorrespondence.LF} {m : ℕ} (V : LocalCorrespondence.WD x m) (χ : Fin m → (x.W →* ℂˣ)) (X : GL (Fin m) ℂ)
    (hX : ∀ w, V.ρ w * X.val = X.val * Matrix.diagonal fun a => ((χ a w : ℂˣ) : ℂ)) (i : Fin m) :
    IsOpen {w : x.W | χ i w = 1} := by
  have hsub : {w : x.W | V.ρ w = 1} ⊆ ((χ i).ker : Set x.W) := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    have h := hX w
    rw [hw, Matrix.one_mul] at h
    have h2 : Matrix.diagonal (fun a => ((χ a w : ℂˣ) : ℂ)) = 1 := by
      have e : Matrix.diagonal (fun a => ((χ a w : ℂˣ) : ℂ)) =
          (X⁻¹ : GL (Fin m) ℂ).val * (X.val * Matrix.diagonal fun a => ((χ a w : ℂˣ) : ℂ)) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [e, ← h, Units.inv_mul]
    have h3 := congrFun (congrFun h2 i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h3
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    exact Units.val_eq_one.1 h3
  have hopen := Subgroup.isOpen_of_mem_nhds (χ i).ker (g := 1)
    (Filter.mem_of_superset (V.smooth.mem_nhds (by simp)) hsub)
  convert hopen using 1
  ext w
  simp [MonoidHom.mem_ker]

def chRho {x : LocalCorrespondence.LF} (χ : x.W →* ℂˣ) : x.W →* LocalCorrespondence.Mat 1 where
  toFun w := Matrix.diagonal fun _ => ((χ w : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [Matrix.diagonal_mul_diagonal]

def charWeilDeligne {x : LocalCorrespondence.LF} (χ : x.W →* ℂˣ) (hχ : IsOpen {w : x.W | χ w = 1}) : LocalCorrespondence.WD x 1 where
  ρ := chRho χ
  N := 0
  smooth := by
    convert hχ using 1
    ext w
    simp only [Set.mem_ofPred_eq, chRho, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro h
      have h0 := congrFun (congrFun h 0) 0
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h0
      exact Units.val_eq_one.1 h0
    · intro h
      simp [h]
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := by
    have e : (chRho χ w).mulVecLin = ((χ w : ℂˣ) : ℂ) • LinearMap.id := by
      ext v i
      simp [chRho, Matrix.mulVec_diagonal]
    rw [e]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

theorem sum_of_isSumOfCharacters {x : LocalCorrespondence.LF} {m : ℕ} (V : LocalCorrespondence.WD x m) (hS : ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters V) (hN : V.N = 0) :
    ∃ χ : Fin m → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum χ 0 V := by
  obtain ⟨χ, X, hX⟩ := hS
  refine ⟨fun i => charWeilDeligne (χ i) (ker_open V χ X hX i), by simp, fun i => Matrix.of fun a (_ : Fin 1) => X.val a i,
    ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro y _
    have hy : y = ∑ i, (Matrix.of fun a (_ : Fin 1) => X.val a i).mulVecLin
        (fun _ => ((X⁻¹ : GL (Fin m) ℂ).val *ᵥ y) i) := by
      have e : y = X.val *ᵥ ((X⁻¹ : GL (Fin m) ℂ).val *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      ext a
      conv_lhs => rw [e]
      simp [Matrix.mulVec, dotProduct]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)
  · simp [hN, charWeilDeligne]
  · ext a b
    have h := congrFun (congrFun (hX w) a) i
    rw [Matrix.mul_diagonal] at h
    have e1 : (V.ρ w * Matrix.of fun a (_ : Fin 1) => X.val a i) a b = (V.ρ w * X.val) a i := by
      simp [Matrix.mul_apply]
    rw [e1, h]
    simp [charWeilDeligne, chRho, LocalCorrespondence.LF.nrm, Matrix.mul_diagonal]

end ArtinGaloisProofs.parB

theorem ArtinGalois.TopFieldSteps.parB_holds : ArtinGalois.TopFieldSteps.IsobaricSumLocalParameter := by
  unfold ArtinGalois.TopFieldSteps.IsobaricSumLocalParameter
  intro _ hT a ε r hL
  refine ⟨?_, fun x m V hS hN => ArtinGaloisProofs.parB.sum_of_isSumOfCharacters V hS hN, ?_⟩
  · intro F _ A X v m V hX hV
    have hsph : ∀ i, ArtinGalois.Aut.Sph (A.f i).φ := by
      obtain ⟨U, hU, -⟩ := hV
      intro i
      obtain ⟨σ, hσ, -⟩ := hU i
      exact hσ.1
    exact (ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT a ε r hL F A X hsph hX v).2 m V hV
  · intro F _ f v hf
    obtain ⟨σ, hσ, -⟩ := ((hT.compF a ε r hL F f hf).1 v).1
    exact ⟨σ, hσ⟩
