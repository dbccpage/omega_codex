import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.MatrixComplexes
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompleteRingCompactness
open ArtinGalois.Fam

variable {K : Type} [Field K] {rankAtPoint rkZ : ℕ → ℕ}
  {dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) K} {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) K}

theorem cohomologyMap_mk {F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) K} (hF : IsCM dY dZ F) (i : ℕ)
    (x : Fin (rankAtPoint i) → K) (hx : x ∈ Cy dY i) :
    cohomologyMapOfChainMap hF i (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨F i *ᵥ x, mulVec_mem_matrixComplexCycles hF i x hx⟩ := by
  simp only [cohomologyMapOfChainMap, Submodule.mapQ_apply]
  rfl

theorem sub_mem_boundaries_of_homotopic {F F' : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) K} (h : MatrixFamiliesHomotopic dY dZ F F') (i : ℕ)
    (x : Fin (rankAtPoint i) → K) (hx : x ∈ Cy dY i) : F i *ᵥ x - F' i *ᵥ x ∈ Bd dZ i := by
  obtain ⟨h, h0, hs⟩ := h
  have hx' : dY i *ᵥ x = 0 := by simpa [Cy, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
  rw [← Matrix.sub_mulVec]
  cases i with
  | zero =>
    rw [h0, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
    exact (Bd dZ 0).zero_mem
  | succ i =>
    rw [hs i, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero,
      add_zero]
    simp only [Bd, LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨_, rfl⟩

theorem assemble {G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) K} (hG : IsCM dY dZ G) (i : ℕ)
    (W : Submodule K (MatrixComplexCohomology dZ i)) (hinj : Function.Injective (cohomologyMapOfChainMap hG i))
    (hrange : LinearMap.range (cohomologyMapOfChainMap hG i) = W) {τ : Type}
    (tY : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) K) (tZ : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) K)
    (htY : ∀ t, IsCM dY dY (tY t)) (htZ : ∀ t, IsCM dZ dZ (tZ t))
    (hh : ∀ t, MatrixFamiliesHomotopic dY dZ (fun i => G i * tY t i) (fun i => tZ t i * G i)) :
    ∃ g : (Fin (rankAtPoint i) → K) →ₗ[K] MatrixComplexCohomology dZ i,
      (∀ x ∈ Cy dY i, g x = 0 ↔ x ∈ Bd dY i) ∧ (Cy dY i).map g = W ∧
      ∀ t, ∀ x ∈ Cy dY i, g (tY t i *ᵥ x) = cohomologyMapOfChainMap (htZ t) i (g x) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Cy dY i)
  let P := Submodule.linearProjOfIsCompl (Cy dY i) q hq
  have hP : ∀ x (hx : x ∈ Cy dY i), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.linearProjOfIsCompl_apply_left hq ⟨x, hx⟩
  let g := (cohomologyMapOfChainMap hG i).comp ((Submodule.mkQ _).comp P)
  have hg : ∀ x (hx : x ∈ Cy dY i), g x = cohomologyMapOfChainMap hG i (Submodule.Quotient.mk ⟨x, hx⟩) := fun x hx => by
    simp only [g, LinearMap.comp_apply, Submodule.mkQ_apply, hP x hx]
  refine ⟨g, fun x hx => ?_, ?_, fun t x hx => ?_⟩
  · rw [hg x hx, map_eq_zero_iff _ hinj, Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.coe_subtype]
  · rw [← hrange]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hg x hx).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨x, hx, hg x hx⟩
  · have htx : tY t i *ᵥ x ∈ Cy dY i := mulVec_mem_matrixComplexCycles (htY t) i x hx
    rw [hg _ htx, hg x hx, cohomologyMap_mk, cohomologyMap_mk, cohomologyMap_mk, Submodule.Quotient.eq]
    have := sub_mem_boundaries_of_homotopic (hh t) i x hx
    simp only [Matrix.mulVec_mulVec] at this ⊢
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] using this
