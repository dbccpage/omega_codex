import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilGroupInducedCharacters
open ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (WD)
open Module.End
open scoped Matrix

section la
variable {m : ℕ}

abbrev lin (A : Matrix (Fin m) (Fin m) ℂ) : Module.End ℂ (Fin m → ℂ) := A.mulVecLin

theorem lin_mul (A B : Matrix (Fin m) (Fin m) ℂ) : lin (A * B) = lin A * lin B := Matrix.mulVecLin_mul A B

theorem mat_ext {n : ℕ} {A B : Matrix (Fin n) (Fin m) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem tr_lin (A : Matrix (Fin m) (Fin m) ℂ) : LinearMap.trace ℂ _ A.mulVecLin = A.trace := by
  rw [← Matrix.toLin'_apply', LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem scal {A : Matrix (Fin m) (Fin m) ℂ} (hs : (lin A).IsSemisimple) {c : ℂ}
    (h : (lin A).maxGenEigenspace c = ⊤) : A = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have h2 : (lin A).eigenspace c = ⊤ := by
    rw [← h]
    exact ((Module.End.IsSemisimple.isFinitelySemisimple hs).maxGenEigenspace_eq_eigenspace c).symm
  refine mat_ext fun v => ?_
  have hv : v ∈ (lin A).eigenspace c := h2 ▸ Submodule.mem_top
  rw [mem_eigenspace_iff] at hv
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using hv

def CommutingFamilyWeightSpace {ι : Type} (f : ι → Matrix (Fin m) (Fin m) ℂ) (χ : ι → ℂ) : Submodule ℂ (Fin m → ℂ) :=
  ⨅ i, (lin (f i)).maxGenEigenspace (χ i)

theorem wt_top {ι : Type} (f : ι → Matrix (Fin m) (Fin m) ℂ) (hc : ∀ i j, f i * f j = f j * f i) :
    ⨆ χ, CommutingFamilyWeightSpace f χ = ⊤ := by
  refine iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo _ (fun i j φ => mapsTo_maxGenEigenspace_of_comm ?_ φ)
    fun i => iSup_maxGenEigenspace_eq_top _
  show lin (f j) * lin (f i) = lin (f i) * lin (f j)
  rw [← lin_mul, ← lin_mul, hc]

theorem wt_ind {ι : Type} (f : ι → Matrix (Fin m) (Fin m) ℂ) (hc : ∀ i j, f i * f j = f j * f i) :
    iSupIndep (CommutingFamilyWeightSpace f) := by
  refine independent_iInf_maxGenEigenspace_of_forall_mapsTo _ (fun i j φ => mapsTo_maxGenEigenspace_of_comm ?_ φ)
  show lin (f j) * lin (f i) = lin (f i) * lin (f j)
  rw [← lin_mul, ← lin_mul, hc]

theorem wt_maps {ι : Type} (f : ι → Matrix (Fin m) (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (hc : ∀ i, A * f i = f i * A) (χ : ι → ℂ) : Set.MapsTo (lin A) (CommutingFamilyWeightSpace f χ) (CommutingFamilyWeightSpace f χ) := by
  intro v hv
  simp only [CommutingFamilyWeightSpace, SetLike.mem_coe, Submodule.mem_iInf] at hv ⊢
  intro i
  refine mapsTo_maxGenEigenspace_of_comm ?_ (χ i) (hv i)
  show lin (f i) * lin A = lin A * lin (f i)
  rw [← lin_mul, ← lin_mul, hc]

theorem wt_move {ι : Type} (f : ι → Matrix (Fin m) (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) (c : ι → ι)
    (hc : ∀ i, A * f (c i) = f i * A) (χ : ι → ℂ) :
    Set.MapsTo (lin A) (CommutingFamilyWeightSpace f χ) (CommutingFamilyWeightSpace f (χ ∘ c)) := by
  intro v hv
  simp only [CommutingFamilyWeightSpace, SetLike.mem_coe, Submodule.mem_iInf, mem_maxGenEigenspace] at hv ⊢
  intro i
  obtain ⟨k, hk⟩ := hv (c i)
  refine ⟨k, ?_⟩
  have hs : SemiconjBy (lin A) (lin (f (c i)) - χ (c i) • 1) (lin (f i) - χ (c i) • 1) := by
    show lin A * (lin (f (c i)) - χ (c i) • 1) = (lin (f i) - χ (c i) • 1) * lin A
    rw [mul_sub, sub_mul, ← lin_mul, ← lin_mul, hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have := congrArg (fun g => g v) (hs.pow_right k).eq
  simp only [Module.End.mul_apply, hk, map_zero] at this
  exact this.symm

end la
end ArtinGaloisProofs.WeilGroupInducedCharacters
