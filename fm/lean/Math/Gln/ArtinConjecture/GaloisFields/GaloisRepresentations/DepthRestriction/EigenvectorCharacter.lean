import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ
open Matrix

theorem rho_eq {z : LocalCorrespondence.LF} {n : ℕ} (U : LocalCorrespondence.WD z n) (χs : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ)
    (hX : ∀ w, U.ρ w * X.val = X.val * Matrix.diagonal fun b => ((χs b w : ℂˣ) : ℂ)) (h : z.W) :
    U.ρ h = X.val * Matrix.diagonal (fun b => ((χs b h : ℂˣ) : ℂ)) * (X⁻¹ : GL (Fin n) ℂ).val := by
  rw [← hX h, mul_assoc, show X.val * (X⁻¹ : GL (Fin n) ℂ).val = 1 from by simp, mul_one]

theorem rho_comm {z : LocalCorrespondence.LF} {n : ℕ} (U : LocalCorrespondence.WD z n) (χs : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ)
    (hX : ∀ w, U.ρ w * X.val = X.val * Matrix.diagonal fun b => ((χs b w : ℂˣ) : ℂ)) (h1 h2 : z.W) :
    U.ρ h1 * U.ρ h2 = U.ρ h2 * U.ρ h1 := by
  rw [rho_eq U χs X hX h1, rho_eq U χs X hX h2]
  have hXX : (X⁻¹ : GL (Fin n) ℂ).val * X.val = 1 := by simp
  simp only [mul_assoc]
  rw [← mul_assoc _ X.val, hXX, one_mul, ← mul_assoc _ X.val, hXX, one_mul,
    ← mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), ← mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 3
  funext b; ring

theorem match_char {z : LocalCorrespondence.LF} {n : ℕ} (U : LocalCorrespondence.WD z n) (χs : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ)
    (hX : ∀ w, U.ρ w * X.val = X.val * Matrix.diagonal fun b => ((χs b w : ℂˣ) : ℂ))
    (S : Set z.W) {I : Type} (u : I → (Fin n → ℂ)) (lam : I → S → ℂ)
    (hspan : Submodule.span ℂ (Set.range u) = ⊤)
    (heig : ∀ i (h : S), U.ρ h.1 *ᵥ u i = lam i h • u i) (b : Fin n) :
    ∃ i, u i ≠ 0 ∧ ∀ h : S, lam i h = ((χs b h.1 : ℂˣ) : ℂ) := by
  classical
  let f : S → Module.End ℂ (Fin n → ℂ) := fun h => (U.ρ h.1).mulVecLin
  have hcomm : ∀ h1 h2 : S, Commute (f h1) (f h2) := fun h1 h2 => by
    show (U.ρ h1.1).mulVecLin * (U.ρ h2.1).mulVecLin = (U.ρ h2.1).mulVecLin * (U.ρ h1.1).mulVecLin
    refine LinearMap.ext fun v => ?_
    show U.ρ h1.1 *ᵥ (U.ρ h2.1 *ᵥ v) = U.ρ h2.1 *ᵥ (U.ρ h1.1 *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rho_comm U χs X hX]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  let E : (S → ℂ) → Submodule ℂ (Fin n → ℂ) := fun μ => ⨅ h, (f h).maxGenEigenspace (μ h)
  have hmem : ∀ (μ : S → ℂ) (v : Fin n → ℂ), (∀ h : S, U.ρ h.1 *ᵥ v = μ h • v) → v ∈ E μ := by
    intro μ v hv
    refine Submodule.mem_iInf _ |>.2 fun h => Module.End.eigenspace_le_maxGenEigenspace ?_
    rw [Module.End.mem_eigenspace_iff]
    exact hv h
  let c : S → ℂ := fun h => ((χs b h.1 : ℂˣ) : ℂ)
  set v : Fin n → ℂ := X.val *ᵥ Pi.single b 1 with hvdef
  have hv0 : v ≠ 0 := by
    intro h0
    have := congrArg (fun v => (X⁻¹ : GL (Fin n) ℂ).val *ᵥ v) h0
    simp only [hvdef, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rw [show (X⁻¹ : GL (Fin n) ℂ).val * X.val = 1 from by simp, Matrix.one_mulVec] at this
    have h1 := congrFun this b
    simp at h1
  have hvE : v ∈ E c := hmem c v fun h => by
    rw [hvdef, Matrix.mulVec_mulVec, hX h.1, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one,
      ← Matrix.mulVec_smul]
    congr 1
    ext k
    by_cases hk : k = b
    · subst hk; simp [c]
    · simp [hk]
  by_contra hno
  push Not at hno
  have hsub : Submodule.span ℂ (Set.range u) ≤ ⨆ (μ) (_ : μ ≠ c), E μ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hu : u i = 0
    · rw [hu]; exact Submodule.zero_mem _
    · obtain ⟨h, hh⟩ := hno i hu
      have hne : lam i ≠ c := fun he => hh (congrFun he h)
      exact (le_iSup₂_of_le (lam i) hne le_rfl : E (lam i) ≤ ⨆ (μ) (_ : μ ≠ c), E μ) (hmem _ _ (heig i))
  rw [hspan] at hsub
  have hd := hind c
  have : v ∈ E c ⊓ ⨆ (μ) (_ : μ ≠ c), E μ := ⟨hvE, hsub Submodule.mem_top⟩
  rw [hd.eq_bot] at this
  exact hv0 ((Submodule.mem_bot ℂ).1 this)

end ArtinGaloisProofs.depthResZ
