import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.Reduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.EulerProductBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)
open Matrix

theorem conjInv : ArtinGalois.AutomorphicHeckeAnalysis.ConjInv := fun k _ _ w => ArtinGaloisProofs.g1true.conjOf_conjOf w

theorem eig_of_root {m : ℕ} {S : Submodule ℂ (Fin m → ℂ)} (A : Matrix (Fin m) (Fin m) ℂ)
    (hS : ∀ y ∈ S, A.mulVecLin y ∈ S) {μ : ℂ} (hμ : μ ∈ (LinearMap.charpoly (A.mulVecLin.restrict hS)).roots) :
    ∃ y ∈ S, y ≠ 0 ∧ A *ᵥ y = μ • y := by
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).2 (Polynomial.isRoot_of_mem_roots hμ)
  obtain ⟨⟨y, hyS⟩, hy⟩ := h.exists_hasEigenvector
  refine ⟨y, hyS, fun h0 => hy.2 (Subtype.ext h0), ?_⟩
  have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hy.1)
  simpa using this

theorem card_root {m : ℕ} {S : Submodule ℂ (Fin m → ℂ)} (A : Matrix (Fin m) (Fin m) ℂ)
    (hS : ∀ y ∈ S, A.mulVecLin y ∈ S) :
    Multiset.card (LinearMap.charpoly (A.mulVecLin.restrict hS)).roots ≤ m := by
  refine (Polynomial.card_roots' _).trans ?_
  rw [LinearMap.charpoly_natDegree]
  exact (Submodule.finrank_le S).trans (by simp)

theorem eig_of_root' {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {μ : ℂ} (hμ : μ ∈ A.charpoly.roots) :
    ∃ y : Fin m → ℂ, y ≠ 0 ∧ A *ᵥ y = μ • y := by
  rw [← Matrix.charpoly_toLin'] at hμ
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).2 (Polynomial.isRoot_of_mem_roots hμ)
  obtain ⟨y, hy⟩ := h.exists_hasEigenvector
  refine ⟨y, hy.2, ?_⟩
  have := Module.End.mem_eigenspace_iff.1 hy.1
  simpa [Matrix.toLin'_apply] using this

section
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem par_bound (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (w : RamanujanSelberg.Pl k) (V : WD (lf w) f.n) (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w f.φ V)
    {Φ : (lf w).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {μ : ℂ} {y : Fin f.n → ℂ} (hy : y ≠ 0) (hN : V.N *ᵥ y = 0)
    (he : V.ρ Φ *ᵥ y = μ • y) : ‖μ‖ ≤ ((lf w).q : ℝ) ^ (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1)) := by
  obtain ⟨φ0, θ, hθ, -⟩ := (hT.comp a ε r hr k (ArtinGalois.Par.single f) fun _ => hf).1
  have hφ : ArtinGalois.Par.OfForm r f (θ ⟨0, Nat.one_pos⟩) := hθ ⟨0, Nat.one_pos⟩
  generalize θ ⟨0, Nat.one_pos⟩ = φ at hφ
  obtain ⟨kk, d, Vs, t, h1, h2⟩ := (hT.ms a ε r hr k f φ hf hφ).1 w
  have hG := ArtinGaloisProofs.a12_ht.weightBound_sum₂ h2 hΦ (fun i => ArtinGaloisProofs.a12_ht.weightBound_zero_of_ess (h1 i).1 hΦ) fun i => (h1 i).2
  obtain ⟨hn, hiff⟩ := (hT.compF a ε r hr k f hf).2.2 φ hφ
  have hI := (hiff w V).1 hV
  obtain ⟨n', fin', re', co', dR, dC, unr⟩ := φ
  dsimp only at hn hI hG
  subst hn
  obtain ⟨X, hXN, hXρ⟩ := hI
  have hX0 : X.val *ᵥ y ≠ 0 := fun h0 => hy (by
    have := congrArg (fun z => (X⁻¹).val *ᵥ z) h0
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rwa [show (X⁻¹).val * X.val = 1 from by simp, Matrix.one_mulVec] at this)
  refine ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le hG hX0 ?_ ?_
  · rw [Matrix.mulVec_mulVec, hXN, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec, hXρ, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]

end
end ArtinGaloisProofs.a12_b41
