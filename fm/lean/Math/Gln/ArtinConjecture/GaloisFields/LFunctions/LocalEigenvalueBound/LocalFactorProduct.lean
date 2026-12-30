import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.CharpolyRoots
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.entLocA
open Matrix

theorem inverse_lFactor_eq_prod_eigenvalues {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) :
    ∃ M : Multiset ℂ, M.card ≤ n ∧ (∀ l ∈ M, ∃ y ∈ V.inertiaInvariantsKerMonodromy, y ≠ 0 ∧ V.ρ Φ *ᵥ y = l • y) ∧
      ∀ s : ℂ, V.WeilDeligneLFactorInv Φ s = (M.map fun l => 1 - l * (x.q : ℂ) ^ (-s)).prod := by
  have hst := ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ
  set f : Module.End ℂ V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict hst with hf
  have hr : ∀ a : V.inertiaInvariantsKerMonodromy, ((f a : V.inertiaInvariantsKerMonodromy) : Fin n → ℂ) = V.ρ Φ *ᵥ (a : Fin n → ℂ) := fun a => rfl
  refine ⟨f.charpoly.roots, ?_, ?_, ?_⟩
  · rw [roots_card]
    calc Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ (Fin n → ℂ) := Submodule.finrank_le _
      _ = n := by simp
  · intro l hl
    obtain ⟨y, hy0, hy⟩ := roots_eig f l hl
    refine ⟨y, y.2, fun h => hy0 (Subtype.ext h), ?_⟩
    have := congrArg Subtype.val hy
    rw [hr] at this
    simpa using this
  · intro s
    have h2 : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := by
      intro a ha
      have e : (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a = a - (x.q : ℂ) ^ (-s) • (V.ρ Φ *ᵥ a) := by
        simp
      rw [e]
      exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (hst a ha))
    rw [LocalCorrespondence.WD.WeilDeligneLFactorInv, LocalCorrespondence.detOn, dif_pos h2, ← det_one_sub_smul]
    congr 1
    apply LinearMap.ext; intro a; apply Subtype.ext
    show (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ (a : Fin n → ℂ) = (a : Fin n → ℂ) - (x.q : ℂ) ^ (-s) • ((f a : V.inertiaInvariantsKerMonodromy) : Fin n → ℂ)
    rw [hr, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

end ArtinGaloisProofs.entLocA
