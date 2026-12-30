import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FactorizationStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.DihedralRelations
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem thetaPart_ne_bot_of_eigenvector {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) (A : ArtinSchreierPicard.PicardTorsionPairMatrix T) (hA : T.mt a * A = θ • A) (hA0 : A ≠ 0) : Vp T a θ ≠ ⊥ := by
  set Ma := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, a (T.b v) = T.b (M *ᵥ v) with hMa
  have hmt : T.mt a = Ma.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  obtain ⟨i, hi⟩ : ∃ i, A *ᵥ Pi.single i 1 ≠ 0 := by
    by_contra h; push_neg at h; apply hA0; ext r i
    have := congrFun (h i) r; simpa [Matrix.mulVec_single_one] using this
  set v := A *ᵥ Pi.single i 1
  have hv : Ma.map (algebraMap ℚ_[l] ℂ_[l]) *ᵥ v = θ • v := by
    rw [← hmt, Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec]
  set P := minpoly ℚ_[l] θ
  set W := Polynomial.aeval Ma P
  have hW : W.map (algebraMap ℚ_[l] ℂ_[l]) *ᵥ v = 0 := by
    have e1 : W.map (algebraMap ℚ_[l] ℂ_[l]) = Polynomial.aeval (Ma.map (algebraMap ℚ_[l] ℂ_[l])) (P.map (algebraMap ℚ_[l] ℂ_[l])) := by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ_[l] ℂ_[l]).mapMatrix Ma P).symm
    rw [e1]
    have hev : Module.End.HasEigenvector (Matrix.toLin' (Ma.map (algebraMap ℚ_[l] ℂ_[l]))) θ v :=
      Module.End.hasEigenvector_iff.mpr ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hv, hi⟩
    have e2 := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℚ_[l] ℂ_[l])) hev
    rw [Polynomial.eval_map_algebraMap, minpoly.aeval, zero_smul] at e2
    rw [← e2, ← Matrix.toLin'_apply]
    congr 1
    exact (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin T.w) (Fin T.w) ℂ_[l] ≃ₐ[ℂ_[l]] _) _ _).symm
  have hdet : W.det = 0 := by
    have : (algebraMap ℚ_[l] ℂ_[l]) W.det = 0 := by
      rw [RingHom.map_det]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hi, hW⟩
    exact (algebraMap ℚ_[l] ℂ_[l]).injective (this.trans (map_zero _).symm)
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  intro hbot
  have hmem : u ∈ Vp T a θ := by
    show u ∈ LinearMap.ker (Polynomial.aeval (mq T a) (minpoly ℚ_[l] θ))
    rw [LinearMap.mem_ker]
    have : mq T a = Matrix.toLinAlgEquiv' Ma := rfl
    rw [this, Polynomial.aeval_algHom_apply]
    rw [Matrix.toLinAlgEquiv'_apply]; exact hu
  rw [hbot] at hmem
  exact hu0 ((Submodule.mem_bot _).mp hmem)

theorem exists_normalised_torsion_automorphism_of_correspondence (hM0 : M0) (hMC : SourceDataMember) (hTM : ArtinSchreierPicard.TM) (hH : ExistsCorrespondenceForAutomorphism) : ExistsNormalisedTorsionAutomorphism := by
  intro hND hSR l _ Ω F X _ _ _ _ _ j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hGal hA0
  have hac := hLo.ac
  obtain ⟨⟨κ, hκ, b, hbj⟩, -⟩ := (hM0 l Ω F).1 j k τ hac
  have hLo' : ArtinSchreierPicard.Lo b.j k τ T a θ := hbj ▸ hLo
  obtain ⟨t, ζ, ζ', J, k₁, ht, hζt, hτt, hJ, hSc⟩ := hMC l Ω κ F b k τ T a θ hLo' hMc (thetaPart_ne_bot_of_eigenvector T a θ A hA hA0)
  obtain ⟨M, hMt, -⟩ := ((hM0 l Ω F).2 κ b).2.2 t hac.ff.2.1 ht
  obtain ⟨-, -, -, -, -, hdi, m, q, hz, hl1, ha, -⟩ := hSc M k₁ (by rw [hMt]; exact hζt) le_rfl
  obtain ⟨hgal, hza, hJ'⟩ := dihedral_commutation_relations hTM T a k τ ζ ζ' J hJ hdi (l ^ m) q hz ha
  obtain ⟨φ, g, g', ψ, N', hVp, hCr, hN', hRs, hRs', hFu, hψ0, hgn, hgs, hφ⟩ :=
    hH hND hSR l Ω F X j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hGal hA0 κ b hbj t ζ ζ' J k₁
      ht hζt hτt hJ hSc
  exact ⟨ζ', J, φ, g, g', ψ, N', hl1, hgal, hza, hJ', hVp, hCr, hN', hRs, hRs', hFu, hψ0, hgn, hgs, hφ⟩
end PadicSections.G.LocalCurveModels
