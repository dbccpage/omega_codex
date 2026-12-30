import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMasses.NewtonSums
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertCentralTriviality
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

theorem trace_pow_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) (hj : 0 < j) :
    (A ^ j).trace = (A.charpoly.roots.map (· ^ j)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, ArtinGaloisProofs.SpecialUnitaryWeylMoments.charpoly_pow A j hj,
    show (A.charpoly.roots.map fun z => Polynomial.X - Polynomial.C (z ^ j)) =
      (A.charpoly.roots.map (· ^ j)).map fun z => Polynomial.X - Polynomial.C z by
        rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem det_eq_of_trace_pow {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ j : ℕ, 0 < j → (A ^ j).trace = (B ^ j).trace) : A.det = B.det := by
  rw [Matrix.det_eq_prod_roots_charpoly, Matrix.det_eq_prod_roots_charpoly,
    ArtinGaloisProofs.SpectralMassNewtonSums.multiset_eq_of_powerSum_eq A.charpoly.roots B.charpoly.roots (by
      rw [IsAlgClosed.card_roots_eq_natDegree (k := ℂ), IsAlgClosed.card_roots_eq_natDegree (k := ℂ),
        Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim])
      (fun j hj => by rw [← trace_pow_roots A j hj, ← trace_pow_roots B j hj]; exact h j hj)]

theorem det_rho {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (hU : V.Unr) (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.det = 1) (h : ∀ (w : x.W) (m : ℕ), LocalCorrespondence.LF.deg w = -m → 0 < m → V.tr w = (P ^ m).trace)
    (w : x.W) : (V.ρ w).det = 1 := by
  have hneg : ∀ w : x.W, LocalCorrespondence.LF.deg w < 0 → (V.ρ w).det = 1 := by
    intro w hw
    obtain ⟨m, hm⟩ : ∃ m : ℕ, LocalCorrespondence.LF.deg w = -(m : ℤ) := ⟨(-LocalCorrespondence.LF.deg w).toNat, by omega⟩
    have e : (V.ρ w).det = (P ^ m).det := by
      refine det_eq_of_trace_pow _ _ fun j hj => ?_
      rw [← map_pow, ← pow_mul]
      refine h (w ^ j) (m * j) ?_ (Nat.mul_pos (by omega) hj)
      show ((w.1 ^ j).2).toAdd = -((m * j : ℕ) : ℤ)
      rw [Prod.pow_snd, toAdd_pow, nsmul_eq_mul]
      show (j : ℤ) * LocalCorrespondence.LF.deg w = _
      rw [hm]; push_cast; ring
    rw [e, Matrix.det_pow, hP, one_pow]
  rcases lt_trichotomy (LocalCorrespondence.LF.deg w) 0 with hw | hw | hw
  · exact hneg w hw
  · have hw1 : V.ρ w = 1 := by
      have hi : ∀ a, a ∈ V.inv := fun a => by rw [hU.2]; exact Submodule.mem_top
      apply Matrix.ext_of_mulVec_single
      intro i
      have := hi (Pi.single i 1)
      simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.sub_mulVec, sub_eq_zero] at this
      exact this w hw
    rw [hw1, Matrix.det_one]
  · have hi : LocalCorrespondence.LF.deg w⁻¹ < 0 := by
      show (((w.1)⁻¹).2).toAdd < 0
      rw [Prod.snd_inv, toAdd_inv]
      exact neg_lt_zero.2 hw
    have e : (V.ρ w).det * (V.ρ w⁻¹).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
    rwa [hneg _ hi, mul_one] at e

theorem cc_one {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.det = 1) (hu : IsUnramifiedWithPowerSums σ fun j => (P ^ j).trace)
    (χ : x.Kˣ →* ℂˣ) (hχ : σ.IsCentralCharacter χ) (z : x.Kˣ) : (χ z : ℂ) = 1 := by
  obtain ⟨w, rfl⟩ := (hL.1 x).1 z
  rw [← hL.2.2.cc x n σ χ hχ w]
  exact det_rho _ (hu a ε r hL).1 P hP (hu a ε r hL).2 w

theorem act_mul {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QL G) {n : ℕ} (s g h : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (g * h) = Q.act (Q.act s g) h := by
  unfold QL.act QL.entrywiseConjugate
  rw [Matrix.map_mul, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem whittaker_scalar_eq_centralCharacter_mul {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (χ : x.Kˣ →* ℂˣ) (hχ : σ.IsCentralCharacter χ)
    (W : x.G n → ℂ) (hW : W ∈ σ.Wh ψ) (z : x.Kˣ) : W (RamanujanSelberg.blockScalarDiagonal n z) = (χ z : ℂ) * W 1 := by
  obtain ⟨Λ, b, -, rfl⟩ := hW
  simp only [hχ z b, map_smul, smul_eq_mul, map_one, Module.End.one_apply]

theorem coe_dia_eq_smul_one {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) :
    ((RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = (z : A) • 1 := by
  rw [ArtinGaloisProofs.a5_cc.scalarMatrix_coe_eq_diagonal, Matrix.smul_one_eq_diagonal]

end ArtinGaloisProofs.InertCentralTriviality

namespace ArtinGalois.AutomorphicHeckeAnalysis.Cen2
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

theorem locI_holds : ArtinGalois.AutomorphicHeckeAnalysis.Cen2.InertCentralLawUnramified := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Cen2.InertCentralLawUnramified
  intro hT k _ _ G Q m ωv Φ E c P hTest hc hf hdet hu z
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  have hW : ∀ o, E.W o (RamanujanSelberg.blockScalarDiagonal (m + 1) z) = E.W o 1 := by
    intro o
    obtain ⟨χ, hχ⟩ := ArtinGaloisProofs.a5_cc.cc_of (E.τ o)
    rw [ArtinGaloisProofs.InertCentralTriviality.whittaker_scalar_eq_centralCharacter_mul (E.τ o) Q.Dx.ψ χ hχ (E.W o) (E.wh o) z,
      ArtinGaloisProofs.InertCentralTriviality.cc_one (E.τ o) a ε r hL (P o) (hdet o) (hu o) χ hχ z, one_mul]
  have h1 : Q.InertWhittakerOfTestFunction Φ (1 : Q.x.G (m + 1)) = c := by
    have := E.prob
    rw [E.mean]
    simp [hf, E.one]
  have h2 : Q.InertWhittakerOfTestFunction Φ (RamanujanSelberg.blockScalarDiagonal (m + 1) z : Q.x.G (m + 1)) = (ωv z : ℂ) * Q.InertWhittakerOfTestFunction Φ (1 : Q.x.G (m + 1)) := by
    unfold QL.InertWhittakerOfTestFunction
    rw [← integral_const_mul]
    congr 1
    funext b
    rw [ArtinGaloisProofs.InertCentralTriviality.coe_dia_eq_smul_one, ArtinGaloisProofs.InertCentralTriviality.act_mul, hTest.2.2.2 z, Units.val_one, mul_one, mul_assoc]
  have h3 : Q.InertWhittakerOfTestFunction Φ (RamanujanSelberg.blockScalarDiagonal (m + 1) z : Q.x.G (m + 1)) = c := by
    rw [E.mean]
    simp only [hW]
    rw [← E.mean]
    exact h1
  rw [h1, h3] at h2
  exact Units.ext (mul_right_cancel₀ hc (h2.symm.trans (one_mul c).symm))

end ArtinGalois.AutomorphicHeckeAnalysis.Cen2
