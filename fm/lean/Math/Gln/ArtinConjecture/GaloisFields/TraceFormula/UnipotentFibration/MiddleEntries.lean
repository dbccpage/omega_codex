import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.StabiliserBlock
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnfoldingTiling
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

instance adBorel : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
instance secondCountableTopology_adele : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstanceAs (SecondCountableTopology (ArtinGalois.UGrp.A k))
instance locallyCompactSpace_adele : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (ArtinGalois.UGrp.A k))
instance adT2 : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (ArtinGalois.UGrp.A k))
instance gBorel {n : ℕ} : BorelSpace (RamanujanSelberg.G k n) := ⟨rfl⟩
instance borelSpace_adelicUnipotent {n : ℕ} : BorelSpace (AdelicUpperUnipotent k n) := ⟨rfl⟩

theorem continuous_yM {n s : ℕ} : Continuous (yM (k := k) n s) := by
  refine continuous_matrix fun i j => ?_
  simp only [yM, of_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

theorem det_yM {n s : ℕ} (c : YCo k n s) : (yM n s c).det = 1 := by
  rw [Matrix.det_of_upperTriangular (yM_blockTriangular_and_diag_eq_one c).1]
  exact Finset.prod_eq_one fun i _ => (yM_blockTriangular_and_diag_eq_one c).2 i

theorem yfull_cont {n s : ℕ} : Continuous (yfull (k := k) n s) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ yfull (k := k) n s) = yM n s := funext fun c => yfull_val c
    rw [e]; exact continuous_yM
  · have e : ∀ c : YCo k n s, (((yfull n s c)⁻¹ : RamanujanSelberg.G k n) : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) = (yM n s c).adjugate :=
      fun c => by rw [Matrix.coe_units_inv, yfull_val, Matrix.inv_def, det_yM, Ring.inverse_one, one_smul]
    simp_rw [e]
    exact continuous_yM.matrix_adjugate

theorem R_cont : Continuous (R (k := k) N r) :=
  Continuous.prodMk (continuous_pi fun p => continuous_apply _)
    (continuous_pi fun p => (p.2.2.2.2 ⟨Nat.zero_le _, by have := p.1.2.isLt; omega⟩).elim)

theorem mid_meas : Measurable (mid (k := k) N r) :=
  (Continuous.subtype_mk (yfull_cont.comp R_cont) _).measurable

def Psi (N r : ℕ) (x : RamanujanSelberg.G k (N - 2 * r)) : QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k := fun p =>
  (x : Matrix (Fin (N - 2 * r)) (Fin (N - 2 * r)) (RamanujanSelberg.Ad k)) ⟨p.1.1.val - r, by obtain ⟨_, h2, h3⟩ := p.2; omega⟩
    ⟨p.1.2.val - r, by obtain ⟨_, h2, h3⟩ := p.2; omega⟩

theorem Psi_cont : Continuous (Psi (k := k) N r) :=
  continuous_pi fun p => (Units.continuous_val.matrix_elem _ _)

theorem middleEntries_eq : middleEntries (k := k) N r = Psi N r ∘ Subtype.val := rfl

theorem measurable_middleEntries : Measurable (middleEntries (k := k) N r) := by
  rw [middleEntries_eq]; exact (Psi_cont.comp continuous_subtype_val).measurable

def middleMeasurableEquiv (N r : ℕ) : (QL.InertMiddleCoordinates N r → RamanujanSelberg.Ad k) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r) where
  toFun := mid N r
  invFun := middleEntries N r
  left_inv := middleEntries_mid
  right_inv := mid_middleEntries
  measurable_toFun := mid_meas
  measurable_invFun := measurable_middleEntries

def sg (N r : ℕ) : QL.InertMiddleCoordinates (N - 2 * r) 0 ≃ QL.InertMiddleCoordinates N r where
  toFun p := ⟨(⟨p.1.1.val + r, by omega⟩, ⟨p.1.2.val + r, by omega⟩), by
      obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := p
      exact ⟨show a.val + r < b.val + r by have : a.val < b.val := h1; omega, show r ≤ a.val + r by omega,
        show b.val + r < N - r by omega⟩⟩
  invFun p := ⟨(⟨p.1.1.val - r, by obtain ⟨_, h2, h3⟩ := p.2; omega⟩, ⟨p.1.2.val - r, by obtain ⟨_, h2, h3⟩ := p.2; omega⟩), by
      obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := p
      have h1' : a.val < b.val := h1
      have h2' : r ≤ a.val := h2
      have h3' : b.val < N - r := h3
      exact ⟨show a.val - r < b.val - r by omega, Nat.zero_le _, show b.val - r < N - 2 * r - 0 by omega⟩⟩
  left_inv p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    exact Subtype.ext (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
  right_inv p := by
    obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := p
    have h1' : a.val < b.val := h1
    have h2' : r ≤ a.val := h2
    exact Subtype.ext (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))

theorem Psi_yfull (c : YCo k (N - 2 * r) 0) (p : QL.InertMiddleCoordinates N r) : Psi N r (yfull (N - 2 * r) 0 c) p = c.1 ((sg N r).symm p) := by
  obtain ⟨⟨i, j⟩, h1, h2, h3⟩ := p
  have h1' : i.val < j.val := h1
  have h2' : r ≤ i.val := h2
  have h3' : j.val < N - r := h3
  simp only [Psi]
  rw [yfull_val]
  simp only [yM, of_apply]
  rw [if_neg (fun e => by have := congrArg Fin.val e; simp at this; omega)]
  split_ifs with a1 a2
  · rfl
  · exfalso; exact a2 ⟨Nat.zero_le _, by simp; omega⟩
  · exfalso; exact a1 ⟨by simp only [Fin.lt_def]; omega, by simp, by simp; omega⟩

end ArtinGaloisProofs.UnipotentBlockFibration
