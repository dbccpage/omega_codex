import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Fld)
open LocalCorrespondence (lf WD)

theorem character_eq_of_artin_eq {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (U : WD (lf v) 1) {g h : (lf v).W} (e : a (lf v) g = a (lf v) h) : U.ρ g 0 0 = U.ρ h 0 0 := by
  obtain ⟨σ, hσ⟩ := hL.2.2.surj _ 1 U
  obtain ⟨μ, -, -, -, hμ⟩ := ArtinGaloisProofs.l3b.one_of σ
  show ArtinGaloisProofs.l3b.sc U g = ArtinGaloisProofs.l3b.sc U h
  rw [ArtinGaloisProofs.l3b.par_chr hL hσ hμ g, ArtinGaloisProofs.l3b.par_chr hL hσ hμ h, e]

theorem sum_basis {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) :
    ∃ J : GL (Fin n) ℂ, ∀ w, V.ρ w * J.val = J.val * diagonal fun i => (U i).ρ w 0 0 := by
  obtain ⟨-, j, hj, hi⟩ := h
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a i => j i a 0
  have hJ : IsUnit J := by
    refine mulVec_surjective_iff_isUnit.1 ?_
    show Function.Surjective J.mulVecLin
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj, iSup_le_iff]
    rintro i _ ⟨u, rfl⟩
    refine ⟨Pi.single i (u 0), ?_⟩
    ext a
    simp [J, Matrix.mulVec, dotProduct, Pi.single_apply]
  obtain ⟨J', hJ'⟩ := hJ
  refine ⟨J', fun w => ?_⟩
  rw [hJ']
  ext a i
  have := congrFun (congrFun ((hi i).2 w) a) 0
  simp [Matrix.mul_apply, LocalCorrespondence.LF.nrm] at this
  rw [Matrix.mul_diagonal]
  simpa [J, Matrix.mul_apply] using this

theorem sum_res {x y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {U : Fin n → WD x 1} {V : WD x n} {U' : Fin n → WD y 1}
    {V' R : WD y n} (hU : WD.IsSum U 0 V) (hU' : WD.IsSum U' 0 V') (hR : WD.IsRes e V R) (hi : WD.Iso R V') (i : Fin n) :
    ∃ j, ∀ w' w, e.Im w' w → (U' i).ρ w' 0 0 = (U j).ρ w 0 0 := by
  obtain ⟨J, hJ⟩ := sum_basis hU
  obtain ⟨J', hJ'⟩ := sum_basis hU'
  obtain ⟨X, -, hX⟩ := hR
  obtain ⟨Y, -, hY⟩ := hi
  let M : GL (Fin n) ℂ := J⁻¹ * X⁻¹ * Y⁻¹ * J'
  have key : ∀ w' w, e.Im w' w →
      diagonal (fun k => (U k).ρ w 0 0) * M.val = M.val * diagonal (fun k => (U' k).ρ w' 0 0) := by
    intro w' w hw
    have eq1 : V'.ρ w' * (Y * X * J : GL (Fin n) ℂ).val =
        (Y * X * J : GL (Fin n) ℂ).val * diagonal (fun k => (U k).ρ w 0 0) := by
      simp only [Units.val_mul]
      rw [← mul_assoc, ← mul_assoc, hY w', mul_assoc Y.val, hX w' w hw, mul_assoc, mul_assoc X.val, hJ w]
      simp only [mul_assoc]
    have eM : (Y * X * J : GL (Fin n) ℂ) * M = J' := by simp [M, mul_assoc]
    apply (Y * X * J : GL (Fin n) ℂ).isUnit.mul_left_cancel
    rw [← mul_assoc, ← eq1, mul_assoc, ← mul_assoc _ M.val, ← Units.val_mul, eM, hJ' w']
  obtain ⟨j, hj⟩ : ∃ j, M.val j i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact M.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero i hc)
  refine ⟨j, fun w' w hw => ?_⟩
  have h := congrFun (congrFun (key w' w hw) j) i
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (M.val j i)] at h
  exact (mul_left_cancel₀ hj h).symm

theorem one_unr {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → WD x 1} {V : WD x n} (hU : WD.IsSum U 0 V) (hV : V.Unr) (i : Fin n)
    {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : (U i).ρ w 0 0 = 1 := by
  obtain ⟨J, hJ⟩ := sum_basis hU
  have h := hJ w
  rw [ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one hV.2 hw, one_mul] at h
  have h' : diagonal (fun k => (U k).ρ w 0 0) = (1 : Matrix (Fin n) (Fin n) ℂ) :=
    J.isUnit.mul_left_cancel (by rw [mul_one]; exact h.symm)
  simpa using congrFun (congrFun h' i) i

end ArtinGaloisProofs.BaseChangeFamilyExistence
