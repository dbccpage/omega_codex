import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.RestrictionDimensions
set_option autoImplicit false

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerLimit

namespace ArtinGaloisProofs.CohomologyRestrictScalars₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Form
variable {E : IntermediateField ℚ_[p] (Qp p)} {V : Type} [AddCommGroup V] [Module E V] [Module ℚ_[p] V]
  [IsScalarTower ℚ_[p] E V] {m : ℕ} (H : Subgroup (Γ p)) (w : Fin m → V) (ρ : Γ p → Module.End E V)

def psiL : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] V where
  toFun a := ∑ i, a i • w i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

theorem basisCombinationMap_apply (a : Fin m → ℚ_[p]) : psiL w a = ∑ i, a i • w i := rfl

variable {H w ρ}

theorem basisCombinationMap_bijective (hw : IntBasis H w ρ) : Function.Bijective (psiL (p := p) w) := by
  have e : (psiL (p := p) w : (Fin m → ℚ_[p]) → V) = fun a => ∑ i, algebraMap ℚ_[p] E (a i) • w i := by
    funext a; simp [basisCombinationMap_apply, algebraMap_smul]
  rw [e]; exact hw.1

open Classical in
def integralBasisMatrix (hw : IntBasis H w ρ) (g : Γ p) : Matrix (Fin m) (Fin m) ℤ_[p] :=
  if hg : g ∈ H then Matrix.of fun i j => Classical.choose (hw.2 g hg j) i else 1

theorem apply_eq_sum_integralBasisMatrix (hw : IntBasis H w ρ) {g : Γ p} (hg : g ∈ H) (j : Fin m) :
    ρ g (w j) = ∑ i, ((integralBasisMatrix hw g i j : ℤ_[p]) : ℚ_[p]) • w i := by
  rw [Classical.choose_spec (hw.2 g hg j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_smul, integralBasisMatrix, dif_pos hg, Matrix.of_apply]

theorem psi_comm (hw : IntBasis H w ρ) {g : Γ p} (hg : g ∈ H) (a : Fin m → ℚ_[p]) :
    psiL w (integralMatrixRep p (integralBasisMatrix hw) g a) = ρ g (psiL w a) := by
  simp only [basisCombinationMap_apply, integralMatrixRep, Matrix.toLin'_apply, map_sum, LinearMap.map_smul_of_tower, apply_eq_sum_integralBasisMatrix hw hg,
    Matrix.mulVec, dotProduct, Matrix.map_apply, PadicInt.algebraMap_apply, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem integralMatrixRep_integralBasisMatrix_congr (hw : IntBasis H w ρ) {g : Γ p} (hg : g ∈ H) (h : Γ p) (hh : h ∈ H)
    (hgh : ∀ v, ρ g v = ρ h v) : integralMatrixRep p (integralBasisMatrix hw) g = integralMatrixRep p (integralBasisMatrix hw) h :=
  LinearMap.ext fun a => (basisCombinationMap_bijective hw).1 (by rw [psi_comm hw hg, psi_comm hw hh, hgh])

theorem padicIntMatrix_eq_of_toLin_map_eq {M N : Matrix (Fin m) (Fin m) ℤ_[p]}
    (h : Matrix.toLin' (M.map (algebraMap ℤ_[p] ℚ_[p])) = Matrix.toLin' (N.map (algebraMap ℤ_[p] ℚ_[p]))) : M = N := by
  have h2 := Matrix.toLin'.injective h
  exact Matrix.ext fun i j => IsFractionRing.injective ℤ_[p] ℚ_[p] (congrArg (fun K => K i j) h2)

theorem integralBasisMatrix_one (hw : IntBasis H w ρ) (h1 : ρ 1 = 1) : integralBasisMatrix hw 1 = 1 := by
  refine padicIntMatrix_eq_of_toLin_map_eq ?_
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]
  exact LinearMap.ext fun a => (basisCombinationMap_bijective hw).1 (by
    rw [show Matrix.toLin' ((integralBasisMatrix hw 1).map (algebraMap ℤ_[p] ℚ_[p])) a = integralMatrixRep p (integralBasisMatrix hw) 1 a from rfl,
      psi_comm hw H.one_mem, h1]; rfl)

theorem integralBasisMatrix_mul (hw : IntBasis H w ρ) (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) {a b : Γ p} (ha : a ∈ H)
    (hb : b ∈ H) : integralBasisMatrix hw (a * b) = integralBasisMatrix hw a * integralBasisMatrix hw b := by
  refine padicIntMatrix_eq_of_toLin_map_eq ?_
  rw [Matrix.map_mul, Matrix.toLin'_mul]
  exact LinearMap.ext fun x => (basisCombinationMap_bijective hw).1 (by
    rw [show Matrix.toLin' ((integralBasisMatrix hw (a * b)).map (algebraMap ℤ_[p] ℚ_[p])) x = integralMatrixRep p (integralBasisMatrix hw) (a * b) x from rfl,
      psi_comm hw (H.mul_mem ha hb), LinearMap.comp_apply,
      show Matrix.toLin' ((integralBasisMatrix hw a).map (algebraMap ℤ_[p] ℚ_[p])) _ = integralMatrixRep p (integralBasisMatrix hw) a _ from rfl,
      show Matrix.toLin' ((integralBasisMatrix hw b).map (algebraMap ℤ_[p] ℚ_[p])) x = integralMatrixRep p (integralBasisMatrix hw) b x from rfl,
      psi_comm hw ha, psi_comm hw hb, hm a ha b hb, Module.End.mul_apply])

end Form
end
end ArtinGaloisProofs.CohomologyRestrictScalars₂
