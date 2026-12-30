import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialIdentity.SeriesTerms
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped ComplexConjugate Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalFactorExponentialIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

section gen
variable {B : Places} (v : B.V)

def pF (m : ℕ+) : B.P := ⟨(v, false, m), by intro h; cases h⟩
def pT (hs : B.split v) (m : ℕ+) : B.P := ⟨(v, true, m), fun _ => hs⟩

def eS (hs : B.split v) : ℕ+ ⊕ ℕ+ ≃ {p : B.P // pl p = v} where
  toFun := Sum.elim (fun m => ⟨pF v m, rfl⟩) (fun m => ⟨pT v hs m, rfl⟩)
  invFun := fun p => if p.1.1.2.1 then Sum.inr p.1.1.2.2 else Sum.inl p.1.1.2.2
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro ⟨⟨⟨w, s, m⟩, h⟩, hw⟩
    simp only [pl] at hw; subst hw
    cases s <;> rfl

def eI (hs : ¬ B.split v) : ℕ+ ≃ {p : B.P // pl p = v} where
  toFun := fun m => ⟨pF v m, rfl⟩
  invFun := fun p => p.1.1.2.2
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨⟨w, s, m⟩, h⟩, hw⟩
    simp only [pl] at hw; subst hw
    cases s
    · rfl
    · exact absurd (h rfl) hs

theorem hs_split (hs : B.split v) (f : B.P → ℂ) {a b : ℂ} (ha : HasSum (fun m => f (pF v m)) a)
    (hb : HasSum (fun m => f (pT v hs m)) b) : HasSum (fun p : {p : B.P // pl p = v} => f p.1) (a + b) := by
  rw [← (eS v hs).hasSum_iff]
  exact HasSum.sum ha hb

theorem hs_inert (hs : ¬ B.split v) (f : B.P → ℂ) {a : ℂ} (ha : HasSum (fun m => f (pF v m)) a) :
    HasSum (fun p : {p : B.P // pl p = v} => f p.1) a := by
  rw [← (eI v hs).hasSum_iff]; exact ha

theorem summable_fiber_of_inert (hs : ¬ B.split v) (f : B.P → ℂ) (ha : Summable (fun m => f (pF v m))) :
    Summable (fun p : {p : B.P // pl p = v} => f p.1) := by
  rw [← (eI v hs).summable_iff]; exact ha
end gen

theorem Aloc_mul_Vl_eq_exp {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (a : B.P → ℂ) (g : W.K) {L : ℂ}
    (hL : HasSum (fun p : {p : B.P // pl p = v} => a p.1 * W.tracePowerAtPrime i p.1 g / (Real.sqrt (deg p.1) : ℂ)) L)
    (hm : Summable (fun p : {p : B.P // pl p = v} => mu p.1 * a p.1 / (Real.sqrt (deg p.1) : ℂ))) :
    LocalExponentialFactor v a * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v a g = Complex.exp L := by
  unfold LocalExponentialFactor ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂
  rw [← Complex.exp_add]; congr 1
  have hx : (fun p : {p : B.P // pl p = v} => a p.1 * W.x i p.1 g) = fun p =>
      a p.1 * W.tracePowerAtPrime i p.1 g / (Real.sqrt (deg p.1) : ℂ) - mu p.1 * a p.1 / (Real.sqrt (deg p.1) : ℂ) := by
    funext p; unfold TowerWithFamilies.x; ring
  rw [hx, (hL.sub hm.hasSum).tsum_eq]; ring

theorem norm_mul_mul_lt_one_of_exponent_bound {q θ r : ℝ} (hq : 1 < q) (hθr : 0 < θ + r) {α t X : ℂ} (hα : ‖α‖ ≤ q ^ ((1:ℝ)/2 - θ))
    (ht : ‖t‖ = 1) (hX : ‖X‖ = q ^ (-(1/2:ℝ) - r)) : ‖α * t * X‖ < 1 := by
  rw [norm_mul, norm_mul, ht, mul_one, hX]
  have hq0 : 0 < q := by linarith
  calc ‖α‖ * q ^ (-(1/2:ℝ) - r) ≤ q ^ ((1:ℝ)/2 - θ) * q ^ (-(1/2:ℝ) - r) :=
        mul_le_mul_of_nonneg_right hα (by positivity)
    _ = q ^ (-(θ + r)) := by rw [← Real.rpow_add hq0]; ring_nf
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)

theorem norm_cpow_neg_mul_I_mul_cpow_neg_half_add (q : ℝ) (hq : 0 < q) (s : ℝ) (u : ℂ) :
    ‖(q : ℂ) ^ (-(s * I)) * (q : ℂ) ^ (-(1 / 2 + u))‖ = q ^ (-(1/2:ℝ) - u.re) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hq]
  simp; ring_nf

theorem norm_cpow_mul_I_mul_cpow_sub_half (q : ℝ) (hq : 0 < q) (s : ℝ) (u : ℂ) :
    ‖(q : ℂ) ^ (s * I) * (q : ℂ) ^ (u - 1 / 2)‖ = q ^ (-(1/2:ℝ) - -u.re) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hq]
  simp; ring_nf

theorem unit_smul {N : ℕ} (ζ : Circle) (M : Matrix (Fin N) (Fin N) ℂ) (hM : star M * M = 1) :
    star ((ζ : ℂ) • M) * ((ζ : ℂ) • M) = 1 := by
  rw [star_smul, smul_mul_smul_comm, hM]
  have : star (ζ : ℂ) * (ζ : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp
  rw [this, one_smul]

theorem unit_map {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (hZ : star Z * Z = 1) :
    star (Z.map (starRingEnd ℂ)) * Z.map (starRingEnd ℂ) = 1 := by
  have : star (Z.map (starRingEnd ℂ)) = (star Z).map (starRingEnd ℂ) := by
    ext i j; simp [Matrix.star_apply]
  rw [this, ← Matrix.map_mul, hZ, Matrix.map_one _ (map_zero _) (map_one _)]

end ArtinGaloisProofs.LocalFactorExponentialIdentity
