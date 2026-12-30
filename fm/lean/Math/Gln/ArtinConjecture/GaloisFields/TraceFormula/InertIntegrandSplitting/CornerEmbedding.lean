import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.LocalConjugation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.SobolevBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section mats
variable {R S : Type} [CommRing R] [CommRing S] {N r : ℕ}

def ulR (N : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

theorem cornerEmbed_one : ulR N (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  refine Matrix.ext fun i c => ?_
  simp only [ulR, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> rfl

theorem cornerEmbed_mul_apply_lt (h : r ≤ N) (a : Matrix (Fin r) (Fin r) R) (P : Matrix (Fin N) (Fin N) R)
    (i c : Fin N) (hi : i.val < r) :
    (ulR N a * P) i c = ∑ s : Fin r, a ⟨i.val, hi⟩ s * P (Fin.castLE h s) c := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun t ht => ?_) fun s => ?_).symm
  · have : ¬ t.val < r := fun h' => ht ⟨⟨t.val, h'⟩, rfl⟩
    have hne : i ≠ t := by rintro rfl; exact this hi
    simp [ulR, this, hne]
  · simp [ulR, hi]

theorem cornerEmbed_mul_apply_ge (a : Matrix (Fin r) (Fin r) R) (P : Matrix (Fin N) (Fin N) R)
    (i c : Fin N) (hi : ¬ i.val < r) : (ulR N a * P) i c = P i c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [ulR, hi]
  · intro t _ ht; simp [ulR, hi, Ne.symm ht]
  · simp

theorem cornerEmbed_mul (h : r ≤ N) (a b : Matrix (Fin r) (Fin r) R) : ulR N a * ulR N b = ulR N (a * b) := by
  refine Matrix.ext fun i c => ?_
  by_cases hi : i.val < r
  · rw [cornerEmbed_mul_apply_lt h a _ i c hi]
    by_cases hc : c.val < r
    · simp [ulR, hi, hc, Matrix.mul_apply]
    · have hne : ∀ s : Fin r, Fin.castLE h s ≠ c := fun s e => hc (e ▸ s.isLt)
      have hic : i ≠ c := fun e => hc (e ▸ hi)
      simp [ulR, hc, hne, hic]
  · rw [cornerEmbed_mul_apply_ge a _ i c hi]
    simp [ulR, hi]

theorem isUnit_cornerEmbed (h : r ≤ N) (a : GL (Fin r) R) : IsUnit (ulR N a.val) :=
  ⟨⟨ulR N a.val, ulR N (a⁻¹).val, by rw [cornerEmbed_mul h, a.mul_inv, cornerEmbed_one], by rw [cornerEmbed_mul h, a.inv_mul, cornerEmbed_one]⟩, rfl⟩

theorem cornerEmbed_map (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1) (a : Matrix (Fin r) (Fin r) R) :
    (ulR N a).map f = ulR N (a.map f) := by
  ext i j
  simp only [ulR, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [h0, h1]

theorem isUnit_uni (M : Matrix (Fin N) (Fin N) R) (hd : ∀ i, M i i = 1) (hl : ∀ i j, j < i → M i j = 0) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular (fun i j h => hl i j h)]
  simp [hd]
end mats

section B
variable {k : Fld} [NumberField k] [IsCMField k]

def uMat (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
    else 0

theorem adelicUnipotent_eq_unit (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : uH g N r b = GlobalChoices.un (uMat g N r b) := rfl

theorem uMat_unit (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : IsUnit (uMat g N r b) :=
  isUnit_uni _ (fun i => by simp [uMat]) (fun i j hij => by
    have h1 : i ≠ j := fun e => lt_irrefl _ (e ▸ hij)
    have h2 : ¬ i < j := fun e => lt_asymm e hij
    simp [uMat, h1, h2])

theorem adelicCorner_eq_unit_cornerEmbed (N r : ℕ) (a : RamanujanSelberg.G k r) : aH N r a = GlobalChoices.un (ulR N a.val) := rfl

theorem isUnit_map_blockSwapMatrix {N r : ℕ} (h : 2 * r ≤ N) : IsUnit ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))) := by
  have e : (blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) * (blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)) = 1 := by
    rw [← Matrix.map_mul, ArtinGaloisProofs.a12_l7n_exp7.blockSwapMatrix_mul_self h, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨_, _, e, e⟩, rfl⟩

theorem component_unit_val {N : ℕ} {M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (hM : IsUnit M) (w : RamanujanSelberg.Pl k) :
    (cpt w (GlobalChoices.un M)).val = M.map (fun a => a.2 w) := by
  unfold GlobalChoices.un; rw [dif_pos hM]; rfl

end B
end ArtinGaloisProofs.InertIntegrandFactorisation
