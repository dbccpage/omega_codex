import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.DomainCoordinates
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.TriangularShear
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates

abbrev Tri (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

section gen
variable {R : Type} [CommRing R] {N : ℕ}
def mT (x : Tri N → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if i = j then 1 else if h : i < j then x ⟨(i, j), h⟩ else 0

lemma blockTriangular_mT (x : Tri N → R) : (mT x).BlockTriangular id := by
  intro i j hij
  have h1 : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
  have h2 : ¬ i < j := fun h => lt_asymm h hij
  simp [mT, h1, h2]

lemma unitriangular_mT (x : Tri N → R) : IsUpperUnitriangular₇ (mT x) := ⟨blockTriangular_mT x, fun i => by simp [mT]⟩

lemma det_mT (x : Tri N → R) : (mT x).det = 1 := by
  rw [det_of_upperTriangular (blockTriangular_mT x)]; simp [mT]

lemma mT_apply_tri (x : Tri N → R) (p : Tri N) : mT x p.1.1 p.1.2 = x p := by
  have h1 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  simp only [mT, of_apply, h1, if_false, dif_pos p.2]

def uT (x : Tri N → R) : GL (Fin N) R :=
  ⟨mT x, (mT x).adjugate, by rw [mul_adjugate, det_mT, one_smul], by rw [adjugate_mul, det_mT, one_smul]⟩

lemma uT_val_eq_mT (x : Tri N → R) : (uT x).val = mT x := rfl

lemma mT_entries_of_unitriangular (A : Matrix (Fin N) (Fin N) R) (h : IsUpperUnitriangular₇ A) : mT (fun p : Tri N => A p.1.1 p.1.2) = A := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [mT, ne_of_lt hij, hij]
  · subst hij; simp [mT, h.2]
  · have h2 : ¬ i < j := fun h' => lt_asymm h' hij
    simp [mT, ne_of_gt hij, h2, h.1 hij]

variable [TopologicalSpace R] [IsTopologicalRing R]
lemma continuous_unitriangularMatrixOfEntries : Continuous (mT : (Tri N → R) → Matrix (Fin N) (Fin N) R) := by
  refine continuous_matrix fun i j => ?_
  simp only [mT, of_apply]
  split_ifs with h1 h2
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

lemma continuous_unitriangularUnitOfEntries : Continuous (uT : (Tri N → R) → GL (Fin N) R) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_unitriangularMatrixOfEntries, continuous_unitriangularMatrixOfEntries.matrix_adjugate⟩
end gen

variable {k : Fld} [NumberField k] [IsCMField k]

lemma unitriangularUnitOfEntries_mem_adelicUnipotent {N : ℕ} (x : Tri N → RamanujanSelberg.Ad k) : uT x ∈ AdelicUpperUnipotent k N := (mem_adelicUnipotent_iff_isUpperUnitriangular _).2 (unitriangular_mT x)

def UnipotentEntryHomeomorph (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) : (Tri N → RamanujanSelberg.Ad k) ≃ₜ AdelicUpperUnipotent k N where
  toFun x := ⟨uT x, unitriangularUnitOfEntries_mem_adelicUnipotent x⟩
  invFun u p := u.1.val p.1.1 p.1.2
  left_inv x := funext fun p => mT_apply_tri x p
  right_inv u := Subtype.ext (Units.ext (mT_entries_of_unitriangular _ ((mem_adelicUnipotent_iff_isUpperUnitriangular _).1 u.2)))
  continuous_toFun := continuous_unitriangularUnitOfEntries.subtype_mk _
  continuous_invFun := continuous_pi fun p =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem p.1.1 p.1.2

lemma EU_val_eq_mT {N : ℕ} (x : Tri N → RamanujanSelberg.Ad k) : (UnipotentEntryHomeomorph k N x).1.val = mT x := rfl

instance borelTri (N : ℕ) : BorelSpace (Tri N → RamanujanSelberg.Ad k) := inferInstance

def UnipotentEntryMeasurableEquiv (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) : (Tri N → RamanujanSelberg.Ad k) ≃ᵐ AdelicUpperUnipotent k N :=
  have := ArtinGaloisProofs.a12_unimod.borelU (k := k) (r := N)
  (UnipotentEntryHomeomorph k N).toMeasurableEquiv

lemma EM_apply {N : ℕ} (x : Tri N → RamanujanSelberg.Ad k) : UnipotentEntryMeasurableEquiv k N x = UnipotentEntryHomeomorph k N x := rfl
end ArtinGaloisProofs.OrbitalDecomposition
