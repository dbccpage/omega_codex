import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.EntryCoordinates
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

def ht {N : ℕ} (p : Tri N) : ℕ := p.1.2.val - p.1.1.val

def fG {N : ℕ} (γ : AdelicUpperUnipotent k N) (p : Tri N) (x : Tri N → RamanujanSelberg.Ad k) : RamanujanSelberg.Ad k := (γ.1.val * mT x) p.1.1 p.1.2 - x p

lemma shearTerm_eq_of_eq_lower_height {N : ℕ} (γ : AdelicUpperUnipotent k N) (p : Tri N) (x x' : Tri N → RamanujanSelberg.Ad k) (h : ∀ q, ht q < ht p → x q = x' q) :
    fG γ p x = fG γ p x' := by
  have hγ : IsUpperUnitriangular₇ γ.1.val := (mem_adelicUnipotent_iff_isUpperUnitriangular _).1 γ.2
  obtain ⟨⟨i, j⟩, hij⟩ := p
  simp only [fG, mul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have e1 : ∀ y : Tri N → RamanujanSelberg.Ad k, γ.1.val i i * mT y i j = y ⟨(i, j), hij⟩ := fun y => by
    rw [hγ.2, one_mul]; exact mT_apply_tri y ⟨(i, j), hij⟩
  rw [e1, e1, add_sub_cancel_left, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hli : l ≠ i := Finset.ne_of_mem_erase hl
  rcases lt_or_gt_of_ne hli with hl' | hl'
  · rw [hγ.1 hl', zero_mul, zero_mul]
  · congr 1
    rcases lt_trichotomy l j with hlj | hlj | hlj
    · rw [mT_apply_tri x ⟨(l, j), hlj⟩, mT_apply_tri x' ⟨(l, j), hlj⟩]
      apply h
      simp only [ht]
      have : i.val < l.val := hl'
      omega
    · subst hlj; simp [mT]
    · have h2 : ¬ l < j := fun h' => lt_asymm h' hlj
      simp [mT, ne_of_gt hlj, h2]

lemma measurable_shearTerm {N : ℕ} (γ : AdelicUpperUnipotent k N) (p : Tri N) : Measurable (fG γ p) := by
  apply Continuous.measurable
  exact ((continuous_const.matrix_mul continuous_unitriangularMatrixOfEntries).matrix_elem _ _).sub (continuous_apply p)

lemma EM_shear {N : ℕ} (γ : AdelicUpperUnipotent k N) (x : Tri N → RamanujanSelberg.Ad k) :
    UnipotentEntryMeasurableEquiv k N (fun p => fG γ p x + x p) = γ * UnipotentEntryMeasurableEquiv k N x := by
  have hγ : IsUpperUnitriangular₇ γ.1.val := (mem_adelicUnipotent_iff_isUpperUnitriangular _).1 γ.2
  have hp : IsUpperUnitriangular₇ (γ.1.val * mT x) := isUpperUnitriangular_mul hγ (unitriangular_mT x)
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, EM_apply, EM_apply, EU_val_eq_mT, EU_val_eq_mT, ← mT_entries_of_unitriangular _ hp]
  congr 1; funext p; simp [fG]

variable (k) in
def mU (N : ℕ) (μS : Measure (RamanujanSelberg.Ad k)) : Measure (AdelicUpperUnipotent k N) := (Measure.pi fun _ : Tri N => μS).map (UnipotentEntryMeasurableEquiv k N)

lemma mU_haar {N : ℕ} (μS : Measure (RamanujanSelberg.Ad k)) [μS.IsAddHaarMeasure] : (mU k N μS).IsHaarMeasure := by
  have := ArtinGaloisProofs.a12_unimod.borelU (k := k) (r := N)
  have inv : (mU k N μS).IsMulLeftInvariant := by
    refine ⟨fun γ => ?_⟩
    unfold mU
    rw [Measure.map_map (measurable_const_mul γ) (UnipotentEntryMeasurableEquiv k N).measurable]
    have : (fun x => γ * x) ∘ UnipotentEntryMeasurableEquiv k N = UnipotentEntryMeasurableEquiv k N ∘ fun x p => fG γ p x + x p := by
      funext x; simp [EM_shear]
    have hm : Measurable (fun x (p : Tri N) => fG γ p x + x p) :=
      CompatibilityTheory.measurable_pi_lambda _ fun p => (measurable_shearTerm γ p).add (measurable_pi_apply p)
    rw [this, ← Measure.map_map (UnipotentEntryMeasurableEquiv k N).measurable hm,
      (shear_mp (fun _ : Tri N => μS) ht (fun p => fG γ p) (fun p => measurable_shearTerm γ p) (fun p x x' h => shearTerm_eq_of_eq_lower_height γ p x x' h)).map_eq]
  have fin : IsFiniteMeasureOnCompacts (mU k N μS) := by
    refine ⟨fun K hK => ?_⟩
    unfold mU
    rw [MeasurableEquiv.map_apply]
    have : (UnipotentEntryMeasurableEquiv k N) ⁻¹' K = (UnipotentEntryHomeomorph k N).symm '' K := by rw [congrFun (UnipotentEntryHomeomorph k N).image_symm K]; rfl
    rw [this]
    exact (hK.image (UnipotentEntryHomeomorph k N).symm.continuous).measure_lt_top
  have pos : (mU k N μS).IsOpenPosMeasure := by
    refine ⟨fun U hU hne => ?_⟩
    unfold mU
    rw [MeasurableEquiv.map_apply]
    exact (hU.preimage (UnipotentEntryHomeomorph k N).continuous).measure_ne_zero _ (hne.preimage (UnipotentEntryHomeomorph k N).surjective)
  exact { }

theorem exists_unipotentHaar_eq_smul_entryMeasure (g : GlobalChoices k) (N : ℕ) (μS : Measure (RamanujanSelberg.Ad k)) [μS.IsAddHaarMeasure] :
    ∃ c : NNReal, (g.Z N).μU = c • mU k N μS := by
  have := ArtinGaloisProofs.a12_unimod.borelU (k := k) (r := N)
  have := ArtinGaloisProofs.a12_unimod.lcU (k := k) (r := N)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  have := (g.Z N).hU
  have := mU_haar (k := k) (N := N) μS
  exact ⟨_, Measure.isMulLeftInvariant_eq_smul (g.Z N).μU (mU k N μS)⟩
end ArtinGaloisProofs.OrbitalDecomposition
