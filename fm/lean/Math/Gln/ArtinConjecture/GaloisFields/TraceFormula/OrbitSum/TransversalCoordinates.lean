import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.UnipotentDecomposition
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

def bU (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) : UnipotentSectionCoordinates g N :=
  (fun q => ⟨(yU g u).val q.1.1 q.1.2, yU_entry_mem_Am g u (eYM N q)⟩, fun _ => 0)

def eF (g : GlobalChoices k) {N : ℕ} (q : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N) : AdelicUpperUnipotent k N :=
  ⟨q.1.1 * uH g N 0 q.2, Subgroup.mul_mem _ (Subgroup.mem_inf.1 q.1.2).1 (uH_zero_mem_UA g q.2)⟩

lemma aU_eF_eq_EPm_symm (g : GlobalChoices k) {N : ℕ} (q : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N) : aU g (eF g q) = (EPm g N).symm q.1 := by
  funext p
  set x := (EPm g N).symm q.1
  have hφ : q.1 = EPm g N x := ((EPm g N).apply_symm_apply q.1).symm
  set b' : Tri N → AntiInvariantAdeles g.c := fun p => q.2.1 ((eYM N).symm p)
  have hv : (eF g q).1.val = mT (fun p => (x p).1 + (Psi g x b' p).1) := by
    show (q.1.1 * uH g N 0 q.2).val = _
    rw [uH_zero_eq_uT, Units.val_mul, hφ, val_conjFixedEntryEquiv, uT_val_eq_mT, uT_val_eq_mT, unitriangular_fixed_mul_antiFixed]
  show ((SA g).symm ((eF g q).1.val p.1.1 p.1.2)).1 = x p
  rw [hv, mT_apply_tri]; exact SA_symm_fst g (x p) _

lemma conjFixedUnipotentFactor_mul_section (g : GlobalChoices k) {N : ℕ} (q : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N) : conjFixedUnipotentFactor g (eF g q) = q.1 := by
  rw [conjFixedUnipotentFactor, aU_eF_eq_EPm_symm, MeasurableEquiv.apply_symm_apply]

lemma yU_eF_eq_uH_zero (g : GlobalChoices k) {N : ℕ} (q : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N) : yU g (eF g q) = uH g N 0 q.2 := by
  rw [yU, conjFixedUnipotentFactor_mul_section]; show q.1.1⁻¹ * (q.1.1 * uH g N 0 q.2) = _; rw [inv_mul_cancel_left]

lemma unipotentSection_coord_eq_transversalFactor (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) : uH g N 0 (bU g u) = yU g u := by
  rw [uH_zero_eq_uT]
  apply Units.ext
  rw [uT_val_eq_mT]
  conv_rhs => rw [← mT_entries_of_unitriangular _ (unitriangular_yU g u)]
  congr 1

def eE (g : GlobalChoices k) (N : ℕ) : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N ≃ AdelicUpperUnipotent k N where
  toFun := eF g
  invFun u := (conjFixedUnipotentFactor g u, bU g u)
  left_inv q := by
    obtain ⟨φ, b⟩ := q
    refine Prod.ext (conjFixedUnipotentFactor_mul_section g (φ, b)) (Prod.ext ?_ ?_)
    · funext q'
      apply Subtype.ext
      show (yU g (eF g (φ, b))).val q'.1.1 q'.1.2 = (b.1 q').1
      rw [yU_eF_eq_uH_zero, uH_zero_eq_uT, uT_val_eq_mT]
      refine (mT_apply_tri _ (eYM N q')).trans ?_
      simp
    · funext q'; exact isEmptyElim q'
  right_inv u := by
    apply Subtype.ext
    show (conjFixedUnipotentFactor g u).1 * uH g N 0 (bU g u) = u.1
    rw [unipotentSection_coord_eq_transversalFactor, yU, mul_inv_cancel_left]

theorem unipotentMeasurableCoordinates_holds : UnipotentMeasurableCoordinates := by
  intro k _ _ g N
  have := ArtinGaloisProofs.a12_unimod.borelU (k := k) (r := N)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  have : SecondCountableTopology (ConjFixedAdelicUnipotent g N) :=
    inferInstanceAs (SecondCountableTopology ((ConjFixedAdelicUnipotent g N : Subgroup (RamanujanSelberg.G k N)) : Set (RamanujanSelberg.G k N)))
  have : SecondCountableTopology (AdelicUpperUnipotent k N) :=
    inferInstanceAs (SecondCountableTopology ((AdelicUpperUnipotent k N : Subgroup (RamanujanSelberg.G k N)) : Set (RamanujanSelberg.G k N)))
  have ha1 : Continuous fun q : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have ha2 : Continuous fun q : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N => uH g N 0 q.2 := (continuous_unipotentSection₂ g N).comp continuous_snd
  have hc0 : Continuous fun q : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N => q.1.1 * uH g N 0 q.2 := ha1.mul ha2
  have hc1 : Continuous (eF g (N := N)) := hc0.subtype_mk _
  have hEP : Continuous (EPm g N) := (EPt g N).continuous
  have haU : Continuous (aU g (N := N)) := continuous_pi fun p =>
    continuous_fst.comp ((SA g).symm.continuous.comp
      ((Units.continuous_val.comp continuous_subtype_val).matrix_elem p.1.1 p.1.2))
  have hphi : Continuous (conjFixedUnipotentFactor g (N := N)) := hEP.comp haU
  have hyU : Continuous (yU g (N := N)) :=
    ((continuous_subtype_val.comp hphi).inv).mul continuous_subtype_val
  have hbU : Continuous (bU g (N := N)) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_const
    exact ((Units.continuous_val.comp hyU).matrix_elem q.1.1 q.1.2).subtype_mk _
  exact ⟨MeasurableEquiv.mk (eE g N) hc1.measurable (hphi.prodMk hbU).measurable, fun p => rfl⟩
end ArtinGaloisProofs.OrbitalDecomposition
