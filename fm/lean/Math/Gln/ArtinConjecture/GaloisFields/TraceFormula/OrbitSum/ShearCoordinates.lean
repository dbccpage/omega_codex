import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.AdeleSplitting
import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentQuotient.ProductDecomposition
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

instance scAm (g : GlobalChoices k) : SecondCountableTopology (AntiInvariantAdeles g.c) :=
  inferInstanceAs (SecondCountableTopology ((AntiInvariantAdeles g.c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)))
instance scAp (g : GlobalChoices k) : SecondCountableTopology (ConjFixedAdeles g) :=
  inferInstanceAs (SecondCountableTopology ((ConjFixedAdeles g : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)))
instance sigmaFinite_minusAdeleMeasure (g : GlobalChoices k) : SigmaFinite g.μm := by
  have : g.μm.IsAddHaarMeasure := g.hμm.1
  have : SigmaCompactSpace (AntiInvariantAdeles g.c) := sigmaCompactSpace_of_locallyCompact_secondCountable
  infer_instance
instance sigmaFinite_adeleMeasure (g : GlobalChoices k) : SigmaFinite g.μ := by
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  infer_instance

lemma conj_unitriangular_of_conjFixedAdeles (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) : g.bar (uT fun p => (x p).1) = uT fun p => (x p).1 := by
  apply Units.ext
  ext i j
  have h := fun p : Tri N => (x p).2
  simp only [GlobalChoices.bar, Matrix.GeneralLinearGroup.map_apply, uT_val_eq_mT, mT, of_apply]
  split_ifs with h1 h2
  · simp
  · exact (mem_Ap g _).1 (h _)
  · simp

def EPt (g : GlobalChoices k) (N : ℕ) : (Tri N → ConjFixedAdeles g) ≃ₜ ConjFixedAdelicUnipotent g N where
  toFun x := ⟨uT fun p => (x p).1, Subgroup.mem_inf.2 ⟨unitriangularUnitOfEntries_mem_adelicUnipotent _, conj_unitriangular_of_conjFixedAdeles g x⟩⟩
  invFun u p := ⟨u.1.val p.1.1 p.1.2, by
    have hb : g.bar u.1 = u.1 := (Subgroup.mem_inf.1 u.2).2
    have := congrArg (fun M : RamanujanSelberg.G k N => M.val p.1.1 p.1.2) hb
    exact (mem_Ap g _).2 (by simpa [GlobalChoices.bar] using this)⟩
  left_inv x := funext fun p => Subtype.ext (mT_apply_tri (fun q => (x q).1) p)
  right_inv u := Subtype.ext (Units.ext (mT_entries_of_unitriangular _ ((mem_adelicUnipotent_iff_isUpperUnitriangular _).1 (Subgroup.mem_inf.1 u.2).1)))
  continuous_toFun := (continuous_unitriangularUnitOfEntries.comp (continuous_pi fun p => continuous_subtype_val.comp (continuous_apply p))).subtype_mk _
  continuous_invFun := continuous_pi fun p =>
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem p.1.1 p.1.2).subtype_mk _

def EPm (g : GlobalChoices k) (N : ℕ) : (Tri N → ConjFixedAdeles g) ≃ᵐ ConjFixedAdelicUnipotent g N := (EPt g N).toMeasurableEquiv

lemma val_conjFixedEntryEquiv (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) : (EPm g N x).1 = uT fun p => (x p).1 := rfl

def sM (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) (b : Tri N → AntiInvariantAdeles g.c) (p : Tri N) : RamanujanSelberg.Ad k :=
  ∑ l : Fin N, if h : p.1.1 < l ∧ l < p.1.2 then (x ⟨(p.1.1, l), h.1⟩).1 * (b ⟨(l, p.1.2), h.2⟩).1 else 0

lemma sM_mem_Am (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) (b : Tri N → AntiInvariantAdeles g.c) (p : Tri N) : sM g x b p ∈ AntiInvariantAdeles g.c := by
  rw [mem_Am, sM, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [map_mul, (mem_Ap g _).1 (x _).2, (mem_Am g _).1 (b _).2, mul_neg]
  · simp

def fS (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) (p : Tri N) (b : Tri N → AntiInvariantAdeles g.c) : AntiInvariantAdeles g.c := ⟨sM g x b p, sM_mem_Am g x b p⟩

lemma continuous_transversalShear (g : GlobalChoices k) {N : ℕ} (p : Tri N) : Continuous fun q : (Tri N → ConjFixedAdeles g) × (Tri N → AntiInvariantAdeles g.c) => sM g q.1 q.2 p := by
  unfold sM
  refine continuous_finsetSum _ fun l _ => ?_
  split_ifs
  · exact (continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd))
  · exact continuous_const

lemma fS_dep (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) (p : Tri N) (b b' : Tri N → AntiInvariantAdeles g.c)
    (h : ∀ q, ht q < ht p → b q = b' q) : fS g x p b = fS g x p b' := by
  apply Subtype.ext
  simp only [fS, sM]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [h]; simp only [ht]; have := hl.1; have := hl.2
    have a1 : p.1.1.val < l.val := hl.1
    have a2 : l.val < p.1.2.val := hl.2
    omega
  · rfl

def Psi (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) (b : Tri N → AntiInvariantAdeles g.c) : Tri N → AntiInvariantAdeles g.c := fun p => fS g x p b + b p

lemma Psi_mp (g : GlobalChoices k) (N : ℕ) (x : Tri N → ConjFixedAdeles g) :
    MeasurePreserving (Psi g x) (Measure.pi fun _ : Tri N => g.μm) (Measure.pi fun _ : Tri N => g.μm) := by
  have : g.μm.IsAddHaarMeasure := g.hμm.1
  refine shear_mp (fun _ : Tri N => g.μm) ht (fun p b => fS g x p b) (fun p => ?_) (fun p b b' h => fS_dep g x p b b' h)
  apply Continuous.measurable
  exact ((continuous_transversalShear g p).comp (Continuous.prodMk continuous_const continuous_id)).subtype_mk _

lemma Psi_meas (g : GlobalChoices k) (N : ℕ) : Measurable fun q : (Tri N → ConjFixedAdeles g) × (Tri N → AntiInvariantAdeles g.c) => Psi g q.1 q.2 := by
  apply Continuous.measurable
  refine continuous_pi fun p => Continuous.add ?_ ((continuous_apply p).comp continuous_snd)
  exact (continuous_transversalShear g p).subtype_mk _

end ArtinGaloisProofs.OrbitalDecomposition
