import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.ProductMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

lemma mul_entry {R : Type} [CommRing R] {N : ℕ} (y z : Tri N → R) (p : Tri N) :
    (mT y * mT z) p.1.1 p.1.2 = z p + y p +
      ∑ l : Fin N, if h : p.1.1 < l ∧ l < p.1.2 then y ⟨(p.1.1, l), h.1⟩ * z ⟨(l, p.1.2), h.2⟩ else 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  simp only [mul_apply]
  rw [Finset.sum_congr rfl fun l _ => mT_apply_mul_mT_apply _ _ i j l hij, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

lemma uH_zero_eq_uT (g : GlobalChoices k) {N : ℕ} (b : UnipotentSectionCoordinates g N) : uH g N 0 b = uT fun p => (b.1 ((eYM N).symm p)).1 := by
  have hb : b = Rb g (fun p => b.1 ((eYM N).symm p)) := by
    ext q
    · rfl
    · exact isEmptyElim q
  conv_lhs => rw [hb]
  exact uH_zero_Rb_eq_uT g _

lemma uH_zero_mem_UA (g : GlobalChoices k) {N : ℕ} (b : UnipotentSectionCoordinates g N) : uH g N 0 b ∈ AdelicUpperUnipotent k N := by rw [uH_zero_eq_uT]; exact unitriangularUnitOfEntries_mem_adelicUnipotent _

lemma continuous_unipotentSection₂ (g : GlobalChoices k) (N : ℕ) : Continuous fun b : UnipotentSectionCoordinates g N => uH g N 0 b := by
  simp_rw [uH_zero_eq_uT]
  exact continuous_unitriangularUnitOfEntries.comp (continuous_pi fun p => continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst))

def aU (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) : Tri N → ConjFixedAdeles g := fun p => ((SA g).symm (u.1.val p.1.1 p.1.2)).1

def conjFixedUnipotentFactor (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) : ConjFixedAdelicUnipotent g N := EPm g N (aU g u)

def yU (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) : RamanujanSelberg.G k N := (conjFixedUnipotentFactor g u).1⁻¹ * u.1

lemma unitriangular_yU (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) : IsUpperUnitriangular₇ (yU g u).val :=
  (mem_adelicUnipotent_iff_isUpperUnitriangular _).1 (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_inf.1 (conjFixedUnipotentFactor g u).2).1) u.2)

lemma SA_symm_fst (g : GlobalChoices k) (a : ConjFixedAdeles g) (m : AntiInvariantAdeles g.c) : ((SA g).symm (a.1 + m.1)).1 = a := by
  rw [← SA_apply g (a, m), ContinuousAddEquiv.symm_apply_apply]

lemma SA_decomp (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : x = ((SA g).symm x).1.1 + ((SA g).symm x).2.1 := by
  rw [← SA_apply, ContinuousAddEquiv.apply_symm_apply]

lemma yU_entry_mem_Am (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) (p : Tri N) : (yU g u).val p.1.1 p.1.2 ∈ AntiInvariantAdeles g.c := by
  have hu : u.1 = (conjFixedUnipotentFactor g u).1 * yU g u := by rw [yU, mul_inv_cancel_left]
  have hy : (yU g u).val = mT fun q : Tri N => (yU g u).val q.1.1 q.1.2 := (mT_entries_of_unitriangular _ (unitriangular_yU g u)).symm
  induction h : ht p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    have e1 := congrArg (fun M : RamanujanSelberg.G k N => M.val p.1.1 p.1.2) hu
    simp only [Units.val_mul] at e1
    rw [conjFixedUnipotentFactor, val_conjFixedEntryEquiv, uT_val_eq_mT, hy, mul_entry] at e1
    have e2 := SA_decomp g (u.1.val p.1.1 p.1.2)
    have ha : (aU g u p).1 = ((SA g).symm (u.1.val p.1.1 p.1.2)).1.1 := rfl
    have hsum : (∑ l : Fin N, if h : p.1.1 < l ∧ l < p.1.2 then (aU g u ⟨(p.1.1, l), h.1⟩).1 *
        (yU g u).val l p.1.2 else 0) ∈ AntiInvariantAdeles g.c := by
      refine AddSubgroup.sum_mem _ fun l _ => ?_
      split_ifs with hl
      · rw [mem_Am, map_mul, (mem_Ap g _).1 (aU g u _).2]
        have := (mem_Am g _).1 (ih (ht (⟨(l, p.1.2), hl.2⟩ : Tri N)) (by
          rw [← h]; simp only [ht]; have a1 : p.1.1.val < l.val := hl.1; have a2 : l.val < p.1.2.val := hl.2; omega)
          ⟨(l, p.1.2), hl.2⟩ rfl)
        rw [this, mul_neg]
      · exact zero_mem _
    have : (yU g u).val p.1.1 p.1.2 = ((SA g).symm (u.1.val p.1.1 p.1.2)).2.1 -
        ∑ l : Fin N, (if h : p.1.1 < l ∧ l < p.1.2 then (aU g u ⟨(p.1.1, l), h.1⟩).1 * (yU g u).val l p.1.2 else 0) := by
      rw [eq_sub_iff_add_eq]
      have e3 : u.1.val p.1.1 p.1.2 = (yU g u).val p.1.1 p.1.2 + (aU g u p).1 +
          ∑ l : Fin N, (if h : p.1.1 < l ∧ l < p.1.2 then (aU g u ⟨(p.1.1, l), h.1⟩).1 * (yU g u).val l p.1.2 else 0) := e1
      rw [ha] at e3
      have := e2.symm.trans e3
      linear_combination -this
    rw [this]
    exact sub_mem (SA g |>.symm _).2.2 hsum
end ArtinGaloisProofs.OrbitalDecomposition
