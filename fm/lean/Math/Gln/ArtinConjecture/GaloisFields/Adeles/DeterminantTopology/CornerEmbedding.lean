import Gln.ArtinConjecture.GaloisFields.Statements.Volumes.AdelicTopology
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CornerEmbeddingContinuity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.SD
variable {k : Fld} [NumberField k] [IsCMField k]

def cor (N : ℕ) {r : ℕ} (M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  of fun i j => if h : i.val < r ∧ j.val < r then M ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

theorem cor_continuous (N : ℕ) {r : ℕ} : Continuous (cor (k := k) N (r := r)) := by
  refine continuous_matrix fun i j => ?_
  simp only [cor, of_apply]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const

theorem cor_one (N r : ℕ) : cor (k := k) N (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) = 1 := by
  ext i j
  simp only [cor, of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all

theorem cor_mul {N r : ℕ} (h : r ≤ N) (A B : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) :
    cor N A * cor N B = cor N (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · have hs : ∀ l : Fin N, cor N A i l = if hl : l.val < r then A ⟨i, hi⟩ ⟨l, hl⟩ else 0 := by
      intro l
      simp only [cor, of_apply, Fin.ext_iff, hi, true_and]
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
    simp only [hs]
    by_cases hj : j.val < r
    · simp only [cor, of_apply, hi, hj, and_self, dif_pos, Matrix.mul_apply]
      symm
      refine Finset.sum_bij_ne_zero (fun l _ _ => Fin.castLE h l) (by simp) ?_ ?_ ?_
      · intro a _ _ b _ _ e; exact Fin.castLE_injective h e
      · intro b _ hb
        by_cases hb' : b.val < r
        · refine ⟨⟨b, hb'⟩, Finset.mem_univ _, ?_, rfl⟩
          simpa [hb', hj] using hb
        · simp [hb'] at hb
      · intro a _ _
        simp [hj]
    · rw [Finset.sum_eq_zero]
      · simp only [cor, of_apply, Fin.ext_iff, hj, and_false, dite_false]
        rw [if_neg]; omega
      · intro l _
        by_cases hl : l.val < r
        · simp only [cor, of_apply, Fin.ext_iff, hj, and_false, dite_false]
          rw [if_neg (by omega), mul_zero]
        · simp [hl]
  · rw [Finset.sum_eq_single i]
    · simp [cor, hi]
    · intro l _ hl
      simp [cor, hi, Ne.symm hl]
    · simp

theorem toUnit_val₅ {N : ℕ} (u : RamanujanSelberg.G k N) : GlobalChoices.un u.val = u := by
  unfold GlobalChoices.un
  rw [dif_pos u.isUnit]
  exact Units.ext rfl

theorem continuous_un_of_mul_eq_one {X : Type} [TopologicalSpace X] {N : ℕ} (f f' : X → Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hf : Continuous f) (hf' : Continuous f') (h : ∀ x, f x * f' x = 1) :
    Continuous fun x => GlobalChoices.un (f x) := by
  have e : (fun x => GlobalChoices.un (f x)) = fun x => (⟨f x, f' x, h x, mul_eq_one_comm.1 (h x)⟩ : RamanujanSelberg.G k N) :=
    funext fun x => toUnit_val₅ ⟨f x, f' x, h x, mul_eq_one_comm.1 (h x)⟩
  rw [e]
  exact Units.continuous_iff.2 ⟨hf, hf'⟩

theorem continuous_mm_of_le {N r : ℕ} (h : r ≤ N) : Continuous fun a : RamanujanSelberg.G k r => mm N a := by
  refine continuous_un_of_mul_eq_one (fun a : RamanujanSelberg.G k r => cor N a.val) (fun a => cor N (a⁻¹).val)
    ((cor_continuous N).comp Units.continuous_val) ((cor_continuous N).comp Units.continuous_coe_inv) fun a => ?_
  rw [cor_mul h, Units.mul_inv, cor_one]

def um (g : GlobalChoices k) (N r : ℕ) (b : SliceIntegrationDomain g N r) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
    else 0

theorem continuous_um (g : GlobalChoices k) (N r : ℕ) : Continuous (um g N r) := by
  refine continuous_matrix fun i j => ?_
  simp only [um, of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

theorem unimodular_det_eq_one (g : GlobalChoices k) (N r : ℕ) (b : SliceIntegrationDomain g N r) : (um g N r b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [um]
  · intro i j hij
    have h1 : ¬ i = j := fun e => by subst e; exact lt_irrefl _ hij
    have h2 : ¬ i < j := fun e => lt_asymm e hij
    simp [um, h1, h2]

theorem continuous_uu (g : GlobalChoices k) (N r : ℕ) : Continuous (uu g N r) := by
  refine continuous_un_of_mul_eq_one (um g N r) (fun b => (um g N r b).adjugate) (continuous_um g N r)
    (continuous_um g N r).matrix_adjugate fun b => ?_
  rw [Matrix.mul_adjugate, unimodular_det_eq_one, one_smul]

theorem sm (g : GlobalChoices k) (N r : ℕ) (f : SliceIntegrationDomain g N r → ℂ) (hf : Continuous f) :
    AEStronglyMeasurable f (meas g N r) := by
  haveI : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstance
  haveI : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
  haveI : SecondCountableTopology (AntiInvariantAdeles g.c) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : OpensMeasurableSpace (AntiInvariantAdeles g.c) := Subtype.opensMeasurableSpace _
  exact hf.aestronglyMeasurable

end ArtinGaloisProofs.CornerEmbeddingContinuity

theorem ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity.coordinatesContinuous_holds : ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity.CoordinatesContinuous := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceCoordinateContinuity.CoordinatesContinuous
  intro k _ _ g N r h
  exact ⟨ArtinGaloisProofs.CornerEmbeddingContinuity.continuous_mm_of_le h, ArtinGaloisProofs.CornerEmbeddingContinuity.continuous_uu g N r, ArtinGaloisProofs.CornerEmbeddingContinuity.sm g N r⟩
