import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.ShearCoordinates
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

section gen
variable {R : Type} [CommRing R] {N : ℕ}
lemma mT_apply_of_lt (y : Tri N → R) {i j : Fin N} (h : i < j) : mT y i j = y ⟨(i, j), h⟩ := mT_apply_tri y ⟨(i, j), h⟩
lemma mT_apply_diag (y : Tri N → R) (i : Fin N) : mT y i i = 1 := by simp [mT]
lemma mT_apply_of_gt (y : Tri N → R) {i j : Fin N} (h : j < i) : mT y i j = 0 := blockTriangular_mT y h

lemma mT_apply_mul_mT_apply (y z : Tri N → R) (i j l : Fin N) (hij : i < j) :
    mT y i l * mT z l j = (if l = i then z ⟨(i, j), hij⟩ else 0) + (if l = j then y ⟨(i, j), hij⟩ else 0) +
      (if h : i < l ∧ l < j then y ⟨(i, l), h.1⟩ * z ⟨(l, j), h.2⟩ else 0) := by
  rcases lt_trichotomy l i with hli | rfl | hli
  · have h1 : l ≠ j := ne_of_lt (hli.trans hij)
    have h2 : ¬ (i < l ∧ l < j) := fun h => lt_asymm h.1 hli
    rw [mT_apply_of_gt y hli, zero_mul, if_neg (ne_of_lt hli), if_neg h1, dif_neg h2]; simp
  · have h2 : ¬ (l < l ∧ l < j) := fun h => lt_irrefl _ h.1
    rw [mT_apply_diag, one_mul, mT_apply_of_lt z hij, if_pos rfl, if_neg (ne_of_lt hij), dif_neg h2]; simp
  · rcases lt_trichotomy l j with hlj | rfl | hlj
    · rw [mT_apply_of_lt y hli, mT_apply_of_lt z hlj, if_neg (ne_of_gt hli), if_neg (ne_of_lt hlj), dif_pos ⟨hli, hlj⟩]; simp
    · have h2 : ¬ (i < l ∧ l < l) := fun h => lt_irrefl _ h.2
      rw [mT_apply_diag z, mul_one, mT_apply_of_lt y hli, if_neg (ne_of_gt hli), if_pos rfl, dif_neg h2]; simp
    · have h2 : ¬ (i < l ∧ l < j) := fun h => lt_asymm h.2 hlj
      rw [mT_apply_of_gt z hlj, mul_zero, if_neg (ne_of_gt hli), if_neg (ne_of_gt hlj), dif_neg h2]; simp
end gen

lemma unitriangular_fixed_mul_antiFixed (g : GlobalChoices k) {N : ℕ} (x : Tri N → ConjFixedAdeles g) (b : Tri N → AntiInvariantAdeles g.c) :
    mT (fun p => (x p).1) * mT (fun p => (b p).1) = mT (fun p => (x p).1 + (Psi g x b p).1) := by
  rw [← mT_entries_of_unitriangular _ (isUpperUnitriangular_mul (unitriangular_mT _) (unitriangular_mT _))]
  congr 1; funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  simp only [mul_apply]
  rw [Finset.sum_congr rfl fun l _ => mT_apply_mul_mT_apply _ _ i j l hij, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Psi, fS, AddSubgroup.coe_add, sM]
  abel

def Rb (g : GlobalChoices k) {N : ℕ} (b : Tri N → AntiInvariantAdeles g.c) : (QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k) :=
  (fun q => b ⟨q.1, q.2.1⟩, fun _ => 0)

lemma un_mT_eq_uT {N : ℕ} (y : Tri N → RamanujanSelberg.Ad k) : GlobalChoices.un (mT y) = uT y := by
  unfold GlobalChoices.un
  rw [dif_pos ((isUnit_iff_isUnit_det _).2 (by rw [det_mT]; exact isUnit_one))]
  exact Units.ext rfl

lemma uH_zero_Rb_eq_uT (g : GlobalChoices k) {N : ℕ} (b : Tri N → AntiInvariantAdeles g.c) : uH g N 0 (Rb g b) = uT fun p => (b p).1 := by
  unfold uH
  rw [← un_mT_eq_uT]
  congr 1
  ext i j
  have hi := i.isLt
  by_cases h1 : i = j
  · subst h1; simp [mT]
  · by_cases h2 : i < j
    · have h3 : ¬ N - 0 ≤ i.val := by omega
      have h4 : 0 ≤ i.val ∧ j.val < N - 0 := ⟨Nat.zero_le _, by have := j.isLt; omega⟩
      simp only [of_apply, if_neg h1, Nat.not_lt_zero, not_false_eq_true, h3, and_self, h2, true_and, dif_pos, h4]
      rw [mT_apply_of_lt _ h2]; rfl
    · simp [mT, h1, h2]

instance isEmpty_index_rank_zero (N : ℕ) : IsEmpty (QL.OffBlockIndex N 0) := ⟨fun q => q.2.2.2.2 ⟨Nat.zero_le _, by have := q.1.2.isLt; omega⟩⟩

def eYM (N : ℕ) : QL.InertMiddleCoordinates N 0 ≃ Tri N where
  toFun q := ⟨q.1, q.2.1⟩
  invFun p := ⟨p.1, p.2, Nat.zero_le _, by have := p.1.2.isLt; omega⟩
  left_inv q := rfl
  right_inv p := rfl

lemma map_reindex {A : Type} [MeasurableSpace A] (m : Measure A) [SigmaFinite m] (N : ℕ) :
    (Measure.pi fun _ : Tri N => m).map (fun b (q : QL.InertMiddleCoordinates N 0) => b (eYM N q)) = Measure.pi fun _ : QL.InertMiddleCoordinates N 0 => m := by
  have h := (measurePreserving_piCongrLeft (fun _ : Tri N => m) (eYM N)).symm
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Tri N => A) (eYM N)).symm = fun b (q : QL.InertMiddleCoordinates N 0) => b (eYM N q) := by
    funext b q
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← e]; exact h.map_eq

lemma μY_eq (g : GlobalChoices k) (N : ℕ) :
    μY g N 0 = (Measure.pi fun _ : QL.InertMiddleCoordinates N 0 => g.μm).map (fun a => (a, fun _ => (0 : RamanujanSelberg.Ad k))) := by
  unfold μY
  rw [Measure.pi_of_empty _ (fun _ => (0 : RamanujanSelberg.Ad k)), Measure.prod_dirac]

end ArtinGaloisProofs.OrbitalDecomposition
