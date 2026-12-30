import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NormalisedLeviOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PartialUOperatorExistence
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation
open NumberField IsDedekindDomain
section exist
variable {B : Base} {D : Datum B}

def partialOperatorDiagonal (w : RamanujanSelberg.Pl D.K) (i : ℕ) (π : w.adicCompletion D.K) : Fin D.N → w.adicCompletion D.K :=
  fun j => if j.val < i then (if Str D w then π else π⁻¹) else 1

lemma partialOperatorDiagonal_ne_zero {w : RamanujanSelberg.Pl D.K} {i : ℕ} {π : w.adicCompletion D.K} (hπ : π ≠ 0) (j : Fin D.N) : partialOperatorDiagonal w i π j ≠ 0 := by
  unfold partialOperatorDiagonal; split_ifs <;> simp [hπ]

lemma blockDet_conj_partialOperatorDiagonal {w : RamanujanSelberg.Pl D.K} {i : ℕ} {π : w.adicCompletion D.K} (hπ : π ≠ 0) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (partialOperatorDiagonal w i π)) t) (u : FiniteAdelicGL₁₁ D) (w' : RamanujanSelberg.Pl D.K) (k : ℕ) :
    lowerBlockDet D k (atW D w' (t * u * t⁻¹)) = lowerBlockDet D k (atW D w' u) := by
  rw [map_mul, map_mul, map_inv]
  by_cases hw : w' = w
  · subst hw; exact blockDet_conj_diagonal k _ _ _ (partialOperatorDiagonal_ne_zero hπ) ht.1
  · rw [ht.2 w' hw]; simp

lemma isPartialUniformiserDiagonal_pPart {w : RamanujanSelberg.Pl D.K} (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) {i : ℕ} {π : w.adicCompletion D.K} {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (partialOperatorDiagonal w i π)) t) : IsPartialUniformiserDiagonal ⟨w, hp⟩ i π (pPart D t) := by
  refine ⟨fun w' hw' => ?_, ht.1⟩
  have : w'.1 ≠ w := fun h => hw' (Subtype.ext h)
  exact ht.2 _ this

lemma isPartialUniformiserDiagonal_unique {w : PlP D} {i : ℕ} {π : w.1.adicCompletion D.K} {g g' : PadicGeneralLinearProduct D} (hg : IsPartialUniformiserDiagonal w i π g)
    (hg' : IsPartialUniformiserDiagonal w i π g') : g = g' := by
  funext w'
  by_cases h : w' = w
  · subst h; exact Units.ext (hg.2.trans hg'.2.symm)
  · rw [hg.1 w' h, hg'.1 w' h]

theorem comm_normalisedDiagonalAction_partialOperatorDiagonal (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (htw : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
    (w : RamanujanSelberg.Pl D.K) (i : ℕ) (π : w.adicCompletion D.K) (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (partialOperatorDiagonal w i π)) t) :
    Comm D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t (normalisedDiagonalAction D c W0 n 𝔞 w i π) := by
  intro u hu v
  have hρ : ∀ u', coefficientModuleRep D c W0 n 𝔞 cc u' = twAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
      (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1) u' := by
    intro u'; unfold coefficientModuleRep twRep; rw [dif_pos ⟨htw.2.1, htw.2.2⟩]; rfl
  rw [hρ, hρ]
  unfold normalisedDiagonalAction
  split_ifs with hp
  swap
  · simp
  have hε : inverseNebentypus D c n 𝔞 (t * u * t⁻¹) = inverseNebentypus D c n 𝔞 u :=
    inverseNebentypus_congr c n 𝔞 _ _ (blockDet_conj_partialOperatorDiagonal hπ ht u)
  have hz : Classical.epsilon (IsPartialUniformiserDiagonal ⟨w, hp⟩ i π) = pPart D t :=
    isPartialUniformiserDiagonal_unique (Classical.epsilon_spec ⟨_, isPartialUniformiserDiagonal_pPart hp ht⟩) (isPartialUniformiserDiagonal_pPart hp ht)
  exact comm_abs _ _ (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1) u ⟨_, hu⟩ _ _ htw.1 hε
    (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact pPart_conj _ _) v

lemma unif_ne {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hπ : IsUnif π) : π ≠ 0 := by
  intro h
  unfold IsUnif at hπ
  rw [h] at hπ
  simp only [map_zero] at hπ
  exact WithZero.exp_ne_zero hπ.symm

theorem exists_isPartialUpOperator (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (hop : OpHyp D c W0 n 𝔞 cc)
    (w : RamanujanSelberg.Pl D.K) (i : ℕ) (π : w.adicCompletion D.K) (hπ : IsUnif π) :
    ∃ ψ, IsPartialUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i π (normalisedDiagonalAction D c W0 n 𝔞 w i π) ψ := by
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (partialOperatorDiagonal w i π)) t
  · refine ⟨doubleCosetOperatorBy D _ _ ht.choose (normalisedDiagonalAction D c W0 n 𝔞 w i π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := locAt_unique ht' ht.choose_spec
    rw [e]
    exact isDoubleCosetOperatorOnReps_dop (comm_normalisedDiagonalAction_partialOperatorDiagonal c W0 n 𝔞 cc hop.2.2 w i π (unif_ne hπ) _ ht.choose_spec)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

end exist
end ArtinGaloisProofs.PartialUOperatorExistence
