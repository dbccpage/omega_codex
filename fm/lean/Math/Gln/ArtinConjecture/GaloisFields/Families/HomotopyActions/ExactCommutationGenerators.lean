import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.ExactCommutation
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.PositiveMonoid
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperatorsLargeLevel
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHeckeCommutation
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetLeftReps
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

section dg
variable {w : RamanujanSelberg.Pl D.K}

theorem diagonalUnit_ext {e e' : Fin D.N → w.adicCompletion D.K} {he : ∀ i, e i ≠ 0} {he' : ∀ i, e' i ≠ 0} (h : ∀ i, e i = e' i) :
    dg e he = dg e' he' := Units.ext (by rw [diagonalUnit_val_eq_diagonal, diagonalUnit_val_eq_diagonal, funext h])

theorem diagonalUnit_mul₆ {e e' e'' : Fin D.N → w.adicCompletion D.K} {he : ∀ i, e i ≠ 0} {he' : ∀ i, e' i ≠ 0}
    {he'' : ∀ i, e'' i ≠ 0} (h : ∀ i, e i * e' i = e'' i) : dg e he * dg e' he' = dg e'' he'' := by
  apply Units.ext
  rw [Units.val_mul, diagonalUnit_val_eq_diagonal, diagonalUnit_val_eq_diagonal, diagonalUnit_val_eq_diagonal, Matrix.diagonal_mul_diagonal, funext h]

theorem dg_const_mul_comm (z : w.adicCompletion D.K) (hz : ∀ _ : Fin D.N, z ≠ 0) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    dg (fun _ => z) hz * g = g * dg (fun _ => z) hz := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, diagonalUnit_val_eq_diagonal]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem DC_dg_of_rev {e e' : Fin D.N → w.adicCompletion D.K} {he : ∀ i, e i ≠ 0} {he' : ∀ i, e' i ≠ 0}
    (h : ∀ i, e i.rev = e' i) : InDoubleCoset₂ (IntegralGeneralLinear₄ w D.N) (dg e he) (dg e' he') := by
  let M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) := Matrix.of fun i j => if i.rev = j then 1 else 0
  have hM : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev] <;> simp +contextual [M, Matrix.one_apply, eq_comm]
  let P : GL (Fin D.N) (w.adicCompletion D.K) := ⟨M, M, hM, hM⟩
  have hP : P ∈ IntegralGeneralLinear₄ w D.N := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    · show M i j ∈ _
      simp only [M, Matrix.of_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  refine ⟨P, hP, P, hP, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, diagonalUnit_val_eq_diagonal, diagonalUnit_val_eq_diagonal]
  show Matrix.diagonal e' = M * Matrix.diagonal e * M
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev] <;>
    simp +contextual [M, Matrix.mul_diagonal, Matrix.diagonal_apply, eq_comm, h]

end dg

section targets
variable {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}
  {ψT : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))}
  {ψI : PlaceOutsideLevel D n → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))}
  (hT : ∀ w i, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) (ψT w i))
  (hI : ∀ w, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (ψI w))

include hT in
theorem ev_top (w : PlaceOutsideLevel D n) (i : Fin D.N) {π : w.1.adicCompletion D.K} (hπ : IsUnif π)
    (he : ∀ j : Fin D.N, (if j.val < i.val + 1 then π else 1) ≠ 0) : IsLocalDoubleCosetOperator w.1 (dg _ he) (ψT w i) :=
  ev_of_isDoubleCosetOperatorOnReps w.2 _ fun t ht => hT w i π hπ t ht

include hI in
theorem ev_inv (w : PlaceOutsideLevel D n) {π : w.1.adicCompletion D.K} (hπ : IsUnif π) (he : ∀ _ : Fin D.N, π⁻¹ ≠ 0) :
    IsLocalDoubleCosetOperator w.1 (dg (fun _ => π⁻¹) he) (ψI w) :=
  ev_of_isDoubleCosetOperatorOnReps w.2 _ fun t ht => hI w π hπ t ht

def galoisMovePlace {γ : AbsGaloisRat} (hγ : GalK D γ) (w : PlaceOutsideLevel D n) : PlaceOutsideLevel D n := ⟨mvF (D := D) γ w.1, fun h => w.2 ((mv_In hγ w.1 _).1 h)⟩

theorem sig_triv {γ : AbsGaloisRat} (ht : FixesBaseFieldPointwise (B := B) γ) {w w' : RamanujanSelberg.Pl D.K} (e : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)
    {u : Fin D.N → w.adicCompletion D.K} {u' : Fin D.N → w'.adicCompletion D.K} {hu : ∀ i, u i ≠ 0} {hu' : ∀ i, u' i ≠ 0}
    (h : ∀ i, e (u i) = u' i) : sig e γ (dg u hu) = dg u' hu' := by
  apply Units.ext
  rw [sig, if_pos ht, diagonalUnit_val_eq_diagonal]
  show (Matrix.diagonal u).map e = _
  rw [Matrix.diagonal_map (map_zero e), funext h]

theorem sig_flip {γ : AbsGaloisRat} (ht : ¬ FixesBaseFieldPointwise (B := B) γ) {w w' : RamanujanSelberg.Pl D.K} (e : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)
    {u : Fin D.N → w.adicCompletion D.K} {u' : Fin D.N → w'.adicCompletion D.K} {hu : ∀ i, u i ≠ 0} {hu' : ∀ i, u' i ≠ 0}
    (h : ∀ i, (e (u i))⁻¹ = u' i) : sig e γ (dg u hu) = dg u' hu' := by
  apply Units.ext
  rw [sig, if_neg ht, diagonalUnit_val_eq_diagonal, MonoidHom.comp_apply]
  show Matrix.transpose ((Matrix.GeneralLinearGroup.map e.toRingHom (dg u hu))⁻¹).val = _
  rw [← map_inv]
  show ((Matrix.diagonal fun i => (u i)⁻¹).map e).transpose = _
  rw [Matrix.diagonal_map (map_zero e), Matrix.diagonal_transpose]
  exact congrArg Matrix.diagonal (funext fun i => (map_inv₀ e _).trans (h i))

variable {γ : AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹}
  {φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}

include hT in
theorem top_triv (hG : GalGood hγ φ) (ht : FixesBaseFieldPointwise (B := B) γ) (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    cochainMapOfHom D (ψT w i) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ = galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (ψT (galoisMovePlace hγ w) i) := by
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w.1
  have h0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < i.val + 1 then π else 1) ≠ 0 := fun j => by split_ifs <;> simp [h0]
  refine cochains_comm (gal_comm hG (ev_top hT w i hπ he) fun e => ?_)
  have he' : ∀ j : Fin D.N, (if j.val < i.val + 1 then e π else 1) ≠ 0 := fun j => by split_ifs <;> simp [h0]
  rw [sig_triv ht e (hu' := he') fun j => by split_ifs <;> simp]
  exact ev_top hT (galoisMovePlace hγ w) i (unif_map e hπ) he'

include hI in
theorem inv_triv (hG : GalGood hγ φ) (ht : FixesBaseFieldPointwise (B := B) γ) (w : PlaceOutsideLevel D n) :
    cochainMapOfHom D (ψI w) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ = galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (ψI (galoisMovePlace hγ w)) := by
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w.1
  have h0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  refine cochains_comm (gal_comm hG (ev_inv hI w hπ fun _ => inv_ne_zero h0) fun e => ?_)
  rw [sig_triv ht e (hu' := fun _ => inv_ne_zero (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (unif_map e hπ))) fun j => map_inv₀ e π]
  exact ev_inv hI (galoisMovePlace hγ w) (unif_map e hπ) _

include hT hI in
theorem inv_flip (hG : GalGood hγ φ) (ht : ¬ FixesBaseFieldPointwise (B := B) γ) (w : PlaceOutsideLevel D n) (i : Fin D.N) (hi : i.val + 1 = D.N) :
    cochainMapOfHom D (ψI w) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ = galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (ψT (galoisMovePlace hγ w) i) := by
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w.1
  have h0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  refine cochains_comm (gal_comm hG (ev_inv hI w hπ fun _ => inv_ne_zero h0) fun e => ?_)
  have he' : ∀ j : Fin D.N, (if j.val < i.val + 1 then e π else 1) ≠ 0 := fun j => by split_ifs <;> simp [h0]
  rw [sig_flip ht e (hu' := he') fun j => by rw [map_inv₀, inv_inv, if_pos (by have := j.isLt; omega)]]
  exact ev_top hT (galoisMovePlace hγ w) i (unif_map e hπ) he'

include hT hI in
theorem top_flip_last (hG : GalGood hγ φ) (ht : ¬ FixesBaseFieldPointwise (B := B) γ) (w : PlaceOutsideLevel D n) (i : Fin D.N) (hi : i.val + 1 = D.N) :
    cochainMapOfHom D (ψT w i) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ = galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (ψI (galoisMovePlace hγ w)) := by
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w.1
  have h0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < i.val + 1 then π else 1) ≠ 0 := fun j => by split_ifs <;> simp [h0]
  refine cochains_comm (gal_comm hG (ev_top hT w i hπ he) fun e => ?_)
  rw [sig_flip ht e (hu' := fun _ => inv_ne_zero (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (unif_map e hπ)))
    fun j => by rw [if_pos (by have := j.isLt; omega)]]
  exact ev_inv hI (galoisMovePlace hγ w) (unif_map e hπ) _

include hT hI in
theorem top_flip (hG : GalGood hγ φ) (ht : ¬ FixesBaseFieldPointwise (B := B) γ) (w : PlaceOutsideLevel D n) (i k : Fin D.N) (hk : i.val + k.val + 2 = D.N) :
    cochainMapOfHom D (ψT w i) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ =
      galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (ψT (galoisMovePlace hγ w) k ≫ ψI (galoisMovePlace hγ w)) := by
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w.1
  have h0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < i.val + 1 then π else 1) ≠ 0 := fun j => by split_ifs <;> simp [h0]
  refine cochains_comm (gal_comm hG (ev_top hT w i hπ he) fun e => ?_)
  have h1 : e π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (unif_map e hπ)
  have hek : ∀ j : Fin D.N, (if j.val < k.val + 1 then e π else 1) ≠ 0 := fun j => by split_ifs <;> simp [h1]
  have hm : ∀ j : Fin D.N, (if j.val < k.val + 1 then 1 else (e π)⁻¹) ≠ 0 := fun j => by split_ifs <;> simp [h1]
  have hf : ∀ j : Fin D.N, (if j.val < i.val + 1 then (e π)⁻¹ else 1) ≠ 0 := fun j => by split_ifs <;> simp [h1]
  rw [sig_flip ht e (hu' := hf) fun j => by split_ifs <;> simp]
  have hc := ev_central (galoisMovePlace hγ w).2 (dg_const_mul_comm _ fun _ => inv_ne_zero h1)
    (ev_top hT (galoisMovePlace hγ w) k (unif_map e hπ) hek) (ev_inv hI (galoisMovePlace hγ w) (unif_map e hπ) fun _ => inv_ne_zero h1)
  have hd : dg (fun _ : Fin D.N => (e π)⁻¹) (fun _ => inv_ne_zero h1) * dg _ hek = dg _ hm :=
    diagonalUnit_mul₆ fun j => by split_ifs <;> simp [h1]
  erw [hd] at hc
  refine ev_conj_eq hc (DC_dg_of_rev fun j => ?_)
  have := j.isLt
  simp only [Fin.val_rev]
  split_ifs <;> first | rfl | omega

end targets
end ArtinGaloisProofs.GaloisHeckeCommutation
