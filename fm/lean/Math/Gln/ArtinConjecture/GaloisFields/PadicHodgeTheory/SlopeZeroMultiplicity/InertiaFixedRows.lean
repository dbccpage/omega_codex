import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.UnitRootRows
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part02
set_option autoImplicit false
set_option maxHeartbeats 800000
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SlopeZeroCount
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem coe_fT_pow (i : ℕ) : ⇑(fT (p := p) ^ i) = (⇑fT)^[i] := AlgHom.coe_pow _ _

theorem alg_F0 {a b : ℕ} (Y : Matrix (Fin a) (Fin b) (Qp p)) (i : Fin a) (j : Fin b) :
    (Y.map (algebraMap (Qp p) (TT p))) i j ∈ F0 p := F0_alg _

theorem alg_fix {a b : ℕ} (F : TT p →ₐ[Qp p] TT p) (Y : Matrix (Fin a) (Fin b) (Qp p)) :
    (Y.map (algebraMap (Qp p) (TT p))).map F = Y.map (algebraMap (Qp p) (TT p)) := by
  ext k l; exact F.commutes _

theorem x_fix (hFS : ArtinGalois.AutomorphyLiftingGlobalData.FrobeniusPeriodicElements₂) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ρ : LRep p n} {ρu : LRep p m}
    (f : ℕ) (f0 : 0 < f)
    (P : GL (Fin n) (TT p)) (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val) (hP0 : ∀ i j, P⁻¹.val i j ∈ F0 p)
    (R : Matrix (Fin n) (Fin n) (Qp p)) (hPf : P.val.map (⇑fT)^[f] = P.val * R.map (algebraMap (Qp p) (TT p)))
    (U : GL (Fin m) (TT p)) (hU : ∀ g ∈ H, acT sT ρu g U.val = U.val) (hU0 : ∀ i j, U.val i j ∈ F0 p)
    (A : Matrix (Fin m) (Fin m) (Qp p)) (hUf : U.val.map (⇑fT)^[f] = U.val * A.map (algebraMap (Qp p) (TT p)))
    (Y : Matrix (Fin m) (Fin n) (Qp p)) (hY : A * Y = Y * R) (hu : ∀ g ∈ H, Deg g 0 0 → ρu g = 1) :
    ∀ g ∈ H, Deg g 0 0 → (U.val * Y.map (algebraMap (Qp p) (TT p)) * P⁻¹.val) * (ρ g).val.map (algebraMap (Qp p) (TT p)) =
      U.val * Y.map (algebraMap (Qp p) (TT p)) * P⁻¹.val := by
  set Y' := Y.map (algebraMap (Qp p) (TT p)) with hY'
  set X := U.val * Y' * P⁻¹.val with hX
  have hc : ∀ i, ∀ g x, sT g ((fT ^ i : TT p →ₐ[Qp p] TT p) x) = (fT ^ i : TT p →ₐ[Qp p] TT p) (sT g x) :=
    fun i g x => by rw [coe_fT_pow]; exact sT_fTi g i x
  have hfix : X.map (⇑fT)^[f] = X := by
    rw [← coe_fT_pow] at hPf hUf ⊢
    set F := (fT ^ f : TT p →ₐ[Qp p] TT p)
    have e1 : (R.map (algebraMap (Qp p) (TT p))) * P⁻¹.val.map F = P⁻¹.val := by
      have e2 : P⁻¹.val * P.val.map F = R.map (algebraMap (Qp p) (TT p)) := by
        rw [hPf, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [← e2, Matrix.mul_assoc, show P.val.map F * P⁻¹.val.map F = 1 from map_mul_inv F.toRingHom P, Matrix.mul_one]
    have e3 : A.map (algebraMap (Qp p) (TT p)) * Y' = Y' * R.map (algebraMap (Qp p) (TT p)) := by
      rw [hY', ← Matrix.map_mul, ← Matrix.map_mul, hY]
    rw [hX, Matrix.map_mul, Matrix.map_mul, hUf, alg_fix, Matrix.mul_assoc U.val, e3, Matrix.mul_assoc,
      Matrix.mul_assoc, e1, ← Matrix.mul_assoc]
  have hit : ∀ i k l, (X.map (⇑fT)^[i]) k l ∈ F0 p := fun i k l => by
    rw [← coe_fT_pow, hX, Matrix.map_mul, Matrix.map_mul, alg_fix]
    exact matrix_mul_entry_mem _ (matrix_mul_entry_mem _ (per_map_F0 hH _ (hc i) U hU hU0) (alg_F0 Y)) (inv_map_F0 hH _ (hc i) P hP hP0) k l
  intro g hg hd
  have hs : X.map (sT g) = X := by
    ext k l
    rw [Matrix.map_apply]
    exact hFS p f (X k l) f0 (by have := congrFun (congrFun hfix k) l; rwa [Matrix.map_apply] at this)
      (fun i => by have := hit i k l; rwa [Matrix.map_apply] at this) g hd
  have hσ : X.map (sT g) = X * (ρ g).val.map (algebraMap (Qp p) (TT p)) := by
    rw [hX, Matrix.map_mul, Matrix.map_mul, per_act U hU hg, inv_act P hP hg, alg_fix, hu g hg hd, inv_one,
      Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    simp only [hY', Matrix.mul_assoc]
  rw [← hσ, hs]

end ArtinGaloisProofs.SlopeZeroCount
