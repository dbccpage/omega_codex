import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.PeriodMatrixFiltration
set_option autoImplicit false
set_option maxHeartbeats 800000
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SlopeZeroCount
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

abbrev fT : TT p →ₐ[Qp p] TT p := algClosureTensorMap φT

theorem galoisAction_frobenius_comm (g : Γ p) (x : TT p) : sT g (fT x) = fT (sT g x) := tmap_tmap_eq_of_comm_sq (fun y => σT_φ g y) x

theorem sT_fTi (g : Γ p) (i : ℕ) (x : TT p) : sT g ((⇑fT)^[i] x) = (⇑fT)^[i] (sT g x) := Function.Semiconj.iterate_right (f := sT g) (fun y => galoisAction_frobenius_comm g y) i x

theorem left_inv_eq {R : Type} [CommRing R] {k : ℕ} {A B C : Matrix (Fin k) (Fin k) R} (h1 : B * A = 1) (h2 : A * C = 1) :
    B = C := by
  calc B = B * (A * C) := by rw [h2, Matrix.mul_one]
    _ = C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem per_act {H : Subgroup (Γ p)} {ρ : LRep p n} (P : GL (Fin n) (TT p))
    (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val) {g : Γ p} (hg : g ∈ H) :
    P.val.map (sT g) = (ρ g)⁻¹.val.map (algebraMap (Qp p) (TT p)) * P.val := by
  have := hP g hg
  rw [acT] at this
  have e := map_inv_mul (algebraMap (Qp p) (TT p)) (ρ g)
  calc P.val.map (sT g) = ((ρ g)⁻¹.val.map (algebraMap (Qp p) (TT p)) * (ρ g).val.map (algebraMap (Qp p) (TT p))) *
        P.val.map (sT g) := by rw [e, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, this]

theorem inv_act {H : Subgroup (Γ p)} {ρ : LRep p n} (P : GL (Fin n) (TT p))
    (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val) {g : Γ p} (hg : g ∈ H) :
    P⁻¹.val.map (sT g) = P⁻¹.val * (ρ g).val.map (algebraMap (Qp p) (TT p)) := by
  refine left_inv_eq (A := P.val.map (sT g)) (map_inv_mul (sT g).toRingHom P) ?_
  rw [per_act P hP hg, Matrix.mul_assoc, ← Matrix.mul_assoc P.val, Units.mul_inv, Matrix.one_mul,
    map_inv_mul]

theorem matrix_mul_entry_mem {R : Type} [CommRing R] (S : Subring R) {a b c : ℕ} {A : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin c) R} (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (i : Fin a) (j : Fin c) :
    (A * B) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

variable {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (F : TT p →ₐ[Qp p] TT p)
  (hF : ∀ g x, sT g (F x) = F (sT g x))
include hH hF

theorem inv_map_F0 {ρ : LRep p n} (P : GL (Fin n) (TT p)) (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val)
    (h0 : ∀ i j, P⁻¹.val i j ∈ F0 p) (i j : Fin n) : (P⁻¹.val.map F) i j ∈ F0 p := by
  set D := P⁻¹.val.map F * P.val with hD
  have hinv : ∀ g ∈ H, D.map (sT g) = D := fun g hg => by
    have e1 : (P⁻¹.val.map F).map (sT g) = (P⁻¹.val.map (sT g)).map F := by
      ext k l; exact hF g _
    rw [hD, Matrix.map_mul, e1, inv_act P hP hg, per_act P hP hg, Matrix.map_mul]
    have e2 : ((ρ g).val.map (algebraMap (Qp p) (TT p))).map F = (ρ g).val.map (algebraMap (Qp p) (TT p)) := by
      ext k l; exact F.commutes _
    rw [e2, Matrix.mul_assoc, ← Matrix.mul_assoc ((ρ g).val.map _), ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have hDF : ∀ k l, D k l ∈ F0 p := fun k l => F0_inv hH fun g hg => by
    have := congrFun (congrFun (hinv g hg) k) l
    rwa [Matrix.map_apply] at this
  have e : P⁻¹.val.map F = D * P⁻¹.val := by
    rw [hD, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e]
  exact mat_mem _ hDF h0 i j

theorem per_map_F0 {ρ : LRep p n} (P : GL (Fin n) (TT p)) (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val)
    (h0 : ∀ i j, P.val i j ∈ F0 p) (i j : Fin n) : (P.val.map F) i j ∈ F0 p := by
  set C := P⁻¹.val * P.val.map F with hC
  have hinv : ∀ g ∈ H, C.map (sT g) = C := fun g hg => by
    have e1 : (P.val.map F).map (sT g) = (P.val.map (sT g)).map F := by
      ext k l; exact hF g _
    rw [hC, Matrix.map_mul, e1, inv_act P hP hg, per_act P hP hg, Matrix.map_mul]
    have e2 : ((ρ g)⁻¹.val.map (algebraMap (Qp p) (TT p))).map F = (ρ g)⁻¹.val.map (algebraMap (Qp p) (TT p)) := by
      ext k l; exact F.commutes _
    rw [e2, Matrix.mul_assoc, ← Matrix.mul_assoc ((ρ g).val.map _), ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have hCF : ∀ k l, C k l ∈ F0 p := fun k l => F0_inv hH fun g hg => by
    have := congrFun (congrFun (hinv g hg) k) l
    rwa [Matrix.map_apply] at this
  have e : P.val.map F = P.val * C := by
    rw [hC, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [e]
  exact mat_mem _ h0 hCF i j

end ArtinGaloisProofs.SlopeZeroCount
