import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.Statement
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.EtaSmallPlaces
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SmallPlaceUnits
open PadicHodge

theorem m11 {R : Type} [NonUnitalNonAssocSemiring R] (A B : Matrix (Fin 1) (Fin 1) R) :
    (A * B) 0 0 = A 0 0 * B 0 0 := by simp [Matrix.mul_apply]

theorem fin_one_matrix_ext {R : Type} {A B : Matrix (Fin 1) (Fin 1) R} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

variable {p : ℕ} [Fact p.Prime]

theorem monodromy_leibniz₂ (b d : Bst p) : (BstMonodromy : Bst p →ₗ[ℤ_[p]] Bst p) (b * d) = BstMonodromy b * d + b * BstMonodromy d := by
  simp [BstMonodromy, Polynomial.derivative_mul]; ring

theorem monodromy_baseChange_leibniz₃ (x y : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (x * y) = BstMonodromy.baseChange (Qp p) x * y + x * BstMonodromy.baseChange (Qp p) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [add_mul, map_add, hs, ht]; ring
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [mul_add, map_add, hs, ht]; ring
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]
      rw [← TensorProduct.tmul_add, monodromy_leibniz₂]

theorem act_apply_rank_one {σ : Γ p → Bst p →ₐ[ℤ_[p]] Bst p} (ρ : LRep p 1) (g : Γ p)
    (W : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bst p)) :
    act σ ρ g W 0 0 = algebraMap (Qp p) _ ((ρ g).val 0 0) * algClosureTensorMap (σ g) (W 0 0) := by
  simp [act, m11, Matrix.map_apply]

theorem iterate_frobenius_mul₂ (a : ℕ) (x y : Qp p ⊗[ℤ_[p]] Bst p) :
    (algClosureTensorMap (φS (p := p)))^[a] (x * y) = (algClosureTensorMap φS)^[a] x * (algClosureTensorMap φS)^[a] y := by
  rw [← AlgHom.coe_pow]; exact map_mul _ _ _

theorem wd_mul {H : Subgroup (Γ p)} {ρ1 ρ2 ρ3 : LRep p 1} {r1 r2 : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)}
    {N : Matrix (Fin 1) (Fin 1) (Qp p)} (h1 : IsWeilDeligneRepOf H ρ1 r1 N) (h2 : IsWeilDeligneRepOf H ρ2 r2 0) (h3 : IsRepL H ρ3)
    (e : ∀ g ∈ H, (ρ3 g).val 0 0 = (ρ1 g).val 0 0 * (ρ2 g).val 0 0) :
    IsWeilDeligneRepOf H ρ3 (fun g => r1 g * r2 g) N := by
  obtain ⟨-, U1, W1, o1, l1, i1, n1, f1⟩ := h1
  obtain ⟨-, U2, W2, o2, l2, i2, n2, f2⟩ := h2
  refine ⟨h3, U1 ⊓ U2, W1 * W2, o1.inter o2, inf_le_left.trans l1, fun g hg => ?_, ?_, fun g hg a b d => ?_⟩
  · have a1 := congrArg (· 0 0) (i1 g hg.1)
    have a2 := congrArg (· 0 0) (i2 g hg.2)
    simp only [act_apply_rank_one] at a1 a2
    apply fin_one_matrix_ext
    rw [act_apply_rank_one, Units.val_mul, m11, e g (l1 hg.1), map_mul, map_mul]
    calc _ = (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) ((ρ1 g).val 0 0) * algClosureTensorMap (σS g) (W1.val 0 0)) *
          (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) ((ρ2 g).val 0 0) * algClosureTensorMap (σS g) (W2.val 0 0)) := by ring
      _ = _ := by rw [a1, a2]
  · have a1 := congrArg (· 0 0) n1
    have a2 := congrArg (· 0 0) n2
    simp only [Matrix.map_apply, m11, Matrix.map_zero, map_zero, Matrix.zero_apply, mul_zero] at a1 a2
    apply fin_one_matrix_ext
    simp only [Matrix.map_apply, Units.val_mul, m11]
    rw [monodromy_baseChange_leibniz₃, a1, a2]; ring
  · have a1 := congrArg (· 0 0) (f1 g hg a b d)
    have a2 := congrArg (· 0 0) (f2 g hg a b d)
    simp only [Matrix.map_apply, m11, act_apply_rank_one] at a1 a2
    apply fin_one_matrix_ext
    simp only [Matrix.map_apply, m11, act_apply_rank_one, Units.val_mul]
    rw [e g hg, map_mul, map_mul, mul_mul_mul_comm, iterate_frobenius_mul₂, a1, a2, iterate_frobenius_mul₂, map_mul]; ring

end ArtinGaloisProofs.SmallPlaceUnits
