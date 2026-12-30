import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix MvPolynomial

section
variable {A : Type} [CommRing A] {g : ℕ}

theorem sz_mu_add_left (y z w : Fin g ⊕ Fin g → A) : mu (y + z) w = mu y w + mu z w := by
  unfold mu; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

theorem sz_mu_add_right (y z w : Fin g ⊕ Fin g → A) : mu w (y + z) = mu w y + mu w z := by
  unfold mu; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

theorem sz_mu_smul_left (c : A) (y w : Fin g ⊕ Fin g → A) : mu (c • y) w = c * mu y w := by
  unfold mu; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem sz_mu_smul_right (c : A) (y w : Fin g ⊕ Fin g → A) : mu w (c • y) = c * mu w y := by
  unfold mu; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem sz_mu_neg_right (y w : Fin g ⊕ Fin g → A) : mu w (-y) = - mu w y := by
  rw [← neg_one_smul A y, sz_mu_smul_right]; ring

theorem sz_mu_sub_right (y z w : Fin g ⊕ Fin g → A) : mu w (y - z) = mu w y - mu w z := by
  rw [sub_eq_add_neg, sz_mu_add_right, sz_mu_neg_right]; ring

theorem sz_mu_self (y : Fin g ⊕ Fin g → A) : mu y y = 0 := by
  unfold mu; exact Finset.sum_eq_zero fun i _ => by ring

theorem sz_mu_comm (y z : Fin g ⊕ Fin g → A) : mu y z = - mu z y := by
  unfold mu; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring

theorem sz_mu_map {B : Type} [CommRing B] (φ : A →+* B) (y z : Fin g ⊕ Fin g → A) :
    φ (mu y z) = mu (φ ∘ y) (φ ∘ z) := by
  simp [mu, map_sum, map_sub, map_mul]

theorem sz_J_mulVec (v : Fin g ⊕ Fin g → A) :
    J (Fin g) A *ᵥ v = Sum.elim (fun i => -v (.inr i)) (fun i => v (.inl i)) := by
  rw [J, fromBlocks_mulVec]; funext i; cases i <;> simp [neg_mulVec]

theorem sz_mu_single_left (o : Fin g) (y : Fin g ⊕ Fin g → A) : mu (Pi.single (.inl o) 1) y = y (.inr o) := by
  simp [mu, Pi.single_apply]
end

section
variable {F : Type} [Field F] {g : ℕ}

theorem sz_dot (v y : Fin g ⊕ Fin g → F) : (J (Fin g) F *ᵥ v) ⬝ᵥ y = mu v y := by
  simp only [sz_J_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mu,
    Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]; ring

theorem infinitesimalTransvection_mulVec_eq_mu_smul (v y : Fin g ⊕ Fin g → F) : tv v *ᵥ y = mu v y • v := by
  funext i; rw [tv, vecMulVec_mulVec, sz_dot]; simp [mul_comm]

theorem sz_T_mulVec (c : F) (v y : Fin g ⊕ Fin g → F) : (1 + c • tv v) *ᵥ y = y + (c * mu v y) • v := by
  rw [add_mulVec, one_mulVec, smul_mulVec, infinitesimalTransvection_mulVec_eq_mu_smul, smul_smul]
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
