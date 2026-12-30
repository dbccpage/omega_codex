import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WedgeAndStokes
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.PointwiseHomotopyCap
open ArtinGalois.StokesWedgeAlexanderWhitney

variable {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

def phi (p r : ℕ) : Fin r ⊕ Fin p ≃ Fin p ⊕ Fin r :=
  finSumFinEquiv.trans ((finCongr (Nat.add_comm r p)).trans finSumFinEquiv.symm)

def rho (p r : ℕ) : Equiv.Perm (Fin r ⊕ Fin p) := (Equiv.sumComm (Fin r) (Fin p)).trans (phi p r).symm

def sg (p r : ℕ) : ℤˣ := Equiv.Perm.sign (rho p r)

def Phi (p r : ℕ) : Equiv.Perm (Fin p ⊕ Fin r) ≃ Equiv.Perm (Fin r ⊕ Fin p) where
  toFun τ := (Equiv.sumComm (Fin r) (Fin p)).trans (τ.trans (phi p r).symm)
  invFun τ := (Equiv.sumComm (Fin r) (Fin p)).symm.trans (τ.trans (phi p r))
  left_inv τ := by ext x; simp
  right_inv τ := by ext x; simp

theorem sign_Phi (p r : ℕ) (τ : Equiv.Perm (Fin p ⊕ Fin r)) :
    Equiv.Perm.sign (Phi p r τ) = sg p r * Equiv.Perm.sign τ := by
  have : Phi p r τ = rho p r * ((Equiv.sumComm (Fin r) (Fin p)).symm.permCongr τ) := by
    ext x; simp [Phi, rho, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  rw [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, sg]

theorem Phi_apply (p r : ℕ) (τ : Equiv.Perm (Fin p ⊕ Fin r)) (x : Fin r ⊕ Fin p) :
    Phi p r τ x = (phi p r).symm (τ x.swap) := rfl

theorem cast_phi (p r : ℕ) (z : Fin p ⊕ Fin r) :
    Fin.cast (Nat.add_comm r p) (finSumFinEquiv ((phi p r).symm z)) = finSumFinEquiv z := by
  simp [phi]

theorem gw_flip_eq_sign_smul (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (α : E [⋀^Fin p]→L[ℝ] V) (γ : E [⋀^Fin r]→L[ℝ] W)
    (w : Fin (p + r) → E) :
    gw B.flip γ α (fun i => w (Fin.cast (Nat.add_comm r p) i)) = ((sg p r : ℤ) : ℝ) • gw B α γ w := by
  unfold gw
  rw [smul_comm ((sg p r : ℤ) : ℝ), Nat.mul_comm r.factorial]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Phi p r).symm _ _ (fun τ' => ?_)
  obtain ⟨τ, rfl⟩ := (Phi p r).surjective τ'
  rw [Equiv.symm_apply_apply, sign_Phi, Units.val_mul, Int.cast_mul, mul_smul, ContinuousLinearMap.flip_apply]
  simp only [Phi_apply, Sum.swap_inl, Sum.swap_inr, cast_phi]

theorem gw_flip_eq_sign_smul_of_eq_cast (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (α : E [⋀^Fin p]→L[ℝ] V) (γ : E [⋀^Fin r]→L[ℝ] W)
    (w : Fin (p + r) → E) (w' : Fin (r + p) → E) (hw : ∀ i, w' i = w (Fin.cast (Nat.add_comm r p) i)) :
    gw B.flip γ α w' = ((sg p r : ℤ) : ℝ) • gw B α γ w := by
  obtain rfl : w' = fun i => w (Fin.cast (Nat.add_comm r p) i) := funext hw
  exact gw_flip_eq_sign_smul B α γ w

theorem int_cast {n m : ℕ} (h : n = m) (y : Fin (n + 1) → E) (y' : Fin (m + 1) → E)
    (hy : ∀ i, y' i = y (Fin.cast (by omega) i)) (G : E → F) :
    ∫ t in ArtinGalois.Z.Setup.simp m, G (associatedPoint y' t) = ∫ t in ArtinGalois.Z.Setup.simp n, G (associatedPoint y t) := by
  subst h
  have : y' = y := funext fun i => (hy i).trans (congrArg y (Fin.ext rfl))
  subst this
  rfl

theorem wedgeSimplexIntegral_swap (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (α : E → E [⋀^Fin p]→L[ℝ] V) (γ : E → E [⋀^Fin r]→L[ℝ] W)
    (y : Fin (p + r + 1) → E) (y' : Fin (r + p + 1) → E) (hy : ∀ i, y' i = y (Fin.cast (by omega) i)) :
    wedgeSimplexIntegral B.flip γ α y' = ((sg p r : ℤ) : ℝ) • wedgeSimplexIntegral B α γ y := by
  unfold wedgeSimplexIntegral
  have hw : ∀ i : Fin (r + p), y' i.succ - y' 0 =
      (fun j : Fin (p + r) => y j.succ - y 0) (Fin.cast (Nat.add_comm r p) i) := fun i => by
    rw [hy, hy]
    exact congrArg₂ (· - ·) (congrArg y (Fin.ext (by simp))) (congrArg y (Fin.ext (by simp)))
  have key : ∀ x, gw B.flip (γ x) (α x) (fun i : Fin (r + p) => y' i.succ - y' 0) =
      ((sg p r : ℤ) : ℝ) • gw B (α x) (γ x) (fun j : Fin (p + r) => y j.succ - y 0) := fun x =>
    gw_flip_eq_sign_smul_of_eq_cast B (α x) (γ x) _ _ hw
  simp_rw [key]
  rw [int_cast (Nat.add_comm p r) y y' hy
    (fun x => ((sg p r : ℤ) : ℝ) • gw B (α x) (γ x) (fun j : Fin (p + r) => y j.succ - y 0)), integral_smul]

end ArtinGaloisProofs.PointwiseHomotopyCap
