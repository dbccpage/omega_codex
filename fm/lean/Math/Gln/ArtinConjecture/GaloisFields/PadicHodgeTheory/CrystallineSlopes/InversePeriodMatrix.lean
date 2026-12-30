import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped TensorProduct Matrix
open Polynomial

noncomputable section
namespace ArtinGaloisProofs.UnramifiedSlopeZero
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def NoNegativeSlopeEigenvectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : ℕ) (β : Qp p) (y : TT p), 0 < F → 1 < ‖β‖ →
  (∀ l, ∃ w : B0 p, co q1 l y = W.bT p _ w) → (algClosureTensorMap φT)^[F] y = algebraMap _ _ β * y → y = 0

theorem const_of_der (f : (TT p)[X]) (h : -derivative f = 0) : f = C (f.coeff 0) := by
  ext d
  rcases d with _ | d
  · simp
  · rw [coeff_C, if_neg (Nat.succ_ne_zero d)]
    have h1 := congrArg (fun g => g.coeff d) h
    simp only [coeff_neg, coeff_derivative, coeff_zero, neg_eq_zero] at h1
    have hu : IsUnit ((d : TT p) + 1) := by
      have e : ((d : TT p) + 1) = algebraMap (Qp p) (TT p) ((d : Qp p) + 1) := by
        rw [map_add, map_natCast, map_one]
      rw [e]
      exact (IsUnit.mk0 _ (by exact_mod_cast Nat.succ_ne_zero d)).map _
    exact hu.mul_left_eq_zero.1 h1


abbrev matrixPeriodAction (ρ : LRep p n) (g : Γ p) (V : Matrix (Fin n) (Fin n) (TT p)) : Matrix (Fin n) (Fin n) (TT p) :=
  acT (fun g => algClosureTensorMap (σT _ g)) ρ g V

theorem acT_map_C (ρ : LRep p n) (g : Γ p) (V : Matrix (Fin n) (Fin n) (TT p)) :
    acT σX ρ g (V.map C) = (matrixPeriodAction ρ g V).map C := by
  simp only [matrixPeriodAction, acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, σX_C]
  rfl

theorem φX_iter (m : ℕ) (a : TT p) : φX^[m] (C a) = C ((algClosureTensorMap φT)^[m] a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, φX_C, ih]

theorem Ψ_iter (m : ℕ) (x : Qp p ⊗[ℤ_[p]] Bst p) : ΨX ((algClosureTensorMap φS)^[m] x) = φX^[m] (ΨX x) :=
  Function.Semiconj.iterate_right (f := ΨX) (fun y => ΨX_φ y) m x


theorem mul_mem_sub {R : Type} [CommRing R] (S : Subring R) {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) : ∀ i j, (A * B) i j ∈ S := fun i j => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hA i k) (hB k j)

theorem inv_F0 {H H' : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (hH' : IsOpen (H' : Set (Γ p)))
    (hle : H' ≤ H) (hT : ∀ δ M, HasHT H' ρ δ M → ∀ m ∈ M, m ≤ 0)
    (V : GL (Fin n) (TT p)) (hV : ∀ g ∈ H', matrixPeriodAction ρ g V.val = V.val) : ∀ i j, V⁻¹.val i j ∈ F0 p := by
  have hρ' : IsRepL H' ρ := ⟨hH', fun a ha b hb => hρ.2.1 a (hle ha) b (hle hb), hρ.2.2.mono hle⟩
  intro i j
  rw [mem_F0]
  intro δ
  let Wd := Matrix.GeneralLinearGroup.map (coeffTensorMap _ κT).toRingHom V
  have hWd : ∀ g ∈ H', act σD ρ g Wd.val = Wd.val := fun g hg => by
    have := congrArg (·.map (coeffTensorMap (Qp p) κT)) (hV g hg)
    simp only [matrixPeriodAction, acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes,
      cmap_tmap_eq_tmap_cmap (κT_σ g)] at this
    exact this
  obtain ⟨G, M, a, e, hb⟩ := deRham_exists_diagonal_tU_pow_form hρ' Wd hWd δ⁻¹
  rw [inv_inv] at e
  have ha : ∀ l, a l ≤ 0 := fun l =>
    hT _ _ (hb.has hρ') _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val l))
  let Ue := Matrix.GeneralLinearGroup.map (evT δ) V
  have hUe : Ue.val = Wd.val.map (nz (fZ p) δ) := by
    simp only [Ue, Wd, Matrix.GeneralLinearGroup.map, evT]
    rfl
  let X := G.val.map (fZ p) * Matrix.diagonal (fun l => (tU p ^ (-a l)).val) * (M⁻¹).val.map (dD p)
  have hX : Ue.val * X = 1 := by
    rw [show Ue.val * X = (Ue.val * G.val.map (fZ p)) * Matrix.diagonal (fun l => (tU p ^ (-a l)).val) *
      (M⁻¹).val.map (dD p) by simp only [X, Matrix.mul_assoc], hUe, e, Matrix.mul_assoc (M.val.map (dD p)),
      Matrix.diagonal_mul_diagonal]
    have : (fun l => (tU p ^ a l).val * (tU p ^ (-a l)).val) = fun _ => (1 : BdR p) := funext fun l => by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [this, Matrix.diagonal_one, Matrix.mul_one, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv : (V⁻¹).val.map (evT δ) = X := by
    have e1 : (V⁻¹).val.map (evT δ) = Ue⁻¹.val := by
      simp [Ue, Matrix.GeneralLinearGroup.map]
    rw [e1, ← Matrix.mul_one Ue⁻¹.val, ← hX, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hm : ∀ i j, X i j ∈ (dD p).range := by
    refine mul_mem_sub _ (mul_mem_sub _ (fun i j => ⟨fD p (G.val i j), rfl⟩) fun i j => ?_)
      fun i j => ⟨(M⁻¹).val i j, rfl⟩
    rw [Matrix.diagonal_apply]
    split_ifs
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, -a i = k := ⟨(-a i).toNat, by have := ha i; omega⟩
      rw [hk, zpow_natCast, Units.val_pow_eq_pow_val, tUnit_bdR_val, ← map_pow]
      exact ⟨_, rfl⟩
    · exact Subring.zero_mem _
  have := hm i j
  rw [← hinv] at this
  exact this

end ArtinGaloisProofs.UnramifiedSlopeZero
