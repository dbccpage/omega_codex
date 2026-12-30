import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.Wedge

set_option autoImplicit false
open Equiv
noncomputable section

namespace ArtinGaloisProofs.OmegaLeibnizWedge

def finSuccSumEquivLeft (d q : ℕ) : Fin (d + q + 1) ≃ Fin (d + 1) ⊕ Fin q where
  toFun x := Fin.cases (Sum.inl 0)
    (fun y => Sum.elim (fun i => Sum.inl i.succ) Sum.inr (finSumFinEquiv.symm y)) x
  invFun s := Sum.elim (fun k => Fin.cases 0 (fun i => (Fin.castAdd q i).succ) k)
    (fun j => (Fin.natAdd d j).succ) s
  left_inv x := by
    refine Fin.cases ?_ (fun y => ?_) x
    · simp
    · obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective y
      cases z <;> simp
  right_inv s := by
    rcases s with k | j
    · refine Fin.cases ?_ (fun i => ?_) k <;> simp
    · simp

def finSuccSumEquivRight (d q : ℕ) : Fin (d + q + 1) ≃ Fin d ⊕ Fin (q + 1) where
  toFun x := Fin.cases (Sum.inr 0)
    (fun y => Sum.elim Sum.inl (fun j => Sum.inr j.succ) (finSumFinEquiv.symm y)) x
  invFun s := Sum.elim (fun i => (Fin.castAdd q i).succ)
    (fun k => Fin.cases 0 (fun j => (Fin.natAdd d j).succ) k) s
  left_inv x := by
    refine Fin.cases ?_ (fun y => ?_) x
    · simp
    · obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective y
      cases z <;> simp
  right_inv s := by
    rcases s with i | k
    · simp
    · refine Fin.cases ?_ (fun j => ?_) k <;> simp

variable {d q : ℕ}

@[simp] theorem finSuccSumEquivLeft_zero : finSuccSumEquivLeft d q 0 = Sum.inl 0 := by simp [finSuccSumEquivLeft]
@[simp] theorem finSuccSumEquivLeft_castAdd_succ (i : Fin d) : finSuccSumEquivLeft d q (Fin.castAdd q i).succ = Sum.inl i.succ := by
  simp [finSuccSumEquivLeft]
@[simp] theorem finSuccSumEquivLeft_natAdd_succ (j : Fin q) : finSuccSumEquivLeft d q (Fin.natAdd d j).succ = Sum.inr j := by
  simp [finSuccSumEquivLeft]
@[simp] theorem finSuccSumEquivLeft_symm_inr (j : Fin q) : (finSuccSumEquivLeft d q).symm (Sum.inr j) = (Fin.natAdd d j).succ := rfl
@[simp] theorem finSuccSumEquivRight_zero : finSuccSumEquivRight d q 0 = Sum.inr 0 := by simp [finSuccSumEquivRight]
@[simp] theorem finSuccSumEquivRight_castAdd_succ (i : Fin d) : finSuccSumEquivRight d q (Fin.castAdd q i).succ = Sum.inl i := by
  simp [finSuccSumEquivRight]
@[simp] theorem finSuccSumEquivRight_natAdd_succ (j : Fin q) : finSuccSumEquivRight d q (Fin.natAdd d j).succ = Sum.inr j.succ := by
  simp [finSuccSumEquivRight]
@[simp] theorem finSuccSumEquivRight_symm_inl (i : Fin d) : (finSuccSumEquivRight d q).symm (Sum.inl i) = (Fin.castAdd q i).succ :=
  rfl

theorem cancel_nsmul {G : Type*} [AddCommGroup G] [Module ℝ G] {n : ℕ} (hn : n ≠ 0) {x : G}
    (h : n • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hn)

variable {E F1 F2 G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F1] [NormedSpace ℝ F1] [NormedAddCommGroup F2] [NormedSpace ℝ F2]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem closed_alt {n : ℕ} {T : E → E [⋀^Fin n]→L[ℝ] F1} {p : E} (hdT : extDeriv T p = 0)
    (w : Fin (n + 1) → E) :
    ∑ ρ : Perm (Fin (n + 1)), Perm.sign ρ • fderiv ℝ T p (w (ρ 0)) (fun i => w (ρ i.succ)) = 0 := by
  rw [altUncurry (fun u => fderiv ℝ T p u) w]
  have h := congrArg (fun f => f w) hdT
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
  rw [h]; simp

theorem bilinear_sum_units_smul_left (Bp : F1 →L[ℝ] F2 →L[ℝ] G) {K : Type*} [Fintype K] (s : K → ℤˣ) (a : K → F1)
    (y : F2) : ∑ k, s k • Bp (a k) y = Bp (∑ k, s k • a k) y := by
  simp [map_sum, Units.smul_def]

theorem bilinear_sum_units_smul_right (Bp : F1 →L[ℝ] F2 →L[ℝ] G) {K : Type*} [Fintype K] (s : K → ℤˣ) (x : F1)
    (b : K → F2) : ∑ k, s k • Bp x (b k) = Bp x (∑ k, s k • b k) := by
  simp [map_sum, Units.smul_def]

def WedgeDerivLeftTerm (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (T' : E →L[ℝ] E [⋀^Fin d]→L[ℝ] F1) (C : E [⋀^Fin q]→L[ℝ] F2)
    (v : Fin (d + q + 1) → E) : G :=
  Bp (T' (v 0) (fun i => v (Fin.castAdd q i).succ)) (C (fun j => v (Fin.natAdd d j).succ))

def WedgeDerivRightTerm (Bp : F1 →L[ℝ] F2 →L[ℝ] G) (A : E [⋀^Fin d]→L[ℝ] F1) (η' : E →L[ℝ] E [⋀^Fin q]→L[ℝ] F2)
    (v : Fin (d + q + 1) → E) : G :=
  Bp (A (fun i => v (Fin.castAdd q i).succ)) (η' (v 0) (fun j => v (Fin.natAdd d j).succ))

theorem sum_sign_smul_wedgeDerivLeftTerm (Bp : F1 →L[ℝ] F2 →L[ℝ] G) {T : E → E [⋀^Fin d]→L[ℝ] F1} {p : E}
    (hdT : extDeriv T p = 0) (C : E [⋀^Fin q]→L[ℝ] F2) (v : Fin (d + q + 1) → E) :
    ∑ σ : Perm (Fin (d + q + 1)), Perm.sign σ • WedgeDerivLeftTerm Bp (fderiv ℝ T p) C (fun x => v (σ x)) = 0 := by
  have hab := absorb (fun ρ : Perm (Fin (d + 1)) => (finSuccSumEquivLeft d q).symm.permCongr (Equiv.sumCongr ρ 1))
    (fun ρ => by simp [Perm.sign_permCongr, Perm.sign_sumCongr]) (WedgeDerivLeftTerm Bp (fderiv ℝ T p) C) v
  have inner : ∀ w : Fin (d + q + 1) → E, ∑ ρ : Perm (Fin (d + 1)), Perm.sign ρ •
      WedgeDerivLeftTerm Bp (fderiv ℝ T p) C (fun x => w ((finSuccSumEquivLeft d q).symm.permCongr (Equiv.sumCongr ρ 1) x)) = 0 := by
    intro w
    have h0 := closed_alt hdT (fun k => w ((finSuccSumEquivLeft d q).symm (Sum.inl k)))
    simp only [WedgeDerivLeftTerm, permCongr_apply, symm_symm, finSuccSumEquivLeft_zero, finSuccSumEquivLeft_castAdd_succ, finSuccSumEquivLeft_natAdd_succ, sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Perm.coe_one, id_eq, finSuccSumEquivLeft_symm_inr]
    rw [bilinear_sum_units_smul_left, h0]; simp
  have inner' : ∀ σ : Perm (Fin (d + q + 1)), ∑ ρ : Perm (Fin (d + 1)), Perm.sign ρ •
      WedgeDerivLeftTerm Bp (fderiv ℝ T p) C (fun x => v (σ ((finSuccSumEquivLeft d q).symm.permCongr (Equiv.sumCongr ρ 1) x))) = 0 :=
    fun σ => inner (fun x => v (σ x))
  rw [Finset.sum_eq_zero (fun σ _ => by rw [inner' σ, smul_zero])] at hab
  exact cancel_nsmul (Fintype.card_pos.ne') hab.symm

theorem sum_sign_smul_wedgeDerivRightTerm (Bp : F1 →L[ℝ] F2 →L[ℝ] G) {η : E → E [⋀^Fin q]→L[ℝ] F2} {p : E}
    (hdη : extDeriv η p = 0) (A : E [⋀^Fin d]→L[ℝ] F1) (v : Fin (d + q + 1) → E) :
    ∑ σ : Perm (Fin (d + q + 1)), Perm.sign σ • WedgeDerivRightTerm Bp A (fderiv ℝ η p) (fun x => v (σ x)) = 0 := by
  have hab := absorb (fun ρ : Perm (Fin (q + 1)) => (finSuccSumEquivRight d q).symm.permCongr (Equiv.sumCongr 1 ρ))
    (fun ρ => by simp [Perm.sign_permCongr, Perm.sign_sumCongr]) (WedgeDerivRightTerm Bp A (fderiv ℝ η p)) v
  have inner : ∀ w : Fin (d + q + 1) → E, ∑ ρ : Perm (Fin (q + 1)), Perm.sign ρ •
      WedgeDerivRightTerm Bp A (fderiv ℝ η p) (fun x => w ((finSuccSumEquivRight d q).symm.permCongr (Equiv.sumCongr 1 ρ) x)) = 0 := by
    intro w
    have h0 := closed_alt hdη (fun k => w ((finSuccSumEquivRight d q).symm (Sum.inr k)))
    simp only [WedgeDerivRightTerm, permCongr_apply, symm_symm, finSuccSumEquivRight_zero, finSuccSumEquivRight_castAdd_succ, finSuccSumEquivRight_natAdd_succ, sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Perm.coe_one, id_eq, finSuccSumEquivRight_symm_inl]
    rw [bilinear_sum_units_smul_right, h0]; simp
  have inner' : ∀ σ : Perm (Fin (d + q + 1)), ∑ ρ : Perm (Fin (q + 1)), Perm.sign ρ •
      WedgeDerivRightTerm Bp A (fderiv ℝ η p) (fun x => v (σ ((finSuccSumEquivRight d q).symm.permCongr (Equiv.sumCongr 1 ρ) x))) = 0 :=
    fun σ => inner (fun x => v (σ x))
  rw [Finset.sum_eq_zero (fun σ _ => by rw [inner' σ, smul_zero])] at hab
  exact cancel_nsmul (Fintype.card_pos.ne') hab.symm

theorem wedge_closed (Bp : F1 →L[ℝ] F2 →L[ℝ] G) {T : E → E [⋀^Fin d]→L[ℝ] F1}
    {η : E → E [⋀^Fin q]→L[ℝ] F2} {p : E} (hT : DifferentiableAt ℝ T p)
    (hη : DifferentiableAt ℝ η p) (hdT : extDeriv T p = 0) (hdη : extDeriv η p = 0) :
    extDeriv (fun p => wedge Bp (T p) (η p)) p = 0 := by
  have hD : ∀ u, fderiv ℝ (fun p => wedge Bp (T p) (η p)) p u =
      wedge Bp (T p) (fderiv ℝ η p u) + wedge Bp (fderiv ℝ T p u) (η p) := by
    intro u
    have h1 := ((wedge_bilin (E := E) (d := d) (q := q) Bp).hasFDerivAt (T p, η p)).comp p
      (hT.hasFDerivAt.prodMk hη.hasFDerivAt)
    rw [show (fun p => wedge Bp (T p) (η p)) =
      ((fun x : (E [⋀^Fin d]→L[ℝ] F1) × (E [⋀^Fin q]→L[ℝ] F2) => wedge Bp x.1 x.2) ∘
        fun x => (T x, η x)) from rfl, h1.fderiv]
    simp [IsBoundedBilinearMap.deriv_apply]
  ext v
  rw [show (0 : E [⋀^Fin (d + q + 1)]→L[ℝ] G) v = 0 from rfl]
  apply cancel_nsmul (Nat.factorial_ne_zero (d + q))
  have e1 : extDeriv (fun p => wedge Bp (T p) (η p)) p v = ∑ i : Fin (d + q + 1),
      (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun p => wedge Bp (T p) (η p)) p (v i) (i.removeNth v) := by
    simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [e1, ← altUncurry (fun u => fderiv ℝ (fun p => wedge Bp (T p) (η p)) p u) v]
  have e2 : ∀ σ : Perm (Fin (d + q + 1)),
      fderiv ℝ (fun p => wedge Bp (T p) (η p)) p (v (σ 0)) (fun j => v (σ j.succ)) =
      ∑ τ : Perm (Fin (d + q)), Perm.sign τ •
        (fun w => WedgeDerivRightTerm Bp (T p) (fderiv ℝ η p) w + WedgeDerivLeftTerm Bp (fderiv ℝ T p) (η p) w)
          (fun x => v (σ (Perm.decomposeFin.symm ((0 : Fin (d + q + 1)), τ) x))) := by
    intro σ
    rw [hD, ContinuousAlternatingMap.add_apply, wedge_apply, wedge_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [WedgeDerivRightTerm, WedgeDerivLeftTerm, smul_add]
  simp only [e2]
  have hab := absorb (fun τ : Perm (Fin (d + q)) => Perm.decomposeFin.symm ((0 : Fin (d + q + 1)), τ))
    (fun τ => by simp) (fun w => WedgeDerivRightTerm Bp (T p) (fderiv ℝ η p) w + WedgeDerivLeftTerm Bp (fderiv ℝ T p) (η p) w) v
  beta_reduce at hab
  rw [hab]
  simp only [smul_add, Finset.sum_add_distrib, sum_sign_smul_wedgeDerivLeftTerm Bp hdT, sum_sign_smul_wedgeDerivRightTerm Bp hdη, add_zero, smul_zero]

end ArtinGaloisProofs.OmegaLeibnizWedge

end
