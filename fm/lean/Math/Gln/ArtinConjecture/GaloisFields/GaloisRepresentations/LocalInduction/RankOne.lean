import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.WeilDeligneRepresentation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem fin_one_eq_zero_of_isNilpotent_of_isReduced {R : Type} [CommRing R] [IsReduced R] {N : Matrix (Fin 1) (Fin 1) R} (h : IsNilpotent N) : N = 0 := by
  obtain ⟨k, hk⟩ := h
  have hpow : ∀ m : ℕ, (N ^ m) 0 0 = N 0 0 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  have h0 : N 0 0 ^ k = 0 := by rw [← hpow, hk]; rfl
  have := IsReduced.eq_zero _ ⟨k, h0⟩
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, this]; rfl

def degHom (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem deg_zpow {x : LocalCorrespondence.LF} (a : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (a ^ k) = k * LocalCorrespondence.LF.deg a := by
  show Multiplicative.toAdd (degHom x (a ^ k)) = k * Multiplicative.toAdd (degHom x a)
  rw [map_zpow, toAdd_zpow, smul_eq_mul]

theorem isWeilDeligne_rank_one_apply {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (ρ : Rep p 1) {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F}
    (i : Qb →+* (lf v).Kb) (V : LocalCorrespondence.WD (lf v) 1) (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) (u : (lf v).W) (g : AbsGaloisRat)
    (hg : RegularReciprocity.St.IsWeilGroupImage i u g) : ι ((ρ g).val 0 0) = V.ρ u 0 0 := by
  obtain ⟨Φ, t, U, X, hΦ, -, -, -, hU, -, -, hmain⟩ := h
  have hN : V.N = 0 := fin_one_eq_zero_of_isNilpotent_of_isReduced V.nil
  have hU1 : U = 1 := by
    have := fin_one_eq_zero_of_isNilpotent_of_isReduced hU
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    have h00 := congrFun (congrFun this 0) 0
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq] at h00
    rw [Units.val_one, Matrix.one_apply_eq]
    exact sub_eq_zero.1 h00
  set m : ℤ := - LocalCorrespondence.LF.deg u
  have ha : LocalCorrespondence.LF.deg (Φ ^ (-m) * u) = 0 := by
    rw [deg_mul, deg_zpow, hΦ]; simp [m]
  have he : Φ ^ m * (Φ ^ (-m) * u) = u := by rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have H := hmain m (Φ ^ (-m) * u) g ha (by rw [he]; exact hg)
  rw [he, hU1, hN, _root_.one_zpow, Units.val_one, mul_one, smul_zero, IsNilpotent.exp_zero, mul_one] at H
  have hn : LocalCorrespondence.LF.nrm (0 : ℂ) u = 1 := by simp [LocalCorrespondence.LF.nrm]
  rw [hn, one_smul] at H
  have H00 := congrFun (congrFun H 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply] at H00
  have hX : X.val 0 0 ≠ 0 := by
    intro h0
    have hd : X.val.det = X.val 0 0 := Matrix.det_unique _
    have hu : IsUnit X.val.det := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
    rw [hd, h0] at hu
    exact not_isUnit_zero hu
  rw [mul_comm (X.val 0 0)] at H00
  exact mul_right_cancel₀ hX H00

end ArtinGaloisProofs.LocalInductionOfCharacter
