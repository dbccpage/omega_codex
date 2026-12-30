import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.ColumnRecursion
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt)
open ArtinGaloisProofs.WhittakerOfAverage (cAt_two)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

def OrbitalRowRecursionMatrix (h : r ≤ n) (Tm : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K) (zq : Fin r × Fin (n - j - 1) → Q.x.K) :
    Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  Tm.toBlocks₂₂ - HMul.hMul Tm.toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h zq))

def recoverRowStep (h : r ≤ n) (Tm : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K)
    (zq : Fin r × Fin (n - j - 1) → Q.x.K) (q : (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) :
    (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K) :=
  (fun d => cAt Q (-(OrbitalRowRecursionMatrix Q h Tm zq d.1.1 d.1.2 +
      ∑ k ∈ Finset.Ioo d.1.1 d.1.2, OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 d.1.1 k * OrbitalRowRecursionMatrix Q h Tm zq k d.1.2)),
   fun e => -(Tm.toBlocks₂₁ e.1.1 ⟨e.1.2.val - (n - 2 * r), by have := e.1.2.isLt; omega⟩ +
      ∑ k ∈ Finset.Ioo e.1.1 e.1.2, OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 e.1.1 k *
        Tm.toBlocks₂₁ k ⟨e.1.2.val - (n - 2 * r), by have := e.1.2.isLt; omega⟩) / (2 * Q.δv))

def recoverLowerLeftCoords (h : r ≤ n) (hjn : j < n) (Tm : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K)
    (q : (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) : Fin (j - r) × Fin r → Q.y.K := fun p =>
  cAt Q (-(∑ k, OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 ⟨p.1.val, by have := p.1.isLt; omega⟩ k * Tm.toBlocks₂₁ k p.2))

variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)

theorem orbitalSectionLowerRightBlock_eq_zero_arg (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    OrbitalSectionLowerRightBlock Q h X yd yk = OrbitalSectionLowerRightBlock Q h 0 yd yk := by
  ext a b; rw [orbitalSectionLowerRightBlock_apply, orbitalSectionLowerRightBlock_apply]

theorem sum_Icc_eq_add_sum_Ioo_add {m : ℕ} (f : Fin m → Q.x.K) (a b : Fin m) (hab : a < b) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Ioo a b, f k + f b := by
  rw [Finset.Icc_eq_cons_Ico (le_of_lt hab), Finset.sum_cons, Finset.Ico_eq_cons_Ioo hab, Finset.sum_cons]; ring

theorem Y_agree (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (q : (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) (b : Fin (n - r))
    (hd : ∀ d : TYd n r j, d.1.2 < b → q.1 d = yd d) (hk : ∀ e : TYk n r j, e.1.2 < b → q.2 e = yk e)
    (a k : Fin (n - r)) (hkb : k < b) : OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 a k = OrbitalSectionLowerRightBlock Q h X yd yk a k := by
  rw [orbitalSectionLowerRightBlock_apply, orbitalSectionLowerRightBlock_apply]
  split_ifs
  · rfl
  · exact hk _ hkb
  · congr 2; exact hd _ hkb
  · rfl

include hrj h2 in
theorem recoverRowStep_Tb_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (q : (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) (b : Fin (n - r))
    (hd : ∀ d : TYd n r j, d.1.2 < b → q.1 d = yd d) (hk : ∀ e : TYk n r j, e.1.2 < b → q.2 e = yk e) :
    (∀ d : TYd n r j, d.1.2 = b → (recoverRowStep Q h (OrbitalReindexedPoint Q h X yd yk z) z q).1 d = yd d) ∧
    (∀ e : TYk n r j, e.1.2 = b → (recoverRowStep Q h (OrbitalReindexedPoint Q h X yd yk z) z q).2 e = yk e) := by
  have h2δ := two_δ_ne Q
  constructor
  · intro d hdb
    obtain ⟨⟨a, b'⟩, hab, hd2⟩ := d
    simp only at hdb hab hd2; subst hdb
    simp only [recoverRowStep]
    have hR : OrbitalRowRecursionMatrix Q h (OrbitalReindexedPoint Q h X yd yk z) z = Rb Q h X yd yk z := rfl
    rw [hR]
    have hs : ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 a k * Rb Q h X yd yk z k b' =
        ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h X yd yk a k * Rb Q h X yd yk z k b' :=
      Finset.sum_congr rfl fun k hk' => by
        rw [Y_agree Q h X yd yk q b' hd hk a k (Finset.mem_Ioo.1 hk').2]
    rw [hs]
    have e := sum_lowerRightBlock_mul_sub_eq_sigma Q h hrj X yd yk z a b'
    rw [show ((OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₂ - HMul.hMul (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) =
      Rb Q h X yd yk z from rfl] at e
    rw [sum_Y Q h X yd yk a _ b' (le_of_lt hab) (fun k hk' => by
      rw [R_tri Q h hrj X yd yk z _ k rfl b' (le_of_lt hk'), if_neg (ne_of_lt hk')])] at e
    rw [sum_Icc_eq_add_sum_Ioo_add Q _ a b' hab, orbitalSectionLowerRightBlock_apply_self, one_mul] at e
    rw [R_tri Q h hrj X yd yk z _ b' rfl b' le_rfl, if_pos rfl, mul_one] at e
    have hy : OrbitalSectionLowerRightBlock Q h X yd yk a b' = Q.δv * Q.e.f (yd ⟨(a, b'), hab, hd2⟩) := by
      rw [orbitalSectionLowerRightBlock_apply, if_neg (ne_of_lt hab), dif_pos hab, dif_neg hd2]
    rw [hy, map_mul, σδ, σe] at e
    rw [show -(Rb Q h X yd yk z a b' + ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h X yd yk a k * Rb Q h X yd yk z k b') =
      2 * Q.δv * Q.e.f (yd ⟨(a, b'), hab, hd2⟩) by linear_combination -e, cAt_two]
  · intro e hdb
    obtain ⟨⟨a, b'⟩, hab, ha, hb2⟩ := e
    simp only at hdb hab ha hb2; subst hdb
    simp only [recoverRowStep]
    set c : Fin r := ⟨b'.val - (n - 2 * r), by have := b'.isLt; omega⟩ with hc
    have hs : ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 a k * (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ k c =
        ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h X yd yk a k * (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ k c :=
      Finset.sum_congr rfl fun k hk' => by
        rw [Y_agree Q h X yd yk q b' hd hk a k (Finset.mem_Ioo.1 hk').2]
    rw [hs]
    have e := sum_lowerRightBlock_mul_toBlocks_eq_E2 Q h hrj X yd yk z a c
    rw [sum_Y Q h X yd yk a _ b' (le_of_lt hab) (fun k hk' => by
      rw [D_low Q h hrj h2 X yd yk z _ k rfl (by have := Fin.lt_def.1 hab; have := Fin.lt_def.1 hk'; omega) c
        (by left; simp [hc]; have := Fin.lt_def.1 hk'; omega)])] at e
    rw [sum_Icc_eq_add_sum_Ioo_add Q _ a b' hab, orbitalSectionLowerRightBlock_apply_self, one_mul] at e
    have hd' : (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ b' c = 2 * Q.δv := by
      rw [← D_diag Q h hrj h2 X yd yk z c (by simp [hc]; omega)]
      congr 1; ext; simp [hc]; omega
    rw [hd', E2_apply, if_neg (by simp [hc]; have := Fin.lt_def.1 hab; omega), orbitalSectionLowerLeftBlock_apply, dif_neg (by omega)] at e
    have hy : OrbitalSectionLowerRightBlock Q h X yd yk a b' = yk ⟨(a, b'), hab, ha, hb2⟩ := by
      rw [orbitalSectionLowerRightBlock_apply, if_neg (ne_of_lt hab), dif_pos hab, dif_pos ⟨ha, hb2⟩]
    rw [hy] at e
    rw [div_eq_iff h2δ]
    linear_combination -e

include hrj in
theorem recoverLowerLeftCoords_Tb (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    recoverLowerLeftCoords Q h hjn (OrbitalReindexedPoint Q h X yd yk z) (yd, yk) = X := by
  funext p
  obtain ⟨a', c⟩ := p
  simp only [recoverLowerLeftCoords]
  rw [← orbitalSectionLowerRightBlock_eq_zero_arg Q h X yd yk]
  have e := sum_lowerRightBlock_mul_toBlocks_eq_E2 Q h hrj X yd yk z ⟨a'.val, by have := a'.isLt; omega⟩ c
  rw [e, E2_apply, if_neg (by simp; have := a'.isLt; omega), orbitalSectionLowerLeftBlock_apply, dif_pos (by simp)]
  convert cAt_two Q (X (a', c)) using 2
  ring

end ArtinGaloisProofs.InertOrbitalIntegrability
