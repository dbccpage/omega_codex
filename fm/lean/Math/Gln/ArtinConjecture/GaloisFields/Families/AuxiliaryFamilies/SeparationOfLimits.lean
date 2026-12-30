import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
set_option autoImplicit false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem approx_le {y : bT D c →+* Ql B.p} {f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hl : IsLim y f) (hle : ∀ t, ‖y t‖ ≤ 1) :
    ∀ᶠ n in NatHyperfilter₂, ∀ z, ‖f n z‖ ≤ 1 := by
  let t : bT D c := fun n => if h : ∃ z, 1 < ‖f n z‖ then h.choose else 0
  filter_upwards [(Metric.tendsto_nhds.1 (hl t)) 1 one_pos] with n hn
  intro z
  by_contra hz
  have h : ∃ z, 1 < ‖f n z‖ := ⟨z, not_le.1 hz⟩
  change dist (f n (dite _ _ _)) (y t) < 1 at hn
  rw [dif_pos h, dist_eq_norm] at hn
  have h1 := (um (f n h.choose - y t) (y t)).trans (max_le hn.le (hle t))
  rw [sub_add_cancel] at h1
  exact absurd h1 (not_le.2 h.choose_spec)

theorem close_all {n : ℕ} (f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (h : ∀ z, ‖f z‖ ≤ 1) (h' : ∀ z, ‖f' z‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ s, f (algebraMap (LevelWeightDiamondAlgebra D c n) _ s) = f' (algebraMap (LevelWeightDiamondAlgebra D c n) _ s))
    (hT : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ‖f (T D c n w (j.val + 1)) - f' (T D c n w (j.val + 1))‖ ≤ ε) (z : AbstractLevelHeckeAlgebra D c n) :
    ‖f z - f' z‖ ≤ ε := by
  have hg : ∀ x, ‖f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X x)) - f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X x))‖ ≤ ε := by
    rintro (⟨w, j⟩ | w)
    · rw [← inl_T]; exact hT w j
    · set a := AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) with ha
      set b := AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) with hb
      have e : a * b = 1 := inl_inr w
      have e1 : f a * f b = 1 := by rw [← map_mul, e, map_one]
      have e2 : f' a * f' b = 1 := by rw [← map_mul, e, map_one]
      have hab : f b - f' b = f b * f' b * (f' a - f a) := by linear_combination (f' b) * e1 - (f b) * e2
      rw [hab, norm_mul, norm_mul, norm_sub_rev]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (h b) (norm_nonneg _) (h' b))) ?_
      rw [ha, ← inl_T]
      exact hT w _
  induction z using mk_ind with
  | hs s => rw [hs s, sub_self, norm_zero]; exact hε
  | ha a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact (um _ _).trans (max_le ha hb)
  | hm a x ha =>
    set g := AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X x)
    rw [map_mul, map_mul, show f a * f g - f' a * f' g = (f a - f' a) * f g + f' a * (f g - f' g) by ring]
    refine (um _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) (h g)).trans ha
    · exact (mul_le_of_le_one_left (norm_nonneg _) (h' a)).trans (hg x)

theorem norm_sub_coeff_Hn_eq_norm_sub_T (hO : CoefficientRingProperties) {n : ℕ} (w : PlaceOutsideLevel D n) (j : Fin D.N) (f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) :
    ‖f ((LevelHeckePolynomial D c n w).coeff (j.val + 1)) - f' ((LevelHeckePolynomial D c n w).coeff (j.val + 1))‖ =
      ‖f (T D c n w (j.val + 1)) - f' (T D c n w (j.val + 1))‖ := by
  have hj := j.2
  rw [coeff_heckePolynomial_eq_ite_mem, if_pos (Finset.mem_range.2 (by omega)), map_mul, map_mul, map_mul, map_mul, map_unitZpow_absNorm hO, map_unitZpow_absNorm hO, map_pow,
    map_pow, map_neg, map_one, map_neg, map_one, ← mul_sub, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_zpow, norm_absNorm_goodPlace_eq_one, one_zpow, one_mul]

set_option maxHeartbeats 800000 in
theorem separate (hO : CoefficientRingProperties) (hS : WeightRingProperties) {χ : Arith D} {Fs Fs' : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {y y' : bT D c →+* Ql B.p}
    (h : LimOf χ y Fs) (h' : LimOf χ y' Fs') (hle : ∀ t, ‖y t‖ ≤ 1) (hle' : ∀ t, ‖y' t‖ ≤ 1)
    (heq : ∀ w, Off D w → (LimitHeckePolynomial₂ D c w).map y = (LimitHeckePolynomial₂ D c w).map y') : y = y' := by
  obtain ⟨f, hf, hl⟩ := h
  obtain ⟨f', hf', hl'⟩ := h'
  by_contra hne
  obtain ⟨t, ht⟩ : ∃ t, y t ≠ y' t := by
    by_contra hh
    exact hne (RingHom.ext fun t => not_not.1 fun h => hh ⟨t, h⟩)
  have hd : (0 : ℝ) < ‖y t - y' t‖ := norm_pos_iff.2 (sub_ne_zero.2 ht)
  set ε := ‖y t - y' t‖ / 2 with hεd
  have hε : 0 < ε := half_pos hd
  have hbad : ∀ᶠ n in NatHyperfilter₂, ∃ (w : PlaceOutsideLevel D n) (j : Fin D.N), ε < ‖f n (T D c n w (j.val + 1)) - f' n (T D c n w (j.val + 1))‖ := by
    filter_upwards [hf, hf', approx_le hl hle, approx_le hl' hle',
      ((hl t).sub (hl' t)).norm.eventually_const_lt (half_lt_self hd)] with n h1 h1' h2 h2' h3
    by_contra hc
    simp only [not_exists, not_lt] at hc
    refine absurd (close_all (f n) (f' n) h2 h2' hε.le (fun s => ?_) hc (t n)) (not_le.2 h3)
    exact RingHom.congr_fun (((((hS B D c).2.2.1 χ).2 n h1.1.2.1).1).unique h1.2.1 h1'.2.1) s
  obtain ⟨n0, w0, j0, -⟩ := hbad.exists
  let w : ℕ → RamanujanSelberg.Pl D.K := fun n =>
    if h : ∃ (w : PlaceOutsideLevel D n) (j : Fin D.N), ε < ‖f n (T D c n w (j.val + 1)) - f' n (T D c n w (j.val + 1))‖ then h.choose.1 else w0.1
  let jj : ℕ → Fin D.N := fun n =>
    if h : ∃ (w : PlaceOutsideLevel D n) (j : Fin D.N), ε < ‖f n (T D c n w (j.val + 1)) - f' n (T D c n w (j.val + 1))‖ then h.choose_spec.choose else j0
  have hw : Off D w := hbad.mono fun n hn => by
    show ¬ D.LiesAbovePlaceSet₂ _ (dite _ _ _)
    rw [dif_pos hn]
    exact hn.choose.2
  obtain ⟨j, hj⟩ : ∃ j, ∀ᶠ n in NatHyperfilter₂, jj n = j := by
    by_contra hno
    obtain ⟨n, hn⟩ := (eventually_all.2 fun j : Fin D.N => Ultrafilter.eventually_not.2 fun hh => hno ⟨j, hh⟩).exists
    exact hn (jj n) rfl
  have e := congrArg (fun P : (Ql B.p)[X] => P.coeff (j.val + 1)) (heq w hw)
  simp only [coeff_map] at e
  have hlim := ((tendsto_coeff_Hn_coeff_HW hw hl (j.val + 1)).sub (tendsto_coeff_Hn_coeff_HW hw hl' (j.val + 1))).norm
  rw [e, sub_self, norm_zero] at hlim
  obtain ⟨n, ⟨⟨hn, hjn⟩, hwn⟩, hsm⟩ := (((hbad.and hj).and hw).and (hlim.eventually_lt_const hε)).exists
  rw [dif_pos hwn, dif_pos hwn, norm_sub_coeff_Hn_eq_norm_sub_T hO] at hsm
  have hs := hn.choose_spec.choose_spec
  have ew : (⟨w n, hwn⟩ : PlaceOutsideLevel D n) = hn.choose := Subtype.ext (show dite _ _ _ = _ from dif_pos hn)
  have ej : j = hn.choose_spec.choose := hjn.symm.trans (show dite _ _ _ = _ from dif_pos hn)
  rw [ew, ej] at hsm
  exact lt_asymm hs hsm

end ArtinGaloisProofs.AnchorFamilyExistence
