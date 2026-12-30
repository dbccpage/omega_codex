import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Substitution

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
open MvPolynomial Aff
variable {R Cl C' : Type} [Fintype R] [DecidableEq R] [Fintype Cl] [Fintype C'] {T : ℕ}

def fm {S : Type} [CommRing S] (C' : Type) (h : Aff R Cl S) (v : R × (Cl ⊕ C')) : MvPolynomial (R × (Cl ⊕ C')) S :=
  ∑ r, C (h.a v.1 r) * X (r, v.2) + C (Sum.elim (h.b v.1) 0 v.2)
theorem tau_eq {S : Type} [CommRing S] (h : Aff R Cl S) : tau C' T h = sub T (fm C' h) := rfl
theorem totalDegree_affineForm_le_one {S : Type} [CommRing S] (h : Aff R Cl S) (v) : (fm C' h v).totalDegree ≤ 1 := deg_aff _ _ _
theorem tau_one (S : Type) [CommRing S] : tau C' T (1 : Aff R Cl S) = 1 := by
  rw [tau_eq, ← sub_X]
  congr 1
  funext ⟨r, c⟩
  rcases c with c | c <;> simp [fm, Matrix.one_apply, apply_ite C]
theorem tau_mul {S : Type} [CommRing S] (h k : Aff R Cl S) : tau C' T (h * k) = tau C' T k * tau C' T h := by
  rw [tau_eq, tau_eq, tau_eq, sub_mul (totalDegree_affineForm_le_one h)]
  congr 1
  funext ⟨r, c⟩
  simp only [fm, map_add, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', mul_a, mul_b, Matrix.mul_apply, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
  rw [Finset.sum_comm]
  congr 1
  rcases c with c | c <;> simp [Matrix.mul_apply]
theorem tau_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (h : Aff R Cl S) :
    tau C' T (Aff.map f h) = (tau C' T h).map f := by
  rw [tau_eq, tau_eq, ← sub_map]
  congr 1
  funext ⟨r, c⟩
  rcases c with c | c <;> simp [fm, Aff.map]

section Jet
variable {n : ℕ} (a : Fin n → Matrix R R ℤ)
def fam {S : Type} [CommRing S] (Cl : Type) (α : Fin n → S) : Aff R Cl S := lin (1 + ∑ i, α i • intCastMatrix₂ S (a i))
omit [Fintype Cl] in
theorem fam_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (α : Fin n → S) :
    Aff.map f (fam a Cl α) = fam a Cl (f ∘ α) := by
  refine Aff.ext ?_ (Matrix.map_zero _ f.map_zero)
  ext r r'
  simp [fam, lin, Aff.map, intCastMatrix₂, Matrix.sum_apply, Matrix.one_apply, apply_ite f]
omit [Fintype Cl] in
theorem fam_add (h : ∀ i k, a i * a k = 0) {S : Type} [CommRing S] (α β : Fin n → S) :
    fam a Cl (α + β) = fam a Cl β * fam a Cl α := by
  have : ∀ i k, intCastMatrix₂ S (a i) * intCastMatrix₂ S (a k) = 0 := fun i k => by
    have := Matrix.map_mul (L := a i) (M := a k) (f := Int.castRingHom S)
    rw [h, Matrix.map_zero _ (map_zero _)] at this
    exact this.symm
  rw [fam, fam, fam, ← map_mul]
  congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, Finset.sum_mul_sum, smul_mul_smul_comm, this, _root_.smul_zero,
    Finset.sum_const_zero, add_zero, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel
abbrev AA (n : ℕ) := MvPolynomial (Fin n) ℤ
open TrivSqZeroExt in
theorem dual (i : Fin n) (φ : AA n →+* AA n) (p : AA n) :
    eval₂Hom (Int.castRingHom (TrivSqZeroExt (AA n) (AA n)))
      (fun k => inl (φ (X k)) + inr ((Pi.single i 1 : Fin n → AA n) k)) p = inl (φ p) + inr (φ (pderiv i p)) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q a b => rw [map_add, a, b, map_add, map_add, map_add, inl_add, inr_add]; abel
  | mul_X p k a =>
    rw [map_mul, a, eval₂Hom_X']
    ext1
    · simp
    · by_cases e : k = i
      · subst e; simp [mul_comm]
      · simp [e, pderiv_X, mul_comm]
open TrivSqZeroExt in
theorem der (h : ∀ i k, a i * a k = 0) (i : Fin n) (s s') :
    pderiv i (tau C' T (fam a Cl (X : Fin n → AA n)) s s') = ∑ u, tau C' T (fam a Cl (X : Fin n → AA n)) s u *
      C (constantCoeff (pderiv i (tau C' T (fam a Cl (X : Fin n → AA n)) u s'))) := by
  let f := fun φ : AA n →+* AA n => eval₂Hom (Int.castRingHom (TrivSqZeroExt (AA n) (AA n)))
      (fun k => inl (φ (X k)) + inr ((Pi.single i 1 : Fin n → AA n) k))
  have e : (f (RingHom.id _) ∘ X : Fin n → _) = inlHom _ _ ∘ X + f (C.comp constantCoeff) ∘ X := by
    funext k; simp [f]
  have := congrArg (fun α => tau C' T (fam a Cl α)) e
  simp only [fam_add a h, tau_mul, ← fam_map, tau_map] at this
  have := congrArg snd (congrFun (congrFun this s) s')
  simp only [Matrix.mul_apply, Matrix.map_apply, f, dual, snd_sum] at this
  simpa using this

theorem jet_bd (h : ∀ i r r', |a i r r'| ≤ 1) (d : Fin n →₀ ℕ) (s s') :
    ‖(tau C' T (fam a Cl (X : Fin n → AA n)) s s').coeff d‖ ≤
      ((n * card R + 1 : ℕ) : ℝ) ^ T * if d.degree ≤ T then 1 else 0 := by
  classical
  let Mo : ℕ → Set (MvPolynomial (R × (Cl ⊕ C')) (AA n)) := fun k =>
    {m | ∃ x y, y.degree ≤ k ∧ m = monomial x (monomial y 1)}
  have r1 : ∀ v, Rep ℤ (Mo 1) (fm C' (fam a Cl (X : Fin n → AA n)) v) (n * card R + 1 : ℕ) := fun v => by
    refine ⟨Option (Fin n × R), inferInstance, fun o => o.elim 1 fun p => a p.1 v.1 p.2,
      fun o => o.elim (X v) fun p => C (X p.1) * X (p.2, v.2), ?_, ?_, ?_⟩
    · rintro (_ | p)
      · exact ⟨_, 0, by simp, rfl⟩
      · exact ⟨_, Finsupp.single p.1 1, by simp, C_mul_X_eq_monomial⟩
    · obtain ⟨r, c⟩ := v
      have : Sum.elim ((fam a Cl (X : Fin n → AA n)).b r) (0 : C' → AA n) c = 0 := by rcases c with c | c <;> rfl
      rw [fm, this, Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_comm]
      simp [fam, lin, intCastMatrix₂, Matrix.sum_apply, Matrix.one_apply, add_mul, Finset.sum_add_distrib, apply_ite C,
        Finset.sum_mul, mul_assoc, mul_left_comm]
    · rw [Fintype.sum_option]
      have := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin n × R => ‖a p.1 v.1 p.2‖) 1 fun p _ => by
        rw [Int.norm_eq_abs]; exact_mod_cast h _ _ _
      simp at this ⊢
      linarith
  have := (Rep.pw Mo ⟨0, 0, by simp, rfl⟩ (by
    rintro _ _ _ ⟨x, y, b, rfl⟩ _ ⟨x', y', b', rfl⟩
    exact ⟨x + x', y + y', by rw [map_add]; omega, by simp [monomial_mul]⟩) r1 s'.1).bound
    ((lcoeff ℤ d) ∘ₗ (lcoeff (AA n) s.1).toAddMonoidHom.toIntLinearMap) (κ := if d.degree ≤ T then 1 else 0)
    (by positivity) (by
      rintro _ ⟨x, y, b, rfl⟩
      change ‖((monomial x (monomial y (1 : ℤ))).coeff s.1).coeff d‖ ≤ _
      rw [coeff_monomial]
      by_cases e : x = s.1
      · rw [if_pos e, coeff_monomial]
        by_cases e' : y = d
        · rw [if_pos e', if_pos (e' ▸ b.trans s'.2), norm_one]
        · rw [if_neg e', norm_zero]; positivity
      · rw [if_neg e]; simp; positivity)
  exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left _ _) s'.2) (by positivity))
end Jet

theorem tauP (R Cl C' : Type) [Fintype R] [DecidableEq R] [Fintype Cl] [Fintype C'] (T : ℕ) : TauProperties R Cl C' T := by
  refine ⟨tau_one, tau_mul, tau_map, fun h m h1 ha hb d e => ?_, fun h x => ?_, fun n a h0 h1 => ?_⟩
  · refine sub_bd (φ := fm C' h) (by nlinarith [(Nat.cast_nonneg (card R) : (0 : ℝ) ≤ _)]) (fun v => ?_) d e
    refine ⟨Option R, inferInstance, fun o => o.elim (Sum.elim (h.b v.1) 0 v.2) (h.a v.1),
      fun o => o.elim 1 fun r => X (r, v.2), by rintro (_ | _); exacts [⟨0, rfl⟩, ⟨_, rfl⟩], ?_, ?_⟩
    · simp [fm, smul_eq_C_mul, add_comm]
    · have := Finset.sum_le_card_nsmul Finset.univ (fun r => ‖h.a v.1 r‖) m fun r _ => ha _ _
      have h2 : ‖Sum.elim (h.b v.1) (0 : C' → ℂ) v.2‖ ≤ m := by
        rcases v with ⟨r, c | c⟩
        · exact hb _ _
        · simpa using zero_le_one.trans h1
      simp at this ⊢
      linarith
  · rw [tau_eq, ev_sub (totalDegree_affineForm_le_one h)]
    congr 1; ext s v; simp [fm]
  · let M := tau C' T (fam a Cl (X : Fin n → AA n))
    let Xd : (Fin n →₀ ℕ) → Matrix (Mon (R × (Cl ⊕ C')) T) (Mon (R × (Cl ⊕ C')) T) ℤ := fun d s s' =>
      (∏ i, ((d i).factorial : ℤ)) * (M s s').coeff d
    have hz : ∀ d : Fin n →₀ ℕ, T < d.degree → ∀ s s', (M s s').coeff d = 0 := fun d hd s s' => by
      have := jet_bd (Cl := Cl) (C' := C') (T := T) a h1 d s s'
      rwa [if_neg hd.not_ge, mul_zero, norm_le_zero_iff] at this
    have x0 : Xd 0 = 1 := by
      have : fam a Cl (constantCoeff ∘ (X : Fin n → AA n)) = 1 := Aff.ext (by simp [fam, lin]) rfl
      rw [← tau_one (C' := C') (Cl := Cl) ℤ, ← this, ← fam_map, tau_map]
      ext s s'
      simp [Xd, M, constantCoeff_eq]
    have step : ∀ i, ∃ Y, ∀ d, Xd (d + Finsupp.single i 1) = Xd d * Y := fun i => by
      refine ⟨fun u s' => constantCoeff (pderiv i (M u s')), fun d => ?_⟩
      ext s s'
      have := congrArg (fun p : AA n => p.coeff d) (der (Cl := Cl) (C' := C') (T := T) a h0 i s s')
      simp only [coeff_pderiv, coeff_sum, mul_comm _ (C _), coeff_C_mul] at this
      have e : ∏ k, (((d + Finsupp.single i 1 : Fin n →₀ ℕ) k).factorial : ℤ) = (∏ k, ((d k).factorial : ℤ)) * (d i + 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Finset.prod_congr rfl fun k hk => by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]]
        simp [Nat.factorial_succ]; ring
      simp only [Xd, Matrix.mul_apply, e]
      rw [mul_assoc, mul_comm (_ + 1 : ℤ), this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by simp only [M]; ring
    refine ⟨Xd, x0, fun d e => ?_, fun d hd => ?_, fun d s s' => ?_, fun α => ?_⟩
    · induction e using Finsupp.induction_linear generalizing d with
      | zero => rw [x0, add_zero, mul_one]
      | add f g p q => rw [← add_assoc, q, p, q, mul_assoc]
      | single i k =>
        obtain ⟨Y, hY⟩ := step i
        induction k with
        | zero => rw [Finsupp.single_zero, x0, add_zero, mul_one]
        | succ k ih => rw [Finsupp.single_add, ← add_assoc, hY, hY, ih, mul_assoc]
    · ext s s'; simp [Xd, hz d hd]
    · by_cases hd : d.degree ≤ T
      · have b := jet_bd (Cl := Cl) (C' := C') (T := T) a h1 d s s'
        rw [if_pos hd, mul_one, Int.norm_eq_abs] at b
        have b' : |(M s s').coeff d| ≤ ((n * card R + 1 : ℕ) : ℤ) ^ T := by exact_mod_cast b
        have c : ∏ i, (d i).factorial ≤ (T + 1) ^ T := by
          refine le_trans (Finset.prod_le_prod' fun i _ => (Nat.factorial_le_pow _).trans
            (Nat.pow_le_pow_left (((Finsupp.le_degree i d).trans hd).trans T.le_succ) _)) ?_
          rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
          exact Nat.pow_le_pow_right T.succ_pos hd
        have c' : ∏ i, ((d i).factorial : ℤ) ≤ ((T + 1 : ℕ) : ℤ) ^ T := by exact_mod_cast c
        rw [Nat.cast_mul, mul_pow, mul_comm, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul c' b' (abs_nonneg _) (by positivity)
      · simp only [Xd, hz d (not_le.1 hd), mul_zero, abs_zero]; positivity
    · have : α = eval₂Hom (Int.castRingHom ℂ) α ∘ X := by funext k; simp
      change tau C' T (fam a Cl α) = _
      conv_lhs => rw [this, ← fam_map, tau_map]
      ext s s'
      rw [Matrix.map_apply, hom_expand _ _ _ fun d hd => hz d hd s s', Matrix.sum_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.prod_fintype _ _ (by simp), Finset.prod_div_distrib]
      have : ∏ i, ((d.1 i).factorial : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
      change _ * (((M s s').coeff d.1 : ℤ) : ℂ) = _ * (((∏ i, ((d.1 i).factorial : ℤ)) * (M s s').coeff d.1 : ℤ) : ℂ)
      push_cast
      field_simp
end Ta

theorem tauStatement_holds : MonomialMatrixTauStatement := ⟨Ta.tauP, Ta.shiftP⟩

end HeightLimitLattices
