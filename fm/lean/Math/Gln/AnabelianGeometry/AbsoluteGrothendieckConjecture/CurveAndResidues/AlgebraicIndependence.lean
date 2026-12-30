import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Basic
import Gln.ForMathlib.Compatibility.MemLp

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem totalDegree_pderiv_le_sub_one {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (i : σ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have hc : coeff (m + Finsupp.single i 1) p ≠ 0 := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, CompatibilityTheory.MvPolynomial.coeff_pderiv] at hm
    intro h0; apply hm; rw [h0, zero_mul]
  have h1 := le_totalDegree (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h1
  omega

theorem derivation_eval2_eq_eval2_pderiv {R L : Type*} [CommRing R] [CommRing L] (φ : R →+* L) {n : ℕ}
    (t : Fin n → L) (δ : Derivation ℤ L L) (hk : ∀ c, δ (φ c) = 0) (l : Fin n)
    (ht : ∀ m, δ (t m) = if m = l then 1 else 0) (P : MvPolynomial (Fin n) R) :
    δ (eval₂ φ t P) = eval₂ φ t (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, hk, pderiv_C, eval₂_zero]
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, map_add, eval₂_add]
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, pderiv_mul, eval₂_add, eval₂_mul,
      eval₂_mul, eval₂_X, ht, smul_eq_mul, smul_eq_mul]
    by_cases hi : i = l
    · subst hi
      rw [pderiv_X_self, eval₂_one, if_pos rfl]
      ring
    · rw [pderiv_X_of_ne hi, eval₂_zero, if_neg hi]
      ring

theorem eq_C_of_forall_pderiv_eq_zero {R : Type*} [Field R] [CharZero R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (h : ∀ l, pderiv l P = 0) : P = C (coeff 0 P) := by
  classical
  ext s
  rw [CompatibilityTheory.MvPolynomial.coeff_C]
  split_ifs with hs
  · rw [hs]
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra hne
      push_neg at hne
      exact hs (Finsupp.ext fun j => (hne j).symm)
    have hsm : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [Ne.symm hj]
    have h2 := congrArg (coeff (s - Finsupp.single i 1)) (h i)
    rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, hsm, CompatibilityTheory.MvPolynomial.coeff_zero] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (Nat.cast_add_one_ne_zero _)

theorem indep_der {L : Type*} [Field L] [CharZero L] (k : Subfield L) {n : ℕ}
    (t : Fin n → L) (δ : Fin n → Derivation ℤ L L) (hk : ∀ l, ∀ c ∈ k, δ l c = 0)
    (ht : ∀ l m, δ l (t m) = if m = l then 1 else 0)
    (P : MvPolynomial (Fin n) k) (hP : eval₂ k.subtype t P = 0) : P = 0 := by
  classical
  have hinj : Function.Injective k.subtype := Subtype.val_injective
  letI : CharZero k := (RingHom.charZero_iff hinj).mpr inferInstance
  have key : ∀ N, ∀ Q : MvPolynomial (Fin n) k, Q.totalDegree ≤ N →
      eval₂ k.subtype t Q = 0 → Q = 0 := by
    intro N
    induction N with
    | zero =>
      intro Q hQ hQ0
      have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hQ)
      rw [hc, eval₂_C] at hQ0
      rw [hc, (map_eq_zero_iff _ hinj).mp hQ0, map_zero]
    | succ N ih =>
      intro Q hQ hQ0
      have hd : ∀ l, pderiv l Q = 0 := fun l => ih _
        (by have := totalDegree_pderiv_le_sub_one Q l; omega)
        (by rw [← derivation_eval2_eq_eval2_pderiv k.subtype t (δ l) (fun c => hk l c c.2) l (ht l) Q, hQ0,
              map_zero])
      have hc := eq_C_of_forall_pderiv_eq_zero Q hd
      rw [hc, eval₂_C] at hQ0
      rw [hc, (map_eq_zero_iff _ hinj).mp hQ0, map_zero]
  exact key _ P le_rfl hP

theorem θ'_indep (h : isHyperplaneMomentData K d HH D' u M x) (y : Y)
    (P : MvPolynomial (Fin d) (pointCoordSubfield K d HH u y))
    (hP : eval₂ (pointCoordSubfield K d HH u y).subtype (fun l => extensionVar K d HH l.succ) P = 0) :
    P = 0 := by
  letI : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  letI : CharZero HH :=
    (RingHom.charZero_iff (algebraMap (GaussCompletion K d) HH).injective).mp inferInstance
  exact indep_der _ _ (hyperplaneDerivation D' (u y)) (fun l c hc => hyperplaneDerivation_F h y l c hc)
    (fun l m => hyperplaneDerivation_θ h (u y) l m) P hP

theorem varPointField_eq_closure_pointCoordSubfield_union (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    thetaPointCoordSubfield K d HH u y = Subfield.closure ((pointCoordSubfield K d HH u y : Set HH) ∪
      Set.range (fun l : Fin d => extensionVar K d HH l.succ)) := by
  apply le_antisymm
  · refine Subfield.closure_le.mpr ?_
    have hF : ∀ z ∈ pointCoordSubfield K d HH u y, z ∈ Subfield.closure ((pointCoordSubfield K d HH u y : Set HH) ∪
        Set.range (fun l : Fin d => extensionVar K d HH l.succ)) :=
      fun z hz => Subfield.subset_closure (Or.inl hz)
    have hθ : ∀ j, extensionVar K d HH j ∈ Subfield.closure ((pointCoordSubfield K d HH u y : Set HH) ∪
        Set.range (fun l : Fin d => extensionVar K d HH l.succ)) := by
      intro j
      refine Fin.cases ?_ (fun l => Subfield.subset_closure (Or.inr ⟨l, rfl⟩)) j
      rw [extensionVar_zero_eq_neg_sum h y]
      exact neg_mem (sum_mem fun l _ => mul_mem (Subfield.subset_closure (Or.inr ⟨l, rfl⟩))
        (hF _ (u_mem_F y _)))
    have hpoly : ∀ p : MvPolynomial (Fin (d + 1)) K,
        ratFuncToExtension K d HH (algebraMap _ (MvRationalFunctionField K d) p) ∈ Subfield.closure
          ((pointCoordSubfield K d HH u y : Set HH) ∪
            Set.range (fun l : Fin d => extensionVar K d HH l.succ)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        exact hF _ (κ_mem_F y a)
      | add p q hp hq =>
        rw [map_add, map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        exact mul_mem hp (hθ i)
    rintro _ (⟨r, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) r
      rw [map_div₀]
      exact div_mem (hpoly p) (hpoly q)
    · exact hF _ (u_mem_F y j)
  · refine Subfield.closure_le.mpr ?_
    rintro _ (hz | ⟨l, rfl⟩)
    · exact F_le_Ω y hz
    · exact θ_mem_Ω y _

end
