import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.CommutantScalar

noncomputable section
namespace ProPGrothendieck.IR
open Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {F : Type} [Field F] {h : ℕ}
def y1C : (Fin h ⊕ Fin h → F) →ₗ[F] Fin h ⊕ Fin h → F⟦X⟧ := (Algebra.linearMap F F⟦X⟧).compLeft _
def y1c (n : ℕ) : (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F] Fin h ⊕ Fin h → F := (coeff n).compLeft _
theorem constVector_apply (w : Fin h ⊕ Fin h → F) (i) : y1C w i = C (w i) := rfl
theorem coeffVector_apply₂ (n) (w : Fin h ⊕ Fin h → F⟦X⟧) (i) : y1c n w i = coeff n (w i) := rfl
theorem y1_m0 (a b : F⟦X⟧) : coeff 0 (a * b) = coeff 0 a * coeff 0 b := by simp
theorem y1_m1 (a b : F⟦X⟧) : coeff 1 (a * b) = coeff 0 a * coeff 1 b + coeff 1 a * coeff 0 b := by simp [coeff_one_mul, add_comm, mul_comm]
section
variable (a : F⟦X⟧) (y z : Fin h ⊕ Fin h → F⟦X⟧) (w : Fin h ⊕ Fin h → F) (M : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F⟦X⟧)
theorem y1_s0 : y1c 0 (a • y) = coeff 0 a • y1c 0 y := funext fun _ => y1_m0 ..
theorem y1_s1 : y1c 1 (a • y) = coeff 0 a • y1c 1 y + coeff 1 a • y1c 0 y := funext fun _ => y1_m1 ..
theorem y1_v0 : y1c 0 (M *ᵥ y) = M.map (coeff 0) *ᵥ y1c 0 y := funext fun _ => by simp only [coeffVector_apply₂, mulVec, dotProduct, map_sum, y1_m0, map_apply]
theorem y1_v1 : y1c 1 (M *ᵥ y) = M.map (coeff 0) *ᵥ y1c 1 y + M.map (coeff 1) *ᵥ y1c 0 y := funext fun _ => by
  simp only [coeffVector_apply₂, mulVec, dotProduct, map_sum, y1_m1, map_apply, Finset.sum_add_distrib, Pi.add_apply]
theorem y1_u0 : coeff 0 (mu y z) = mu (y1c 0 y) (y1c 0 z) := by simp only [mu, map_sum, map_sub, y1_m0, coeffVector_apply₂]
theorem y1_u1 : coeff 1 (mu y z) = mu (y1c 0 y) (y1c 1 z) + mu (y1c 1 y) (y1c 0 z) := by
  simp only [mu, map_sum, map_sub, y1_m1, coeffVector_apply₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem y1_C0 : y1c 0 (y1C w) = w := funext fun _ => coeff_zero_C _
theorem y1_C1 : y1c 1 (y1C w) = 0 := funext fun _ => by simp [coeffVector_apply₂, constVector_apply]
theorem y1_dec : ∃ r, y = y1C (y1c 0 y) + (X : F⟦X⟧) • r := ⟨fun i => mk fun p => coeff (p + 1) (y i), funext fun i => (eq_X_mul_shift_add_const (y i)).trans (by simp [constVector_apply, coeffVector_apply₂, add_comm])⟩
theorem y1_can (e : (X : F⟦X⟧) • y = (X : F⟦X⟧) • z) : y = z := funext fun i => mul_left_cancel₀ X_ne_zero (congrFun e i)
end
theorem mu_add_smul_left₂ {R : Type} [CommRing R] (a b : R) (y z u : Fin h ⊕ Fin h → R) : mu (a • y + b • z) u = a * mu y u + b * mu z u := by
  simp only [mu, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem y1_as {R : Type} [CommRing R] (y z : Fin h ⊕ Fin h → R) : mu y z = -mu z y := by
  simp only [mu, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable (o : Fin h) (ξ x : Fin h ⊕ Fin h → F) (E : Module.End F (Fin h ⊕ Fin h → F)) {N : Type} (J : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F)
  (D : N → (Fin h ⊕ Fin h → F) →ₗ[F] Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F) (J₂ J₃ : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F⟦X⟧) (Y : Fin h ⊕ Fin h → F⟦X⟧)
def y1H (T : (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F⟦X⟧] (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F⟦X⟧] Fin h ⊕ Fin h → F⟦X⟧) (d : F⟦X⟧) : Prop := ∀ w, mu x w = 0 → (∃ a : F⟦X⟧, T (y1C w) (y1C ξ) - d • y1C (E w) = a • Y) ∧ ∀ u, mu ξ u = 0 →
  (∃ r, mu Y (T (y1C w) (y1C u)) + d * C (mu (E w) u) = d * X * r) ∧ ∀ k, ∃ (a : F⟦X⟧) (r : _ → F⟦X⟧), J₃ k *ᵥ T (y1C w) (y1C u) + d • y1C (D k w *ᵥ u) - T (J₂ k *ᵥ y1C w) (y1C (J k *ᵥ u)) - (d * X) • r = a • Y
def y1T (T : (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F⟦X⟧] (Fin h ⊕ Fin h → F⟦X⟧) →ₗ[F⟦X⟧] Fin h ⊕ Fin h → F⟦X⟧) (n : ℕ) (w : Fin h ⊕ Fin h → F) : Module.End F (Fin h ⊕ Fin h → F) :=
  y1c n ∘ₗ (T (y1C w)).restrictScalars F ∘ₗ y1C
theorem coeffVector_bilinear_constVector (T) (n) (w u : Fin h ⊕ Fin h → F) : y1c n (T (y1C w) (y1C u)) = y1T T n w u := rfl
variable {o ξ x E J D J₂ J₃ Y}
theorem y1_core (n : ξ (.inl o) ≠ 0) (n' : x (.inl o) ≠ 0) (y0 : y1c 0 Y = ξ) (y1 : y1c 1 Y = E x) (j0 : ∀ k, (J₃ k).map (coeff 0) = J k) (j1 : ∀ k, (J₃ k).map (coeff 1) = D k x) (j3 : ∀ k, J₃ k *ᵥ Y = Y)
    (i0 : ∀ k, (J₂ k).map (coeff 0) = 1) (i1 : ∀ k w, mu x w = 0 → mu (y1C x) (J₂ k *ᵥ y1C w) = 0) (jp : ∀ k u, mu ξ u = 0 → mu ξ (J k *ᵥ u) = 0)
    (sp : Submodule.span F {A | ∃ k, isInducedOnOrthogonalQuotient ξ (J k) A} = ⊤) (m : ℕ) : ∀ T d, coeff m d ≠ 0 → y1H ξ x E J D J₂ J₃ Y T d → T (Pi.single (.inr o) 1) = 0 → (∀ w, T w (Pi.single (.inr o) 1) = 0) → (∀ w u, T w u (.inl o) = 0) →
    ∃ (e : F) (l : _ → F), (e ≠ 0 ∨ ∃ w, mu x w = 0 ∧ l w ≠ 0) ∧ ∀ w, mu x w = 0 → y1D ξ (E (l w • x + e • w)) J fun k => D k (l w • x + e • w) := by
  have i2 : ∀ k w, mu x w = 0 → ∃ w' r, mu x w' = 0 ∧ J₂ k *ᵥ y1C w = y1C w + (X : F⟦X⟧) • (y1C w' + (X : F⟦X⟧) • r) := fun k w p => by
    obtain ⟨r, e⟩ := y1_dec (J₂ k *ᵥ y1C w)
    obtain ⟨r', e'⟩ := y1_dec r
    rw [y1_v0, i0, y1_C0, one_mulVec] at e
    refine ⟨_, r', ?_, e' ▸ e⟩
    simpa [e, y1_u1, y1_C0, y1_C1, y1_s1, show ∀ z : Fin h ⊕ Fin h → F, mu 0 z = 0 by simp [mu]] using congrArg (coeff 1) (i1 k w p)
  have k0 : ∀ k, J k *ᵥ ξ = ξ := fun k => by simpa only [y1_v0, j0, y0] using congrArg (y1c 0) (j3 k)
  have k1 : ∀ k, J k *ᵥ E x + D k x *ᵥ ξ = E x := fun k => by simpa only [y1_v1, j0, j1, y0, y1] using congrArg (y1c 1) (j3 k)
  have inj : ∀ a b : F, a • ξ = b • ξ → a = b := fun a b e => mul_right_cancel₀ n (congrFun e _)
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro T d dm H t1 t2 t3
  have q : ∀ w, mu x w = 0 → (∃ a a' : F, y1T T 0 w ξ - coeff 0 d • E w = a • ξ ∧ y1T T 1 w ξ - coeff 1 d • E w = a • E x + a' • ξ) ∧ (∀ u, mu ξ u = 0 → mu ξ (y1T T 0 w u) + coeff 0 d * mu (E w) u = 0 ∧
      (coeff 0 d = 0 → mu ξ (y1T T 1 w u) + mu (E x) (y1T T 0 w u) + coeff 1 d * mu (E w) u = 0)) ∧ ∀ k, ∃ w', mu x w' = 0 ∧ ∀ u, mu ξ u = 0 → ∃ a a' : F,
        J k *ᵥ y1T T 0 w u + coeff 0 d • D k w *ᵥ u - y1T T 0 w (J k *ᵥ u) = a • ξ ∧ (coeff 0 d = 0 →
          J k *ᵥ y1T T 1 w u + D k x *ᵥ y1T T 0 w u + coeff 1 d • D k w *ᵥ u - (y1T T 1 w (J k *ᵥ u) + y1T T 0 w' (J k *ᵥ u)) = a • E x + a' • ξ) := fun w p => by
    obtain ⟨⟨a, e⟩, f⟩ := H w p
    refine ⟨⟨coeff 0 a, coeff 1 a, by simpa only [map_sub, y1_s0, y1_C0, coeffVector_bilinear_constVector, y0] using congrArg (y1c 0) e,
      by simpa only [map_sub, y1_s1, y1_C0, y1_C1, coeffVector_bilinear_constVector, y0, y1, smul_zero, zero_add] using congrArg (y1c 1) e⟩, fun u p' => ?_, fun k => ?_⟩
    · obtain ⟨⟨r, e⟩, -⟩ := f u p'
      exact ⟨by simpa only [map_add, y1_u0, y1_m0, y0, coeffVector_bilinear_constVector, coeff_zero_C, coeff_zero_X, mul_zero, zero_mul] using congrArg (coeff 0) e, fun z => by
        simpa only [map_add, y1_u1, y1_m0, y1_m1, y0, y1, coeffVector_bilinear_constVector, coeff_zero_C, coeff_zero_X, mul_zero, zero_mul, z, zero_add] using congrArg (coeff 1) e⟩
    · obtain ⟨w', r', p', g⟩ := i2 k w p
      refine ⟨w', p', fun u p' => ?_⟩
      obtain ⟨a, r, e⟩ := (f u p').2 k
      simp only [g, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at e
      exact ⟨coeff 0 a, coeff 1 a, by simpa only [map_add, map_sub, y1_v0, y1_s0, y1_m0, y1_C0, y0, j0, coeffVector_bilinear_constVector, coeff_zero_X, mul_zero, zero_smul, add_zero, sub_zero] using congrArg (y1c 0) e, fun z => by
        simpa only [map_add, map_sub, y1_v1, y1_s0, y1_s1, y1_m0, y1_m1, y1_C0, y0, y1, j0, j1, coeffVector_bilinear_constVector, coeff_zero_X, coeff_one_X, mul_zero, zero_mul, zero_smul, add_zero, sub_zero, z, zero_add, one_smul] using congrArg (y1c 1) e⟩
  by_cases z : coeff 0 d ≠ 0
  · refine ⟨_, 0, .inl z, fun w p => ?_⟩
    obtain ⟨⟨a, -, q1, -⟩, q2, q3⟩ := q w p
    simp only [Pi.zero_apply, zero_smul, zero_add, map_smul]
    refine ⟨y1T T 0 w, fun u p' => by simpa using (congrArg _ (mu_add_smul_left₂ 0 _ 0 _ u)).trans (by simpa using (q2 u p').1), ⟨a, q1⟩, fun k => ⟨0, fun u p' => ?_⟩⟩
    obtain ⟨_, -, q3⟩ := q3 k
    obtain ⟨a, -, e, -⟩ := q3 u p'
    exact ⟨a, by rw [← e, smul_mulVec, zero_smul, sub_zero, add_comm]⟩
  rw [not_not] at z
  simp only [z, zero_smul, zero_mul, add_zero, sub_zero, true_implies] at q
  choose! l hl using fun w p => exists_scalar_of_commute_mod_line sp (y1T T 0 w) (fun u p' => ((q w p).2.1 u p').1) ((q w p).1.imp fun _ ⟨_, e⟩ => e.1) fun k u p' =>
    let ⟨_, _, e⟩ := (q w p).2.2 k; (e u p').imp fun _ ⟨_, e⟩ => e.1
  have hθ : ∀ w, mu x w = 0 → ∀ u, mu ξ u = 0 → y1T T 0 w u = l w • u - (l w * (ξ (.inl o))⁻¹ * u (.inl o)) • ξ := fun w p u p' => by
    obtain ⟨a, e⟩ := hl w p u p'
    have : 0 = l w * u (.inl o) + a * ξ (.inl o) := ((map_zero _).symm.trans (congrArg (coeff 0) (t3 _ _).symm)).trans (congrFun e (.inl o))
    rw [e, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
    linear_combination -this
  by_cases z' : ∃ w, mu x w = 0 ∧ l w ≠ 0
  · refine ⟨coeff 1 d, l, .inr z', fun w p => ?_⟩
    obtain ⟨⟨a, a', q0, q1⟩, q2, q3⟩ := q w p
    simp only [map_add, map_smul]
    let Z := y1T T 1 w + ((l w * (ξ (.inl o))⁻¹) • LinearMap.proj (.inl o) : _ →ₗ[F] F).smulRight (E x)
    have hZ : ∀ u, Z u = y1T T 1 w u + (l w * (ξ (.inl o))⁻¹ * u (.inl o)) • E x := fun _ => rfl
    refine ⟨Z, fun u p' => ?_, ⟨a', ?_⟩, fun k => ?_⟩
    · have := (q2 u p').2
      rw [hθ w p u p'] at this
      rw [hZ, mu_add_smul_left₂]
      simp only [← koszulMap_eq_mu, map_add, map_sub, map_smul, smul_eq_mul] at this ⊢
      simp only [koszulMap_eq_mu, y1_as ξ (E x)] at this ⊢
      linear_combination this
    · rw [hθ w p _ (mu_self_eq_zero _), inv_mul_cancel_right₀ n, sub_self, ← zero_smul F ξ] at q0
      rw [← inj _ _ q0] at q1
      rw [hZ, inv_mul_cancel_right₀ n]
      linear_combination (norm := module) q1
    · obtain ⟨w', p', q3⟩ := q3 k
      refine ⟨l w', fun u s => ?_⟩
      obtain ⟨b, b', e, e'⟩ := q3 u s
      rw [hθ w p u s, hθ w p _ (jp k u s), mulVec_sub, mulVec_smul, mulVec_smul, k0, sub_sub_sub_cancel_left, ← sub_smul] at e
      rw [hθ w p u s, hθ w' p' _ (jp k u s), mulVec_sub, mulVec_smul, mulVec_smul, ← inj _ _ e] at e'
      refine ⟨b' - l w' * (ξ (.inl o))⁻¹ * (J k *ᵥ u) (.inl o), ?_⟩
      rw [hZ, hZ, add_mulVec, smul_mulVec, smul_mulVec, mulVec_add, mulVec_smul]
      linear_combination (norm := module) e' + (l w * (ξ (.inl o))⁻¹ * u (.inl o)) • k1 k
  push Not at z'
  have sg : ∀ i (s : F), y1C (Pi.single i s : Fin h ⊕ Fin h → F) = (C s : F⟦X⟧) • Pi.single i 1 := fun i s => funext fun j => by simp [constVector_apply, Pi.single_apply, apply_ite C]
  have t0 : ∀ w u, y1c 0 (T (y1C w) (y1C u)) = 0 := fun w u => by
    have := hθ _ (mu_sub_smul_single_eq_zero n' w) _ (mu_sub_smul_single_eq_zero n u)
    rw [z' _ (mu_sub_smul_single_eq_zero n' w), ← coeffVector_bilinear_constVector, ← Pi.single_smul', ← Pi.single_smul'] at this
    simpa only [sg, t1, t2, map_sub, map_smul, smul_zero, sub_zero, zero_mul, zero_smul] using this
  choose t ht using fun i j => y1_dec (T (y1C (Pi.single i 1)) (y1C (Pi.single j 1)))
  simp only [t0, map_zero, zero_add] at ht
  simp only [sg, map_one, one_smul] at ht
  obtain ⟨T, rfl⟩ : ∃ T', T = (X : F⟦X⟧) • T' := ⟨(Pi.basisFun _ _).constr F⟦X⟧ fun i => (Pi.basisFun _ _).constr F⟦X⟧ (t i), (Pi.basisFun _ _).ext fun i => (Pi.basisFun _ _).ext fun j => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.Basis.constr_basis, Module.Basis.constr_basis, Pi.basisFun_apply, Pi.basisFun_apply, ht]⟩
  obtain ⟨d, rfl⟩ := X_dvd_iff.2 (coeff_zero_eq_constantCoeff_apply d ▸ z)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by rintro rfl; exact dm z)
  have dv : ∀ (A : _ → F⟦X⟧) (a : F⟦X⟧), (X : F⟦X⟧) • A = a • Y → ∃ a' : F⟦X⟧, A = a' • Y := fun A a e => by
    obtain ⟨a, rfl⟩ := X_dvd_iff.2 (coeff_zero_eq_constantCoeff_apply a ▸ inj (coeff 0 a) 0 (by simpa only [y1_s0, y0, coeff_zero_X, zero_smul] using congrArg (y1c 0) e.symm))
    exact ⟨a, y1_can _ _ (e.trans (mul_smul ..))⟩
  refine ih m m.lt_succ_self T d (coeff_succ_X_mul m d ▸ dm) (fun w p => ?_) (LinearMap.ext fun u => y1_can _ _ ((LinearMap.congr_fun t1 u).trans (smul_zero _).symm))
    (fun w => y1_can _ _ ((t2 w).trans (smul_zero _).symm)) fun w u => (mul_eq_zero.1 (t3 w u)).resolve_left X_ne_zero
  obtain ⟨⟨a, e⟩, f⟩ := H w p
  simp only [LinearMap.smul_apply] at e f
  refine ⟨dv _ a (by simpa only [smul_sub, smul_add, mul_smul] using e), fun u s => ⟨(f u s).1.imp fun r e => mul_left_cancel₀ X_ne_zero ?_, fun k => ?_⟩⟩
  · rw [← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, smul_eq_mul] at e
    linear_combination e
  · obtain ⟨a, r, e⟩ := (f u s).2 k
    rw [mulVec_smul] at e
    exact exists_comm.1 ⟨r, dv _ a (by simpa only [smul_sub, smul_add, mul_smul] using e)⟩
end ProPGrothendieck.IR
