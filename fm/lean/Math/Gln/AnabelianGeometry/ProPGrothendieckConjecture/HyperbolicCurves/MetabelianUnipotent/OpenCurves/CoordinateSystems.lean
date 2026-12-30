import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open scoped Matrix commutatorElement
theorem eq_zero_of_trace_mul_spanning_eq_zero {Λ K B I : Type} [CommRing Λ] [Field K] [CommRing B] [IsDomain B] {r : ℕ} (ev : Λ →+* K) (γ : Λ →+* B) (k : ∀ φ, γ φ = 0 → ev φ = 0) (a : I → Matrix (Fin r) (Fin r) Λ)
    (sp : Submodule.span K (Set.range fun i => (a i).map ev) = ⊤) {C : Matrix (Fin r) (Fin r) B} (h : ∀ i, (C * (a i).map γ).trace = 0) : C = 0 := by
  obtain ⟨κ, n, -, s, li⟩ := exists_linearIndependent' K fun i => (a i).map ev
  have := li.finite
  have := Fintype.ofFinite κ
  have c := finrank_span_eq_card li
  rw [s, sp, finrank_top, Module.finrank_matrix] at c
  let q : Fin r × Fin r ≃ κ := Fintype.equivOfCardEq (by simpa using c)
  let W : Matrix (Fin r × Fin r) (Fin r × Fin r) Λ := .of fun u v => a (n (q u)) v.2 v.1
  have d : (W.map γ).det ≠ 0 := fun o => by
    obtain ⟨v, v0, z⟩ := Matrix.exists_vecMul_eq_zero_iff.2 ((ev.map_det W).symm.trans (k _ ((γ.map_det W).trans o)))
    exact v0 (funext (Fintype.linearIndependent_iff.1 (li.comp q q.injective) v (Matrix.ext fun i j => by
      simpa [Matrix.vecMul, dotProduct, Matrix.sum_apply, W] using congrFun z (j, i))))
  have := Matrix.eq_zero_of_mulVec_eq_zero d (v := fun v => C v.1 v.2) (funext fun u => by
    simpa [Matrix.mulVec, dotProduct, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, W, mul_comm] using h (n (q u)))
  exact Matrix.ext fun i j => congrFun this (i, j)
theorem pow_scalar_of_commutators_scalar {K E : Type} [Field K] [Group E] {r : ℕ} (ρ : E →* Matrix (Fin r) (Fin r) K) {D : Set E} (sp : Submodule.span K (ρ '' D) = ⊤) {g : E} (h : ∀ k ∈ D, ∃ c : K, ρ ⁅g, k⁆ = c • 1) :
    ∃ c : K, ρ (g ^ r) = c • 1 := by
  have a : ∀ M ∈ Submodule.span K (ρ '' D), Commute M (ρ (g ^ r)) := fun M m => by
    refine Submodule.span_induction (p := fun M _ => Commute M (ρ (g ^ r))) ?_ (.zero_left _) (fun _ _ _ _ => .add_left) (fun c _ _ o => o.smul_left c) m
    rintro _ ⟨k, m, rfl⟩
    obtain ⟨c, e⟩ := h k m
    have e1 : ρ g * ρ k = c • (ρ k * ρ g) := by
      rw [← one_mul (ρ k * ρ g), ← smul_mul_assoc, ← e, ← map_mul, ← map_mul, ← map_mul, commutatorElement_def]; congr 1; group
    have e2 : c ^ r = 1 := by
      have := congrArg Matrix.det e1
      rw [Matrix.det_smul, Matrix.det_mul_comm, ← map_mul, Fintype.card_fin] at this
      exact (mul_eq_right₀ ((Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit _).map ρ)).ne_zero).1 this.symm
    have e3 : ∀ n, ρ g ^ n * ρ k = c ^ n • (ρ k * ρ g ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n i => rw [pow_succ', mul_assoc, i, mul_smul_comm, ← mul_assoc, e1, smul_mul_assoc, smul_smul, mul_assoc, pow_succ]
    exact show _ = _ by rw [map_pow, e3, e2, one_smul]
  obtain ⟨c, e⟩ := Matrix.mem_range_scalar_of_commute_single (M := ρ (g ^ r)) fun i j _ => a _ (sp.ge trivial)
  exact ⟨c, by rw [← e, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
theorem exists_coordinate_change {B M : Type} [CommRing B] [IsDomain B] [CharZero B] [AddCommGroup M] [Module B M] (Z : Submodule B M) {r n : ℕ} (R : M →ₗ[B] Fin r → B) (P : M →ₗ[B] Fin n → B) {D : B} (D0 : D ≠ 0) (F : Fin n → M) {o : M}
    (f1 : ∀ k, F k ∈ Z) (f2 : ∀ k, P (F k) = Pi.single k D) (hT : ∀ a (T : M →ₗ[B] Fin a → B), T o = 0 → ∀ c ∈ Z, ∀ j, D * T c j = ∑ k, T (F k) j * P c k) (R0 : R o = 0) (P0 : P o = 0)
    (hR : ∀ d ∈ Z, R d = 0 → P d = 0) (b : Fin r → M) (b1 : ∀ k, b k ∈ Z) (b2 : (Matrix.of fun j k => R (b k) j).det ≠ 0) :
    r = n ∧ ∃ (T : Matrix (Fin r) (Fin n) B) (U : Matrix (Fin n) (Fin r) B) (c : B), c ≠ 0 ∧ (∀ C : Matrix (Fin r) (Fin r) B, U * C * T = 0 → C = 0) ∧
      ∀ f : M →ₗ[B] M, f o = o → (∀ d ∈ Z, f d ∈ Z) → ∀ d ∈ Z, c • R (f d) = (T * (Matrix.of fun j k => P (f (F k)) j) * U) *ᵥ R d := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix _ _ B, N = .of fun j k => R (b k) j := ⟨_, rfl⟩
  rw [← hN] at b2
  let T : Matrix _ _ B := .of fun j k => R (F k) j
  let V : Matrix _ _ B := .of fun j k => P (b k) j
  have t : ∀ c ∈ Z, D • R c = T *ᵥ P c := fun c m => funext (hT _ R R0 c m)
  have s : ∀ {a} (S : M →ₗ[B] Fin a → B) (w : Fin r → B), S (∑ k, w k • b k) = (Matrix.of fun j k => S (b k) j) *ᵥ w := fun S w => funext fun j => by simp [Matrix.mulVec, dotProduct, mul_comm]
  have u : ∀ c ∈ Z, N.det • P c = (V * N.adjugate) *ᵥ R c := fun c m => by
    have := hR _ (sub_mem (Z.smul_mem N.det m) (sum_mem (t := .univ) fun k _ => Z.smul_mem ((N.adjugate *ᵥ R c) k) (b1 k))) (by
      rw [map_sub, s, ← hN, Matrix.mulVec_mulVec, Matrix.mul_adjugate, map_smul, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self])
    rwa [map_sub, s, map_smul, Matrix.mulVec_mulVec, sub_eq_zero] at this
  have e1 : T * (V * N.adjugate) = (D * N.det) • (1 : Matrix _ _ B) := by
    rw [← Matrix.mul_assoc, show T * V = D • N from Matrix.ext fun j k => by rw [hN]; exact (congrFun (t _ (b1 k)) j).symm, Matrix.smul_mul, Matrix.mul_adjugate, smul_smul]
  generalize V * N.adjugate = U at u e1
  have e2 : U * T = (D * N.det) • (1 : Matrix _ _ B) := Matrix.ext fun j k => (congrFun (u _ (f1 k)) j).symm.trans (by simp [f2, Matrix.one_apply, Pi.single_apply, mul_comm])
  have c0 := mul_ne_zero D0 b2
  refine ⟨?_, T, U, D * (D * N.det), mul_ne_zero D0 c0, fun C z => ?_, fun f a a' d m => ?_⟩
  · have := Matrix.trace_mul_comm T U
    simpa [e1, e2, D0, b2] using this
  · have : T * U * C * (T * U) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc T, Matrix.mul_assoc T, z, Matrix.mul_zero, Matrix.zero_mul]
    simpa [e1, D0, b2] using this
  · have : D • P (f d) = (Matrix.of fun j k => P (f (F k)) j) *ᵥ P d := funext (hT _ (P ∘ₗ f) (by rw [LinearMap.comp_apply, a, P0]) d m)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← u d m, Matrix.mulVec_smul, ← this, Matrix.mulVec_smul, Matrix.mulVec_smul, ← t _ (a' d m), smul_smul, smul_smul]
    congr 1; ring
end ProPGrothendieck.HyperbolicCurves
