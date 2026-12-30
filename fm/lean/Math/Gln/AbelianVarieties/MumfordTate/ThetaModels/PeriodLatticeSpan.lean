import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.Rational
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.HodgeFormCriterion
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Eigenbasis

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

variable {n : ℕ} {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

theorem tateMatrix_intertwine_lattice_basis_change (u : V →+ A) (b : Module.Basis (Fin n) ℤ u.ker) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ a j, L.symm (b j) a = M a j) ∧ M.det ≠ 0 ∧ ∀ (l : ℕ) [Fact l.Prime] (φ : A →+ A)
      (R R' : Matrix (Fin n) (Fin n) ℤ_[l]), IsTateMatrix u (fun i => (b i : V)) l φ R →
      (∀ ν, ∃ U : Matrix (Fin n) (Fin n) ℤ,
        U.map (Int.cast : ℤ → ZMod (l ^ ν)) = R'.map (PadicInt.toZModPow ν) ∧
        ∀ m : Fin n → ℤ, φ (u (L fun a => (m a : ℝ) / (l ^ ν : ℕ)))
          = u (L fun a => ((U *ᵥ m) a : ℝ) / (l ^ ν : ℕ))) →
      R' * M.map (↑) = M.map (↑) * R := by
  have ex : ∀ a j, ∃ m : ℤ, L.symm (b j) a = m := fun a j =>
    h₁ _ (by rw [L.apply_symm_apply]; exact (b j).2) a
  choose M hM using ex
  have hL : ∀ (t : ℝ) (c : Fin n → ℤ), (L fun a => (((Matrix.of M) *ᵥ c) a : ℝ) / t)
      = t⁻¹ • ∑ i, c i • (b i : V) := fun t c => by
    rw [← L.eq_symm_apply, map_smul, map_sum]
    funext a
    simp only [map_zsmul, Pi.smul_apply, Finset.sum_apply, hM, Matrix.mulVec, dotProduct,
      Matrix.of_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [div_eq_inv_mul]
    simp [mul_comm, hM]
  refine ⟨Matrix.of M, hM, fun h => ?_, fun l _ φ R R' hR hU => ?_⟩
  · obtain ⟨c, hc, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have e := hL 1 c
    rw [h0] at e
    have e' : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      push_cast
      have z : (fun a : Fin n => (((0 : Fin n → ℤ) a : ℤ) : ℝ) / 1) = 0 := by funext a; simp
      rw [z, map_zero, inv_one, one_smul] at e
      exact e.symm
    exact hc (funext (Fintype.linearIndependent_iff.1 b.linearIndependent c e'))
  · ext1 a j
    refine PadicInt.ext_of_toZModPow.1 fun ν => ?_
    obtain ⟨U, hU1, hU2⟩ := hU ν
    have hN : l ^ ν ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have hN' : ((l ^ ν : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN
    haveI : NeZero (l ^ ν) := ⟨hN⟩
    have e := hU2 (Matrix.of M *ᵥ Pi.single j 1)
    have s : ∑ i, (Pi.single j 1 : Fin n → ℤ) i • (b i : V) = b j := by
      simp [Pi.single_apply]
    rw [hL, s, (tateMatrix_iff_forall_toZModPow ..).1 hR ν j, ← hL, ← sub_eq_zero, ← map_sub, ← map_sub] at e
    obtain ⟨m, hm⟩ := h₁ _ e a
    rw [Pi.sub_apply, ← sub_div, div_eq_iff hN', ← Int.cast_natCast (R := ℝ) (l ^ ν),
      ← Int.cast_sub, ← Int.cast_mul, Int.cast_inj] at hm
    have e2 := congrArg (Int.cast : ℤ → ZMod (l ^ ν)) hm
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, Int.cast_sub,
      sub_eq_zero, Matrix.mulVec_single_one] at e2
    have hU3 : ∀ i, ((U a i : ℤ) : ZMod (l ^ ν)) = PadicInt.toZModPow ν (R' a i) := fun i =>
      congrFun (congrFun hU1 a) i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, hU3, Matrix.col_apply] at e2
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, map_intCast]
    exact e2.symm


theorem hasDerivAt_tensor_action {J : Type} [Fintype J] [DecidableEq J] (w : Ten ℝ J n) {M : ℝ → Mat ℝ n}
    {X : Mat ℝ n} {t : ℝ} (h : ∀ i j, HasDerivAt (fun s => M s i j) ((M t * X) i j) t) (I) :
    HasDerivAt (fun s => ev w (M s) I) (der X (ev w (M t)) I) t := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun (i : J → Fin n) _ =>
    (HasDerivAt.fun_finset_prod (u := Finset.univ) fun s _ => h (i s) (I s)).const_mul (w i)
  refine HasDerivAt.congr_deriv this (Eq.symm ?_)
  simp only [der, ev, Finset.mul_sum, Finset.sum_mul, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (J → Fin n)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), Function.update_self,
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
  ring

theorem circle_action_eq_normSq_pow_iff_derivation_eq_zero {k : ℕ} {ξ : Mat ℝ n} (hξ : ξ * ξ = -1) (w : Ten ℝ (Fin (2 * k)) n) :
    (∀ z : ℂ, ev w (z.re • 1 + z.im • ξ) = normSq z ^ k • w) ↔ der ξ w = 0 := by
  let R : ℝ → Mat ℝ n := fun t => Real.cos t • 1 + Real.sin t • ξ
  have hR : ∀ t I, HasDerivAt (fun s => ev w (R s) I) (ev (der ξ w) (R t) I) t := fun t I => by
    rw [← der_ev (X' := ξ) (by simp [R, add_mul, mul_add])]
    refine hasDerivAt_tensor_action w (fun i j => ?_) I
    have := ((Real.hasDerivAt_cos t).mul_const ((1 : Mat ℝ n) i j)).add
      ((Real.hasDerivAt_sin t).mul_const (ξ i j))
    refine HasDerivAt.congr_deriv this ?_
    simp only [R, add_mul, smul_mul_assoc, hξ, one_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul]
    ring
  have R0 : R 0 = 1 := by simp [R]
  constructor
  · intro h
    funext I
    have h1 : (fun s => ev w (R s) I) = fun _ => w I := funext fun s => by
      have := h ⟨Real.cos s, Real.sin s⟩
      rw [normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_pow, one_smul] at this
      exact congrFun this I
    have h2 := hR 0 I
    rw [h1, R0, ev_one] at h2
    exact h2.unique (hasDerivAt_const _ _)
  · intro h z
    have h1 : ∀ t, ev w (R t) = w := fun t => funext fun I => by
      have := is_const_of_deriv_eq_zero (fun s => (hR s I).differentiableAt)
        (fun s => by rw [(hR s I).deriv, h]; simp [ev]) t 0
      simpa only [R0, ev_one] using this
    have h2 : z.re • (1 : Mat ℝ n) + z.im • ξ = ‖z‖ • R (arg z) := by
      simp only [R, smul_add, smul_smul, norm_mul_cos_arg, norm_mul_sin_arg]
    rw [h2, ev_smul_right, h1, Fintype.card_fin, pow_mul, normSq_eq_norm_sq]

theorem eval_eq_smul_iff_of_intertwining {S J : Type} [Field S] [Fintype J] [DecidableEq J] {M R R' : Mat S n}
    (hM : M.det ≠ 0) (h : R' * M = M * R) {w w' : Ten S J n} {d : S} (hd : d ≠ 0)
    (hw : ev w' M = d • w) (c : S) : ev w' R' = c • w' ↔ ev w R = c • w := by
  obtain ⟨P, hP⟩ := exists_evLin (J := J) M
  obtain ⟨Q, hQ⟩ := exists_evLin (J := J) R
  have inj : Function.Injective P := fun x y e => by
    have := congrArg (ev · M⁻¹) e
    simpa only [hP, ev_mul, mul_nonsing_inv _ hM.isUnit, ev_one] using this
  rw [← inj.eq_iff, map_smul, hP, hP, ev_mul, h, ← ev_mul, hw, ← hQ, map_smul, hQ, smul_comm c,
    (smul_right_injective _ hd).eq_iff]

theorem mem_hodgeForms_iff_of_tate_iff_hodge {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (u : (Fin g → ℂ) →+ A)
    (hu : Function.Surjective u) (b : Module.Basis (Fin n) ℤ u.ker)
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m)
    {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A) (X : GalRep K n)
    (hrel : ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 → ∃ U : Mat ℤ n, (∃ h : G γ.toRingEquiv,
      ∀ m : Fin n → ℤ, φ _ h (u (L fun a => (m a : ℝ) / N)) = u (L fun a => ((U *ᵥ m) a : ℝ) / N)) ∧
      U.map (Int.cast : ℤ → ZMod N) = X.r N γ)
    {ξ : Mat ℝ n} (hξ : ∀ x, L (ξ *ᵥ x) = I • L x) {k l : ℕ} [hl : Fact l.Prime]
    (hT : ∀ w : Ten ℤ (Fin (2 * k)) n, TateAt X l k w ↔ IsHodgeTensor ξ k w) (w : Ten ℚ (Fin (2 * k)) n) :
    w ∈ HodgeForms (fun i => (b i : Fin g → ℂ)) k ↔
      (fun i => (w i : ℚ_[l])) ∈ TateForms u (fun i => (b i : Fin g → ℂ)) φ l k := by
  obtain ⟨M, hb, hM, hint⟩ := tateMatrix_intertwine_lattice_basis_change u b L h₁
  have det : ∀ (S : Type) [Field S] [CharZero S], (M.map (Int.cast : ℤ → S)).det ≠ 0 :=
    fun S _ _ => by rw [← Int.cast_det]; exact Int.cast_ne_zero.mpr hM
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (ev w (M.map (Int.cast : ℤ → ℚ))⁻¹)
  choose w' hw' using hd
  have d0 : (d : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have e0 : ev (fun i => (w' i : ℚ)) (M.map Int.cast) = ((d : ℤ) : ℚ) • w := by
    obtain ⟨P, hP⟩ := exists_evLin (J := Fin (2 * k)) (M.map (Int.cast : ℤ → ℚ))
    have : (fun i => (w' i : ℚ)) = ((d : ℤ) : ℚ) • ev w (M.map (Int.cast : ℤ → ℚ))⁻¹ :=
      funext fun i => by simpa using hw' i
    rw [this, ← hP, map_smul, hP, ev_mul, nonsing_inv_mul _ (det ℚ).isUnit, ev_one]
  have e1 : ∀ (S : Type) [Field S] [CharZero S], ev (fun i => (w' i : S)) (M.map Int.cast)
      = ((d : ℤ) : S) • fun i => (w i : S) := fun S _ _ => funext fun i => by
    have := congrArg (Rat.cast : ℚ → S) (congrFun e0 i)
    simpa [ev] using this
  have sq : ξ * ξ = -1 := by
    refine Matrix.ext_iff_mulVec.2 fun x => L.injective ?_
    rw [← mulVec_mulVec, hξ, hξ, smul_smul, I_mul_I, neg_mulVec, one_mulVec, map_neg, neg_one_smul]
  have hz : ∀ (z : ℂ) x, L ((z.re • 1 + z.im • ξ) *ᵥ x) = z • L x := fun z x => by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, map_add, map_smul, map_smul, hξ]
    conv_rhs => rw [← re_add_im z]
    rw [add_smul, mul_smul, coe_smul, coe_smul]
  have hod : ∀ z h, IsHodgeMatrix (fun i => (b i : Fin g → ℂ)) z h ↔
      (z.re • 1 + z.im • ξ) * M.map Int.cast = M.map Int.cast * h := fun z h => by
    rw [← Matrix.ext_iff, forall_comm]
    refine forall_congr' fun j => ?_
    beta_reduce
    rw [← L.apply_symm_apply (b j), ← hz, ← L.eq_symm_apply, map_sum, funext_iff]
    refine forall_congr' fun a => ?_
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, hb, smul_eq_mul, Matrix.mul_apply,
      mulVec, dotProduct, map_apply, mul_comm]
  have left : w ∈ HodgeForms (fun i => (b i : Fin g → ℂ)) k ↔ IsHodgeTensor ξ k w' := by
    have a1 : IsHodgeTensor ξ k w' ↔ der ξ (fun i => (w' i : ℝ)) = 0 :=
      ⟨fun h => h.elim (fun h => by rw [h]; funext i; simp [der]) fun h => h.2,
        fun h => .inr ⟨Fintype.card_fin _, h⟩⟩
    rw [a1, ← circle_action_eq_normSq_pow_iff_derivation_eq_zero sq]
    refine forall_congr' fun z => ⟨fun h => ?_, fun h h' hh => ?_⟩
    · have : (z.re • 1 + z.im • ξ) * M.map Int.cast = M.map Int.cast *
          ((M.map (Int.cast : ℤ → ℝ))⁻¹ * ((z.re • 1 + z.im • ξ) * M.map Int.cast)) := by
        rw [mul_nonsing_inv_cancel_left _ _ (det ℝ).isUnit]
      exact (eval_eq_smul_iff_of_intertwining (det ℝ) this (Int.cast_ne_zero.2 d0) (e1 ℝ) _).2
        (funext (h _ ((hod _ _).2 this)))
    · exact congrFun ((eval_eq_smul_iff_of_intertwining (det ℝ) ((hod _ _).1 hh) (Int.cast_ne_zero.2 d0) (e1 ℝ) _).1 h)
  rw [left, ← hT]
  obtain ⟨R', hR'⟩ := X.exists_padic l
  have key : ∀ (γ : ℂ ≃ₐ[K] ℂ) (h : G γ.toRingEquiv) R,
      IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (φ _ h) R →
      (R' γ).map ((↑) : ℤ_[l] → ℚ_[l]) * M.map (Int.cast : ℤ → ℚ_[l])
        = M.map (Int.cast : ℤ → ℚ_[l]) * R.map (↑) := by
    intro γ h R hR
    have := hint l (φ _ h) R (R' γ) hR fun ν => by
      obtain ⟨U, ⟨h', hU⟩, hU'⟩ := hrel γ (l ^ ν) (pow_ne_zero _ hl.out.ne_zero)
      exact ⟨U, hU'.trans (hR' γ ν).symm, hU⟩
    have h2 := congrArg (fun Z => Matrix.map Z (PadicInt.Coe.ringHom (p := l))) this
    simp only [Matrix.map_mul] at h2
    convert h2 using 2 <;> first | rfl | (ext i j; simp)
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨K ⊔ F, inferInstance, fun σ hG hσ R hR => ?_⟩
    let γ : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ) fun z =>
      hσ z ((le_sup_left : K ≤ K ⊔ F) z.2)
    exact congrFun ((eval_eq_smul_iff_of_intertwining (det _) (key γ hG R hR) (Int.cast_ne_zero.2 d0) (e1 _) _).1
      ((fixMod_iff X (hR' γ) k w').1 (h γ fun z hz => hσ z ((le_sup_right : F ≤ K ⊔ F) hz))))
  · rintro ⟨F, hF, h⟩
    refine ⟨F, hF, fun γ hγ => (fixMod_iff X (hR' γ) k w').2 ?_⟩
    obtain ⟨U, ⟨hG, -⟩, -⟩ := hrel γ 1 one_ne_zero
    obtain ⟨R, hR, -⟩ := existsUnique_tateMatrix u hu b l (φ _ hG)
    exact (eval_eq_smul_iff_of_intertwining (det _) (key γ hG R hR) (Int.cast_ne_zero.2 d0) (e1 _) _).2
      (funext (h _ hG hγ R hR))

theorem span_kernel_basis_eq_top (u : V →+ A) (b : Module.Basis (Fin n) ℤ u.ker) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m) :
    Submodule.span ℝ (Set.range fun i => (b i : V)) = ⊤ := by
  obtain ⟨M, hb, hM, -⟩ := tateMatrix_intertwine_lattice_basis_change u b L h₁
  have det : IsUnit (M.map (Int.cast : ℤ → ℝ)).det := by
    rw [← Int.cast_det]; exact (Int.cast_ne_zero.mpr hM).isUnit
  refine eq_top_iff.2 fun v _ => (Submodule.mem_span_range_iff_exists_fun ℝ).2
    ⟨(M.map Int.cast)⁻¹ *ᵥ L.symm v, L.symm.injective ?_⟩
  conv_rhs => rw [← one_mulVec (L.symm v), ← mul_nonsing_inv _ det, ← mulVec_mulVec]
  generalize (M.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ L.symm v = y
  funext a
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hb, smul_eq_mul, mulVec,
    dotProduct, map_apply, mul_comm]

end MumfordTateTateForms
