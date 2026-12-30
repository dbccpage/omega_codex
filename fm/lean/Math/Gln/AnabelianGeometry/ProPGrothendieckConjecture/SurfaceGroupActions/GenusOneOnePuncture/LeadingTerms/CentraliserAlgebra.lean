import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.CommutantAlgebra

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open Matrix PowerSeries

theorem exists_eq_scalar_of_commute_powerSeries_family {K W T : Type} [Field K] [Fintype T] [DecidableEq T] (A : W → Matrix T T K⟦X⟧) (h0 : ∀ w x y, coeff 0 (A w x y) = 0)
    (hc : ∀ Z : Matrix T T K, (∀ w x y, ∑ i, Z x i * coeff 1 (A w i y) = ∑ i, coeff 1 (A w x i) * Z i y) → ∃ s, Z = scalar _ s)
    (Z : Matrix T T K⟦X⟧) (z : ∀ w, Z * A w = A w * Z) : ∃ s, Z = scalar _ s := by
  have step (Z : Matrix T T K⟦X⟧) (z : ∀ w, Z * A w = A w * Z) : ∃ s : K, Z.map (coeff 0) = scalar _ s := hc _ fun w x y => by
    simpa only [Matrix.mul_apply, map_sum, coeff_one_mul_powerSeries, h0, mul_zero, zero_mul, zero_add, add_zero, map_apply] using congrArg (fun P => coeff 1 (P x y)) (z w)
  have all (m : ℕ) : ∀ Z : Matrix T T K⟦X⟧, (∀ w, Z * A w = A w * Z) → ∃ s : K, Z.map (coeff m) = scalar _ s := by
    induction m with
    | zero => exact step
    | succ m ih =>
      intro Z z
      obtain ⟨s, e⟩ := step Z z
      have d : Z = (X : K⟦X⟧) • Z.map (fun f => mk fun i => coeff (i + 1) f) + scalar _ (C s) := Matrix.ext fun x y => by
        have := congrFun (congrFun e x) y
        rw [map_apply, scalar_apply, diagonal_apply, coeff_zero_eq_constantCoeff] at this
        rw [Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, scalar_apply, diagonal_apply, ← map_zero C, ← apply_ite C, ← this]
        exact eq_X_mul_shift_add_const _
      obtain ⟨t, k⟩ := ih (Z.map fun f => mk fun i => coeff (i + 1) f) fun w => by
        have := z w
        rw [d, add_mul, mul_add, (scalar_commute _ (fun _ => Commute.all _ _) _).eq, add_left_inj, smul_mul_assoc, mul_smul_comm] at this
        exact smul_right_injective _ X_ne_zero this
      exact ⟨t, .trans (Matrix.ext fun x y => by simp) k⟩
  choose s e using fun m => all m Z z
  refine ⟨mk s, Matrix.ext fun x y => PowerSeries.ext fun m => ?_⟩
  have := congrFun (congrFun (e m) x) y
  rw [map_apply, scalar_apply, diagonal_apply] at this
  rw [this, scalar_apply, diagonal_apply]
  split_ifs <;> simp

theorem exists_eq_scalar_of_commute_shift {K W J : Type} [Field K] [Fintype J] [DecidableEq J] [Unique J] (n : ℕ) [NeZero n] [Nontrivial (ZMod n)] (b : ZMod n → W → K)
    (hc : ∀ i j (r s : K), i ≠ j → (∀ w, r * b j w = s * b i w) → r = 0) (Z : Matrix (ZMod n × J) (ZMod n × J) K)
    (z : ∀ w x y, ∑ i, Z x i * (if i.1 = y.1 + 1 then b y.1 w else 0) = ∑ i, (if x.1 = i.1 + 1 then b i.1 w else 0) * Z i y) : ∃ s, Z = scalar _ s := by
  have e (i j w) : Z (i + 1, default) (j + 1, default) * b j w = Z (i, default) (j, default) * b i w := by
    simpa [Fintype.sum_prod_type, mul_comm] using z w (i + 1, default) (j, default)
  have nx (j) : Z (j + 1, default) (j + 1, default) = Z (j, default) (j, default) := by
    obtain ⟨i, h⟩ := exists_ne j
    exact sub_eq_zero.1 (hc i j _ 0 h fun w => by rw [sub_mul, e, sub_self, zero_mul])
  have al (m : ℕ) : Z (m, default) (m, default) = Z (0, default) (0, default) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, nx, ih]
  refine ⟨Z (0, default) (0, default), Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ => ?_⟩
  rw [Subsingleton.elim k default, Subsingleton.elim l default, scalar_apply, diagonal_apply, ← al i.val, ZMod.natCast_zmod_val]
  split_ifs with h
  · rw [h]
  · simpa using hc (i - 1) (j - 1) _ _ (fun q => h (by rw [sub_left_injective q])) (e (i - 1) (j - 1))

theorem eq_zero_of_mul_ratio_eq_mul_ratio {U W : Type} [CommRing U] [IsDomain U] (e e' : W → U) (u u' : U) (hu : u ≠ 0) (h : ∀ r s : U, (∀ w, r * e w = s * e' w) → r = 0) (r s : FractionRing U)
    (a : ∀ w, r * ((algebraMap U _ u)⁻¹ * algebraMap U _ (e w)) = s * ((algebraMap U _ u')⁻¹ * algebraMap U _ (e' w))) : r = 0 := by
  have hι := IsFractionRing.injective U (FractionRing U)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors U) ![r * (algebraMap U _ u)⁻¹, s * (algebraMap U _ u')⁻¹]
  obtain ⟨x, hx⟩ := hd 0
  obtain ⟨y, hy⟩ := hd 1
  simp only [Algebra.smul_def, cons_val_zero, cons_val_one] at hx hy
  have := h x y fun w => hι (by rw [map_mul, map_mul, hx, hy, mul_assoc, mul_assoc, mul_assoc, mul_assoc, a])
  simpa [this, hu, nonZeroDivisors.coe_ne_zero d] using hx
theorem exists_smul_sub_scalar_minors_eq {A U σ J W : Type} [CommRing A] [IsDomain A] [CommRing U] [IsDomain U] [Fintype σ] [DecidableEq σ] [Nontrivial σ] [Fintype J] [DecidableEq J] [Unique J] (n : ℕ) [NeZero n] [Nontrivial (ZMod n)]
    (φ : A →+* PowerSeries U) (b : σ → A) (N : W → Matrix σ σ A) (hN : ∀ w, N w *ᵥ b = 0) (P0 P1 : Matrix σ (Option (ZMod n × J)) U)
    (hb : ∀ l, (φ (b l)).coeff 0 = P0 l none ∧ (φ (b l)).coeff 1 = P1 l none) (hi : ∀ x, P0 *ᵥ x = 0 → x = 0) (hk : Fintype.card σ ≤ Fintype.card (Option (ZMod n × J)))
    (u : ZMod n → U) (hu : ∀ j, u j ≠ 0) (a e : ZMod n → W → Matrix J J U)
    (h : ∀ w j k, ∃ β β' : U, ∀ l, u j * ∑ m, (φ (N w l m)).coeff 0 * P0 m (some (j, k)) = u j * ∑ i, a j w i k * P0 l (some (j, i)) + β * P0 l none ∧
      u (j + 1) * (u j * ∑ m, ((φ (N w l m)).coeff 1 * P0 m (some (j, k)) + (φ (N w l m)).coeff 0 * P1 m (some (j, k))) - u j * ∑ i, a j w i k * P1 l (some (j, i)) - β * P1 l none -
        ∑ i, e j w i k * P0 l (some (j + 1, i))) = β' * P0 l none)
    (ha : ∀ j w k l, a j w k l = 0) (hc : ∀ i j k, i ≠ j → ∀ r s : U, (∀ w, r * e j w k k = s * e i w k k) → r = 0)
    (Z : Matrix σ σ A) (z1 : ∀ k l, (Z *ᵥ b) k * b l = (Z *ᵥ b) l * b k) (z2 : ∀ w k l m, (Z * N w - N w * Z) k m * b l = (Z * N w - N w * Z) l m * b k) :
    ∃ s t : A, s ≠ 0 ∧ ∀ k l m, (s • Z - scalar σ t) k m * b l = (s • Z - scalar σ t) l m * b k := by
  have hι := IsFractionRing.injective U (FractionRing U)
  have hc' := fun i j r s q => eq_zero_of_mul_ratio_eq_mul_ratio _ _ (u j) (u i) (hu j) (hc i j default q) r s
  generalize algebraMap U (FractionRing U) = ι at hι hc'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A →+* PowerSeries (FractionRing U), ∀ x k, (ψ x).coeff k = ι ((φ x).coeff k) :=
    ⟨(PowerSeries.map ι).comp φ, fun x k => by simp⟩
  obtain ⟨P, p, p0, p1⟩ : ∃ P : Matrix σ (Option (ZMod n × J)) (PowerSeries (FractionRing U)), (∀ l, P l none = ψ (b l)) ∧
      (∀ l x, (P l x).coeff 0 = ι (P0 l x)) ∧ ∀ l x, (P l x).coeff 1 = ι (P1 l x) := by
    refine ⟨of fun l x => x.elim (ψ (b l)) fun _ => PowerSeries.mk fun k => if k = 0 then ι (P0 l x) else ι (P1 l x), fun l => rfl, ?_, ?_⟩ <;> rintro l (_ | x)
    · exact (hψ _ _).trans (congrArg ι (hb l).1)
    · simp [PowerSeries.coeff_mk]
    · exact (hψ _ _).trans (congrArg ι (hb l).2)
    · simp [PowerSeries.coeff_mk]
  obtain ⟨G, hG, hP⟩ := exists_powerSeries_matrix_inverse ι hι P0 hi hk P p0
  obtain ⟨k0, h0⟩ : ∃ k0, ψ (b k0) ≠ 0 := by
    by_contra hn
    have := congrFun (congrFun hG none) none
    simp only [not_exists, not_not] at hn
    simp [Matrix.mul_apply, p, hn] at this
  obtain ⟨k1, h1⟩ := exists_ne k0
  have co : ∀ w x y, coeff 0 ((G * (N w).map ψ * P).submatrix some some x y) = 0 ∧ coeff 1 ((G * (N w).map ψ * P).submatrix some some x y) =
      if x.1 = y.1 + 1 then (ι (u y.1))⁻¹ * ι (e y.1 w default default) else 0 := (fun w ⟨i, k⟩ ⟨j, l⟩ => by
      obtain ⟨β, β', H⟩ := h w j l
      have u0 := (map_ne_zero_iff ι hι).2 (hu j)
      have u1 := (map_ne_zero_iff ι hι).2 (hu (j + 1))
      have := coeff_conj_matrix_column P G hG hP ((N w).map ψ) (some (j, l)) (fun x => x.elim (ι β / ι (u j)) fun y => if y.1 = j then ι (a j w y.2 l) else 0)
        (fun x => x.elim (ι β' / ι (u (j + 1)) / ι (u j)) fun y => if y.1 = j + 1 then (ι (u j))⁻¹ * ι (e j w y.2 l) else 0) (fun m => by
          have := congrArg ι (H m).1
          rw [sum_mul_option_elim_eq _ _ _ fun i => ι (a j w i l)]
          simp only [Matrix.map_apply, hψ, p0, map_mul, map_add, map_sum] at this ⊢
          apply mul_left_cancel₀ u0
          rw [this]; field_simp) (fun m => by
          have := congrArg ι (H m).2
          rw [sum_mul_option_elim_eq _ _ _ fun i => ι (a j w i l), sum_mul_option_elim_eq _ _ _ fun i => (ι (u j))⁻¹ * ι (e j w i l)]
          simp only [Matrix.map_apply, hψ, p0, p1, map_mul, map_add, map_sum, map_sub] at this ⊢
          simp only [mul_assoc (ι (u j))⁻¹, ← Finset.mul_sum]
          field_simp
          linear_combination this) (some (i, k))
      exact ⟨this.1.trans (by simp [ha]), this.2.trans (by rw [Subsingleton.elim k default, Subsingleton.elim l default]; rfl)⟩)
  have cen := exists_eq_scalar_of_commute_powerSeries_family (fun w => (G * (N w).map ψ * P).submatrix some some) (fun w x y => (co w x y).1) fun Z z =>
    exists_eq_scalar_of_commute_shift n (fun j w => (ι (u j))⁻¹ * ι (e j w default default)) hc' Z (by simpa only [(co _ _ _).2] using z)
  refine exists_smul_sub_scalar_proportional b N hN k0 k1 h1.symm (fun q => h0 (by rw [q, map_zero])) (normalizedLinearSystem_eq_zero_descent ψ b N k0 k1 fun Y hY => ?_) Z z1 z2
  refine eq_zero_of_commutator_proportional _ (fun w => (N w).map ψ) (fun w => funext fun l => ?_) P G p hG hP cen k0 k1 h1.symm h0 Y (fun k l => sub_eq_zero.1 (hY (.inl (k, l))))
    (fun w k l m => sub_eq_zero.1 (hY (.inr (.inl (w, k, l, m))))) (fun m => hY (.inr (.inr (some m)))) (hY (.inr (.inr none)))
  simpa [mulVec, dotProduct] using congrArg ψ (congrFun (hN w) l)
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
