import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.NormalisedLinearSystem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.MatrixCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix

theorem exists_matrix_clear_denominators₃ {U J : Type} [CommRing U] [IsDomain U] [Fintype J] (S : Matrix J J (FractionRing U)) :
    ∃ (d : U) (S' : Matrix J J U), d ≠ 0 ∧ S'.map (algebraMap U (FractionRing U)) = algebraMap U (FractionRing U) d • S := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors U) fun p : J × J => S p.1 p.2
  choose z hz using hd
  exact ⟨d, of fun k l => z (k, l), nonZeroDivisors.coe_ne_zero d, by ext k l; simpa [Algebra.smul_def] using hz (k, l)⟩

theorem intertwiner_fractionRing_eq_scalar {U J W : Type} [CommRing U] [IsDomain U] [Fintype J] [DecidableEq J] (a a' : W → Matrix J J U) (Q : Prop)
    (hc : ∀ Z, (∀ w, Z * a w = a' w * Z) → ∃ s, Z = scalar J s ∧ (Q → s = 0)) (Z : Matrix J J (FractionRing U))
    (hZ : ∀ w, Z * (a w).map (algebraMap U _) = (a' w).map (algebraMap U _) * Z) : ∃ s, Z = scalar J s ∧ (Q → s = 0) := by
  have hι := IsFractionRing.injective U (FractionRing U)
  obtain ⟨d, S, hd, hS⟩ := exists_matrix_clear_denominators₃ Z
  obtain ⟨s, rfl, hs⟩ := hc S fun w => Matrix.map_injective hι (by
    simp only [Matrix.map_mul, hS, Matrix.smul_mul, Matrix.mul_smul, hZ])
  have hd' := (map_ne_zero_iff _ hι).2 hd
  refine ⟨algebraMap U _ s / algebraMap U _ d, ?_, fun q => by simp [hs q]⟩
  ext k l
  have := congrFun (congrFun hS k) l
  by_cases h : k = l
  · subst h
    simp only [scalar_apply, Matrix.map_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [this]; field_simp
  · simp only [scalar_apply, Matrix.map_apply, diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul, map_zero] at this ⊢
    exact (mul_eq_zero.1 this.symm).resolve_left hd'

theorem inv_smul_map_ne_twisted_commutator {U J W : Type} [CommRing U] [IsDomain U] [Fintype J] (a a' e : W → Matrix J J U) (u : U) (hu : u ≠ 0)
    (hs : ∀ (s : U) (S : Matrix J J U), s ≠ 0 → ∃ w, s • e w ≠ S * a w - a' w * S) (S : Matrix J J (FractionRing U)) :
    ∃ w, (algebraMap U (FractionRing U) u)⁻¹ • (e w).map (algebraMap U (FractionRing U)) ≠ S * (a w).map (algebraMap U _) - (a' w).map (algebraMap U _) * S := by
  have hι := IsFractionRing.injective U (FractionRing U)
  obtain ⟨d, S', hd, hS⟩ := exists_matrix_clear_denominators₃ (algebraMap U (FractionRing U) u • S)
  obtain ⟨w, hw⟩ := hs d S' hd
  refine ⟨w, fun h => hw (Matrix.map_injective hι ?_)⟩
  have e1 : (d • e w).map (algebraMap U (FractionRing U)) = algebraMap U (FractionRing U) d • (e w).map (algebraMap U (FractionRing U)) := by
    ext k l; simp
  simp only [e1, Matrix.map_sub _ (map_sub _), Matrix.map_mul, hS, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← h]
  rw [smul_inv_smul₀ ((map_ne_zero_iff _ hι).2 hu)]

theorem sum_mul_option_elim_eq {K I J : Type} [CommRing K] [Fintype I] [DecidableEq I] [Fintype J] (p : Option (I × J) → K) (β : K) (j : I) (a : J → K) :
    ∑ x, p x * (x.elim β fun y => if y.1 = j then a y.2 else 0) = ∑ i, a i * p (some (j, i)) + β * p none := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_comm, add_comm]
  simp [mul_comm]

theorem exists_smul_sub_scalar_row_symm (cb : FirstOrderTiedBlocks) {A U σ J W : Type} [CommRing A] [IsDomain A] [CommRing U] [IsDomain U] [Fintype σ] [DecidableEq σ] [Nontrivial σ] [Fintype J] [DecidableEq J] (n : ℕ) [NeZero n]
    (φ : A →+* PowerSeries U) (b : σ → A) (N : W → Matrix σ σ A) (hN : ∀ w, N w *ᵥ b = 0) (P0 P1 : Matrix σ (Option (ZMod n × J)) U)
    (hb : ∀ l, (φ (b l)).coeff 0 = P0 l none ∧ (φ (b l)).coeff 1 = P1 l none) (hi : ∀ x, P0 *ᵥ x = 0 → x = 0) (hk : Fintype.card σ ≤ Fintype.card (Option (ZMod n × J)))
    (u : ZMod n → U) (hu : ∀ j, u j ≠ 0) (a e : ZMod n → W → Matrix J J U)
    (h : ∀ w j k, ∃ β β' : U, ∀ l, u j * ∑ m, (φ (N w l m)).coeff 0 * P0 m (some (j, k)) = u j * ∑ i, a j w i k * P0 l (some (j, i)) + β * P0 l none ∧
      u (j + 1) * (u j * ∑ m, ((φ (N w l m)).coeff 1 * P0 m (some (j, k)) + (φ (N w l m)).coeff 0 * P1 m (some (j, k))) - u j * ∑ i, a j w i k * P1 l (some (j, i)) - β * P1 l none -
        ∑ i, e j w i k * P0 l (some (j + 1, i))) = β' * P0 l none)
    (hc : ∀ i j Z, (∀ w, Z * a j w = a i w * Z) → ∃ s, Z = scalar J s ∧ (i ≠ j → s = 0)) (hs : ∀ i (s : U) S, s ≠ 0 → ∃ w, s • e i w ≠ S * a i w - a (i + 1) w * S)
    (Z : Matrix σ σ A) (z1 : ∀ k l, (Z *ᵥ b) k * b l = (Z *ᵥ b) l * b k) (z2 : ∀ w k l m, (Z * N w - N w * Z) k m * b l = (Z * N w - N w * Z) l m * b k) :
    ∃ s t : A, s ≠ 0 ∧ ∀ k l m, (s • Z - scalar σ t) k m * b l = (s • Z - scalar σ t) l m * b k := by
  have hι := IsFractionRing.injective U (FractionRing U)
  have hc' := fun i j => intertwiner_fractionRing_eq_scalar (a j) (a i) _ (hc i j)
  have hs' := fun i => inv_smul_map_ne_twisted_commutator (a i) (a (i + 1)) (e i) (u i) (hu i) (hs i)
  generalize algebraMap U (FractionRing U) = ι at hι hc' hs'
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
  have cen := cb (FractionRing U) W J n (fun w => (G * (N w).map ψ * P).submatrix some some) (fun i w => (a i w).map ι)
    (fun i w => (ι (u i))⁻¹ • (e i w).map ι) (fun w i j k l => by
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
      refine ⟨this.1.trans ?_, fun q => this.2.trans (if_pos q)⟩
      by_cases q : i = j
      · subst q; simp
      · simp [q]) hc' hs'
  refine exists_smul_sub_scalar_proportional b N hN k0 k1 h1.symm (fun q => h0 (by rw [q, map_zero])) (normalizedLinearSystem_eq_zero_descent ψ b N k0 k1 fun Y hY => ?_) Z z1 z2
  refine eq_zero_of_commutator_proportional _ (fun w => (N w).map ψ) (fun w => funext fun l => ?_) P G p hG hP cen k0 k1 h1.symm h0 Y (fun k l => sub_eq_zero.1 (hY (.inl (k, l))))
    (fun w k l m => sub_eq_zero.1 (hY (.inr (.inl (w, k, l, m))))) (fun m => hY (.inr (.inr (some m)))) (hY (.inr (.inr none)))
  simpa [mulVec, dotProduct] using congrArg ψ (congrFun (hN w) l)
end ProPGrothendieck.SurfaceGroupOuterActions.K
