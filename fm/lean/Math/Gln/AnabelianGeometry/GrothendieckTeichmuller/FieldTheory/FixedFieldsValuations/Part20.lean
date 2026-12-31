import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem coeff_mem_of_X_sub_C_mul_coeff_mem {K : Type} [Field K] (W : ValuationSubring K) (v : K) (q : K[X])
    (h : ∀ k, ((X - C v) * q).coeff k ∈ W) (k : ℕ) : q.coeff k ∈ W := by
  by_cases hv : v ∈ W
  · have key : ∀ n k, q.natDegree < k + n → q.coeff k ∈ W := by
      intro n
      induction n with
      | zero => intro k hk; rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _
      | succ n ih =>
        intro k hk
        have h1 := add_mem (h (k + 1)) (mul_mem hv (ih (k + 1) (by omega)))
        rwa [coeff_X_sub_C_mul, sub_add_cancel] at h1
    exact key (q.natDegree + 1) k (by omega)
  · have hi : v⁻¹ ∈ W := (W.mem_or_inv_mem v).resolve_left hv
    have h0 : v ≠ 0 := fun e => hv (e ▸ zero_mem _)
    induction k with
    | zero =>
      have h1 := neg_mem (mul_mem hi (h 0))
      simpa [sub_mul, h0] using h1
    | succ k ih =>
      have h1 := mul_mem hi (sub_mem ih (h (k + 1)))
      rwa [coeff_X_sub_C_mul, sub_sub_cancel, inv_mul_cancel_left₀ h0] at h1

theorem isIntegral_of_mem_valuationSubrings {K : Type} [Field K] (S : Subring K) (x : K)
    (h : ∀ W : ValuationSubring K, (∀ s ∈ S, s ∈ W) → x ∈ W) : IsIntegral S x := by
  by_contra hx
  obtain ⟨W, h1, h2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure S K).toSubring) (x := x) hx
  exact h2 (h W fun s hs => h1 (isIntegral_algebraMap (x := (⟨s, hs⟩ : S))))

theorem exists_integral_unit_mul_integral {A K : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Field K]
    (f : A →+* K) (S : Subring K) (hS : ∀ a, f a ∈ S) (V : ValuationSubring K)
    (hV : ∀ a, f a ∈ V) (v : K) (hv : v ∈ V) (p : A[X]) (hp : p.IsPrimitive)
    (h0 : eval₂ f v p = 0) :
    ∃ s, IsIntegral S s ∧ V.valuation s = 1 ∧ IsIntegral S (s * v) := by
  obtain ⟨q, hq⟩ : X - C v ∣ p.map f := dvd_iff_isRoot.2 (by rwa [IsRoot, eval_map])
  have hc : ∀ k, ((X - C v) * q).coeff k = f (p.coeff k) := fun k => by rw [← hq, coeff_map]
  have hI : ∀ k, IsIntegral S (q.coeff k) := fun k => isIntegral_of_mem_valuationSubrings S _ fun W hW =>
    coeff_mem_of_X_sub_C_mul_coeff_mem W v q (fun k => hc k ▸ hW _ (hS _)) k
  have hf : ∀ a, IsIntegral S (f a) := fun a => isIntegral_algebraMap (x := (⟨f a, hS a⟩ : S))
  have e0 : f (p.coeff 0) = -(q.coeff 0 * v) := by rw [← hc]; simp [sub_mul, mul_comm]
  have e1 : ∀ k, f (p.coeff (k + 1)) = q.coeff k - q.coeff (k + 1) * v := fun k => by
    rw [← hc, coeff_X_sub_C_mul, mul_comm]
  have hJ : ∀ k, IsIntegral S (q.coeff k * v) := by
    rintro (_ | k)
    · have := (hf (p.coeff 0)).neg
      rwa [e0, neg_neg] at this
    · have := (hI k).sub (hf (p.coeff (k + 1)))
      rwa [e1, sub_sub_cancel] at this
  by_contra hn
  have hlt : ∀ k, V.valuation (q.coeff k) < 1 := fun k =>
    lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (coeff_mem_of_X_sub_C_mul_coeff_mem V v q (fun k => hc k ▸ hV _) k))
      fun e => hn ⟨_, hI k, e, hJ k⟩
  have hlt' : ∀ k, V.valuation (q.coeff k * v) < 1 := fun k => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hv)) (hlt k)
  have hp1 : ∀ k, V.valuation (f (p.coeff k)) < 1 := by
    rintro (_ | k)
    · rw [e0, Valuation.map_neg]; exact hlt' 0
    · rw [e1]; exact Valuation.map_sub_lt _ (hlt k) (hlt' _)
  let g : A →+* V := f.codRestrict V hV
  let I : Ideal A := (IsLocalRing.maximalIdeal V).comap g
  have hu : IsUnit (Submodule.IsPrincipal.generator I) := hp _ <| (C_dvd_iff_dvd_coeff _ _).2
    fun k => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1
      ((V.valuation_lt_one_iff (g (p.coeff k))).2 (hp1 k))
  exact (Submodule.IsPrincipal.generator_mem I) (hu.map g)

theorem valuationRingUnitDenominator_holds : ValuationRingUnitDenominator := by
  classical
  intro V hG ht v hv
  have hf : ∀ a : ℚ[X], algebraMap ℚ[X] RatFuncClosure₂ a = aeval tt a := fun a => by
    have : tt = algebraMap ℚ[X] RatFuncClosure₂ X := by
      rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) RatFuncClosure₂, RatFunc.algebraMap_X]; rfl
    have h2 : algebraMap ℚ[X] RatFuncClosure₂ = (aeval tt : ℚ[X] →ₐ[ℚ] RatFuncClosure₂).toRingHom :=
      Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [this])
    rw [h2]; rfl
  have hinj : Function.Injective (algebraMap ℚ[X] RatFuncClosure₂) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) RatFuncClosure₂]
    exact (algebraMap (RatFunc ℚ) RatFuncClosure₂).injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ))
  obtain ⟨p, hp, h0⟩ : IsAlgebraic ℚ[X] v :=
    (IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) RatFuncClosure₂).2 (Algebra.IsAlgebraic.isAlgebraic v)
  refine exists_integral_unit_mul_integral (algebraMap ℚ[X] RatFuncClosure₂) (Algebra.adjoin ℚ {tt}).toSubring ?_ V ?_ v hv p.primPart
    p.isPrimitive_primPart (eval₂_primPart_eq_zero hinj hp h0)
  · intro a
    rw [hf]
    exact aeval_mem_adjoin_singleton ℚ tt
  · intro a
    rw [hf, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hG (algebraMap ℚ Qb (a.coeff i))) (pow_mem ht _)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
