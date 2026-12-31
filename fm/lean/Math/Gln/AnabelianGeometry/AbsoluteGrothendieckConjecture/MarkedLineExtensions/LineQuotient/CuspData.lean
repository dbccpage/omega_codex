import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.GeneratorAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.InertiaClosure

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

structure LineCuspData {n : ℕ} (y : Fin n → K) (ε : ℕ+ → Ω) (O : Fin n → ValuationSubring Ω)
    (ν : Fin n → (Ω ≃ₐ[RatFunc K] Ω)) (OI : ValuationSubring Ω) (νI : Ω ≃ₐ[RatFunc K] Ω) : Prop where
  inj : Function.Injective y
  prim : ∀ M : ℕ+, IsPrimitiveRoot (ε M) (M : ℕ)
  cmp : ∀ M N : ℕ+, ε (M * N) ^ (N : ℕ) = ε M
  pt : ∀ c, IsPlaceOverPoint K (O c) (algebraMap K Ω (y c))
  ine : ∀ c, Ine K (O c) (ν c)
  inertia_iff_mem_cyclic : ∀ c (γ : Ω ≃ₐ[RatFunc K] Ω), Ine K (O c) γ ↔ γ ∈ ClosedCyclicSubgroup₂ (ν c)
  act : ∀ c (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) →
    ν c r = ε M * r
  ptI : AtI K OI
  inertiaAtInfty : Ine K OI νI
  generatesInertiaAtInfty : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K OI γ ↔ γ ∈ ClosedCyclicSubgroup₂ νI
  actI : ∀ (M : ℕ+) (s : Ω), s ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → νI s = ε M * s

variable {n : ℕ} {y : Fin n → K} {ε : ℕ+ → Ω} {O : Fin n → ValuationSubring Ω} {ν : Fin n → (Ω ≃ₐ[RatFunc K] Ω)}
  {OI : ValuationSubring Ω} {νI : Ω ≃ₐ[RatFunc K] Ω} {M : ℕ+} {r : Fin n → Ω}

omit [CharZero K] in
theorem prod_roots_pow_ne_zero (hr : ∀ c, r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) (a : Fin n → ℕ) :
    ∏ c, r c ^ a c ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ fun h0 => ?_
  have := hr c
  rw [h0, zero_pow M.ne_zero] at this
  exact X_sub_ne_zero_of_isAlgebraic₂ (K := K) (isAlgebraic_algebraMap (y c)) this.symm

omit [CharZero K] in
theorem apply_prod_roots_pow_eq (hr : ∀ c, r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c))
    (a : Fin n → ℕ) (γ : Ω ≃ₐ[RatFunc K] Ω) : γ ((∏ c, r c ^ a c) ^ (M : ℕ)) = (∏ c, r c ^ a c) ^ (M : ℕ) := by
  rw [← Finset.prod_pow, map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, hr c, map_pow, map_sub, AlgEquiv.commutes, cl_K]

theorem outsideInertia_fixes_prod_roots (hr : ∀ c, r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c))
    (a : Fin n → ℕ) {g : Ω ≃ₐ[RatFunc K] Ω} (hg : g ∈ InertiaElementsOutside y) : g (∏ c, r c ^ a c) = ∏ c, r c ^ a c := by
  obtain ⟨O', b, hA, hne, hI⟩ := hg
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [map_pow, ac_fixF hA (isAlgebraic_algebraMap (y c)) (hne c) hI M.pos (hr c)]

theorem nu_prod_roots_pow_eq_mul (h : LineCuspData y ε O ν OI νI)
    (hr : ∀ c, r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c))
    (a : Fin n → ℕ) (c : Fin n) : ν c (∏ d, r d ^ a d) = ε M ^ a c * ∏ d, r d ^ a d := by
  have h1 : ∀ d, ν c (r d) = (if d = c then ε M else 1) * r d := by
    intro d
    by_cases hd : d = c
    · subst hd; rw [if_pos rfl]; exact h.act d M (r d) (hr d)
    · rw [if_neg hd, one_mul]
      exact ac_fixF (h.pt c) (isAlgebraic_algebraMap (y d))
        (fun e => hd (h.inj ((algebraMap K Ω).injective e)).symm) (h.ine c) M.pos (hr d)
  rw [map_prod]
  simp only [map_pow, h1, mul_pow]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single c (fun d _ hd => by rw [if_neg hd, one_pow]) (fun hc => absurd (Finset.mem_univ c) hc),
    if_pos rfl]

theorem nuI_prod_roots_pow_eq_inv_pow_mul (h : LineCuspData y ε O ν OI νI)
    (hr : ∀ c, r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c))
    (a : Fin n → ℕ) : νI (∏ d, r d ^ a d) = (ε M)⁻¹ ^ (∑ d, a d) * ∏ d, r d ^ a d := by
  have h1 : ∀ d, νI (r d) = (ε M)⁻¹ * r d := fun d =>
    ac_inf h.ptI M.pos ((h.prim M).ne_zero M.ne_zero) h.inertiaAtInfty (h.actI M) (isAlgebraic_algebraMap (y d)) (hr d)
  rw [map_prod]
  simp only [map_pow, h1, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
