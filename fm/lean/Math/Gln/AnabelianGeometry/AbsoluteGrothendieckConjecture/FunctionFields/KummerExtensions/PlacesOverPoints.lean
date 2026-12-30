import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.RationalFunctionOrders

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def kvU : Option (Qb p) → RatFunc (Qb p)
  | some a => RatFunc.X - RatFunc.C a
  | none => RatFunc.X⁻¹

theorem un_eq_algebraMap_ratFunc (a : Option (Qb p)) : un p a = algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (kvU p a) := by
  cases a with
  | none =>
    show (tt p)⁻¹ = algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) RatFunc.X⁻¹
    rw [map_inv₀]; rfl
  | some a =>
    show tt p - cst p a = algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (RatFunc.X - RatFunc.C a)
    rw [map_sub]; rfl

theorem localCoordinate_sub_C_ne_zero (a : Option (Qb p)) (b : Qb p) : kvU p a - RatFunc.C b ≠ 0 := by
  cases a with
  | some a =>
    show RatFunc.X - RatFunc.C a - RatFunc.C b ≠ 0
    rw [sub_sub, ← map_add]
    exact ratFunc_X_sub_C_ne_zero p (a + b)
  | none =>
    show (RatFunc.X⁻¹ : RatFunc (Qb p)) - RatFunc.C b ≠ 0
    intro h
    rw [sub_eq_zero] at h
    have hX : (RatFunc.X : RatFunc (Qb p)) ≠ 0 := RatFunc.X_ne_zero
    have h2 : algebraMap (Qb p)[X] (RatFunc (Qb p)) (X * C b) = algebraMap _ _ 1 := by
      rw [map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_one, ← h, mul_inv_cancel₀ hX]
    have h3 := congrArg (fun q : (Qb p)[X] => q.coeff 0) (IsFractionRing.injective _ _ h2)
    simp at h3

theorem eval_inj (u : RatFunc (Qb p)) (hu : ∀ b : Qb p, u - RatFunc.C b ≠ 0) :
    ∀ (n : ℕ) (P : (Qb p)[X]), P.natDegree = n → P.eval₂ RatFunc.C u = 0 → P = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hP
  by_contra hP0
  by_cases hd : P.degree = 0
  · rw [eq_C_of_degree_eq_zero hd, eval₂_C] at hP
    have hc : P.coeff 0 ≠ 0 := by
      intro h0; apply hP0; rw [eq_C_of_degree_eq_zero hd, h0, map_zero]
    exact hc ((map_eq_zero_iff _ (RingHom.injective RatFunc.C)).mp hP)
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P hd
    have e := mul_divByMonic_eq_iff_isRoot.mpr hb
    set Q := P /ₘ (X - C b)
    have hQ0 : Q ≠ 0 := by
      intro h0; apply hP0; rw [← e, h0, mul_zero]
    rw [← e, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at hP
    have hQ : Q.eval₂ RatFunc.C u = 0 := (mul_eq_zero.mp hP).resolve_left (hu b)
    have hdeg : Q.natDegree < n := by
      rw [← hn, ← e, natDegree_mul (X_sub_C_ne_zero b) hQ0, natDegree_X_sub_C]; omega
    exact hQ0 (ih _ hdeg Q rfl hQ)

def kvF (a : Option (Qb p)) : (Qb p)[X] →+* RatFuncAlgClosure p :=
  (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).comp (eval₂RingHom RatFunc.C (kvU p a))

theorem evalUniformizer_injective (a : Option (Qb p)) : Function.Injective (kvF p a) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have h1 : algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (P.eval₂ RatFunc.C (kvU p a)) = 0 := hP
  exact eval_inj p _ (localCoordinate_sub_C_ne_zero p a) _ P rfl
    ((map_eq_zero_iff _ (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).injective).mp h1)

theorem evalUniformizer_C (a : Option (Qb p)) (c : Qb p) : kvF p a (C c) = cst p c := by
  show algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) ((C c).eval₂ RatFunc.C (kvU p a)) = _
  rw [eval₂_C]; rfl

theorem evalUniformizer_X (a : Option (Qb p)) : kvF p a X = un p a := by
  show algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (X.eval₂ RatFunc.C (kvU p a)) = _
  rw [eval₂_X, un_eq_algebraMap_ratFunc]

theorem exists_valuationSubring_over_point (a : Option (Qb p)) : ∃ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a := by
  set φ := kvF p a with hφ
  let x : φ.range := ⟨φ X, RingHom.mem_range_self φ X⟩
  have hI : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨Q, hQ⟩ := RingHom.mem_range.mp y.2
    have h1 : φ (X * Q) = φ 1 := by
      rw [map_mul, map_one, hQ]; exact congrArg Subtype.val hy
    have h2 := congrArg (fun q : (Qb p)[X] => q.coeff 0) (evalUniformizer_injective p a h1)
    simp at h2
  obtain ⟨B, hAB, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨B, fun c => hAB (RingHom.mem_range.mpr ⟨C c, evalUniformizer_C p a c⟩), ?_⟩
  have hx : (x : RatFuncAlgClosure p) ∈ B.nonunits := hB ⟨x, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hx
  rw [← evalUniformizer_X p a]
  exact hx

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
