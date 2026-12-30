import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lineOrd_pow_eq_mul (a : Option (Qb p)) {f : RatFunc (Qb p)} (hf : f ≠ 0) (n : ℕ) :
    lineOrd p a (f ^ n) = n * lineOrd p a f := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have h := lineOrd_mul_eq_add p a (one_ne_zero (α := RatFunc (Qb p))) (one_ne_zero (α := RatFunc (Qb p)))
    rw [mul_one] at h
    linarith
  | succ n ih =>
    rw [pow_succ, lineOrd_mul_eq_add p a (pow_ne_zero n hf) hf, ih]
    push_cast; ring

theorem cst_prim {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) : IsPrimitiveRoot (cst p ζ) p :=
  hζ.map_of_injective (f := (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).comp RatFunc.C) (RingHom.injective _)

theorem character_eq_one_of_fixes_eigenvector (χ : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod p)) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) {r : RatFuncAlgClosure p}
    (hr0 : r ≠ 0) (hr : ∀ γ : RatFuncAbsGaloisGroup p, γ r = cst p ζ ^ (Multiplicative.toAdd (χ γ)).val * r) {δ : RatFuncAbsGaloisGroup p}
    (hδ : δ r = r) : χ δ = 1 := by
  have h1 : cst p ζ ^ (Multiplicative.toAdd (χ δ)).val = 1 := by
    have h := hr δ
    rw [hδ] at h
    exact (mul_eq_right₀ hr0).1 h.symm
  have h2 := ((cst_prim p hζ).pow_eq_one_iff_dvd _).1 h1
  have h3 : (Multiplicative.toAdd (χ δ)).val = 0 :=
    Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)
  rw [ZMod.val_eq_zero] at h3
  exact toAdd_eq_zero.1 h3

theorem dvd_lineOrd_of_unramified (χ : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod p)) (a : Option (Qb p))
    (ha : ∀ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a → ∀ δ : RatFuncAbsGaloisGroup p, Ine p O δ → χ δ = 1)
    {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) {r : RatFuncAlgClosure p} (hr0 : r ≠ 0)
    (hr : ∀ γ : RatFuncAbsGaloisGroup p, γ r = cst p ζ ^ (Multiplicative.toAdd (χ γ)).val * r)
    {F : RatFunc (Qb p)} (hF : algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) F = r ^ p) :
    (p : ℤ) ∣ lineOrd p a F := by
  by_contra hm
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨O, hO⟩ := exists_place_over_point_of_line p a
  by_cases hall : ∀ γ : RatFuncAbsGaloisGroup p, χ γ = 1
  · have hfix : ∀ γ : RatFuncAbsGaloisGroup p, γ r = r := fun γ => by
      rw [hr γ, hall γ]
      simp
    obtain ⟨F0, hF0⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 hfix
    have hyp155 : F0 ≠ 0 := by
      rintro rfl
      rw [map_zero] at hF0
      exact hr0 hF0.symm
    have hFF : F = F0 ^ p := by
      apply (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).injective
      rw [hF, map_pow, hF0]
    apply hm
    rw [hFF, lineOrd_pow_eq_mul p a hyp155 p]
    exact dvd_mul_right _ _
  push_neg at hall
  obtain ⟨γ, hγ1⟩ := hall
  set ξ := cst p ζ ^ (Multiplicative.toAdd (χ γ)).val
  have hξ : ξ ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, (cst_prim p hζ).pow_eq_one, one_pow]
  set L := IntermediateField.adjoin (RatFunc (Qb p)) {r}
  have huni : ∀ x : L, algebraMap L (RatFuncAlgClosure p) x ∈ O ↔
      algebraMap L (RatFuncAlgClosure p) x ∈ O.comap (γ : RatFuncAlgClosure p →+* RatFuncAlgClosure p) := by
    intro x
    rw [ValuationSubring.mem_comap, IntermediateField.algebraMap_apply,
      ← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff]
    change _ ↔ O.valuation (γ (x : RatFuncAlgClosure p)) ≤ 1
    rw [valuation_conj_eq_on_adjoin p hO hr0 hF hm γ hξ (hr γ) x.2]
  obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois O (O.comap (γ : RatFuncAlgClosure p →+* RatFuncAlgClosure p)) huni
  set δ' : RatFuncAbsGaloisGroup p := δ.restrictScalars (RatFunc (Qb p))
  have hδr : δ' r = r := by
    change δ r = r
    exact δ.commutes ⟨r, IntermediateField.mem_adjoin_simple_self _ r⟩
  have hδ1 : χ δ' = 1 := character_eq_one_of_fixes_eigenvector p χ hζ hr0 hr hδr
  have hine : Ine p O (γ * δ') := by
    intro z
    rw [hδ z, ValuationSubring.mem_comap]
    rfl
  have h := ha O hO (γ * δ') hine
  rw [map_mul, hδ1, mul_one] at h
  exact hγ1 h

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
