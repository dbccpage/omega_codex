import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Mathlib
section
open WeierstrassCurve EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusFixedPoints₃
variable {Ω : Type} [Field Ω]

lemma pm_apply_some {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K) (W' : WeierstrassCurve K') (g : K → K')
    {x y : K} (h : W.toAffine.Nonsingular x y) (h' : W'.toAffine.Nonsingular (g x) (g y)) :
    pm W W' g (.some x y h) = .some (g x) (g y) h' := by
  simp only [pm, dif_pos h']

lemma mem_range {κ' : Type} [Field κ'] [Fintype κ'] (ψ : κ' →+* Ω) {z : Ω} (hz : z ^ Fintype.card κ' = z) :
    ∃ x, ψ x = z := by
  by_contra hn
  simp only [not_exists] at hn
  have hQ : 1 < Fintype.card κ' := Fintype.one_lt_card
  have h0 : (X ^ Fintype.card κ' - X : Polynomial Ω) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero Ω hQ
  have hsub : insert z (Finset.univ.image ψ) ⊆ (X ^ Fintype.card κ' - X : Polynomial Ω).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hz
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ht
      rw [← map_pow, FiniteField.pow_card]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hn), Finset.card_image_of_injective _ ψ.injective,
    Finset.card_univ] at h1
  have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (X ^ Fintype.card κ' - X : Polynomial Ω))
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq Ω hQ] at h2
  omega

theorem fix_card {κ' : Type} [Field κ'] [Fintype κ'] (ψ : κ' →+* Ω) (W₀ : WeierstrassCurve κ') :
    Nat.card W₀.toAffine.Point =
      Nat.card {P : Pt (W₀.map ψ) // pm (W₀.map ψ) (W₀.map ψ) (· ^ Fintype.card κ') P = P} := by
  have hn : ∀ {x y : κ'} (h : W₀.toAffine.Nonsingular x y), (W₀.map ψ).toAffine.Nonsingular (ψ x) (ψ y) :=
    fun h => (WeierstrassCurve.Affine.map_nonsingular _ ψ.injective _ _).2 h
  have hfix : ∀ P, pm (W₀.map ψ) (W₀.map ψ) (· ^ Fintype.card κ') (pm W₀ (W₀.map ψ) ψ P) = pm W₀ (W₀.map ψ) ψ P := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · have e : ∀ t : κ', ψ t ^ Fintype.card κ' = ψ t := fun t => by rw [← map_pow, FiniteField.pow_card]
      rw [pm_apply_some _ _ _ h (hn h), pm_apply_some _ _ _ (hn h) (by simpa only [e] using hn h)]
      simp only [e]
  refine Nat.card_congr (Equiv.ofBijective (fun P => ⟨pm W₀ (W₀.map ψ) ψ P, hfix P⟩) ⟨?_, ?_⟩)
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e <;> simp only [Subtype.mk.injEq] at e
    · rfl
    · rw [pm_apply_some _ _ _ h' (hn h')] at e; exact absurd e (by rintro ⟨⟩)
    · rw [pm_apply_some _ _ _ h (hn h)] at e; exact absurd e (by rintro ⟨⟩)
    · rw [pm_apply_some _ _ _ h (hn h), pm_apply_some _ _ _ h' (hn h')] at e
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
      obtain rfl := ψ.injective e.1
      obtain rfl := ψ.injective e.2
      rfl
  · rintro ⟨_ | ⟨X, Y, h⟩, hP⟩
    · exact ⟨0, rfl⟩
    · by_cases h' : (W₀.map ψ).toAffine.Nonsingular (X ^ Fintype.card κ') (Y ^ Fintype.card κ')
      · rw [pm_apply_some _ _ (fun x => x ^ Fintype.card κ') h h'] at hP
        simp only [WeierstrassCurve.Affine.Point.some.injEq] at hP
        obtain ⟨x, rfl⟩ := mem_range ψ hP.1
        obtain ⟨y, rfl⟩ := mem_range ψ hP.2
        have h0 : W₀.toAffine.Nonsingular x y := (WeierstrassCurve.Affine.map_nonsingular _ ψ.injective _ _).1 h
        exact ⟨.some x y h0, Subtype.ext (pm_apply_some _ _ _ h0 h)⟩
      · simp only [pm, dif_neg h'] at hP
        exact absurd hP (by rintro ⟨⟩)

def ss (a q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => a * ss a q (k + 1) - q * ss a q k

lemma pw {R : Type} [CommRing R] (a q : ℤ) (α : R) (h : α ^ 2 = a * α - q) (k : ℕ) :
    α ^ (k + 1) = ss a q (k + 1) * α - q * ss a q k := by
  induction k with
  | zero => simp [ss]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [ss]
    push_cast
    linear_combination (ss a q (k + 1) : R) * h

lemma alg {R : Type} [CommRing R] (a q : ℤ) (α β : R) (hs : α + β = a) (hp : α * β = q) (k : ℕ) :
    α ^ (k + 1) + β ^ (k + 1) = (q : R) ^ (k + 1) + 1 - (((1 + q * ss a q k) ^ 2 +
      a * (1 + q * ss a q k) * -ss a q (k + 1) + q * (-ss a q (k + 1)) ^ 2 : ℤ) : R) := by
  have hα : α ^ 2 = a * α - q := by rw [← hs, ← hp]; ring
  have hβ : β ^ 2 = a * β - q := by rw [← hs, ← hp]; ring
  have hq : (α * β) ^ (k + 1) = (q : R) ^ (k + 1) := by rw [hp]
  rw [mul_pow, pw a q α hα, pw a q β hβ] at hq
  rw [pw a q α hα, pw a q β hβ]
  push_cast
  linear_combination hq + ((ss a q (k + 1) : R) + q * ss a q k * ss a q (k + 1)) * hs - (ss a q (k + 1) : R) ^ 2 * hp

lemma nonsingular_frobenius_pow (W : WeierstrassCurve Ω) (F : Ω →+* Ω) (q : ℕ) (hF : ∀ x, F x = x ^ q) (hW : W.map F = W)
    {x y : Ω} (h : W.toAffine.Nonsingular x y) (k : ℕ) : W.toAffine.Nonsingular (x ^ q ^ k) (y ^ q ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := (WeierstrassCurve.Affine.map_nonsingular _ F.injective _ _).2 ih
    change (W.map F).toAffine.Nonsingular _ _ at this
    rwa [hW, hF, hF, ← pow_mul, ← pow_mul, ← pow_succ] at this

lemma pm_frobenius_pow_succ (W : WeierstrassCurve Ω) (F : Ω →+* Ω) (q : ℕ) (hF : ∀ x, F x = x ^ q) (hW : W.map F = W) (k : ℕ)
    (P : Pt W) : pm W W (· ^ q ^ (k + 1)) P = pm W W F (pm W W (· ^ q ^ k) P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · have e : ∀ t, F (t ^ q ^ k) = t ^ q ^ (k + 1) := fun t => by rw [hF, ← pow_mul, ← pow_succ]
    rw [pm_apply_some _ _ (fun t => t ^ q ^ (k + 1)) h (nonsingular_frobenius_pow W F q hF hW h (k + 1)),
      pm_apply_some _ _ (fun t => t ^ q ^ k) h (nonsingular_frobenius_pow W F q hF hW h k),
      pm_apply_some _ _ F (nonsingular_frobenius_pow W F q hF hW h k) (by rw [e, e]; exact nonsingular_frobenius_pow W F q hF hW h (k + 1))]
    simp only [e]

lemma pm_pow_zero (W : WeierstrassCurve Ω) (P : Pt W) : pm W W (· ^ (q : ℕ) ^ 0) P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [pm_apply_some _ _ (fun t => t ^ q ^ 0) h (by simpa using h)]
    simp

lemma frobenius_pow_succ_eq_smul_sub_smul (W : WeierstrassCurve Ω) (F : Ω →+* Ω) (q : ℕ) (a : ℤ) (hF : ∀ x, F x = x ^ q) (hW : W.map F = W)
    (hadd : ∀ P Q, pm W W F (P + Q) = pm W W F P + pm W W F Q)
    (h2 : ∀ P, pm W W F (pm W W F P) - a • pm W W F P + q • P = 0) (k : ℕ) (P : Pt W) :
    pm W W (· ^ q ^ (k + 1)) P = ss a q (k + 1) • pm W W F P - ((q : ℤ) * ss a q k) • P := by
  let f : Pt W →+ Pt W := AddMonoidHom.mk' (pm W W F) hadd
  have hf : ∀ P, pm W W F P = f P := fun _ => rfl
  induction k with
  | zero => rw [pm_frobenius_pow_succ W F q hF hW, pm_pow_zero]; simp [ss]
  | succ k ih =>
    have hff : pm W W F (pm W W F P) = a • pm W W F P - q • P := by
      rw [← sub_eq_zero, ← h2 P]; abel
    rw [pm_frobenius_pow_succ W F q hF hW, ih, hf, map_sub, map_zsmul, map_zsmul, ← hf, ← hf, hff]
    simp only [ss]
    rw [← natCast_zsmul]
    module

theorem count (hPM : EllipticTateModule.T.PointMapAdditive) (hN2 : EllipticTateModule.T.N2) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p f q : ℕ) [CharP Ω p]
    (W : WeierstrassCurve Ω) (F : Ω →+* Ω) (hp : p.Prime) (hf : 0 < f) (hq : q = p ^ f) (hF : ∀ x, F x = x ^ q)
    (hW : W.map F = W) (hΔ : W.Δ ≠ 0) (k : ℕ) :
    (Nat.card {P : Pt W // pm W W (· ^ q ^ (k + 1)) P = P} : ℤ) = (1 + q * ss (T.trF W q) q k) ^ 2 +
      T.trF W q * (1 + q * ss (T.trF W q) q k) * -ss (T.trF W q) q (k + 1) + q * (-ss (T.trF W q) q (k + 1)) ^ 2 := by
  obtain ⟨h2, -, hc⟩ := hN2 Ω p f q W F (T.trF W q) hp hf hq hF hW hΔ rfl
  have hadd := ((hPM Ω Ω W).1 F W hW.symm).2.1
  set a := T.trF W q
  have hm : ¬ (p : ℤ) ∣ 1 + q * ss a q k := by
    intro hd
    have hq' : (p : ℤ) ∣ (q : ℤ) := by rw [hq]; push_cast; exact dvd_pow_self _ hf.ne'
    have h1 : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_mul_of_dvd_left hq' _)).1 hd
    have := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.1 h1)
    exact absurd hp.one_lt (by omega)
  rw [← (hc _ (-ss a q (k + 1)) hm).1]
  refine congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_))
  have key : ss a q (k + 1) • pm W W F P - ((q : ℤ) * ss a q k) • P - P =
      -((1 + q * ss a q k) • P + (-ss a q (k + 1)) • pm W W F P) := by module
  rw [frobenius_pow_succ_eq_smul_sub_smul W F q a hF hW hadd h2, ← sub_eq_zero, key, neg_eq_zero]

end TotallyRealModularity.FrobeniusFixedPoints₃
end
end
section
open WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.QuadraticTwistPoints
variable {κ : Type} [Field κ]

def cu (a₂ a₄ a₆ x : κ) : κ := x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆

lemma eqn_iff (a₂ a₄ a₆ x y : κ) :
    (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Equation x y ↔ y ^ 2 = cu a₂ a₄ a₆ x := by
  rw [Affine.equation_iff]
  simp [cu]

def ofSol (a₂ a₄ a₆ : κ) [(⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).IsElliptic] :
    Option {p : κ × κ // p.2 ^ 2 = cu a₂ a₄ a₆ p.1} →
      (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Point
  | none => .zero
  | some p => .some p.1.1 p.1.2 ((Affine.equation_iff_nonsingular (W := (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ))).mp
      ((eqn_iff _ _ _ _ _).mpr p.2))

def ptEquiv (a₂ a₄ a₆ : κ) [(⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).IsElliptic] :
    (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Point ≃
      Option {p : κ × κ // p.2 ^ 2 = cu a₂ a₄ a₆ p.1} where
  toFun
    | .zero => none
    | @Affine.Point.some _ _ _ x y h => some ⟨(x, y), (eqn_iff _ _ _ _ _).mp h.1⟩
  invFun := ofSol a₂ a₄ a₆
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

theorem card_pts [Fintype κ] [DecidableEq κ] (a₂ a₄ a₆ : κ) (h2 : (2 : κ) ≠ 0) (hΔ : (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).Δ ≠ 0) :
    (Nat.card (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Point : ℤ) =
      Fintype.card κ + 1 + ∑ x : κ, quadraticChar κ (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) := by
  classical
  have : (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).IsElliptic := ⟨(isUnit_iff_ne_zero.mpr hΔ)⟩
  have hc : ringChar κ ≠ 2 := fun h => h2 (by
    have h0 := ringChar.Nat.cast_ringChar (R := κ)
    rw [h] at h0
    exact_mod_cast h0)
  have e1 : {p : κ × κ // p.2 ^ 2 = cu a₂ a₄ a₆ p.1} ≃ Σ x : κ, {y : κ // y ^ 2 = cu a₂ a₄ a₆ x} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h3 : ∀ x : κ, (Nat.card {y : κ // y ^ 2 = cu a₂ a₄ a₆ x} : ℤ) = quadraticChar κ (cu a₂ a₄ a₆ x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hc, Set.toFinset_card, Nat.card_eq_fintype_card]
    congr 1
  rw [Nat.card_congr (ptEquiv a₂ a₄ a₆), Finite.card_option, Nat.card_congr e1, Nat.card_sigma]
  push_cast
  simp only [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [cu]
  ring

end TotallyRealModularity.QuadraticTwistPoints
end
end
