import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Unramified.Iteration

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical IntermediateField

section

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

def addValuationMaximalIdeal : Ideal (addValuationIntegers v) where
  carrier := {z | 0 < v (z : N)}
  add_mem' {a b} ha hb := by
    show 0 < v ((a : N) + (b : N))
    exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add v _ _)
  zero_mem' := by
    show 0 < v ((0 : addValuationIntegers v) : N)
    simp [AddValuation.map_zero]
  smul_mem' c {x} hx := by
    show 0 < v ((c : N) * (x : N))
    rw [AddValuation.map_mul]
    exact lt_of_lt_of_le hx (le_add_of_nonneg_left c.2)

theorem mem_addValuationMaximalIdeal {z : addValuationIntegers v} : z ∈ addValuationMaximalIdeal v ↔ 0 < v (z : N) := Iff.rfl

instance af4_M_isMaximal' : (addValuationMaximalIdeal v).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h
    rw [mem_addValuationMaximalIdeal] at h
    simp [AddValuation.map_one] at h
  · intro J x _ hx hxJ
    rw [mem_addValuationMaximalIdeal] at hx
    have hx0 : v (x : N) = 0 := le_antisymm (not_lt.mp hx) x.2
    have hxne : (x : N) ≠ 0 := by
      intro h; rw [h, AddValuation.map_zero] at hx0; exact WithTop.top_ne_zero hx0
    have hinv : (x : N)⁻¹ ∈ addValuationIntegers v := by
      show 0 ≤ v (x : N)⁻¹
      rw [AddValuation.map_inv, hx0, neg_zero]
    have e : (1 : addValuationIntegers v) = ⟨(x : N)⁻¹, hinv⟩ * x := Subtype.ext (by simp [inv_mul_cancel₀ hxne])
    rw [e]
    exact J.mul_mem_left _ hxJ

noncomputable instance af4_resField : Field (addValuationIntegers v ⧸ addValuationMaximalIdeal v) := Ideal.Quotient.field _

def subfieldIntegers (K : Subfield N) : Subring (addValuationIntegers v) := K.toSubring.comap (addValuationIntegers v).subtype

theorem mem_subfieldIntegers_iff {K : Subfield N} {a : addValuationIntegers v} : a ∈ subfieldIntegers v K ↔ (a : N) ∈ K := Iff.rfl

noncomputable def subfieldIntegersReduction (K : Subfield N) : subfieldIntegers v K →+* (addValuationIntegers v ⧸ addValuationMaximalIdeal v) :=
  (Ideal.Quotient.mk (addValuationMaximalIdeal v)).comp (subfieldIntegers v K).subtype

noncomputable def subfieldResidueField (K : Subfield N) : Subfield (addValuationIntegers v ⧸ addValuationMaximalIdeal v) :=
  { (subfieldIntegersReduction v K).range with
    inv_mem' := by
      rintro _ ⟨a, rfl⟩
      by_cases ha : subfieldIntegersReduction v K a = 0
      · rw [ha, inv_zero]; exact (subfieldIntegersReduction v K).range.zero_mem
      · have hnm : ¬ 0 < v ((a : addValuationIntegers v) : N) := by
          intro h
          apply ha
          show Ideal.Quotient.mk (addValuationMaximalIdeal v) (a : addValuationIntegers v) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact h
        have hx0 : v ((a : addValuationIntegers v) : N) = 0 := le_antisymm (not_lt.mp hnm) (a : addValuationIntegers v).2
        have hxne : ((a : addValuationIntegers v) : N) ≠ 0 := by
          intro h; rw [h, AddValuation.map_zero] at hx0; exact WithTop.top_ne_zero hx0
        have hinv : ((a : addValuationIntegers v) : N)⁻¹ ∈ addValuationIntegers v := by
          show 0 ≤ v ((a : addValuationIntegers v) : N)⁻¹
          rw [AddValuation.map_inv, hx0, neg_zero]
        let b : subfieldIntegers v K := ⟨⟨((a : addValuationIntegers v) : N)⁻¹, hinv⟩, K.inv_mem a.2⟩
        have hba : b * a = 1 := Subtype.ext (Subtype.ext (by
          show ((a : addValuationIntegers v) : N)⁻¹ * ((a : addValuationIntegers v) : N) = 1
          exact inv_mul_cancel₀ hxne))
        refine ⟨b, ?_⟩
        exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hba, map_one]) }

theorem mem_subfieldResidueField {K : Subfield N} {y : addValuationIntegers v ⧸ addValuationMaximalIdeal v} :
    y ∈ subfieldResidueField v K ↔ y ∈ (subfieldIntegersReduction v K).range := Iff.rfl

end

theorem exists_poly_in_pow_approx_simple_root {N : Type*} [Field N] (p : ℕ) (hp : p.Prime)
    (v : AddValuation N (WithTop ℝ)) (K : Subfield N) (F : N[X]) (x : N)
    (hx : 0 ≤ v x) (hp0 : 0 < v (p : N))
    (hFc : ∀ i, F.coeff i ∈ K ∧ 0 ≤ v (F.coeff i)) (hFx : F.eval x = 0)
    (hF' : v (F.derivative.eval x) = 0) :
    ∃ g : N[X], (∀ i, g.coeff i ∈ K ∧ 0 ≤ v (g.coeff i)) ∧ 0 < v (x - g.eval (x ^ p)) := by
  set O := addValuationIntegers v
  set π := Ideal.Quotient.mk (addValuationMaximalIdeal v)
  set OK := subfieldIntegers v K
  set k := subfieldResidueField v K
  set ι : OK →+* N := O.subtype.comp OK.subtype with hι
  let xO : O := ⟨x, hx⟩
  set xb := π xO with hxb
  have hFl : F ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨⟨F.coeff n, (hFc n).2⟩, (hFc n).1⟩, rfl⟩
  obtain ⟨FK, hFK⟩ := (mem_lifts _).mp hFl
  set FO := FK.map OK.subtype with hFO
  have hFOmap : FO.map O.subtype = F := by rw [hFO, Polynomial.map_map]; exact hFK
  have hevalO : ∀ G : O[X], ((G.eval xO : O) : N) = (G.map O.subtype).eval x := by
    intro G
    exact (Polynomial.eval_map_apply (p := G) (f := O.subtype) xO).symm
  have hFxO : FO.eval xO = 0 := Subtype.ext (by rw [hevalO, hFOmap, hFx]; rfl)
  have hF'O : v ((FO.derivative.eval xO : O) : N) = 0 := by
    rw [hevalO, ← derivative_map, hFOmap]; exact hF'
  have hFkl : FK.map (subfieldIntegersReduction v K) ∈ lifts (algebraMap k (O ⧸ addValuationMaximalIdeal v)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, ⟨FK.coeff n, rfl⟩⟩, rfl⟩
  obtain ⟨Fk, hFk⟩ := (mem_lifts _).mp hFkl
  have hred : ∀ (G : OK[X]) (z : O),
      (G.map (subfieldIntegersReduction v K)).eval (π z) = π ((G.map OK.subtype).eval z) := by
    intro G z
    rw [← Polynomial.eval_map_apply, Polynomial.map_map]
    rfl
  have hroot : aeval xb Fk = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hFk, hxb, hred, ← hFO, hFxO, map_zero]
  have hder : aeval xb (derivative Fk) ≠ 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hFk, derivative_map, hxb, hred,
      ← derivative_map, ← hFO]
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_addValuationMaximalIdeal, hF'O] at h
    exact lt_irrefl _ h
  have hFk0 : Fk ≠ 0 := by
    intro h; apply hder; rw [h, derivative_zero, map_zero]
  have halg : IsAlgebraic k xb := ⟨Fk, hFk0, hroot⟩
  have hint : IsIntegral k xb := halg.isIntegral
  have hsep : IsSeparable k xb := by
    obtain ⟨h, hh⟩ := minpoly.dvd k xb hroot
    have hmp' : derivative (minpoly k xb) ≠ 0 := by
      intro h0
      apply hder
      rw [hh, derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
    exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr hmp'
  have hpk : ((p : ℕ) : k) = 0 := by
    apply (algebraMap k (O ⧸ addValuationMaximalIdeal v)).injective
    rw [map_natCast, map_zero]
    have : ((p : ℕ) : O ⧸ addValuationMaximalIdeal v) = π (p : O) := by rw [map_natCast]
    rw [this, Ideal.Quotient.eq_zero_iff_mem, mem_addValuationMaximalIdeal]
    simpa using hp0
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).mpr hpk
  have : ExpChar k p := ExpChar.prime hp
  have hadj : k⟮xb⟯ = k⟮xb ^ p⟯ := adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable k _ hsep p
  have hmem : xb ∈ Algebra.adjoin k {xb ^ p} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (hint.pow p).isAlgebraic, ← hadj]
    exact mem_adjoin_simple_self k xb
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨gk, hgk⟩ := hmem
  have hgl : gk.map (algebraMap k (O ⧸ addValuationMaximalIdeal v)) ∈ lifts (subfieldIntegersReduction v K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact (gk.coeff n).2
  obtain ⟨gK, hgK⟩ := (mem_lifts _).mp hgl
  refine ⟨gK.map ι, fun i => ?_, ?_⟩
  · rw [coeff_map]
    exact ⟨(gK.coeff i).2, ((gK.coeff i) : O).2⟩
  · have hge : (gK.map ι).eval (x ^ p) = (((gK.map OK.subtype).eval (xO ^ p) : O) : N) := by
      rw [hι, ← Polynomial.map_map]
      exact Polynomial.eval_map_apply (p := gK.map OK.subtype) (f := O.subtype) (xO ^ p)
    rw [hge]
    have : ((xO - (gK.map OK.subtype).eval (xO ^ p) : O) : N) =
        x - (((gK.map OK.subtype).eval (xO ^ p) : O) : N) := rfl
    rw [← this, ← mem_addValuationMaximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change π xO - π ((gK.map OK.subtype).eval (xO ^ p)) = 0
    have h2 : π ((gK.map OK.subtype).eval (xO ^ p)) = xb := by
      rw [← hred gK (xO ^ p), hgK, map_pow, ← hxb, ← eval₂_eq_eval_map, ← aeval_def]
      exact hgk
    rw [h2, ← hxb, sub_self]

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
