import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.PullbackDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part07

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)

variable (p : ℕ) [Fact p.Prime] {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] {C C' : Fn κ} {n : ℕ}

section Density
variable (R : Type) [Field R] [Algebra R C'.F] (τ : Place κ C'.F)

def placeClosure : Submodule R C'.F where
  carrier := {f | ∀ e : C'.F, e ≠ 0 → ∃ a : R, τ.1.valuation (f - algebraMap R _ a) < τ.1.valuation e}
  zero_mem' e he := ⟨0, by simpa [zero_lt_iff] using he⟩
  add_mem' hf hg e he := by
    obtain ⟨a, ha⟩ := hf e he
    obtain ⟨b, hb⟩ := hg e he
    exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact Valuation.map_add_lt _ ha hb⟩
  smul_mem' c f hf e he := by
    by_cases hc : c = 0
    · exact ⟨0, by simpa [hc, zero_lt_iff] using he⟩
    obtain ⟨a, ha⟩ := hf (e / algebraMap R _ c) (by simp [he, hc])
    rw [map_div₀, lt_div_iff₀' (by simp [zero_lt_iff, hc])] at ha
    exact ⟨c * a, by rwa [Algebra.smul_def, map_mul, ← mul_sub, map_mul]⟩

variable {R}

theorem mem_placeClosure (hn : ¬ p ∣ n) {w : C'.F} {u : R} (hu : w ^ n = algebraMap R _ u)
    (hw : τ.1.valuation (w - 1) < 1) : w ∈ placeClosure R τ := by
  intro e he
  have hp : p.Prime := Fact.out
  have : CharP C'.F p := charP_of_injective_algebraMap (algebraMap κ C'.F).injective p
  by_cases h1 : w - 1 = 0
  · exact ⟨1, by simpa [h1, zero_lt_iff] using he⟩
  have unit : τ.1.valuation w = 1 := by simpa using τ.1.valuation.map_one_add_of_lt hw
  have w0 : w ≠ 0 := by rintro rfl; simp at unit
  obtain ⟨j, hj, m, hm⟩ : ∃ j, (ord τ e).toNat < p ^ j ∧ ∃ m, p ^ j = n * m + 1 := by
    have pos : 0 < n.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero p))
    refine ⟨n.totient * (ord τ e).toNat,
      (Nat.le_mul_of_pos_left _ pos).trans_lt (Nat.lt_pow_self hp.one_lt), ?_⟩
    have h := (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.2 hn)).pow (ord τ e).toNat
    rw [← pow_mul, one_pow] at h
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ hp.pos)).1 h.symm
    exact ⟨m, hm.trans (add_comm _ _)⟩
  have key : w - algebraMap R _ (u ^ m)⁻¹ = (w - 1) ^ p ^ j / w ^ (n * m) := by
    rw [sub_pow_char_pow, hm, map_inv₀, map_pow, ← hu, ← pow_mul, one_pow, pow_succ]
    field_simp
  refine ⟨(u ^ m)⁻¹, ?_⟩
  rw [key, map_div₀, map_pow _ w, unit, one_pow, div_one, ← not_le,
    val_le_iff τ he (pow_ne_zero _ h1), ord_pow, not_le]
  exact lt_of_lt_of_le (by omega)
    (le_mul_of_one_le_right (Int.natCast_nonneg _) (((val_lt_one_iff τ _).1 hw).resolve_left h1))

theorem exists_valuation_eq_of_kummer [Algebra κ R] [IsScalarTower κ R C'.F] (hn : ¬ p ∣ n) {s : C'.F}
    {u h : R} (s0 : s ≠ 0) (hs : s ^ n = algebraMap R _ u) (hgen : Algebra.adjoin R {s} = ⊤)
    (hv : τ.1.valuation s = τ.1.valuation (algebraMap R _ h)) {f : C'.F} (f0 : f ≠ 0) :
    ∃ a : R, τ.1.valuation (algebraMap R _ a) = τ.1.valuation f := by
  have h0 : h ≠ 0 := by rintro rfl; simp [s0] at hv
  have power (i : ℕ) : s ^ i ∈ placeClosure R τ := by
    have unit : τ.1.valuation ((s / algebraMap R _ h) ^ i) = 1 := by
      rw [map_pow, map_div₀, hv, div_self (by simpa using h0), one_pow]
    obtain ⟨c, hc⟩ := exists_value_thm τ (τ.1.mem_of_valuation_le_one _ unit.le)
    have c0 : c ≠ 0 := by rintro rfl; rw [map_zero, sub_zero, unit] at hc; exact hc.false
    refine ((placeClosure R τ).smul_mem_iff (s := (h ^ i * algebraMap κ R c)⁻¹) (by simp [h0, c0])).1
      (mem_placeClosure p τ hn (u := (h ^ i * algebraMap κ R c)⁻¹ ^ n * u ^ i) ?_ ?_)
    · rw [smul_pow, pow_right_comm, hs, Algebra.smul_def, map_mul, map_pow _ u]
    · rwa [Algebra.smul_def, map_inv₀, inv_mul_eq_div, map_mul, map_pow, ← div_div, ← div_pow,
        ← IsScalarTower.algebraMap_apply, div_sub_one (by simpa using c0), map_div₀,
        places_val_const τ c0, div_one]
  obtain ⟨P, hP⟩ := Algebra.adjoin_mem_exists_aeval R s (hgen ▸ Algebra.mem_top (x := f))
  have dense : f ∈ placeClosure R τ := by
    rw [← hP, Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (power i)
  obtain ⟨a, ha⟩ := dense f f0
  exact ⟨a, Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])⟩

end Density

include p in
theorem hurwitz_of_unramified (m : CurveMapWithPlaces κ C.F C'.F) {g g' : ℕ} (hg : IsRiemannGenus κ C.F g) (hg' : IsRiemannGenus κ C'.F g')
    {d : Derivation κ C.F C.F} {x : C.F} (dx : d x = 1) {d' : Derivation κ C'.F C'.F} {x' : C'.F}
    (dx' : d' x' = 1) (h : ∀ τ : Place κ C'.F, ∃ a, ord τ (m.ψ a) = 1) : g' + m.dg = m.dg * g + 1 := by
  choose t ht using fun V : Place κ C.F => exists_isUnif_thm V
  obtain ⟨-, -, order, pullback⟩ := (curvePullbackStatement_holds κ C C').2 m t ht
  obtain ⟨-, ⟨K, hK⟩, -, chain, -⟩ := hs_holds p κ C d x dx
  obtain ⟨K', hK'⟩ := (hs_holds p κ C' d' x' dx').2.1
  obtain ⟨E, hE, hdeg⟩ := pullback K
  have canonical : K' = E - dv κ (d' (m.ψ x)) := Finsupp.ext fun τ => by
    obtain ⟨a, ha⟩ := h τ
    have one := Int.eq_one_of_mul_eq_one_left (order τ a).1.le ((order τ a).2.symm.trans ha)
    obtain ⟨h0, e⟩ := hK' τ _ (isUnif_of_ord τ one)
    rw [(chain C'.F).2 m.ψ d'] at h0 e
    rw [e, ord_mul τ (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), (order τ _).2,
      Finsupp.sub_apply, hE, one, principalDivisor_apply₂, (hK _ _ (ht _)).2]
    ring
  have := u2_K hs_holds rk_holds p dx' hK' hg'
  rw [canonical, deg_sub, deg_principal_divisor_eq_zero₃, hdeg, u2_K hs_holds rk_holds p dx hK hg] at this
  zify
  linarith

open IntermediateField in
theorem hurwitz_of_kummer [Algebra C.F C'.F] [IsScalarTower κ C.F C'.F] {g g' : ℕ} (hg : IsRiemannGenus κ C.F g)
    (hg' : IsRiemannGenus κ C'.F g') {d : Derivation κ C.F C.F} {x : C.F} (dx : d x = 1)
    {d' : Derivation κ C'.F C'.F} {x' : C'.F} (dx' : d' x' = 1) (hn : n.Prime) (hp : n ≠ p) {u : C.F}
    {s : C'.F} (hs : s ^ n = algebraMap _ _ u) (hgen : C.F⟮s⟯ = ⊤) (hu : ∀ h : C.F, h ^ n ≠ u)
    (hdiv : ∀ V : Place κ C.F, ∃ h, V.1.valuation u = V.1.valuation h ^ n) : g' + n = n * g + 1 := by
  obtain ⟨m, hm⟩ := (curvePullbackStatement_holds κ C C').1 (IsScalarTower.toAlgHom κ C.F C'.F)
  have ψ (a : C.F) : m.ψ a = algebraMap _ _ a := by rw [hm]; rfl
  have integral : IsIntegral C.F s := .of_pow hn.pos (hs ▸ isIntegral_algebraMap)
  have degree : m.dg = n := by
    have h := adjoin.finrank integral
    rw [hgen, finrank_top', ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hn hu)
      (by simp [hs]) (Polynomial.monic_X_pow_sub_C u hn.ne_zero), Polynomial.natDegree_X_pow_sub_C] at h
    exact (Algebra.finrank_eq_of_equiv_equiv (R₁ := m.ψ.fieldRange)
      (AlgEquiv.ofInjectiveField m.ψ).toRingEquiv (.refl C'.F) (RingHom.ext ψ)).symm.trans h
  have s0 : s ≠ 0 := by
    rintro rfl
    exact hu 0 ((algebraMap C.F C'.F).injective (by rw [← hs, map_pow, map_zero]))
  rw [← degree]
  refine hurwitz_of_unramified p m hg hg' dx dx' fun τ => ?_
  obtain ⟨h, hh⟩ := hdiv (m.π τ)
  obtain ⟨t, ht⟩ := exists_isUnif_thm τ
  have equiv : (m.π τ).1.valuation.IsEquiv (τ.1.valuation.comap (algebraMap C.F C'.F)) :=
    Valuation.isEquiv_of_val_le_one fun a => by
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.valuation_le_one_iff, ← ψ, m.ov]
  rw [← map_pow, equiv.eq_iff, map_pow, Valuation.comap_apply, ← hs, map_pow] at hh
  obtain ⟨a, ha⟩ := exists_valuation_eq_of_kummer p τ
    (fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out hn).1 h).symm) s0 hs
    (Algebra.adjoin_eq_top_of_primitive_element integral.isAlgebraic hgen)
    ((pow_left_inj₀ zero_le zero_le hn.ne_zero).1 hh) ht.1
  exact ⟨a, ord_eq_of_val τ ht (by rw [ψ, ha, zpow_one])⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision
