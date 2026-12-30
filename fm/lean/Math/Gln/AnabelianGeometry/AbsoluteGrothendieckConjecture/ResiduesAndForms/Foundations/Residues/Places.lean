import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.InversionAutomorphism

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem places_mem_of_isIntegral {F : Type*} [Field F] (V : ValuationSubring F) {R : Type*}
    [CommRing R] (f : R →+* F) (hf : ∀ r, f r ∈ V) {a : F} (ha : f.IsIntegralElem a) : a ∈ V := by
  obtain ⟨P, hmon, heval⟩ := ha
  by_contra hna
  have hv : 1 < V.valuation a := by
    rw [← V.valuation_le_one_iff] at hna; exact not_le.mp hna
  have hv0 : V.valuation a ^ P.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hv))
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, map_one, one_mul] at heval
  have hlt : V.valuation (∑ i ∈ Finset.range P.natDegree, f (P.coeff i) * a ^ i) <
      V.valuation (a ^ P.natDegree) := by
    rw [map_pow]
    refine Valuation.map_sum_lt _ hv0 fun i hi => ?_
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hf _))) ?_
    exact pow_lt_pow_right₀ hv (Finset.mem_range.mp hi)
  have := Valuation.map_add_eq_of_lt_right _ hlt
  rw [heval, map_zero, map_pow] at this
  exact hv0 this.symm

section FunField

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {k F}

theorem places_phi_iota (f : k[X]) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) =
      eval₂ (algebraMap k F) (algebraMap (RatFunc k) F RatFunc.X) f := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algebraMap_apply, aeval_def]

theorem places_val_const (V : Place k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have ha : algebraMap k F c ∈ V.1 := V.2.1 c
  have hb : algebraMap k F c⁻¹ ∈ V.1 := V.2.1 c⁻¹
  have hne : algebraMap k F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hu : IsUnit (⟨algebraMap k F c, ha⟩ : V.1) :=
    IsUnit.of_mul_eq_one ⟨algebraMap k F c⁻¹, hb⟩
      (Subtype.ext (by simp [map_inv₀, mul_inv_cancel₀ hne]))
  exact (V.1.valuation_eq_one_iff _).mp hu

theorem places_phi_C (c : k) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (C c)) = algebraMap k F c := by
  rw [places_phi_iota, eval₂_C]

theorem mem_of_not_liesOverInfty (V : Place k F) (hV : ¬ LiesOverInfty V) (f : k[X]) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) ∈ V.1 := by
  have hx : algebraMap (RatFunc k) F RatFunc.X ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff]; exact not_lt.mp hV
  rw [places_phi_iota, eval₂_eq_sum_range]
  exact V.1.toSubring.sum_mem fun i _ => mul_mem (V.2.1 _) (pow_mem hx _)

theorem places_val_infty (V : Place k F) (hV : LiesOverInfty V) {f : k[X]} (hf : f ≠ 0) :
    V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) =
      V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ f.natDegree := by
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hv0 : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ f.natDegree ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hv))
  rw [places_phi_iota, eval₂_eq_sum_range, Finset.sum_range_succ]
  have htop : V.1.valuation (algebraMap k F (f.coeff f.natDegree) *
      algebraMap (RatFunc k) F RatFunc.X ^ f.natDegree) =
      V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ f.natDegree := by
    rw [map_mul, map_pow, coeff_natDegree,
      places_val_const V (leadingCoeff_ne_zero.mpr hf), one_mul]
  rw [Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ hv0 fun i hi => ?_
  rw [map_mul, map_pow]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).mpr (V.2.1 _))) ?_
  exact pow_lt_pow_right₀ hv (Finset.mem_range.mp hi)

theorem places_not_liesOver_of_infty (V : Place k F) (hV : LiesOverInfty V) {p : k[X]}
    (hp : p.Monic) (hirr : Irreducible p) : ¬ LiesOver V p := by
  intro h
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hdeg : p.natDegree ≠ 0 := by
    intro h0
    exact hirr.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hp h0]; exact isUnit_one)
  have := places_val_infty V hV hirr.ne_zero
  unfold LiesOver at h
  rw [this] at h
  exact absurd h (not_lt.mpr (le_of_lt (one_lt_pow₀ hv hdeg)))

theorem place_comap_ne_top (V : Place k F) :
    V.1.comap (algebraMap (RatFunc k) F) ≠ ⊤ := by
  intro h
  apply V.2.2
  rw [eq_top_iff]
  intro a _
  have hR : ∀ r : RatFunc k, algebraMap (RatFunc k) F r ∈ V.1 := fun r => by
    rw [← ValuationSubring.mem_comap, h]; exact ValuationSubring.mem_top _
  exact places_mem_of_isIntegral V.1 (algebraMap (RatFunc k) F) hR
    (Algebra.IsIntegral.isIntegral (R := RatFunc k) a)

theorem places_val_le_one (V : Place k F) (hV : ¬ LiesOverInfty V) (f : k[X]) :
    V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) ≤ 1 :=
  (V.1.valuation_le_one_iff _).mpr (mem_of_not_liesOverInfty V hV f)

theorem places_exists_lt (V : Place k F) (hV : ¬ LiesOverInfty V) :
    ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p := by
  by_contra hno
  push Not at hno
  have hall : ∀ f : k[X], f ≠ 0 →
      V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) = 1 := by
    intro f
    induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd rfl h
    | h₂ u hu =>
      intro _
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
      rw [places_phi_C]
      exact places_val_const V hc.ne_zero
    | h₃ a q ha hq ih =>
      intro _
      rw [map_mul, map_mul, map_mul, ih ha, mul_one]
      have hq0 : q ≠ 0 := hq.ne_zero
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      have hm : (q * C q.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hq0
      have hi : Irreducible (q * C q.leadingCoeff⁻¹) :=
        (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc)))).mpr
          hq.irreducible
      have h1 := hno _ hm hi
      unfold LiesOver at h1
      have hq' : q = (q * C q.leadingCoeff⁻¹) * C q.leadingCoeff := by
        rw [mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
      rw [hq', map_mul, map_mul, map_mul, places_phi_C, places_val_const V hlc, mul_one]
      exact le_antisymm (places_val_le_one V hV _) (not_lt.mp h1)
  apply place_comap_ne_top V
  rw [eq_top_iff]
  intro g _
  rw [ValuationSubring.mem_comap]
  apply (V.1.valuation_le_one_iff _).mp
  have hg : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  rw [hg, map_div₀, hall _ g.denom_ne_zero, div_one]
  exact places_val_le_one V hV _

theorem places_lt_iff_dvd (V : Place k F) {p : k[X]} (hirr : Irreducible p)
    (hpV : LiesOver V p) (hV : ¬ LiesOverInfty V) (f : k[X]) :
    V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) < 1 ↔ p ∣ f := by
  constructor
  · intro hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).mpr hnd
    have h1 := congrArg (fun t => V.1.valuation (algebraMap (RatFunc k) F
      (algebraMap k[X] (RatFunc k) t))) hab
    simp only [map_add, map_mul, map_one] at h1
    have hlt : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) a) *
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) +
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b) *
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) < 1 := by
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (places_val_le_one V hV a)) hpV
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (places_val_le_one V hV b)) hf
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (places_val_le_one V hV q)) hpV

theorem places_not_infty_of_liesOver (V : Place k F) {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (h : LiesOver V p) : ¬ LiesOverInfty V :=
  fun hV => places_not_liesOver_of_infty V hV hp hirr h

theorem liesOverInfty_iff_thm (V : Place k F) :
    LiesOverInfty V ↔ ¬ ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p := by
  constructor
  · rintro hV ⟨p, hp, hirr, h⟩
    exact places_not_liesOver_of_infty V hV hp hirr h
  · intro h
    by_contra hV
    exact h (places_exists_lt V hV)

theorem liesOver_unique_thm (V : Place k F) {p q : k[X]} (hp : p.Monic) (hpi : Irreducible p)
    (hq : q.Monic) (hqi : Irreducible q) (h1 : LiesOver V p) (h2 : LiesOver V q) : p = q := by
  have hV := places_not_infty_of_liesOver V hp hpi h1
  have hd : p ∣ q := (places_lt_iff_dvd V hpi h1 hV q).mp h2
  exact eq_of_monic_of_associated hp hq (hpi.associated_of_dvd hqi hd)

end FunField


section Over

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem mem_of_liesOver {V : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) {g : RatFunc k} (hg : ¬ p ∣ g.denom) : algebraMap (RatFunc k) F g ∈ V.1 := by
  have hI := places_not_infty_of_liesOver V hp hirr hV
  apply (V.1.valuation_le_one_iff _).mp
  have hg' : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  have hd : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) = 1 :=
    le_antisymm (places_val_le_one V hI _)
      (not_lt.mp fun h => hg ((places_lt_iff_dvd V hirr hV hI _).mp h))
  rw [hg', map_div₀, hd, div_one]
  exact places_val_le_one V hI _

theorem places_not_mem_of_dvd {V : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) {g : RatFunc k} (hg : p ∣ g.denom) :
    algebraMap (RatFunc k) F g ∉ V.1 := by
  have hI := places_not_infty_of_liesOver V hp hirr hV
  rw [← V.1.valuation_le_one_iff, not_le]
  have hg' : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  have hn : ¬ p ∣ g.num := fun h =>
    hirr.not_isUnit ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' h hg)
  have hnum : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num)) = 1 :=
    le_antisymm (places_val_le_one V hI _)
      (not_lt.mp fun h => hn ((places_lt_iff_dvd V hirr hV hI _).mp h))
  have hden : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) < 1 :=
    (places_lt_iff_dvd V hirr hV hI _).mpr hg
  have hne : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact RatFunc.algebraMap_ne_zero g.denom_ne_zero
  have hpos : 0 < V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hne)
  rw [hg', map_div₀, hnum, one_div]
  exact (one_lt_inv₀ hpos).mpr hden

theorem places_mem_iff_liesOver {V : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) (g : RatFunc k) :
    algebraMap (RatFunc k) F g ∈ V.1 ↔ ¬ p ∣ g.denom :=
  ⟨fun h hd => places_not_mem_of_dvd hp hirr hV hd h, mem_of_liesOver hp hirr hV⟩

theorem comap_eq_of_liesOver {V W : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) (hW : LiesOver W p) :
    V.1.comap (algebraMap (RatFunc k) F) = W.1.comap (algebraMap (RatFunc k) F) := by
  ext g
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, places_mem_iff_liesOver hp hirr hV,
    places_mem_iff_liesOver hp hirr hW]

theorem liesOver_of_comap_eq {V W : Place k F} {p : k[X]} (hV : LiesOver V p)
    (h : W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F)) :
    LiesOver W p := by
  have key : ∀ g : RatFunc k, algebraMap (RatFunc k) F g ∈ W.1 ↔ algebraMap (RatFunc k) F g ∈ V.1 :=
    fun g => by rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, h]
  unfold LiesOver at hV ⊢
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hV ⊢
  rcases hV with h0 | hinv
  · exact Or.inl h0
  · right
    rw [← map_inv₀] at hinv ⊢
    rwa [key]

theorem places_mem_iff_infty {V : Place k F} (hV : LiesOverInfty V) (g : RatFunc k) :
    algebraMap (RatFunc k) F g ∈ V.1 ↔ g.num.natDegree ≤ g.denom.natDegree := by
  by_cases hg0 : g = 0
  · subst hg0
    simp only [map_zero, RatFunc.num_zero, natDegree_zero, zero_le, iff_true]
    exact V.1.zero_mem
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hg' : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  rw [← V.1.valuation_le_one_iff, hg', map_div₀,
    places_val_infty V hV (RatFunc.num_ne_zero hg0), places_val_infty V hV g.denom_ne_zero,
    div_le_one₀ (pow_pos (lt_trans zero_lt_one hv) _), pow_le_pow_iff_right₀ hv]

theorem mem_of_liesOverInfty {V : Place k F} (hV : LiesOverInfty V) {g : RatFunc k}
    (hg : g.num.natDegree ≤ g.denom.natDegree) : algebraMap (RatFunc k) F g ∈ V.1 :=
  (places_mem_iff_infty hV g).mpr hg

theorem comap_eq_of_liesOverInfty {V W : Place k F} (hV : LiesOverInfty V)
    (hW : LiesOverInfty W) :
    V.1.comap (algebraMap (RatFunc k) F) = W.1.comap (algebraMap (RatFunc k) F) := by
  ext g
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, places_mem_iff_infty hV,
    places_mem_iff_infty hW]

theorem integralClosure_le (V : Place k F) (hV : ¬ LiesOverInfty V) {a : F}
    (ha : ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).IsIntegralElem a) :
    a ∈ V.1 :=
  places_mem_of_isIntegral V.1 _ (mem_of_not_liesOverInfty V hV) ha

end Over


section Finite

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra (RatFunc k) F]

@[instance_reducible] def places_alg : Algebra k[X] F :=
  ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).toAlgebra

attribute [local instance 10] places_alg

theorem places_tower : IsScalarTower k[X] (RatFunc k) F :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] places_tower

theorem places_algebraMap_eq :
    algebraMap k[X] F = (algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k)) := rfl

def places_P (k : Type*) [Field k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
    (V : ValuationSubring F) : Ideal (integralClosure k[X] F) :=
  if h : ∀ a : integralClosure k[X] F, (a : F) ∈ V then
    Ideal.comap (((integralClosure k[X] F).val.toRingHom).codRestrict V.toSubring h)
      (IsLocalRing.maximalIdeal V)
  else ⊥

theorem places_mem_P (V : ValuationSubring F) (h : ∀ a : integralClosure k[X] F, (a : F) ∈ V)
    (a : integralClosure k[X] F) : a ∈ places_P k V ↔ V.valuation (a : F) < 1 := by
  rw [places_P, dif_pos h, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem places_P_isPrime (V : ValuationSubring F) (h : ∀ a : integralClosure k[X] F, (a : F) ∈ V) :
    (places_P k V).IsPrime := by
  rw [places_P, dif_pos h]
  exact Ideal.comap_isPrime _ _

variable [CharZero k] [FiniteDimensional (RatFunc k) F]

theorem mem_or_inv_mem_localization_integralClosure (P : Ideal (integralClosure k[X] F)) [P.IsPrime] (hP : P ≠ ⊥) (a : F) :
    (∃ b s : integralClosure k[X] F, s ∉ P ∧ a * s = b) ∨
      (∃ b s : integralClosure k[X] F, s ∉ P ∧ a⁻¹ * s = b) := by
  have : IsDedekindDomain (integralClosure k[X] F) :=
    integralClosure.isDedekindDomain k[X] (RatFunc k) F
  have : IsFractionRing (integralClosure k[X] F) F :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) F
      (integralClosure k[X] F)
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hP _
  have h1P : (1 : integralClosure k[X] F) ∉ P := fun h => (inferInstance : P.IsPrime).ne_top
    ((Ideal.eq_top_iff_one P).mpr h)
  by_cases ha : a = 0
  · left; exact ⟨0, 1, h1P, by simp [ha]⟩
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure k[X] F) a
  have hcoe : ∀ x : integralClosure k[X] F, algebraMap (integralClosure k[X] F) F x = (x : F) :=
    fun _ => rfl
  simp only [hcoe] at ha ⊢
  have hd0 : (d : F) ≠ 0 := by
    intro h0; rw [h0, div_zero] at ha; exact ha rfl
  have hc0 : (c : F) ≠ 0 := by
    intro h0; rw [h0, zero_div] at ha; exact ha rfl
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  obtain ⟨z, hz⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime P) c)
    (algebraMap _ (Localization.AtPrime P) d)
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
  have hs : (s : integralClosure k[X] F) ∉ P := s.2
  rcases hz with hz | hz
  · have h1 : c * b = d * s := hinj (by
      have := congrArg (· * algebraMap _ (Localization.AtPrime P) (s : integralClosure k[X] F)) hz
      simp only [mul_assoc, IsLocalization.mk'_spec] at this
      simpa [map_mul] using this)
    have h1F : (c : F) * b = d * s := by
      have := congrArg (fun t : integralClosure k[X] F => (t : F)) h1
      simpa using this
    right
    refine ⟨b, s, hs, ?_⟩
    rw [inv_div]
    field_simp
    linear_combination -h1F
  · have h1 : d * b = c * s := hinj (by
      have := congrArg (· * algebraMap _ (Localization.AtPrime P) (s : integralClosure k[X] F)) hz
      simp only [mul_assoc, IsLocalization.mk'_spec] at this
      simpa [map_mul] using this)
    have h1F : (d : F) * b = c * s := by
      have := congrArg (fun t : integralClosure k[X] F => (t : F)) h1
      simpa using this
    left
    refine ⟨b, s, hs, ?_⟩
    field_simp
    linear_combination -h1F

theorem places_char (V : ValuationSubring F) (h : ∀ a : integralClosure k[X] F, (a : F) ∈ V)
    (hP0 : places_P k V ≠ ⊥) (a : F) :
    a ∈ V ↔ ∃ b s : integralClosure k[X] F, s ∉ places_P k V ∧ a * s = b := by
  have := places_P_isPrime V h
  have hval1 : ∀ s : integralClosure k[X] F, s ∉ places_P k V → V.valuation (s : F) = 1 :=
    fun s hs => le_antisymm ((V.valuation_le_one_iff _).mpr (h s))
      (not_lt.mp fun hlt => hs ((places_mem_P V h s).mpr hlt))
  constructor
  · intro haV
    by_cases ha : a = 0
    · exact ⟨0, 1, fun h1 => (inferInstance : (places_P k V).IsPrime).ne_top
        ((Ideal.eq_top_iff_one _).mpr h1), by simp [ha]⟩
    rcases mem_or_inv_mem_localization_integralClosure (places_P k V) hP0 a with hc | ⟨b, s, hs, hbs⟩
    · exact hc
    by_cases hb : b ∈ places_P k V
    · exfalso
      have hb1 := (places_mem_P V h b).mp hb
      have hav : V.valuation a ≤ 1 := (V.valuation_le_one_iff _).mpr haV
      have e1 : V.valuation a⁻¹ * V.valuation (s : F) = V.valuation (b : F) := by
        rw [← map_mul, hbs]
      rw [hval1 s hs, mul_one] at e1
      have e2 : V.valuation a * V.valuation a⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      rw [e1] at e2
      have : V.valuation a * V.valuation (b : F) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' hav) hb1
      rw [e2] at this
      exact lt_irrefl _ this
    · refine ⟨s, b, hb, ?_⟩
      rw [← hbs, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · rintro ⟨b, s, hs, hbs⟩
    apply (V.valuation_le_one_iff _).mp
    have e1 : V.valuation a * V.valuation (s : F) = V.valuation (b : F) := by
      rw [← map_mul, hbs]
    rw [hval1 s hs, mul_one] at e1
    rw [e1]
    exact (V.valuation_le_one_iff _).mpr (h b)

theorem places_finite_core {p : k[X]} (hirr : Irreducible p) :
    {V : ValuationSubring F | (∀ f : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) ∈ V) ∧
      V.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) < 1}.Finite := by
  have : IsDedekindDomain (integralClosure k[X] F) :=
    integralClosure.isDedekindDomain k[X] (RatFunc k) F
  have hmax : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  set S := {V : ValuationSubring F | (∀ f : k[X],
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) ∈ V) ∧
      V.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) < 1} with hSdef
  have hO : ∀ V ∈ S, ∀ a : integralClosure k[X] F, (a : F) ∈ V := fun V hV a =>
    places_mem_of_isIntegral V _ hV.1 a.2
  have hpO : ∀ V ∈ S, algebraMap k[X] (integralClosure k[X] F) p ∈ places_P k V := fun V hV =>
    (places_mem_P V (hO V hV) _).mpr hV.2
  have hinjp : Function.Injective (algebraMap k[X] (integralClosure k[X] F)) := by
    intro f g hfg
    have := congrArg (fun t : integralClosure k[X] F => (t : F)) hfg
    exact (algebraMap (RatFunc k) F).injective.comp (IsFractionRing.injective k[X] (RatFunc k))
      this
  have : Module.IsTorsionFree k[X] (integralClosure k[X] F) := .of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · left; exact hinjp (by rw [h, map_zero])
    · right; exact h
  have hP0 : ∀ V ∈ S, places_P k V ≠ ⊥ := fun V hV h0 => by
    have := hpO V hV
    rw [h0, Ideal.mem_bot] at this
    exact hirr.ne_zero (hinjp (by rw [this, map_zero]))
  have himg : places_P k '' S ⊆ Ideal.primesOver (Ideal.span {p}) (integralClosure k[X] F) := by
    rintro _ ⟨V, hV, rfl⟩
    have := places_P_isPrime V (hO V hV)
    refine ⟨inferInstance, ⟨?_⟩⟩
    refine hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hpO V hV
  have hinj : Set.InjOn (places_P k) S := by
    intro V hV W hW h
    ext a
    rw [places_char V (hO V hV) (hP0 V hV), places_char W (hO W hW) (hP0 W hW), h]
  exact Set.Finite.of_finite_image
    ((IsDedekindDomain.primesOver_finite (Ideal.span {p}) (integralClosure k[X] F)).subset himg)
    hinj


end Finite

section Targets

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {k F}

theorem finite_liesOver_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    {V : Place k F | LiesOver V p}.Finite := by
  have hcore := places_finite_core (k := k) (F := F) hirr
  refine (hcore.preimage Subtype.val_injective.injOn).subset ?_
  intro V hV
  exact ⟨mem_of_not_liesOverInfty V (places_not_infty_of_liesOver V hp hirr hV), hV⟩

end Targets


section PlaceEq

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

attribute [local instance 10] places_alg
attribute [local instance] places_tower

theorem place_eq_of_liesOver {V W : Place k F} (hV : ¬ LiesOverInfty V) (hW : ¬ LiesOverInfty W)
    (h : ∀ a : F, ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).IsIntegralElem a →
      (V.1.valuation a < 1 ↔ W.1.valuation a < 1)) : V = W := by
  have hOV : ∀ a : integralClosure k[X] F, (a : F) ∈ V.1 := fun a =>
    integralClosure_le V hV a.2
  have hOW : ∀ a : integralClosure k[X] F, (a : F) ∈ W.1 := fun a =>
    integralClosure_le W hW a.2
  have hPeq : places_P k V.1 = places_P k W.1 := by
    ext a
    rw [places_mem_P V.1 hOV, places_mem_P W.1 hOW]
    exact h a a.2
  have hinjp : Function.Injective (algebraMap k[X] (integralClosure k[X] F)) := by
    intro f g hfg
    have := congrArg (fun t : integralClosure k[X] F => (t : F)) hfg
    exact (algebraMap (RatFunc k) F).injective.comp (IsFractionRing.injective k[X] (RatFunc k))
      this
  have hP0 : places_P k V.1 ≠ ⊥ := by
    obtain ⟨p, _, hirr, hpV⟩ := places_exists_lt V hV
    intro h0
    have hmem : algebraMap k[X] (integralClosure k[X] F) p ∈ places_P k V.1 :=
      (places_mem_P V.1 hOV _).mpr hpV
    rw [h0, Ideal.mem_bot] at hmem
    exact hirr.ne_zero (hinjp (by rw [hmem, map_zero]))
  apply Subtype.ext
  ext a
  rw [places_char V.1 hOV hP0, places_char W.1 hOW (hPeq ▸ hP0), hPeq]

end PlaceEq

section Infty

theorem places_twist_finite {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F]
    [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] :
    {V : ValuationSubring F | (∀ f : k[X],
      algebraMap (RatFunc k) F (fin_inv k (algebraMap k[X] (RatFunc k) f)) ∈ V) ∧
      V.valuation (algebraMap (RatFunc k) F (fin_inv k (algebraMap k[X] (RatFunc k) X))) < 1}.Finite := by
  have hfd := fin_finiteDimensional (F := F) (fin_inv k)
  let A' : Algebra (RatFunc k) F :=
    ((algebraMap (RatFunc k) F).comp (fin_inv k).toRingHom).toAlgebra
  exact @places_finite_core k _ F _ A' _ hfd X irreducible_X

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {k F}

theorem finite_liesOverInfty_thm : {V : Place k F | LiesOverInfty V}.Finite := by
  refine ((places_twist_finite (k := k) (F := F)).preimage Subtype.val_injective.injOn).subset ?_
  intro V hV
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hinv : (algebraMap (RatFunc k) F RatFunc.X)⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀]
    exact le_of_lt (inv_lt_one_of_one_lt₀ hv)
  refine ⟨fun f => ?_, ?_⟩
  · rw [fin_inv_poly, eval₂_eq_sum_range]
    refine V.1.toSubring.sum_mem fun i _ => mul_mem ?_ (pow_mem hinv _)
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact V.2.1 _
  · rw [RatFunc.algebraMap_X, fin_inv_X, map_inv₀, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hv

end Infty

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
