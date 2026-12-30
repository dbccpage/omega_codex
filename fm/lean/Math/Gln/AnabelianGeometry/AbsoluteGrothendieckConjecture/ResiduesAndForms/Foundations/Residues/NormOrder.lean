import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.IdealFactorisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

noncomputable section

open Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section OrdIdeal

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F]

attribute [local instance 10] places_alg
attribute [local instance] places_tower

theorem ord_isDedekindDomain : IsDedekindDomain (integralClosure k[X] F) :=
  integralClosure.isDedekindDomain k[X] (RatFunc k) F

attribute [local instance] ord_isDedekindDomain

theorem ord_ordAt_algebraMap (p f : k[X]) :
    ordAt p (algebraMap k[X] (RatFunc k) f) = ((normalizedFactors f).count p : ℤ) := by
  unfold ordAt
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, normalizedFactors_one,
    Multiset.count_zero, Nat.cast_zero, sub_zero]

theorem ord_span_irreducible {p : k[X]} (hirr : Irreducible p) : Irreducible (Ideal.span {p}) := by
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
  have h0 : Ideal.span {p} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hirr.ne_zero
  exact (Ideal.prime_of_isPrime h0 hP).irreducible

theorem ord_count_span {p f : k[X]} (hp : p.Monic) (hirr : Irreducible p) (hf : f ≠ 0) :
    (normalizedFactors f).count p =
      (normalizedFactors (Ideal.span {f})).count (Ideal.span {p}) := by
  have h1 := emultiplicity_eq_count_normalizedFactors hirr hf
  have hf' : Ideal.span {f} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hf
  have h2 := emultiplicity_eq_count_normalizedFactors (ord_span_irreducible hirr) hf'
  rw [Ideal.emultiplicity_eq_emultiplicity_span, h1, normalize_eq (Ideal.span {p}),
    hp.normalize_eq_self] at h2
  exact_mod_cast h2

theorem ord_norm_ideal {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (b : integralClosure k[X] F) (hb : b ≠ 0) :
    ordAt p (Algebra.norm (RatFunc k) (b : F)) =
      (((normalizedFactors (Ideal.span {b})).map fun P =>
        if P.under k[X] = Ideal.span {p} then P.inertiaDeg k[X] else 0).sum : ℕ) := by
  have : Module.Finite k[X] (integralClosure k[X] F) :=
    IsIntegralClosure.finite k[X] (RatFunc k) F (integralClosure k[X] F)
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
  have hN : Algebra.norm (RatFunc k) (b : F) =
      algebraMap k[X] (RatFunc k) (Algebra.intNorm k[X] (integralClosure k[X] F) b) :=
    (Algebra.algebraMap_intNorm (K := RatFunc k) (L := F) b).symm
  have hN0 : Algebra.intNorm k[X] (integralClosure k[X] F) b ≠ 0 := by
    intro h0
    have := hN
    rw [h0, map_zero, Algebra.norm_eq_zero_iff] at this
    exact hb (Subtype.ext this)
  have hspan0 : Ideal.span {b} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hb
  have hmem : ∀ P ∈ normalizedFactors (Ideal.span {b}), P.IsMaximal ∧ P ≠ ⊥ := by
    intro P hP
    have hPp : Prime P := prime_of_normalized_factor P hP
    have hP0 : P ≠ ⊥ := hPp.ne_zero
    exact ⟨((Ideal.isPrime_iff_bot_or_prime).mpr (Or.inr hPp)).isMaximal hP0, hP0⟩
  have hmap : (normalizedFactors (Ideal.span {b})).map (Ideal.relNorm k[X]) =
      (normalizedFactors (Ideal.span {b})).map fun P => P.under k[X] ^ P.inertiaDeg k[X] := by
    refine Multiset.map_congr rfl fun P hP => ?_
    have := (hmem P hP).1
    exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under k[X])
  have hrel : Ideal.relNorm k[X] (Ideal.span {b}) =
      ((normalizedFactors (Ideal.span {b})).map fun P => P.under k[X] ^ P.inertiaDeg k[X]).prod := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hspan0]
    rw [map_multiset_prod, hmap]
  rw [hN, ord_ordAt_algebraMap, ord_count_span hp hirr hN0, ← Ideal.relNorm_singleton, hrel]
  have hunder : ∀ P ∈ normalizedFactors (Ideal.span {b}),
      Irreducible (P.under k[X]) ∧ P.under k[X] ≠ ⊥ := by
    intro P hP
    obtain ⟨hPm, hP0⟩ := hmem P hP
    have hU0 : P.under k[X] ≠ ⊥ := fun h => hP0 (Ideal.eq_bot_of_comap_eq_bot h)
    have hUp : (P.under k[X]).IsPrime := Ideal.IsPrime.under k[X] P
    exact ⟨(Ideal.prime_of_isPrime hU0 hUp).irreducible, hU0⟩
  rw [normalizedFactors_multiset_prod]
  · rw [Multiset.count_sum, Multiset.map_map]
    refine congrArg (fun m : Multiset ℕ => ((m.sum : ℕ) : ℤ)) (Multiset.map_congr rfl fun P hP => ?_)
    simp only [Function.comp_apply]
    rw [normalizedFactors_pow, normalizedFactors_irreducible (hunder P hP).1,
      normalize_eq (P.under k[X]), Multiset.count_nsmul, Multiset.count_singleton]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  · intro h0
    obtain ⟨P, hP, hP0⟩ := Multiset.mem_map.mp h0
    exact (hunder P hP).2 (pow_eq_zero_iff'.mp hP0).1

end OrdIdeal


section OrdAt

variable {k : Type*} [Field k]

theorem ord_ordAt_div (p : k[X]) {A B : k[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    ordAt p (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) =
      ((normalizedFactors A).count p : ℤ) - (normalizedFactors B).count p := by
  set g : RatFunc k := algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B with hg
  have hB' : algebraMap k[X] (RatFunc k) B ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hA' : algebraMap k[X] (RatFunc k) A ≠ 0 := RatFunc.algebraMap_ne_zero hA
  have hg0 : g ≠ 0 := div_ne_zero hA' hB'
  have hd' : algebraMap k[X] (RatFunc k) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero g.denom_ne_zero
  have key : g.num * B = A * g.denom := by
    have h1 : algebraMap k[X] (RatFunc k) g.num / algebraMap k[X] (RatFunc k) g.denom =
        algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B := by
      rw [RatFunc.num_div_denom]
    rw [div_eq_div_iff hd' hB'] at h1
    exact IsFractionRing.injective k[X] (RatFunc k) (by simpa [map_mul] using h1)
  have hn0 : g.num ≠ 0 := RatFunc.num_ne_zero hg0
  have hc := congrArg (fun q : k[X] => (normalizedFactors q).count p) key
  simp only [normalizedFactors_mul hn0 hB, normalizedFactors_mul hA g.denom_ne_zero,
    Multiset.count_add] at hc
  unfold ordAt
  omega

theorem ord_ordAt_mul (p : k[X]) {g h : RatFunc k} (hg : g ≠ 0) (hh : h ≠ 0) :
    ordAt p (g * h) = ordAt p g + ordAt p h := by
  have e : g * h = algebraMap k[X] (RatFunc k) (g.num * h.num) /
      algebraMap k[X] (RatFunc k) (g.denom * h.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom g, ← RatFunc.num_div_denom h]
    rw [map_mul, map_mul, div_mul_div_comm]
  have hgn := RatFunc.num_ne_zero hg
  have hhn := RatFunc.num_ne_zero hh
  rw [e, ord_ordAt_div p (mul_ne_zero hgn hhn) (mul_ne_zero g.denom_ne_zero h.denom_ne_zero),
    normalizedFactors_mul hgn hhn, normalizedFactors_mul g.denom_ne_zero h.denom_ne_zero,
    Multiset.count_add, Multiset.count_add]
  unfold ordAt
  push_cast
  ring

end OrdAt

section OrdPlace

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

attribute [local instance 10] places_alg
attribute [local instance] places_tower
attribute [local instance] ord_isDedekindDomain

theorem ord_val_lt_one_iff {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (x : K) : v.valuationSubring.valuation x < 1 ↔ v x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    Valuation.mem_valuationSubring_iff, not_le, map_inv₀]
  have hv0 : 0 < v x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  rw [one_lt_inv₀ hv0]
  simp [hx]

theorem ord_place_of_prime {p : k[X]} (P : Ideal (integralClosure k[X] F)) [hPp : P.IsPrime]
    (hP0 : P ≠ ⊥) (hunder : P.under k[X] = Ideal.span {p}) :
    ∃ W : Place k F, LiesOver W p ∧ places_P k W.1 = P := by
  have : IsFractionRing (integralClosure k[X] F) F :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) F
      (integralClosure k[X] F)
  set w : IsDedekindDomain.HeightOneSpectrum (integralClosure k[X] F) := ⟨P, hPp, hP0⟩ with hw
  set v := w.valuation F with hv
  have hle : ∀ a : integralClosure k[X] F, (a : F) ∈ v.valuationSubring := fun a =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (w.valuation_le_one (K := F) a)
  have hk : ∀ c : k, algebraMap k F c ∈ v.valuationSubring := by
    intro c
    have hint : IsIntegral k[X] (algebraMap k F c) := by
      rw [← places_phi_C (F := F) c]
      exact isIntegral_algebraMap (R := k[X]) (A := F) (x := C c)
    exact hle ⟨_, hint⟩
  have hne : v.valuationSubring ≠ ⊤ := by
    obtain ⟨π, hπP, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have hlt : v (π : F) < 1 := (w.valuation_lt_one_iff_mem (K := F) π).mpr hπP
    have hπF : (π : F) ≠ 0 := fun h => hπ0 (Subtype.ext h)
    intro htop
    have hmem : (π : F)⁻¹ ∈ v.valuationSubring := htop ▸ ValuationSubring.mem_top _
    rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hmem
    have hv0 : 0 < v (π : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hπF)
    exact absurd ((inv_le_one₀ hv0).mp hmem) (not_le.mpr hlt)
  refine ⟨⟨v.valuationSubring, hk, hne⟩, ?_, ?_⟩
  · show v.valuationSubring.valuation _ < 1
    rw [ord_val_lt_one_iff]
    have : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) =
        ((algebraMap k[X] (integralClosure k[X] F) p : integralClosure k[X] F) : F) := rfl
    rw [this]
    have hpP : algebraMap k[X] (integralClosure k[X] F) p ∈ P := by
      show p ∈ P.under k[X]
      rw [hunder]
      exact Ideal.mem_span_singleton_self p
    exact (w.valuation_lt_one_iff_mem (K := F) (algebraMap k[X] (integralClosure k[X] F) p)).mpr hpP
  · ext a
    rw [places_mem_P _ hle a, ord_val_lt_one_iff]
    exact w.valuation_lt_one_iff_mem (K := F) a

end OrdPlace

section OrdNorm

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

attribute [local instance 10] places_alg
attribute [local instance] places_tower
attribute [local instance] ord_isDedekindDomain

theorem ord_under_P (V : Place k F) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) : (places_P k V.1).under k[X] = Ideal.span {p} := by
  have hI := places_not_infty_of_liesOver V hp hirr hV
  have hO : ∀ a : integralClosure k[X] F, (a : F) ∈ V.1 := fun a => integralClosure_le V hI a.2
  have := places_P_isPrime V.1 hO
  have hmax : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  symm
  refine hmax.eq_of_le (Ideal.IsPrime.under k[X] (places_P k V.1)).ne_top ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact (places_mem_P V.1 hO _).mpr hV

theorem ord_pow_inj {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a)
    (h1 : a < 1) {m n : ℕ} (h : a ^ m = a ^ n) : m = n :=
  (pow_right_strictAnti₀ h0 h1).injective h

theorem ord_norm_eq_inertiaDeg (V : Place k F) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) {t : F} (ht : IsUnif V t)
    (hunit : ∀ W : Place k F, LiesOver W p → W ≠ V → W.1.valuation t = 1) :
    ordAt p (Algebra.norm (RatFunc k) t) = (places_P k V.1).inertiaDeg k[X] := by
  have ht0 : t ≠ 0 := ht.1
  have : Algebra.IsAlgebraic k[X] F := (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).mpr inferInstance
  obtain ⟨s, hs0, hsint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k[X]) t).exists_integral_multiple
  set b : integralClosure k[X] F := ⟨s • t, hsint⟩ with hbdef
  set sB : integralClosure k[X] F := algebraMap k[X] (integralClosure k[X] F) s with hsBdef
  have hsF : (sB : F) = algebraMap k[X] F s := rfl
  have hsF0 : (sB : F) ≠ 0 := by
    rw [hsF, places_algebraMap_eq, RingHom.comp_apply, _root_.map_ne_zero]
    exact RatFunc.algebraMap_ne_zero hs0
  have hbF : (b : F) = t * (sB : F) := by
    show s • t = _
    rw [Algebra.smul_def, hsF, mul_comm]
  have hb0 : b ≠ 0 := fun h => mul_ne_zero ht0 hsF0 (by rw [← hbF, h]; rfl)
  have hsB0 : sB ≠ 0 := fun h => hsF0 (by rw [h]; rfl)
  have hNt : Algebra.norm (RatFunc k) t ≠ 0 := (Algebra.norm_ne_zero_iff).mpr ht0
  have hNs : Algebra.norm (RatFunc k) (sB : F) ≠ 0 := (Algebra.norm_ne_zero_iff).mpr hsF0
  have hmulN := ord_ordAt_mul p hNt hNs
  rw [← map_mul, ← hbF, ord_norm_ideal hp hirr b hb0, ord_norm_ideal hp hirr sB hsB0] at hmulN
  set PV := places_P k V.1 with hPV
  set g : Ideal (integralClosure k[X] F) → ℕ :=
    fun P => if P.under k[X] = Ideal.span {p} then P.inertiaDeg k[X] else 0 with hgdef
  set Sb := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) with hSb
  set Ss := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {sB}) with hSs
  have hvt : 0 < V.1.valuation t := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ht0)
  have hcountV : Sb.count PV = Ss.count PV + 1 := by
    have e1 := bridge_val_eq V hp hirr hV ht b hb0
    have e2 := bridge_val_eq V hp hirr hV ht sB hsB0
    rw [hbF, map_mul, e2, ← pow_succ'] at e1
    exact (ord_pow_inj hvt ht.2.1 e1).symm
  have hcountW : ∀ P ∈ Sb.toFinset ∪ Ss.toFinset, P.under k[X] = Ideal.span {p} → P ≠ PV →
      Sb.count P = Ss.count P := by
    intro P hP hunder hne
    have hPmem : P ∈ Sb ∨ P ∈ Ss := by
      rcases Finset.mem_union.mp hP with h | h
      · exact Or.inl (Multiset.mem_toFinset.mp h)
      · exact Or.inr (Multiset.mem_toFinset.mp h)
    have hprime : Prime P := by
      rcases hPmem with h | h
      · exact UniqueFactorizationMonoid.prime_of_normalized_factor P h
      · exact UniqueFactorizationMonoid.prime_of_normalized_factor P h
    have hP0 : P ≠ ⊥ := hprime.ne_zero
    have : P.IsPrime := (Ideal.isPrime_iff_bot_or_prime).mpr (Or.inr hprime)
    obtain ⟨W, hW, hWP⟩ := ord_place_of_prime P hP0 hunder
    have hWV : W ≠ V := fun h => hne (by rw [← hWP, h])
    obtain ⟨u, hu⟩ := exists_isUnif_thm W
    have hvu : 0 < W.1.valuation u := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu.1)
    have e1 := bridge_val_eq W hp hirr hW hu b hb0
    have e2 := bridge_val_eq W hp hirr hW hu sB hsB0
    rw [hbF, map_mul, hunit W hW hWV, one_mul, e2, hWP] at e1
    exact (ord_pow_inj hvu hu.2.1 e1).symm
  have hPVmem : PV ∈ Sb.toFinset ∪ Ss.toFinset := by
    refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ?_)
    exact Multiset.count_pos.mp (by rw [hcountV]; exact Nat.succ_pos _)
  have hsum : ∀ S : Multiset (Ideal (integralClosure k[X] F)), S.toFinset ⊆ Sb.toFinset ∪ Ss.toFinset →
      ((S.map g).sum : ℤ) = ∑ P ∈ Sb.toFinset ∪ Ss.toFinset, (S.count P : ℤ) * g P := by
    intro S hS
    rw [Finset.sum_multiset_map_count, Nat.cast_sum, Finset.sum_subset hS]
    · refine Finset.sum_congr rfl fun P _ => ?_
      simp
    · intro P _ hP
      rw [Multiset.count_eq_zero.mpr (fun h => hP (Multiset.mem_toFinset.mpr h))]
      simp
  rw [hsum Sb Finset.subset_union_left, hsum Ss Finset.subset_union_right] at hmulN
  have hdiff : ∑ P ∈ Sb.toFinset ∪ Ss.toFinset, (Sb.count P : ℤ) * g P =
      ∑ P ∈ Sb.toFinset ∪ Ss.toFinset, (Ss.count P : ℤ) * g P +
        ∑ P ∈ Sb.toFinset ∪ Ss.toFinset, if P = PV then (g P : ℤ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    by_cases hq : P.under k[X] = Ideal.span {p}
    · by_cases hPV' : P = PV
      · rw [if_pos hPV', hPV', hcountV]; push_cast; ring
      · rw [if_neg hPV', hcountW P hP hq hPV', add_zero]
    · have : g P = 0 := by simp [hgdef, hq]
      simp [this]
  rw [hdiff, Finset.sum_ite_eq' _ _ (fun P => (g P : ℤ)), if_pos hPVmem] at hmulN
  have hgV : g PV = PV.inertiaDeg k[X] := by
    simp only [hgdef]
    rw [if_pos (ord_under_P V hp hirr hV)]
  rw [hgV] at hmulN
  linarith

end OrdNorm


section OrdInert

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

attribute [local instance 10] places_alg
attribute [local instance] places_tower
attribute [local instance] ord_isDedekindDomain

set_option synthInstance.maxHeartbeats 400000 in
theorem ord_inertiaDeg_eq_one [IsAlgClosed k] (V : Place k F) {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (hV : LiesOver V p) : (places_P k V.1).inertiaDeg k[X] = 1 := by
  have hI := places_not_infty_of_liesOver V hp hirr hV
  have hO : ∀ a : integralClosure k[X] F, (a : F) ∈ V.1 := fun a => integralClosure_le V hI a.2
  have hPprime := places_P_isPrime V.1 hO
  have hmax : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hlies : (places_P k V.1).LiesOver (Ideal.span {p}) := ⟨(ord_under_P V hp hirr hV).symm⟩
  have hPmax : (places_P k V.1).IsMaximal := by
    have hP0 : places_P k V.1 ≠ ⊥ := by
      intro h0
      have hu := ord_under_P V hp hirr hV
      rw [h0] at hu
      have hmem : p ∈ (⊥ : Ideal (integralClosure k[X] F)).under k[X] := by
        rw [hu]; exact Ideal.mem_span_singleton_self p
      have hz : algebraMap k[X] (integralClosure k[X] F) p = 0 := (Ideal.mem_bot).mp hmem
      have hzF := congrArg (fun z : integralClosure k[X] F => (z : F)) hz
      simp only [ZeroMemClass.coe_zero] at hzF
      have : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) = 0 := hzF
      rw [_root_.map_eq_zero] at this
      exact RatFunc.algebraMap_ne_zero hirr.ne_zero this
    exact hPprime.isMaximal hP0
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {p}) (places_P k V.1)]
  let _ := Ideal.Quotient.field (Ideal.span {p})
  let _ := Ideal.Quotient.field (places_P k V.1)
  rw [finrank_eq_one_iff_of_nonzero' (1 : integralClosure k[X] F ⧸ places_P k V.1) one_ne_zero]
  intro w
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨c, hc⟩ := exists_value_thm V (hO β)
  refine ⟨Ideal.Quotient.mk _ (C c), ?_⟩
  rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_mk_of_liesOver]
  rw [Ideal.Quotient.eq]
  have hmem : β - algebraMap k[X] (integralClosure k[X] F) (C c) ∈ places_P k V.1 := by
    rw [places_mem_P V.1 hO]
    have : ((β - algebraMap k[X] (integralClosure k[X] F) (C c) : integralClosure k[X] F) : F) =
        (β : F) - algebraMap k F c := by
      rw [← places_phi_C (F := F) c]
      rfl
    rw [this]
    exact hc
  rw [← neg_sub]
  exact neg_mem hmem

end OrdInert

section OrdMain

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ord_norm_eq [IsAlgClosed k] (V : Place k F) {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (hV : LiesOver V p) {t : F} (ht : IsUnif V t)
    (hunit : ∀ W : Place k F, LiesOver W p → W ≠ V → W.1.valuation t = 1) :
    ordAt p (Algebra.norm (RatFunc k) t) = 1 := by
  rw [ord_norm_eq_inertiaDeg V hp hirr hV ht hunit, ord_inertiaDeg_eq_one V hp hirr hV,
    Nat.cast_one]

end OrdMain

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
