import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing

section Ev
variable {T : Type} [CommRing T] [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]

theorem dist_X_sub_C {β : T} (hβ : β ∈ maximalIdeal T) :
    (Polynomial.X - Polynomial.C β).IsDistinguishedAt (maximalIdeal T) where
  mem {n} hn := by
    rw [Polynomial.natDegree_X_sub_C] at hn
    obtain rfl : n = 0 := by omega
    simpa using (maximalIdeal T).neg_mem_iff.2 hβ
  monic := Polynomial.monic_X_sub_C β

def evAt (β : T) (hβ : β ∈ maximalIdeal T) : PowerSeries T →ₐ[T] T :=
  ((Polynomial.quotientSpanXSubCAlgEquiv β).toAlgHom.comp
    (dist_X_sub_C hβ).algEquivQuotient.symm.toAlgHom).comp (Ideal.Quotient.mkₐ T _)

variable {β : T} (hβ : β ∈ maximalIdeal T)

theorem evAt_C (a : T) : evAt β hβ (PowerSeries.C a) = a := by
  have := (evAt β hβ).commutes a
  simpa using this

theorem evAt_X : evAt β hβ PowerSeries.X = β := by
  have h : (dist_X_sub_C hβ).algEquivQuotient (Ideal.Quotient.mk _ Polynomial.X) =
      Ideal.Quotient.mk _ (PowerSeries.X : PowerSeries T) := by
    simp [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
  show Polynomial.quotientSpanXSubCAlgEquiv β ((dist_X_sub_C hβ).algEquivQuotient.symm
    (Ideal.Quotient.mk _ PowerSeries.X)) = β
  rw [← h, AlgEquiv.symm_apply_apply, Polynomial.quotientSpanXSubCAlgEquiv_mk, Polynomial.eval_X]

theorem eq_trunc_add (F : PowerSeries T) (K : ℕ) :
    F = ∑ k ∈ Finset.range K, PowerSeries.C (PowerSeries.coeff k F) * PowerSeries.X ^ k +
      PowerSeries.X ^ K * PowerSeries.mk fun i => PowerSeries.coeff (i + K) F := by
  ext n
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
  rw [Finset.sum_ite_eq]
  by_cases h : n < K
  · simp [Finset.mem_range.2 h, show ¬ K ≤ n by omega]
  · simp [Finset.mem_range, h, show K ≤ n by omega, Nat.sub_add_cancel (show K ≤ n by omega)]

theorem evAt_trunc (F : PowerSeries T) (K : ℕ) :
    evAt β hβ F = ∑ k ∈ Finset.range K, PowerSeries.coeff k F * β ^ k +
      β ^ K * evAt β hβ (PowerSeries.mk fun i => PowerSeries.coeff (i + K) F) := by
  conv_lhs => rw [eq_trunc_add F K]
  simp [map_add, map_sum, map_mul, map_pow, evAt_C hβ, evAt_X hβ]

theorem evAt_sub_const (F : PowerSeries T) :
    evAt β hβ F = PowerSeries.constantCoeff F + β * evAt β hβ (PowerSeries.mk fun i => PowerSeries.coeff (i + 1) F) := by
  rw [evAt_trunc hβ F 1]; simp

theorem evAt_sub_const_mem (F : PowerSeries T) : evAt β hβ F - PowerSeries.constantCoeff F ∈ Ideal.span {β} := by
  rw [evAt_sub_const hβ F, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self β)

end Ev

section Ann
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem sq_add_sq_mul {ϖ c a b : O} (hϖ : Irreducible ϖ) (hc : c ≠ 0) (h : a ^ 2 + b ^ 2 * (ϖ * c ^ 2) = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  exfalso
  have ha : a ≠ 0 := by
    rintro rfl
    have : b ^ 2 * (ϖ * c ^ 2) = 0 := by simpa using h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hb (pow_eq_zero_iff (by norm_num) |>.1 h1)
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hϖ.ne_zero h2
      · exact hc (pow_eq_zero_iff (by norm_num) |>.1 h2)
  obtain ⟨i, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  obtain ⟨j, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hϖ
  obtain ⟨l, r, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have e : ((u ^ 2 : Oˣ) : O) * ϖ ^ (2 * i) = ((-(w ^ 2 * r ^ 2)) : Oˣ) * ϖ ^ (2 * j + 2 * l + 1) := by
    push_cast
    linear_combination h
  have := IsDiscreteValuationRing.unit_mul_pow_congr_pow hϖ hϖ _ _ _ _ e
  omega

end Ann

section Ann2
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

def gPoly (ϖ c : O) : Polynomial (PowerSeries O) :=
  Polynomial.X ^ 2 - Polynomial.C PowerSeries.X * Polynomial.X + Polynomial.C (PowerSeries.C (ϖ * c ^ 2))

abbrev Ann (ϖ c : O) : Type := AdjoinRoot (gPoly ϖ c)

variable (ϖ c : O)

theorem gPoly_natDegree : (gPoly ϖ c).natDegree = 2 := by
  unfold gPoly; compute_degree!

theorem gPoly_monic : (gPoly ϖ c).Monic := by
  unfold gPoly; monicity!


theorem root_sq : (AdjoinRoot.root (gPoly ϖ c)) ^ 2 - (AdjoinRoot.of (gPoly ϖ c)) PowerSeries.X * (AdjoinRoot.root (gPoly ϖ c)) + (AdjoinRoot.of (gPoly ϖ c)) (PowerSeries.C (ϖ * c ^ 2)) = 0 := by
  have e : AdjoinRoot.mk (gPoly ϖ c) (Polynomial.X ^ 2 - Polynomial.C PowerSeries.X * Polynomial.X +
      Polynomial.C (PowerSeries.C (ϖ * c ^ 2))) = 0 := AdjoinRoot.mk_self
  simpa only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using e

theorem exists_rep (x : Ann ϖ c) : ∃ a b : PowerSeries O, x = (AdjoinRoot.of (gPoly ϖ c)) a + (AdjoinRoot.of (gPoly ϖ c)) b * (AdjoinRoot.root (gPoly ϖ c)) := by
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    have hdeg : (P %ₘ gPoly ϖ c).degree ≤ 1 := by
      have h1 : gPoly ϖ c ≠ 1 := fun h => by simpa [h] using gPoly_natDegree ϖ c
      have := Polynomial.natDegree_modByMonic_lt P (gPoly_monic ϖ c) h1
      rw [gPoly_natDegree] at this
      have h2 : (P %ₘ gPoly ϖ c).natDegree ≤ 1 := by omega
      exact_mod_cast Polynomial.degree_le_of_natDegree_le h2
    refine ⟨(P %ₘ gPoly ϖ c).coeff 0, (P %ₘ gPoly ϖ c).coeff 1, ?_⟩
    have e1 : AdjoinRoot.mk (gPoly ϖ c) P = AdjoinRoot.mk (gPoly ϖ c) (P %ₘ gPoly ϖ c) := by
      rw [AdjoinRoot.mk_eq_mk]
      have := Polynomial.modByMonic_add_div P (gPoly ϖ c)
      exact ⟨P /ₘ gPoly ϖ c, by linear_combination -this⟩
    rw [e1, Polynomial.eq_X_add_C_of_degree_le_one hdeg]
    simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]

theorem rep_eq_zero {a b : PowerSeries O} (h : (AdjoinRoot.of (gPoly ϖ c)) a + (AdjoinRoot.of (gPoly ϖ c)) b * (AdjoinRoot.root (gPoly ϖ c)) = 0) : a = 0 ∧ b = 0 := by
  have h' : AdjoinRoot.mk (gPoly ϖ c) (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 := by
    simpa [AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at h'
  have hz : Polynomial.C a + Polynomial.C b * Polynomial.X = 0 := by
    by_contra hne
    refine (gPoly_monic ϖ c).not_dvd_of_natDegree_lt hne ?_ h'
    rw [gPoly_natDegree]
    calc _ ≤ 1 := by compute_degree
      _ < 2 := by norm_num
  refine ⟨?_, ?_⟩
  · simpa using congrArg (Polynomial.coeff · 0) hz
  · simpa using congrArg (Polynomial.coeff · 1) hz

theorem of_injective : Function.Injective (AdjoinRoot.of (gPoly ϖ c)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact (rep_eq_zero ϖ c (a := a) (b := 0) (by simpa using ha)).1

theorem norm_rep (a b : PowerSeries O) :
    ((AdjoinRoot.of (gPoly ϖ c)) a + (AdjoinRoot.of (gPoly ϖ c)) b * (AdjoinRoot.root (gPoly ϖ c))) * ((AdjoinRoot.of (gPoly ϖ c)) a + (AdjoinRoot.of (gPoly ϖ c)) b * ((AdjoinRoot.of (gPoly ϖ c)) PowerSeries.X - (AdjoinRoot.root (gPoly ϖ c)))) =
      (AdjoinRoot.of (gPoly ϖ c)) (a ^ 2 + a * b * PowerSeries.X + b ^ 2 * PowerSeries.C (ϖ * c ^ 2)) := by
  have := root_sq ϖ c
  simp only [map_add, map_mul, map_pow] at this ⊢
  linear_combination (-((AdjoinRoot.of (gPoly ϖ c)) b) ^ 2) * this

variable {ϖ c}

theorem norm_eq_zero (hϖ : Irreducible ϖ) (hc : c ≠ 0) {a b : PowerSeries O}
    (h : a ^ 2 + a * b * PowerSeries.X + b ^ 2 * PowerSeries.C (ϖ * c ^ 2) = 0) : a = 0 ∧ b = 0 := by
  have key : ∀ k : ℕ, PowerSeries.X ^ k ∣ a ∧ PowerSeries.X ^ k ∣ b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := ih
      have h2 : (PowerSeries.X : PowerSeries O) ^ (2 * k) *
          (a' ^ 2 + a' * b' * PowerSeries.X + b' ^ 2 * PowerSeries.C (ϖ * c ^ 2)) = 0 := by
        rw [← h, ha', hb']; ring
      have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
      have h4 := congrArg (PowerSeries.constantCoeff (R := O)) h3
      simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, mul_zero, add_zero,
        PowerSeries.constantCoeff_C, map_zero] at h4
      obtain ⟨h5, h6⟩ := sq_add_sq_mul hϖ hc h4
      refine ⟨?_, ?_⟩
      · rw [ha', pow_succ]; exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 h5)
      · rw [hb', pow_succ]; exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 h6)
  refine ⟨?_, ?_⟩
  · ext n; simpa using PowerSeries.X_pow_dvd_iff.1 (key (n + 1)).1 n (Nat.lt_succ_self n)
  · ext n; simpa using PowerSeries.X_pow_dvd_iff.1 (key (n + 1)).2 n (Nat.lt_succ_self n)

theorem isDomain (hϖ : Irreducible ϖ) (hc : c ≠ 0) : IsDomain (Ann ϖ c) := by
  have : Nontrivial (Ann ϖ c) := ⟨⟨0, 1, fun h => by
    have := of_injective ϖ c (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact zero_ne_one this⟩⟩
  have : NoZeroDivisors (Ann ϖ c) := ⟨fun {x y} hxy => by
    obtain ⟨a, b, rfl⟩ := exists_rep ϖ c x
    obtain ⟨a', b', rfl⟩ := exists_rep ϖ c y
    have e := congrArg (· * (((AdjoinRoot.of (gPoly ϖ c)) a + (AdjoinRoot.of (gPoly ϖ c)) b * ((AdjoinRoot.of (gPoly ϖ c)) PowerSeries.X - (AdjoinRoot.root (gPoly ϖ c)))) * ((AdjoinRoot.of (gPoly ϖ c)) a' + (AdjoinRoot.of (gPoly ϖ c)) b' * ((AdjoinRoot.of (gPoly ϖ c)) PowerSeries.X - (AdjoinRoot.root (gPoly ϖ c)))))) hxy
    simp only [zero_mul] at e
    have e2 : (AdjoinRoot.of (gPoly ϖ c)) ((a ^ 2 + a * b * PowerSeries.X + b ^ 2 * PowerSeries.C (ϖ * c ^ 2)) *
        (a' ^ 2 + a' * b' * PowerSeries.X + b' ^ 2 * PowerSeries.C (ϖ * c ^ 2))) = 0 := by
      rw [map_mul, ← norm_rep, ← norm_rep, ← e]; ring
    rw [← map_zero (AdjoinRoot.of (gPoly ϖ c))] at e2
    rcases mul_eq_zero.1 (of_injective ϖ c e2) with h | h
    · left; obtain ⟨rfl, rfl⟩ := norm_eq_zero hϖ hc h; simp
    · right; obtain ⟨rfl, rfl⟩ := norm_eq_zero hϖ hc h; simp⟩
  exact NoZeroDivisors.to_isDomain _

end Ann2

theorem isUnit_one_add {R : Type} [CommRing R] [IsLocalRing R] {a : R} (ha : a ∈ maximalIdeal R) :
    IsUnit (1 + a) := by
  by_contra h
  have := sub_mem ((mem_maximalIdeal _).2 h) ha
  simp only [add_sub_cancel_right] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

section Ann3
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ c : O}


theorem pi_mem (hϖ : Irreducible ϖ) : ϖ * c ^ 2 ∈ maximalIdeal O :=
  Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 hϖ.not_isUnit)

variable (ϖ c) in
def chi (hϖ : Irreducible ϖ) : Ann ϖ c →+* ResidueField O :=
  AdjoinRoot.lift ((residue O).comp (PowerSeries.constantCoeff (R := O))) 0 (by
    simp [gPoly]; exact Or.inl hϖ.not_isUnit)

theorem chi_of (hϖ : Irreducible ϖ) (a : PowerSeries O) :
    chi ϖ c hϖ ((AdjoinRoot.of (gPoly ϖ c)) a) = residue O (PowerSeries.constantCoeff (R := O) a) := by
  simp [chi]

theorem chi_root (hϖ : Irreducible ϖ) : chi ϖ c hϖ (AdjoinRoot.root (gPoly ϖ c)) = 0 := by
  simp [chi]

theorem isUnit_iff_chi (hϖ : Irreducible ϖ) (x : Ann ϖ c) : IsUnit x ↔ chi ϖ c hϖ x ≠ 0 := by
  refine ⟨fun h => (h.map (chi ϖ c hϖ)).ne_zero, fun h => ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_rep ϖ c x
  have ha : IsUnit (PowerSeries.constantCoeff (R := O) a) := by
    rw [← residue_ne_zero_iff_isUnit]
    simpa [chi_of, chi_root] using h
  obtain ⟨u, hu⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := a)).2 ha
  set d := ↑u⁻¹ * b
  have e : (AdjoinRoot.of (gPoly ϖ c)) a + (AdjoinRoot.of (gPoly ϖ c)) b * (AdjoinRoot.root (gPoly ϖ c)) = (AdjoinRoot.of (gPoly ϖ c)) a * (1 + (AdjoinRoot.of (gPoly ϖ c)) d * (AdjoinRoot.root (gPoly ϖ c))) := by
    rw [← hu]; simp only [d, map_mul]; rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul]; simp
  rw [e]
  refine (hu ▸ (u.isUnit.map (AdjoinRoot.of (gPoly ϖ c)))).mul ?_
  have n := norm_rep ϖ c 1 d
  simp only [map_one] at n
  have hn : IsUnit (1 ^ 2 + 1 * d * PowerSeries.X + d ^ 2 * PowerSeries.C (ϖ * c ^ 2) : PowerSeries O) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.constantCoeff_X, mul_zero, add_zero,
      PowerSeries.constantCoeff_C, one_pow]
    exact isUnit_one_add (Ideal.mul_mem_left _ _ (pi_mem hϖ))
  exact isUnit_of_mul_isUnit_left (n ▸ hn.map (AdjoinRoot.of (gPoly ϖ c)))

end Ann3

section Ann4
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  {ϖ c : O}

theorem isCompleteNoetherianLocal_annulusRing (hϖ : Irreducible ϖ) (hc : c ≠ 0) : ArtinSoluble.CA.IsCNL (Ann ϖ c) := by
  haveI := isDomain hϖ hc
  haveI : IsAdicComplete (maximalIdeal (PowerSeries O)) (PowerSeries O) :=
    inferInstanceAs (IsAdicComplete (maximalIdeal (MvPowerSeries Unit O)) (MvPowerSeries Unit O))
  refine ArtinSoluble.CA.isCNL_of_finite_of_isDomain (algebraMap (PowerSeries O) (Ann ϖ c)) ?_
  rw [RingHom.finite_algebraMap]
  exact (AdjoinRoot.powerBasis' (gPoly_monic ϖ c)).finite

theorem chi_isLocalHom (hϖ : Irreducible ϖ) : IsLocalHom (chi ϖ c hϖ) :=
  ⟨fun x hx => (isUnit_iff_chi hϖ x).2 hx.ne_zero⟩

theorem mem_max_iff (hϖ : Irreducible ϖ) (hc : c ≠ 0) (x : Ann ϖ c) :
    letI := isCompleteNoetherianLocal_annulusRing hϖ hc; x ∈ maximalIdeal (Ann ϖ c) ↔ chi ϖ c hϖ x = 0 := by
  letI := isCompleteNoetherianLocal_annulusRing hϖ hc
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_chi hϖ, not_not]

theorem finite_residue (hϖ : Irreducible ϖ) (hc : c ≠ 0) [Finite (ResidueField O)] :
    letI := isCompleteNoetherianLocal_annulusRing hϖ hc; Finite (ResidueField (Ann ϖ c)) := by
  letI := isCompleteNoetherianLocal_annulusRing hϖ hc
  haveI := chi_isLocalHom (c := c) hϖ
  exact Finite.of_injective _ (ResidueField.lift (chi ϖ c hϖ)).injective

theorem sum_mem_max (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) : ϖ + c ^ 2 ∈ maximalIdeal O :=
  add_mem ((mem_maximalIdeal _).2 hϖ.not_isUnit) (Ideal.pow_mem_of_mem _ hcm 2 (by norm_num))

variable (ϖ c) in
def bMap (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) : Ann ϖ c →+* O :=
  AdjoinRoot.lift (evAt (ϖ + c ^ 2) (sum_mem_max hϖ hcm)).toRingHom (c ^ 2) (by
    simp [gPoly, evAt_C, evAt_X, Polynomial.eval₂_pow]; ring)

theorem bMap_of (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) (a : PowerSeries O) :
    bMap ϖ c hϖ hcm ((AdjoinRoot.of (gPoly ϖ c)) a) = evAt (ϖ + c ^ 2) (sum_mem_max hϖ hcm) a := by
  simp [bMap]

theorem bMap_root (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) : bMap ϖ c hϖ hcm (AdjoinRoot.root (gPoly ϖ c)) = c ^ 2 := by
  simp [bMap]

variable (ϖ c) in
def fMap {F : Type} [CommRing F] (ψ : O →+* F) (hψ : ∀ a ∈ maximalIdeal O, ψ a = 0) (hϖ : Irreducible ϖ) :
    Ann ϖ c →+* PowerSeries F :=
  AdjoinRoot.lift (PowerSeries.map ψ) PowerSeries.X (by
    simp [gPoly, hψ ϖ ((mem_maximalIdeal _).2 hϖ.not_isUnit)]; ring)

variable {F : Type} [CommRing F] (ψ : O →+* F) (hψ : ∀ a ∈ maximalIdeal O, ψ a = 0)

theorem fMap_of (hϖ : Irreducible ϖ) (a : PowerSeries O) : fMap ϖ c ψ hψ hϖ ((AdjoinRoot.of (gPoly ϖ c)) a) = PowerSeries.map ψ a := by
  simp [fMap]

theorem fMap_root (hϖ : Irreducible ϖ) : fMap ϖ c ψ hψ hϖ (AdjoinRoot.root (gPoly ϖ c)) = PowerSeries.X := by
  simp [fMap]

theorem cc_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map f a) = f (PowerSeries.constantCoeff a) :=
  Eq.symm (RingHom.congr_fun rfl (PowerSeries.constantCoeff a))

theorem fMap_isLocalHom {F : Type} [Field F] (ψ : O →+* F) (hψ : ∀ a ∈ maximalIdeal O, ψ a = 0)
    (hϖ : Irreducible ϖ) : IsLocalHom (fMap ϖ c ψ hψ hϖ) := ⟨fun x hx => by
  obtain ⟨a, b, rfl⟩ := exists_rep ϖ c x
  rw [isUnit_iff_chi hϖ]
  rw [PowerSeries.isUnit_iff_constantCoeff] at hx
  simp only [map_add, map_mul, fMap_of, fMap_root, chi_of, chi_root, mul_zero, add_zero,
    PowerSeries.constantCoeff_X, cc_map] at hx ⊢
  intro h
  rw [residue_eq_zero_iff] at h
  exact hx.ne_zero (hψ _ h)⟩

variable (ϖ c) in
def bX : Ann ϖ c := (AdjoinRoot.root (gPoly ϖ c)) - (AdjoinRoot.of (gPoly ϖ c)) (PowerSeries.C (c ^ 2))
variable (ϖ c) in
def bE : Ann ϖ c := (AdjoinRoot.root (gPoly ϖ c)) + (AdjoinRoot.of (gPoly ϖ c)) (PowerSeries.C ϖ) - (AdjoinRoot.of (gPoly ϖ c)) PowerSeries.X

theorem annulusRing_bE_mul_relation : bE ϖ c * (bX ϖ c + (AdjoinRoot.of (gPoly ϖ c)) (PowerSeries.C (c ^ 2))) = (AdjoinRoot.of (gPoly ϖ c)) (PowerSeries.C ϖ) * bX ϖ c := by
  have := root_sq ϖ c
  simp only [bE, bX, map_mul, map_pow] at this ⊢
  linear_combination this

theorem bMap_annulusFirstGenerator (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) : bMap ϖ c hϖ hcm (bX ϖ c) = 0 := by
  simp [bX, bMap_root, bMap_of, evAt_C]

theorem bMap_annulusSecondGenerator (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) : bMap ϖ c hϖ hcm (bE ϖ c) = 0 := by
  simp [bE, bMap_root, bMap_of, evAt_C, evAt_X]; ring

theorem fMap_annulusFirstGenerator (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) : fMap ϖ c ψ hψ hϖ (bX ϖ c) = PowerSeries.X := by
  simp [bX, fMap_of, fMap_root, hψ c hcm]

theorem fMap_annulusSecondGenerator (hϖ : Irreducible ϖ) : fMap ϖ c ψ hψ hϖ (bE ϖ c) = 0 := by
  simp [bE, fMap_of, fMap_root, hψ ϖ ((mem_maximalIdeal _).2 hϖ.not_isUnit)]

theorem chi_annulusFirstGenerator (hϖ : Irreducible ϖ) (hcm : c ∈ maximalIdeal O) : chi ϖ c hϖ (bX ϖ c) = 0 := by
  simp [bX, chi_of, chi_root, (residue_eq_zero_iff _).2 hcm]

theorem chi_annulusSecondGenerator (hϖ : Irreducible ϖ) : chi ϖ c hϖ (bE ϖ c) = 0 := by
  simp [bE, chi_of, chi_root, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hϖ.not_isUnit)]

end Ann4
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
