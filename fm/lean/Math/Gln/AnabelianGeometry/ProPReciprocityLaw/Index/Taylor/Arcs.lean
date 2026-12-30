import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Limits
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Criterion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Taylor
open MvPowerSeries MumfordTateTateForms.LG

variable {p : ℕ} [Fact p.Prime]

structure Arc (p : ℕ) [Fact p.Prime] where
  series : ℂ_[p] →+* Series p
  constantCoeff_series : ∀ c, constantCoeff (series c) = c

theorem exists_deformation {R F S : Type} [CommRing R] [IsDomain R] [Field F] [CharZero F] [CommRing S]
    [Algebra R F] [FaithfulSMul R F] [Algebra.IsAlgebraic R F] (I : Ideal S) [IsAdicComplete I S]
    (φ : F →+* S) (ρ : R →+* S) (h : ∀ r, φ (algebraMap R F r) - ρ r ∈ I) :
    ∃ T : F →+* S, (∀ r, T (algebraMap R F r) = ρ r) ∧ ∀ c, T c - φ c ∈ I := by
  let := ρ.toAlgebra
  let := FractionRing.liftAlgebra R F
  have : Algebra.IsAlgebraic (FractionRing R) F := .extendScalars (IsFractionRing.injective R _)
  have := (algebraMap (FractionRing R) F).charZero
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing R) F
  have : Algebra.FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth R F := .comp R (FractionRing R) F
  obtain ⟨T, hT⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R) (I := I)
    ⟨(Ideal.Quotient.mk I).comp φ, fun r => Ideal.Quotient.eq.2 (h r)⟩
  exact ⟨T, T.commutes, fun c => Ideal.Quotient.eq.1 (AlgHom.congr_fun hT c)⟩

theorem mem_span_X_iff {f : Series p} :
    f ∈ Ideal.span (Set.range (X : Fin 1 → Series p)) ↔ constantCoeff f = 0 := by
  rw [Set.range_unique, Ideal.mem_span_singleton, X_dvd_iff]
  refine ⟨fun h => h 0 rfl, fun h m hm => ?_⟩
  rwa [Finsupp.unique_ext (g := 0) hm]

theorem exists_arc {σ : Type} {t : σ → ℂ_[p]} (ht : IsTranscendenceBasis ℤ t) (h : σ → ℂ_[p]) :
    ∃ T : Arc p, ∀ i, T.series (t i) = C (t i) + C (h i) * X 0 := by
  have := ht.isAlgebraic
  let ρ := MvPolynomial.eval₂Hom (Int.castRingHom (Series p)) fun i => C (t i) + C (h i) * X 0
  have hρ : constantCoeff.comp ρ = (MvPolynomial.aeval t).toRingHom :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [ρ])
  obtain ⟨T, hT, h0⟩ := exists_deformation (Ideal.span (Set.range (X : Fin 1 → Series p))) C
    (ρ.comp ht.1.aevalEquiv.symm.toRingHom) fun r => by
      rw [mem_span_X_iff, map_sub, constantCoeff_C, sub_eq_zero]
      exact ((RingHom.congr_fun hρ _).trans (ht.1.aeval_repr r)).symm
  refine ⟨⟨T, fun c => by simpa [sub_eq_zero] using mem_span_X_iff.1 (h0 c)⟩, fun i => ?_⟩
  simpa [ρ] using hT (ht.1.aevalEquiv (.X i))

def endpoint (p : ℕ) [Fact p.Prime] : Fin 1 → ℂ_[p] := fun _ => p

theorem norm_endpoint_lt (i : Fin 1) : ‖endpoint p i‖ < 1 := by
  rw [endpoint, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

def tempered (p : ℕ) [Fact p.Prime] : Subring (Series p) :=
  (exists_subring_hasPolynomialGrowthCoeff ℂ_[p] 1).choose.copy {f | HasPolynomialGrowthCoeff f} (Set.ext (exists_subring_hasPolynomialGrowthCoeff ℂ_[p] 1).choose_spec.1).symm

theorem C_mem_tempered (c : ℂ_[p]) : C c ∈ tempered p :=
  let ⟨_, h, hC, _⟩ := exists_subring_hasPolynomialGrowthCoeff ℂ_[p] 1; (h _).1 (hC c)

def temperedSum : tempered p →+* ℂ_[p] where
  toFun f := evS (endpoint p) f.1
  map_one' := by simpa using evalSeries_C (endpoint p) 1
  map_zero' := by simpa using evalSeries_C (endpoint p) 0
  map_mul' f g := sm_mul norm_endpoint_lt f.2 g.2
  map_add' f g := sm_add norm_endpoint_lt f.2 g.2

namespace Arc
variable (T : Arc p) {a b c : ℂ_[p]} {f : Series p}

def domain : Subring ℂ_[p] := (tempered p).comap T.series

theorem exists_value : ∃ ψ : ℂ_[p] → ℂ_[p], (∀ c ∈ T.domain, ψ c = evS (endpoint p) (T.series c)) ∧
    ∀ a b, IsIntegral T.domain a → IsIntegral T.domain b →
      ψ (a + b) = ψ a + ψ b ∧ ψ (a * b) = ψ a * ψ b := by
  obtain ⟨φ, hφ⟩ := Bound.Weight.exists_comp_eq (i := algebraMap T.domain (integralClosure T.domain ℂ_[p]))
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h :)) Algebra.IsIntegral.isIntegral
    (temperedSum.comp (T.series.restrict T.domain (tempered p) fun _ => id))
  have e c (h : IsIntegral T.domain c) : Function.extend Subtype.val φ 0 c = φ ⟨c, h⟩ :=
    Subtype.val_injective.extend_apply φ 0 ⟨c, h⟩
  refine ⟨_, fun c hc => (e c _).trans (RingHom.congr_fun hφ ⟨c, hc⟩), fun a b ha hb => ?_⟩
  rw [e a ha, e b hb, e _ (ha.add hb), e _ (ha.mul hb), ← map_add, ← map_mul]
  exact ⟨rfl, rfl⟩

def value : ℂ_[p] → ℂ_[p] := T.exists_value.choose

theorem value_eq (hc : c ∈ T.domain) : T.value c = evS (endpoint p) (T.series c) :=
  T.exists_value.choose_spec.1 c hc

theorem value_add (ha : IsIntegral T.domain a) (hb : IsIntegral T.domain b) :
    T.value (a + b) = T.value a + T.value b :=
  (T.exists_value.choose_spec.2 a b ha hb).1

theorem value_mul (ha : IsIntegral T.domain a) (hb : IsIntegral T.domain b) :
    T.value (a * b) = T.value a * T.value b :=
  (T.exists_value.choose_spec.2 a b ha hb).2

theorem value_of_series_eq (hf : f ∈ IntS p 1) (h : T.series c = C c + C a * f) :
    c ∈ T.domain ∧ T.value c = c + a * evS (endpoint p) f := by
  let F : tempered p := ⟨_, C_mem_tempered c⟩ + ⟨_, C_mem_tempered a⟩ * ⟨f, polynomialGrowth_of_mem_integralSeries hf⟩
  have hc : c ∈ T.domain := Set.mem_of_eq_of_mem (s := tempered p) h F.2
  have hC a : temperedSum ⟨_, C_mem_tempered (p := p) a⟩ = a := evalSeries_C _ a
  refine ⟨hc, ?_⟩
  rw [T.value_eq hc, h]
  change temperedSum F = _
  rw [map_add, map_mul, hC, hC]
  rfl

theorem series_of_isAlgebraic (hc : IsAlgebraic ℚ c) : T.series c = C c := by
  have : IsDomain (Series p) := NoZeroDivisors.to_isDomain _
  have h : IsIntegral ℂ_[p] (T.series c) :=
    hc.isIntegral.map_of_comp_eq (algebraMap ℚ ℂ_[p]) T.series (RingHom.ext_rat _ _)
  obtain ⟨a, (ha : C a = _)⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h))
  rw [← ha, ← T.constantCoeff_series c, ← ha, constantCoeff_C]

theorem mem_domain_of_isAlgebraic (hc : IsAlgebraic ℚ c) : c ∈ T.domain :=
  Set.mem_of_eq_of_mem (s := tempered p) (T.series_of_isAlgebraic hc) (C_mem_tempered c)

theorem value_of_isAlgebraic (hc : IsAlgebraic ℚ c) : T.value c = c := by
  rw [T.value_eq (T.mem_domain_of_isAlgebraic hc), T.series_of_isAlgebraic hc, evalSeries_C]

end Arc
end MainClauses.AnabelianReciprocity.ProP.Index.Taylor
