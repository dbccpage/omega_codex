import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.TraceDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SpecializationCommonPoints
open GenericValuationFilter SpecializationOpenStabilizer LocalSystemEquidistribution
variable {A B C kb : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [CommRing C] [Field kb]
def IsChartPointOverCentre (j : A →+* C) (O : ValuationSubring (FractionFieldClosure A)) (ph : Ab A →+* kb) (z : C →+* kb) (ζ : C → Ab A) : Prop :=
  (∀ x : Ab A, ph x = 0 ↔ O.valuation (x : FractionFieldClosure A) < 1) ∧ (∀ a, z (j a) = ph (algebraMap A _ a)) ∧ ∀ t, ph (ζ t) = z t
theorem common {τ R M : Type} [CommRing R] [CommRing M] (f : R →+* M) (p : ℕ) (s : Finset τ) (v : τ → M) (h : ∀ i, ∃ n y, f y = v i ^ p ^ n) :
    ∃ (n : ℕ) (y : τ → R), ∀ i ∈ s, f (y i) = v i ^ p ^ n := by
  choose n y h using h
  refine ⟨s.sup n, fun i => y i ^ p ^ (s.sup n - n i), fun i hi => ?_⟩
  rw [map_pow, h, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Finset.le_sup hi)]
variable (e : FractionFieldClosure A →+* FractionFieldClosure B) (j : A →+* C) (ι : C →+* FractionFieldClosure B) (hι : Function.Injective ι) (hj : ∀ a, ι (j a) = e (algebraMap A _ a))
  (hfix : ∀ (g : FractionFieldGaloisGroup B) t, g (ι t) = ι t) (p : ℕ) [ExpChar (FractionRing A) p]
include hι hj p in
theorem eventually_valuation_integral_relation_lt_one {τ : Type} (s : Finset τ) (β : τ → FractionFieldClosure A) (t : τ → C) (hβ : ∀ i (g : FractionFieldGaloisGroup A), g (β i) = β i) (h : ∑ i ∈ s, e (β i) * ι (t i) = 0) :
    ∀ᶠ O in gen (FractionFieldClosure A), ∀ (ph : Ab A →+* kb) z ζ, IsChartPointOverCentre j O ph z ζ → O.valuation (∑ i ∈ s, β i * ζ (t i)) < 1 := by
  have : ExpChar (FractionFieldClosure A) p := expChar_of_injective_algebraMap (algebraMap (FractionRing A) (FractionFieldClosure A)).injective p
  have : ExpChar (FractionFieldClosure B) p := expChar_of_injective_ringHom e.injective p
  obtain ⟨n, y, hy⟩ := common (algebraMap (FractionRing A) (FractionFieldClosure A)) p s β fun i => SpecializationDescent.inv_pow p _ (hβ i)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s y
  choose! a ha using hd
  have ha' : ∀ i ∈ s, algebraMap A (FractionFieldClosure A) (a i) = algebraMap A (FractionFieldClosure A) d * β i ^ p ^ n := fun i hi => by
    rw [IsScalarTower.algebraMap_apply A (FractionRing A) (FractionFieldClosure A), ha i hi, Algebra.smul_def, map_mul, hy i hi, ← IsScalarTower.algebraMap_apply]
  have h0 : ∑ i ∈ s, j (a i) * t i ^ p ^ n = 0 := by
    apply hι
    have := congrArg (fun v => e (algebraMap A _ d) * v ^ p ^ n) h
    simp only [sum_pow_char_pow, zero_pow (expChar_pow_pos (FractionFieldClosure A) p n).ne', mul_zero, Finset.mul_sum] at this
    rw [map_zero, ← this, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_mul, hj, ha' i hi, map_mul, map_pow, map_pow, mul_pow, mul_assoc]
  filter_upwards [ev_unit (c := algebraMap A (FractionFieldClosure A) d) fun h => nonZeroDivisors.ne_zero d.2 (inj (h.trans (map_zero _).symm))] with O hO ph z ζ hp
  have h1 := (hp.1 (∑ i ∈ s, algebraMap A _ (a i) * ζ (t i) ^ p ^ n)).1 (by
    have := congrArg z h0
    simp only [map_sum, map_mul, map_pow, map_zero, hp.2.1, hp.2.2] at this ⊢
    exact this)
  have e1 : ((∑ i ∈ s, algebraMap A _ (a i) * ζ (t i) ^ p ^ n : Ab A) : FractionFieldClosure A) = algebraMap A _ d * (∑ i ∈ s, β i * ζ (t i)) ^ p ^ n := by
    rw [sum_pow_char_pow, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i hi => by rw [mul_pow, ← mul_assoc, ← ha' i hi]; rfl
  rwa [e1, map_mul, hO, one_mul, map_pow, pow_lt_one_iff (expChar_pow_pos (FractionFieldClosure A) p n).ne'] at h1
theorem sum_lt {K τ : Type} [Field K] (O : ValuationSubring K) (s : Finset τ) (α v : τ → K) (h : ∀ i ∈ s, α i ∈ O ∧ O.valuation (v i) < 1) :
    O.valuation (∑ i ∈ s, α i * v i) < 1 := Valuation.map_sum_lt _ one_ne_zero fun i hi => by
  rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le (h i hi).2 ((O.valuation_le_one_iff _).2 (h i hi).1)
variable (hpr : ∀ g : FractionFieldGaloisGroup A, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x))
include hι hj hfix hpr p
theorem eventually_valuation_linear_relation_lt_one {τ : Type} (s : Finset τ) (μ : τ → FractionFieldClosure A) (t : τ → C) (h : ∑ i ∈ s, e (μ i) * ι (t i) = 0) :
    ∀ᶠ O in gen (FractionFieldClosure A), ∀ (ph : Ab A →+* kb) z ζ, IsChartPointOverCentre j O ph z ζ → O.valuation (∑ i ∈ s, μ i * ζ (t i)) < 1 := by
  have he : ∀ (g : FractionFieldGaloisGroup B) (x : A), g (e (algebraMap A _ x)) = e (algebraMap A _ x) := fun g x => by rw [← hj, hfix]
  obtain ⟨n, α, la, κ, _, σ, ht⟩ := tr e he (s.image μ)
  have ht' := fun i (hi : i ∈ s) => ht (e (μ i)) fun g hg => hg _ (Finset.mem_image_of_mem _ hi)
  choose σ' hσ' using stable e he
  let β : Fin n → τ → FractionFieldClosure A := fun k i => if i ∈ s then ∑ q, σ' (σ q) (la k * μ i) else 0
  have hβ : ∀ k, ∀ i ∈ s, e (β k i) = ∑ q, σ q (e (la k) * e (μ i)) := fun k i hi => by
    simp only [β, if_pos hi, map_sum, ← hσ', ← map_mul e]
  have h1 := eventually_all.2 fun k => (ev_mem (α k)).and (eventually_valuation_integral_relation_lt_one (kb := kb) e j ι hι hj p s (β k) t (fun i g => by
    by_cases hi : i ∈ s
    · obtain ⟨g', hg⟩ := hpr g
      apply e.injective
      rw [← hg, hβ k i hi, (ht' i hi).2]
    · simp [β, hi]) (by
    rw [Finset.sum_congr rfl fun i hi => by rw [hβ k i hi, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have := congrArg (fun v => σ q (e (la k) * v)) h
    simp only [mul_zero, map_zero, Finset.mul_sum, map_sum, map_mul, hfix] at this ⊢
    simpa only [mul_assoc] using this))
  refine h1.mono fun O hO ph z ζ hp => ?_
  have e1 : ∑ i ∈ s, μ i * ζ (t i) = ∑ k, α k * ∑ i ∈ s, β k i * ζ (t i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    congr 1
    apply e.injective
    rw [(ht' i hi).1, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hβ k i hi]
  rw [e1]
  exact sum_lt O _ _ _ fun k _ => ⟨(hO k).1, (hO k).2 ph z ζ hp⟩
theorem rel (P : MvPolynomial C (FractionFieldClosure A)) (h : MvPolynomial.eval₂ e ι P = 0) :
    ∀ᶠ O in gen (FractionFieldClosure A), ∀ (ph : Ab A →+* kb) z ζ, IsChartPointOverCentre j O ph z ζ → O.valuation (MvPolynomial.eval (fun t => (ζ t : FractionFieldClosure A)) P) < 1 := by
  rw [MvPolynomial.eval₂_eq] at h
  have h1 := eventually_valuation_linear_relation_lt_one (kb := kb) e j ι hι hj hfix p hpr P.support (fun d => P.coeff d) (fun d => ∏ i ∈ d.support, i ^ d i) (by
    simpa only [map_prod, map_pow] using h)
  filter_upwards [h1, (eventually_all_finset P.support).2 fun d _ => ev_mem (P.coeff d)] with O h1 h2 ph z ζ hp
  have h3 := sum_lt O P.support (fun d => P.coeff d) (fun d => ((∏ i ∈ d.support, ζ i ^ d i - ζ (∏ i ∈ d.support, i ^ d i) : Ab A) : FractionFieldClosure A))
    fun d hd => ⟨h2 d hd, (hp.1 _).1 (by simp [hp.2.2])⟩
  have := Valuation.map_add_lt _ (h1 ph z ζ hp) h3
  rw [← Finset.sum_add_distrib] at this
  rw [MvPolynomial.eval_eq]
  simpa [← mul_add] using this
omit hpr in
theorem pw [IsDomain C] [IsIntegrallyClosed C] (hB : ∀ y : B, ∃ t, ι t = algebraMap B _ y) (u : FractionFieldClosure B) (s : Finset (FractionFieldClosure A))
    (hs : ∀ g : FractionFieldGaloisGroup B, (∀ c ∈ s, g (e c) = e c) → g u = u)
    (hu : ∀ V : ValuationSubring (FractionFieldClosure B), (∀ c, e c ∈ V) → (∀ t, ι t ∈ V) → u ∈ V) :
    ∃ (n : ℕ) (Q : MvPolynomial C (FractionFieldClosure A)), MvPolynomial.eval₂Hom e ι Q = u ^ p ^ n := by
  have : ExpChar (FractionFieldClosure A) p := expChar_of_injective_algebraMap (algebraMap (FractionRing A) (FractionFieldClosure A)).injective p
  have : ExpChar (FractionFieldClosure B) p := expChar_of_injective_ringHom e.injective p
  have : ExpChar (FractionRing B) p := (algebraMap (FractionRing B) (FractionFieldClosure B)).expChar (algebraMap (FractionRing B) (FractionFieldClosure B)).injective p
  have he : ∀ (g : FractionFieldGaloisGroup B) (x : A), g (e (algebraMap A _ x)) = e (algebraMap A _ x) := fun g x => by rw [← hj, hfix]
  obtain ⟨n, α, la, κ, _, σ, ht⟩ := tr e he s
  obtain ⟨h1, h2⟩ := ht u hs
  obtain ⟨N, Q, hQ⟩ := common (MvPolynomial.eval₂Hom e ι) p Finset.univ (fun i => ∑ q, σ q (e (la i) * u)) fun i => by
    obtain ⟨m, y, hy⟩ := SpecializationDescent.inv_pow p _ (h2 i)
    obtain ⟨a, ha, h3⟩ := exists_ne_zero_centred_of_eventually (eventually_mem_valuationSubring_generic e (Set.range ι) (∑ q, σ q (e (la i) * u)) fun V hV hV' => sum_mem fun q _ => by
      have h4 : ∀ c, σ q (e c) ∈ V := fun c => by obtain ⟨c', h⟩ := stable e he (σ q) c; exact h ▸ hV c'
      rw [map_mul]
      exact V.mul_mem _ _ (h4 _) (hu (V.comap (σ q : FractionFieldClosure B →+* FractionFieldClosure B)) h4 fun t => show σ q _ ∈ V from (hfix _ t).symm ▸ hV' _ ⟨t, rfl⟩))
    have ha0 : ι (j a) ≠ 0 := by rw [hj, _root_.map_ne_zero]; exact fun h => ha (inj (h.trans (map_zero _).symm))
    have hle : Submonoid.powers (j a) ≤ nonZeroDivisors C := powers_le_nonZeroDivisors_of_noZeroDivisors fun h => ha0 (by rw [h, map_zero])
    have : IsDomain (Localization.Away (j a)) := IsLocalization.isDomain_localization hle
    have : IsIntegrallyClosed (Localization.Away (j a)) := isIntegrallyClosed_of_isLocalization _ _ hle
    let ι' : Localization.Away (j a) →+* FractionFieldClosure B := IsLocalization.Away.lift (j a) (g := ι) ha0.isUnit
    have hι' : ∀ t, ι' (algebraMap C _ t) = ι t := IsLocalization.Away.lift_eq _ _
    obtain ⟨y1, y2, -, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    obtain ⟨t1, e1⟩ := hB y1
    obtain ⟨t2, e2⟩ := hB y2
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← e1, ← e2, ← hι', ← hι'] at hy
    obtain ⟨t, ht⟩ := nrm ι' ((IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun h => by rw [← hι', h, hι'], fun h => by rw [hι h]⟩) _ _ fun V hV => by
      rw [hy]
      have h5 : ∀ x : A, algebraMap A _ x ∈ V.comap e := fun x => show e _ ∈ V by rw [← hj, ← hι']; exact hV _
      refine pow_mem (h3 (V.comap e) ⟨h5, (SpecializationValuationComparison.eq_iff _ _).2 ⟨h5 a, ?_⟩⟩ V (fun c hc => hc) (by rintro _ ⟨t, rfl⟩; exact hι' t ▸ hV _)) _
      rw [← SpecializationValuationComparison.lt_of e (W := V) fun _ => Iff.rfl, ← hj, SpecializationValuationComparison.lt_iff]
      rintro (h | h); exact ha0 h
      have := congrArg ι' (IsLocalization.Away.mul_invSelf (S := Localization.Away (j a)) (j a))
      rw [map_mul, map_one, hι'] at this
      exact h (inv_eq_of_mul_eq_one_right this ▸ hV _)
    obtain ⟨⟨c, _, k, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers (j a)) t
    have := congrArg ι' hc
    simp only [map_mul, hι', map_pow] at this
    refine ⟨m, MvPolynomial.X c * MvPolynomial.C ((algebraMap A _ a)⁻¹ ^ k), ?_⟩
    rw [← hy, ← ht, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, ← this, map_pow, map_inv₀, ← hj, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, mul_one]
  refine ⟨N, ∑ i, MvPolynomial.C (α i ^ p ^ N) * Q i, ?_⟩
  conv_rhs => rw [h1, sum_pow_char_pow]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [map_mul, hQ i hi, MvPolynomial.eval₂Hom_C, map_pow, mul_pow]
end PadicSections.G.FunctionFieldLanglands.SpecializationCommonPoints
