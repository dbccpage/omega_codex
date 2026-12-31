import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
section
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.QuadraticRootFiniteField

section fin
variable {k0 k : Type} [Field k0] [Finite k0] [Field k] [Finite k] [Algebra k0 k]

def qp (b a : k0) : k0[X] := X ^ 2 - C b * X - C a

lemma natDegree_quadraticPoly (b a : k0) : (qp b a).natDegree = 2 := by
  unfold qp
  compute_degree!

lemma monic_quadraticPoly (b a : k0) : (qp b a).Monic := by
  unfold qp
  monicity!

lemma irreducible_qp_of_no_root {b a : k0} (h : ∀ x : k0, x ^ 2 - b * x - a ≠ 0) : Irreducible (qp b a) := by
  have hm := monic_quadraticPoly b a
  have hd := natDegree_quadraticPoly b a
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have := (mem_roots'.1 hx).2
  apply h x
  simpa [qp, IsRoot] using this

theorem root_even {b a : k0} (h : ∀ x : k0, x ^ 2 - b * x - a ≠ 0) (hev : Even (Module.finrank k0 k)) :
    ∃ r : k, r ^ 2 - algebraMap k0 k b * r - algebraMap k0 k a = 0 ∧ 2 * r - algebraMap k0 k b ≠ 0 := by
  classical
  have hP := irreducible_qp_of_no_root h
  set P := qp b a with hPd
  obtain ⟨g, hg⟩ := hev
  haveI : Fact (Irreducible P) := ⟨hP⟩
  haveI := Fintype.ofFinite k0
  haveI := Fintype.ofFinite k
  set Q := Fintype.card k0 with hQ
  have hmf : Module.Finite k0 (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  haveI : Finite (AdjoinRoot P) := Module.finite_of_finite k0
  haveI := Fintype.ofFinite (AdjoinRoot P)
  have hL : Fintype.card (AdjoinRoot P) = Q ^ 2 := by
    have h1 := Module.card_eq_pow_finrank (K := k0) (V := AdjoinRoot P)
    have h2 : Module.finrank k0 (AdjoinRoot P) = 2 := by
      rw [(AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_quadraticPoly]
    rw [h1, h2]
  have hk : Fintype.card k = Q ^ (g + g) := by
    rw [Module.card_eq_pow_finrank (K := k0) (V := k), hg]
  have hα : (AdjoinRoot.root P) ^ (Fintype.card k) = AdjoinRoot.root P := by
    have := FiniteField.pow_card_pow g (AdjoinRoot.root P)
    rw [hL, ← pow_mul, two_mul, ← hk] at this
    exact this
  have hdvd : P ∣ X ^ (Fintype.card k) - X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hα, sub_self]
  set Pk := P.map (algebraMap k0 k) with hPk
  have hdk : Pk ∣ (X ^ (Fintype.card k) - X : k[X]) := by
    have := Polynomial.map_dvd (algebraMap k0 k) hdvd
    simpa using this
  have hcard : 1 < Fintype.card k := Fintype.one_lt_card
  have hne := FiniteField.X_pow_card_sub_X_ne_zero k hcard
  have hsp : (X ^ (Fintype.card k) - X : k[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k hcard]
    simp
  have hsk : Pk.Splits := hsp.of_dvd hne hdk
  have hdeg : Pk.degree ≠ 0 := by
    rw [hPk, degree_map, degree_eq_natDegree hP.ne_zero, hPd, natDegree_quadraticPoly]
    norm_num
  obtain ⟨r, hr⟩ := hsk.exists_eval_eq_zero hdeg
  have hev : ∀ x : k, Pk.eval x = x ^ 2 - algebraMap k0 k b * x - algebraMap k0 k a := by
    intro x; simp [hPk, hPd, qp]
  refine ⟨r, by rw [← hev]; exact hr, ?_⟩
  have hsep : Pk.Separable := (PerfectField.separable_of_irreducible hP).map
  obtain ⟨u, v, huv⟩ := hsep
  have h1 := congrArg (Polynomial.eval r) huv
  have hder : (derivative Pk).eval r = 2 * r - algebraMap k0 k b := by
    simp [hPk, hPd, qp, one_add_one_eq_two]
  intro h0
  simp only [eval_add, eval_mul, hr, hder, h0, mul_zero, add_zero, eval_one, zero_ne_one] at h1
end fin

section newton
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem newton {a b r0 : K} {ρ : ℝ} (hρ : ρ < 1) (hf : ‖r0 ^ 2 - b * r0 - a‖ ≤ ρ) (hc : ‖2 * r0 - b‖ = 1) :
    ∃ r : K, r ^ 2 = a + b * r := by
  set c := 2 * r0 - b with hcd
  have hc0 : c ≠ 0 := by intro e; rw [e] at hc; simp at hc
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hf
  let T : K → K := fun x => x - (x ^ 2 - b * x - a) / c
  have hT1 : ∀ x, T x - r0 = -((x - r0) ^ 2 + (r0 ^ 2 - b * r0 - a)) / c := by
    intro x; simp only [T]; field_simp; rw [hcd]; ring
  have hT2 : ∀ x y, T x - T y = (x - y) * ((r0 - x) + (r0 - y)) / c := by
    intro x y; simp only [T]; field_simp; rw [hcd]; ring
  have hn : ∀ {x : K}, ‖x‖ ≤ ρ → ‖x ^ 2‖ ≤ ρ := by
    intro x hx
    rw [norm_pow]; nlinarith [norm_nonneg x]
  let s : ℕ → K := fun n => T^[n] r0
  have hs : ∀ n, s (n + 1) = T (s n) := fun n => Function.iterate_succ_apply' T n r0
  have key : ∀ n, ‖s n - r0‖ ≤ ρ ∧ ‖s n - s (n + 1)‖ ≤ ρ * ρ ^ n := by
    intro n
    induction n with
    | zero =>
      constructor
      · simpa [s] using hρ0
      · have : s 0 - s 1 = (r0 ^ 2 - b * r0 - a) / c := by
          simp only [s, Function.iterate_zero, id, Function.iterate_one, T]; ring
        rw [this, norm_div, hc]; simpa using hf
    | succ n ih =>
      have h1 : ‖s (n + 1) - r0‖ ≤ ρ := by
        rw [hs, hT1, norm_div, hc, div_one, norm_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hn ih.1) hf)
      refine ⟨h1, ?_⟩
      rw [hs (n + 1), hs n, hT2, norm_div, hc, div_one, norm_mul, ← hs n]
      have h2 : ‖(r0 - s n) + (r0 - s (n + 1))‖ ≤ ρ := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_sub_rev]; exact ih.1
        · rw [norm_sub_rev]; exact h1
      calc _ ≤ (ρ * ρ ^ n) * ρ := mul_le_mul ih.2 h2 (norm_nonneg _) (by positivity)
        _ = ρ * ρ ^ (n + 1) := by ring
  have hcs : CauchySeq s := cauchySeq_of_le_geometric ρ ρ hρ fun n => by
    rw [dist_eq_norm]; exact (key n).2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hTc : Continuous T := by
    simp only [T]; fun_prop
  have h1 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds (T L)) := by
    simp only [hs]; exact (hTc.tendsto L).comp hL
  have h2 := tendsto_nhds_unique h1 ((Filter.tendsto_add_atTop_iff_nat 1).2 hL)
  refine ⟨L, ?_⟩
  have h3 : (L ^ 2 - b * L - a) / c = 0 := by
    have : L - (L ^ 2 - b * L - a) / c = L := h2
    simpa using this
  have h4 : L ^ 2 - b * L - a = 0 := by
    rcases div_eq_zero_iff.1 h3 with h | h
    · exact h
    · exact absurd h hc0
  linear_combination h4
end newton
end UnitaryTraceFormula.QuadraticRootFiniteField
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open Polynomial

section
variable (O F K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [Field K] [Algebra F K] [Algebra O K] [IsScalarTower O F K] [FiniteDimensional F K] [CharZero F]

include F
theorem fld_fin : Module.Finite O (integralClosure O K) :=
  IsIntegralClosure.finite O F K (integralClosure O K)

theorem isPrincipalIdealRing_integralClosure : IsPrincipalIdealRing (integralClosure O K) := by
  haveI := integralClosure.isDedekindDomain O F K
  let S := integralClosure O K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hne : algebraMap O S ϖ ≠ 0 := by
    intro h0
    have h1 : algebraMap O K ϖ = 0 := by
      have := congrArg (algebraMap S K) h0
      simpa [← IsScalarTower.algebraMap_apply] using this
    have h2 : algebraMap O F ϖ = 0 := by
      rw [IsScalarTower.algebraMap_apply O F K] at h1
      simpa using h1
    exact hϖ.ne_zero (IsFractionRing.injective O F (by simpa using h2))
  have hfin := Ideal.finite_factors (I := Ideal.span {algebraMap O S ϖ}) (by simpa using hne)
  refine IsPrincipalIdealRing.of_finite_primes ?_
  refine ((hfin.image (fun v => v.asIdeal)).union (Set.finite_singleton (⊥ : Ideal S))).subset ?_
  intro P hP
  by_cases hb : P = ⊥
  · exact Or.inr hb
  left
  refine ⟨⟨P, hP, hb⟩, ?_, rfl⟩
  show P ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  haveI : P.IsPrime := hP
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hc : P.comap (algebraMap O S) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  have hm : (P.comap (algebraMap O S)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hc
  have := IsLocalRing.eq_maximalIdeal hm
  have h2 : ϖ ∈ P.comap (algebraMap O S) := by
    rw [this]; exact (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  exact h2
end

theorem isPrincipalIdealRing_pi_of_finite {ι : Type} [Finite ι] (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, IsPrincipalIdealRing (R i)] :
    IsPrincipalIdealRing (∀ i, R i) := by
  haveI := Fintype.ofFinite ι
  refine ⟨fun J => ?_⟩
  let Ji : ∀ i, Ideal (R i) := fun i => J.map (Pi.evalRingHom R i)
  have hs : ∀ i, Function.Surjective (Pi.evalRingHom R i) := fun i x => ⟨Pi.single i x, by simp⟩
  choose g hg using fun i => (IsPrincipalIdealRing.principal (Ji i)).principal
  refine ⟨⟨g, ?_⟩⟩
  apply le_antisymm
  · intro x hx
    rw [show (Submodule.span _ {g} : Ideal _) = Ideal.span {g} from rfl, Ideal.mem_span_singleton]
    have : ∀ i, ∃ c, x i = g i * c := by
      intro i
      have h1 : x i ∈ Ji i := Ideal.mem_map_of_mem (Pi.evalRingHom R i) hx
      rw [hg i] at h1
      rw [show (Submodule.span _ {g i} : Ideal _) = Ideal.span {g i} from rfl, Ideal.mem_span_singleton] at h1
      exact h1
    choose c hc using this
    exact ⟨c, funext hc⟩
  · rw [show (Submodule.span _ {g} : Ideal _) = Ideal.span {g} from rfl, Ideal.span_singleton_le_iff_mem]
    have : ∀ i, ∃ y ∈ J, y i = g i := by
      intro i
      have h1 : g i ∈ Ji i := by rw [hg i]; exact Submodule.subset_span rfl
      have := (Ideal.mem_map_iff_of_surjective _ (hs i)).1 h1
      obtain ⟨y, hy, e⟩ := this
      exact ⟨y, hy, e⟩
    choose y hy hyg using this
    have : g = ∑ i, (Pi.single i (1 : R i) : ∀ j, R j) * y i := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.mul_apply]
      rw [Finset.sum_eq_single j]
      · simp [hyg]
      · intro b _ hb
        simp [Pi.single_apply, hb.symm]
      · simp
    rw [this]
    exact J.sum_mem fun i _ => J.mul_mem_left _ (hy i)

section
variable (O F E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [CommRing E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E] [CharZero F]
  [IsReduced E]
include F

theorem int_of_pi {ι : Type} [Finite ι] (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, Algebra O (R i)]
    (f : ∀ i, E →ₐ[O] R i) (hf : ∀ y, (∀ i, f i y = 0) → y = 0) (y : E) (hy : ∀ i, IsIntegral O (f i y)) :
    IsIntegral O y := by
  haveI := Fintype.ofFinite ι
  choose p hm hp using hy
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ fun i _ => hm i, ?_⟩
  rw [← aeval_def]
  apply hf
  intro i
  rw [← aeval_algHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [aeval_def]; exact hp i)

theorem sem : Module.Finite O (integralClosure O E) ∧ IsPrincipalIdealRing (integralClosure O E) := by
  haveI : IsArtinianRing E := IsArtinianRing.of_finite F E
  let ι := MaximalSpectrum E
  haveI : Finite ι := inferInstance
  haveI := Fintype.ofFinite ι
  have hmax : ∀ i : ι, i.asIdeal.IsMaximal := fun i => i.isMaximal
  letI fi : ∀ i : ι, Field (E ⧸ i.asIdeal) := fun i => Ideal.Quotient.field i.asIdeal
  haveI fd : ∀ i : ι, FiniteDimensional F (E ⧸ i.asIdeal) := fun i =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F i.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  have hinj : ∀ y : E, (∀ i : ι, Ideal.Quotient.mk i.asIdeal y = 0) → y = 0 := by
    intro y hy
    apply (IsArtinianRing.equivPi E).injective
    rw [map_zero]
    funext i
    rw [IsArtinianRing.equivPi_apply]
    exact hy i
  let R : ι → Type := fun i => integralClosure O (E ⧸ i.asIdeal)
  haveI : ∀ i, Module.Finite O (R i) := fun i => fld_fin O F (E ⧸ i.asIdeal)
  haveI : ∀ i, IsPrincipalIdealRing (R i) := fun i => isPrincipalIdealRing_integralClosure O F (E ⧸ i.asIdeal)
  let mk : ∀ i : ι, E →ₐ[O] E ⧸ i.asIdeal := fun i => Ideal.Quotient.mkₐ O i.asIdeal
  have hsurj : ∀ i : ι, ∀ y : integralClosure O E, IsIntegral O (mk i y) := fun i y => y.2.map (mk i)
  let g : integralClosure O E →ₐ[O] ∀ i, R i :=
    Pi.algHom O R fun i => ((mk i).comp (integralClosure O E).val).codRestrict (integralClosure O (E ⧸ i.asIdeal))
      (fun y => hsurj i y)
  have hg : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      apply Subtype.ext
      apply hinj
      intro i
      exact congrArg Subtype.val (congrFun hy i)
    · intro s
      obtain ⟨y, hy⟩ := (IsArtinianRing.equivPi E).surjective (fun i => (s i : E ⧸ i.asIdeal))
      have hyi : ∀ i, mk i y = s i := by
        intro i
        have := congrFun hy i
        rwa [IsArtinianRing.equivPi_apply] at this
      have hint : IsIntegral O y := int_of_pi O F E (ι := ι) (fun i : ι => E ⧸ i.asIdeal) mk (fun y hy => hinj y hy) y
        (fun i => by rw [hyi]; exact (s i).2)
      refine ⟨⟨y, hint⟩, ?_⟩
      funext i
      exact Subtype.ext (hyi i)
  let ge := AlgEquiv.ofBijective g hg
  haveI := isPrincipalIdealRing_pi_of_finite R
  exact ⟨Module.Finite.equiv ge.symm.toLinearEquiv, IsPrincipalIdealRing.of_surjective ge.symm.toRingEquiv.toRingHom ge.symm.surjective⟩

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open Polynomial IsLocalRing
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.QuadraticRootFiniteField

section
variable (O F K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [Field K] [Algebra F K] [Algebra O K] [IsScalarTower O F K] [FiniteDimensional F K] [CharZero F]

include F
theorem lies [IsLocalRing (integralClosure O K)] :
    (maximalIdeal (integralClosure O K)).LiesOver (maximalIdeal O) := by
  haveI : Algebra.IsIntegral O (integralClosure O K) := integralClosure.AlgebraIsIntegral
  have : ((maximalIdeal (integralClosure O K)).comap (algebraMap O (integralClosure O K))).IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
  exact ⟨(IsLocalRing.eq_maximalIdeal this).symm⟩

theorem ef [IsLocalRing (integralClosure O K)] {π : O} (hπ : Irreducible π) :
    ∃ (t : integralClosure O K) (e : ℕ), Irreducible t ∧ Associated (algebraMap O (integralClosure O K) π) (t ^ e) ∧
      e * Ideal.inertiaDeg' (maximalIdeal O) (maximalIdeal (integralClosure O K)) = Module.finrank F K := by
  set S := integralClosure O K with hS
  haveI := integralClosure.isDedekindDomain O F K
  have hinjK : Function.Injective (algebraMap O K) := by
    rw [IsScalarTower.algebraMap_eq O F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective O F)
  have hinj : Function.Injective (algebraMap O S) := fun x y h => hinjK (by
    rw [IsScalarTower.algebraMap_apply O S K, h, ← IsScalarTower.algebraMap_apply O S K])
  haveI : FaithfulSMul O S := (faithfulSMul_iff_algebraMap_injective O S).2 hinj
  haveI : IsFractionRing S K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite O S := UnitaryTraceFormula.IntegralClosureIndex.fld_fin O F K
  haveI : IsPrincipalIdealRing S := UnitaryTraceFormula.IntegralClosureIndex.isPrincipalIdealRing_integralClosure O F K
  haveI hl := lies O F K
  set p := maximalIdeal O with hp
  set m := maximalIdeal S with hm
  have hp0 : p ≠ ⊥ := by
    rw [hp, hπ.maximalIdeal_eq]; simpa using hπ.ne_zero
  have hπ0 : algebraMap O S π ≠ 0 := fun h => hπ.ne_zero (hinj (by rw [h, map_zero]))
  have hm0 : m ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 m
  haveI : IsDiscreteValuationRing S := ⟨hm0⟩
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hπ0 ht
  refine ⟨t, n, ht, hn, ?_⟩
  have hsum := Ideal.sum_ramification_inertia (R := O) (S := S) (K := F) (L := K) (p := p) hp0
  have hone : IsDedekindDomain.primesOverFinset p S = {m} := by
    ext P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
      exact IsLocalRing.eq_maximalIdeal (h1.isMaximal hP0)
    · rintro rfl
      exact ⟨inferInstance, hl⟩
  rw [hone, Finset.sum_singleton] at hsum
  have hmap : Ideal.map (algebraMap O S) p = Ideal.span {t ^ n} := by
    rw [hp, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_eq_span_singleton.2 hn
  have hmt : m = Ideal.span {t} := ht.maximalIdeal_eq
  have he : Ideal.ramificationIdx' p m = n := by
    apply Ideal.ramificationIdx'_spec
    · rw [hmap, hmt, Ideal.span_singleton_pow]
    · rw [hmap, hmt, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
      intro h
      have h2 : t ^ n ≠ 0 := pow_ne_zero _ ht.ne_zero
      obtain ⟨c, hc⟩ := h
      rw [pow_succ, mul_assoc] at hc
      have h3 : 1 = t * c := by
        have := mul_left_cancel₀ h2 (by rw [mul_one]; exact hc : t ^ n * 1 = t ^ n * (t * c))
        exact this
      exact ht.not_isUnit (IsUnit.of_mul_eq_one c h3.symm)
  rw [he] at hsum
  exact hsum
end

section
variable {O S : Type} [CommRing O] [CommRing S] [IsLocalRing O] [IsLocalRing S] [Algebra O S]

theorem res_root [(maximalIdeal S).LiesOver (maximalIdeal O)] [Finite (O ⧸ maximalIdeal O)] [Module.Finite O S]
    {b a : O} (hno : ∀ x : O, IsUnit (x ^ 2 - b * x - a))
    (hev : Even (Ideal.inertiaDeg' (maximalIdeal O) (maximalIdeal S))) :
    ∃ r : S, ¬ IsUnit (r ^ 2 - algebraMap O S b * r - algebraMap O S a) ∧ IsUnit (2 * r - algebraMap O S b) := by
  set p := maximalIdeal O with hp
  set m := maximalIdeal S with hm
  letI k0 : Field (O ⧸ p) := Ideal.Quotient.field p
  letI k1 : Field (S ⧸ m) := Ideal.Quotient.field m
  rw [Ideal.inertiaDeg'_algebraMap] at hev
  haveI : Module.Finite (O ⧸ p) (S ⧸ m) := Module.Finite.of_restrictScalars_finite O _ _
  haveI : Finite (S ⧸ m) := Module.finite_of_finite (O ⧸ p)
  have h1 : ∀ x : O ⧸ p, x ^ 2 - Ideal.Quotient.mk p b * x - Ideal.Quotient.mk p a ≠ 0 := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h2 : Ideal.Quotient.mk p (x ^ 2 - b * x - a) = 0 := by simpa using hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 h2 (hno x)
  obtain ⟨r, hr, hd⟩ := root_even (k := S ⧸ m) h1 hev
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.algebraMap_mk_of_liesOver] at hr
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at hd
  refine ⟨r, ?_, ?_⟩
  · have h2 : Ideal.Quotient.mk m (r ^ 2 - algebraMap O S b * r - algebraMap O S a) = 0 := by simpa using hr
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 h2
  · by_contra hu
    apply hd
    have h2 : 2 * r - algebraMap O S b ∈ m := (IsLocalRing.mem_maximalIdeal _).2 hu
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_ofNat] at h2
    exact h2
end
end UnitaryTraceFormula.QuadraticRootFiniteField
end
end
