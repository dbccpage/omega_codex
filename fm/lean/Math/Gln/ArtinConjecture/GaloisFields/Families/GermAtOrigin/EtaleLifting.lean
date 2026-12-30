import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ

variable {K : Type} [Field K] {r : ℕ}

abbrev PowerSeriesVariableIdeal (r : ℕ) (K : Type) [Field K] : Ideal (MvPowerSeries (Fin r) K) := Ideal.span (Set.range MvPowerSeries.X)

theorem mem_powerSeriesVariableIdeal {f : MvPowerSeries (Fin r) K} : f ∈ PowerSeriesVariableIdeal r K ↔ MvPowerSeries.constantCoeff f = 0 := by
  constructor
  · intro h
    refine (Ideal.span_le (I := RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin r) (R := K)))).2 ?_ h
    rintro _ ⟨i, rfl⟩
    exact MvPowerSeries.constantCoeff_X i
  · intro h
    let g : Fin r → MvPowerSeries (Fin r) K := fun i e =>
      if ∀ j < i, e j = 0 then MvPowerSeries.coeff (e + Finsupp.single i 1) f else 0
    have hf : f = ∑ i, MvPowerSeries.X i * g i := by
      ext e
      rw [map_sum]
      simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
      by_cases he : e = 0
      · subst he
        rw [Finset.sum_eq_zero]
        · simpa using h
        · intro i _
          rw [if_neg]
          intro hi
          simpa using hi i
      · obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 he
        let S := Finset.univ.filter fun k => e k ≠ 0
        have hS : S.Nonempty := ⟨j, by simpa [S] using hj⟩
        have hm : e (S.min' hS) ≠ 0 := (Finset.mem_filter.1 (S.min'_mem hS)).2
        have hlt : ∀ k < S.min' hS, e k = 0 := fun k hk => by
          by_contra h0
          exact absurd (S.min'_le k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)) (not_le.2 hk)
        have hle : Finsupp.single (S.min' hS) 1 ≤ e := by
          simpa [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero] using hm
        rw [Finset.sum_eq_single (S.min' hS)]
        · rw [if_pos hle, MvPowerSeries.coeff_apply (g (S.min' hS))]
          simp only [g]
          rw [if_pos, tsub_add_cancel_of_le hle]
          intro k hk
          simp [hlt k hk]
        · intro k _ hk
          split_ifs with hk1
          · rw [MvPowerSeries.coeff_apply (g k)]
            simp only [g]
            rw [if_neg]
            intro hall
            have hk0 : e k ≠ 0 := by simpa [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero] using hk1
            have hlt' : S.min' hS < k :=
              lt_of_le_of_ne (S.min'_le k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩)) (Ne.symm hk)
            have := hall _ hlt'
            simp [Finsupp.single_eq_of_ne (Ne.symm hk), hm] at this
          · rfl
        · simp
    rw [hf]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem lift {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) [Algebra.Etale R (Localization.Away a)]
    (σ : R →+* MvPowerSeries (Fin r) K) (x : A →+* K)
    (hx : ∀ s, x (algebraMap R A s) = MvPowerSeries.constantCoeff (σ s)) (ha : x a ≠ 0) :
    ∃! g : A →+* MvPowerSeries (Fin r) K,
      g.comp (algebraMap R A) = σ ∧ ∀ t, MvPowerSeries.constantCoeff (g t) = x t := by
  let P := MvPowerSeries (Fin r) K
  letI : Algebra R P := σ.toAlgebra
  let J := PowerSeriesVariableIdeal r K
  have hu : ∀ p : P, MvPowerSeries.constantCoeff p ≠ 0 → IsUnit p := fun p hp =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hp)
  let x0 : A →ₐ[R] P ⧸ J :=
    { ((Ideal.Quotient.mk J).comp MvPowerSeries.C).comp x with
      commutes' := fun s => by
        change Ideal.Quotient.mk J (MvPowerSeries.C (x (algebraMap R A s))) = Ideal.Quotient.mk J (σ s)
        rw [Ideal.Quotient.eq]
        exact mem_powerSeriesVariableIdeal.2 (by rw [map_sub, MvPowerSeries.constantCoeff_C, hx, sub_self]) }
  have hx0 : IsUnit (x0 a) := by
    change IsUnit (((Ideal.Quotient.mk J).comp MvPowerSeries.C) (x a))
    exact (isUnit_iff_ne_zero.2 ha).map _
  let y0 : Localization.Away a →ₐ[R] P ⧸ J :=
    IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := x0) (by rintro ⟨_, k, rfl⟩; simpa using hx0.pow k)
  let π : ∀ n, n ≠ 0 → (P ⧸ J ^ n →ₐ[R] P ⧸ J) := fun n hn => Ideal.Quotient.factorₐ R (Ideal.pow_le_self (I := J) hn)
  have hπs : ∀ n hn, Function.Surjective (π n hn) := fun n hn => Ideal.Quotient.factor_surjective (Ideal.pow_le_self (I := J) hn)
  have hπk : ∀ n hn, IsNilpotent (RingHom.ker (π n hn : P ⧸ J ^ n →+* P ⧸ J)) := fun n hn => by
    refine ⟨n, ?_⟩
    have hk : RingHom.ker (π n hn : P ⧸ J ^ n →+* P ⧸ J) = J.map (Ideal.Quotient.mk (J ^ n)) :=
      Ideal.Quotient.factor_ker (Ideal.pow_le_self (I := J) hn)
    rw [hk, ← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  have huniq : ∀ n hn (g g' : Localization.Away a →ₐ[R] P ⧸ J ^ n),
      (π n hn).comp g = (π n hn).comp g' → g = g' := fun n hn g g' h =>
    Algebra.FormallyUnramified.lift_unique_of_ringHom (π n hn : P ⧸ J ^ n →+* P ⧸ J) (hπk n hn) g g'
      (congrArg AlgHom.toRingHom h)
  let F : ∀ n, Localization.Away a →ₐ[R] P ⧸ J ^ (n + 1) := fun n =>
    Algebra.FormallySmooth.liftOfSurjective y0 (π (n + 1) n.succ_ne_zero) (hπs (n + 1) n.succ_ne_zero) (hπk (n + 1) n.succ_ne_zero)
  have hF : ∀ n, (π (n + 1) n.succ_ne_zero).comp (F n) = y0 := fun n =>
    AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply y0 _ (hπs (n + 1) n.succ_ne_zero) (hπk (n + 1) n.succ_ne_zero))
  let f : ∀ n, Localization.Away a →ₐ[R] P ⧸ J ^ n := fun n =>
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right n.le_succ)).comp (F n)
  have hf : ∀ n hn, (π n hn).comp (f n) = y0 := fun n hn => by
    rw [← hF n]
    refine AlgHom.ext fun b => ?_
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (F n b)
    simp [π, f, ← hz]
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle)).comp (f n) = f m := by
    intro m n hle
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · haveI : Subsingleton (P ⧸ J ^ 0) := Ideal.Quotient.subsingleton_iff.2 (pow_zero J ▸ Ideal.one_eq_top)
      ext b
      exact Subsingleton.elim _ _
    · refine huniq m hm.ne' _ _ ?_
      rw [hf m hm.ne', ← hf n (by omega)]
      refine AlgHom.ext fun b => ?_
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (f n b)
      simp [π, ← hz]
  let G : Localization.Away a →ₐ[R] P := IsAdicComplete.liftAlgHom J f hcompat
  refine ⟨G.toRingHom.comp (algebraMap A (Localization.Away a)), ⟨?_, fun t => ?_⟩, ?_⟩
  · ext1 s
    change G (algebraMap A _ (algebraMap R A s)) = σ s
    rw [← IsScalarTower.algebraMap_apply, G.commutes]
    rfl
  · have h1 := congrArg (π 1 one_ne_zero) (IsAdicComplete.mk_liftAlgHom J f hcompat 1 (algebraMap A _ t))
    have h2 := DFunLike.congr_fun (hf 1 one_ne_zero) (algebraMap A _ t)
    have h3 : Ideal.Quotient.mk J (G (algebraMap A _ t)) = y0 (algebraMap A _ t) := h1.trans h2
    have h4 : y0 (algebraMap A _ t) = Ideal.Quotient.mk J (MvPowerSeries.C (x t)) := IsLocalization.lift_eq _ _
    rw [h4, Ideal.Quotient.eq, mem_powerSeriesVariableIdeal, map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at h3
    exact h3
  · rintro g ⟨hg1, hg2⟩
    let ga : A →ₐ[R] P := { g with commutes' := fun s => DFunLike.congr_fun hg1 s }
    let gl : Localization.Away a →ₐ[R] P := IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := ga)
      (by rintro ⟨_, k, rfl⟩; exact hu _ (by simpa [ga, hg2] using pow_ne_zero k ha))
    have hgl : ∀ t, gl (algebraMap A _ t) = g t := fun t => IsLocalization.lift_eq _ _
    have hGg : gl = G := by
      refine IsAdicComplete.algHom_ext J fun n => ?_
      rw [IsAdicComplete.mkₐ_comp_liftAlgHom]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · haveI : Subsingleton (P ⧸ J ^ 0) := Ideal.Quotient.subsingleton_iff.2 (pow_zero J ▸ Ideal.one_eq_top)
        ext b
        exact Subsingleton.elim _ _
      · refine huniq n hn.ne' _ _ ?_
        rw [hf n hn.ne']
        refine IsLocalization.algHom_ext (Submonoid.powers a) (AlgHom.ext fun t => ?_)
        change Ideal.Quotient.factor (Ideal.pow_le_self (I := J) hn.ne') (Ideal.Quotient.mk (J ^ n) (gl (algebraMap A _ t))) = y0 (algebraMap A _ t)
        rw [Ideal.Quotient.factor_mk, hgl, show y0 (algebraMap A _ t) = _ from IsLocalization.lift_eq _ _]
        change Ideal.Quotient.mk J (g t) = Ideal.Quotient.mk J (MvPowerSeries.C (x t))
        rw [Ideal.Quotient.eq, mem_powerSeriesVariableIdeal, map_sub, MvPowerSeries.constantCoeff_C, hg2, sub_self]
    ext1 t
    rw [← hgl t, hGg]
    rfl

open ArtinSoluble ArtinSoluble.Iwasawa

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [PComplete p O]

theorem ker_open (hO : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : O)) {L : Type} [Field L]
    (e : Iwasawa O (Multiplicative (Fin r → ℤ_[p])) →+* L)
    (he : ∀ g, ∃ k : ℕ, 0 < k ∧ e (of O g) ^ k = 1) :
    ∃ N : ℕ, ∀ v : Fin r → ℤ_[p], e (of O (Multiplicative.ofAdd ((p : ℤ_[p]) ^ N • v))) = 1 := by
  have hp : p.Prime := Fact.out
  have hpow : ∀ g, ∃ l : ℕ, e (of O g) ^ p ^ l = 1 := fun g => by
    obtain ⟨k, hk, hk1⟩ := he g
    obtain ⟨l, k', hk', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
    refine ⟨l, ?_⟩
    let z : Iwasawa O (Multiplicative (Fin r → ℤ_[p])) := of O (g ^ p ^ l)
    have hz : e z = e (of O g) ^ p ^ l := by simp [z, map_pow]
    have hu : IsUnit (∑ j ∈ Finset.range k', z ^ j) := by
      rw [Iwasawa.isUnit_iff, map_sum]
      simpa [z] using hO k' hk'
    have h0 : e ((∑ j ∈ Finset.range k', z ^ j) * (z - 1)) = 0 := by
      rw [geom_sum_mul, map_sub, map_pow, hz, ← pow_mul, hk1, map_one, sub_self]
    rw [map_mul, mul_eq_zero, or_iff_right (hu.map e).ne_zero, map_sub, map_one, sub_eq_zero, hz] at h0
    exact h0
  choose l hl using hpow
  let b : Fin r → Multiplicative (Fin r → ℤ_[p]) := fun i => Multiplicative.ofAdd (Pi.single i 1)
  refine ⟨∑ i, l (b i), fun v => ?_⟩
  set N := ∑ i, l (b i) with hN
  let s : Set (Multiplicative (Fin r → ℤ_[p])) :=
    Set.range fun i => Multiplicative.ofAdd ((p : ℤ_[p]) ^ N • Pi.single i (1 : ℤ_[p]))
  have hs : augIdeal O s ≤ RingHom.ker e := augIdeal_le.2 (by
    rintro _ ⟨i, rfl⟩
    have hdvd : p ^ l (b i) ∣ p ^ N :=
      pow_dvd_pow p (Finset.single_le_sum (f := fun i => l (b i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    obtain ⟨q, hq⟩ := hdvd
    have hb : Multiplicative.ofAdd ((p : ℤ_[p]) ^ N • Pi.single i (1 : ℤ_[p])) = b i ^ p ^ N := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ofAdd_nsmul]
    beta_reduce
    rw [RingHom.mem_ker, hb, map_sub, map_pow, map_pow, hq, pow_mul, hl, one_pow, map_one, sub_self])
  have hmem : of O (Multiplicative.ofAdd ((p : ℤ_[p]) ^ N • v)) - 1 ∈ augIdeal O s := by
    refine mem_augIdeal_iff.2 fun U hU => ?_
    have hv : Multiplicative.ofAdd ((p : ℤ_[p]) ^ N • v) ∈ U := by
      let φ : Multiplicative (Fin r → ℤ_[p]) →ₜ* Multiplicative (Fin r → ℤ_[p]) :=
        { toMonoidHom := powMonoidHom (p ^ N), continuous_toFun := continuous_pow _ }
      have hφ : ∀ w : Fin r → ℤ_[p], φ (Multiplicative.ofAdd w) = Multiplicative.ofAdd ((p : ℤ_[p]) ^ N • w) := by
        intro w
        rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ofAdd_nsmul]
        rfl
      rw [← hφ]
      exact IsFiniteZpModule.apply_mem φ U.toSubgroup U.isClosed (fun i => by rw [hφ]; exact hU ⟨i, rfl⟩) _
    rw [map_sub, proj_of, (QuotientGroup.eq_one_iff _).2 hv, map_one, MonoidAlgebra.one_def, sub_self]
  have := hs hmem
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  exact this

theorem extend {T R L : Type} [CommRing T] [CommRing R] [Algebra T R] [Algebra.IsIntegral T R]
    [Field L] [IsAlgClosed L] (e : T →+* L) (hk : RingHom.ker (algebraMap T R) ≤ RingHom.ker e) :
    ∃ y : R →+* L, y.comp (algebraMap T R) = e := by
  haveI : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  obtain ⟨Q, hQp, hQ⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e) (⊥ : Ideal R)
    (by rwa [← RingHom.ker_eq_comap_bot])
  haveI := hQ.1
  let T' := T ⧸ RingHom.ker e
  haveI : IsDomain T' := Ideal.Quotient.isDomain _
  letI : Algebra T' (R ⧸ Q) := (Ideal.quotientMap Q (algebraMap T R) hQ.2.ge).toAlgebra
  have hinj : Function.Injective (algebraMap T' (R ⧸ Q)) := Ideal.quotientMap_injective' hQ.2.le
  haveI : FaithfulSMul T' (R ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : Algebra.IsIntegral T' (R ⧸ Q) := ⟨fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨P, hP, hP0⟩ := Algebra.IsIntegral.isIntegral (R := T) z
    refine ⟨P.map (Ideal.Quotient.mk _), hP.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← map_zero (Ideal.Quotient.mk Q), ← hP0, Polynomial.hom_eval₂]
    rfl⟩
  letI : Algebra T' L := (RingHom.kerLift e).toAlgebra
  haveI : FaithfulSMul T' L := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective e)
  haveI : Module.IsTorsionFree T' (R ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  let ψ : (R ⧸ Q) →ₐ[T'] L := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext1 t
  exact ψ.commutes (Ideal.Quotient.mk _ t)

end ArtinGaloisProofs.F9_germ
