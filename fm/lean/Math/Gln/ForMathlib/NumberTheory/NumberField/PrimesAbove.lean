import Gln.ForMathlib.NumberTheory.NumberField.Primes

noncomputable section
namespace AlgebraicNumberTheory
open NumberField Filter IsDedekindDomain
open scoped Classical

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (L) in
scoped instance galSMulCommClassRingOfIntegers : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) :=
  ⟨fun σ a x => by
    apply Subtype.ext
    change σ ((algebraMap (𝓞 K) (𝓞 L) a * x : 𝓞 L) : L) = ((algebraMap (𝓞 K) (𝓞 L) a * (σ • x) : 𝓞 L) : L)
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L, AlgEquiv.commutes]
    rfl⟩

scoped instance liesOver_under {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (w : NonzeroPrime L) : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩

theorem under_under_eq {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (w : NonzeroPrime M) : HeightOneSpectrum.under (𝓞 K) (w.under (𝓞 L)) = w.under (𝓞 K) :=
  HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)

theorem isUnramifiedIn_iff {v : NonzeroPrime K} : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ↔
    ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  refine ⟨fun h w hw => h w.asIdeal ⟨by rw [← hw]; rfl⟩, fun h P _ hP => ?_⟩
  exact h ⟨P, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
    (HeightOneSpectrum.ext hP.over.symm)

theorem exists_under_eq (v : NonzeroPrime K) : ∃ w : NonzeroPrime L, w.under (𝓞 K) = v := by
  obtain ⟨Q, hQ, hQ'⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  refine ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext ?_⟩
  exact hQ'.over.symm

theorem finite_setOf_under_eq (v : NonzeroPrime K) : {w : NonzeroPrime L | w.under (𝓞 K) = v}.Finite := by
  refine Set.Finite.subset ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (f := HeightOneSpectrum.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h) ?_
  rintro w rfl
  exact ⟨w.isPrime, liesOver_under w⟩

theorem eventually_cofinite_under {P : NonzeroPrime K → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : NonzeroPrime L in cofinite, P (w.under (𝓞 K)) := by
  rw [eventually_cofinite] at h ⊢
  refine (h.biUnion fun v _ => finite_setOf_under_eq (L := L) v).subset fun w hw => ?_
  exact Set.mem_biUnion hw rfl

theorem eventually_cofinite_forall_under_eq {P : NonzeroPrime L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : NonzeroPrime K in cofinite, ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → P w := by
  rw [eventually_cofinite] at h ⊢
  refine (h.image (HeightOneSpectrum.under (𝓞 K))).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, hw, hP⟩ := hv
  exact ⟨w, hP, hw⟩

theorem card_under_eq_le_finrank (v : NonzeroPrime K) :
    Nat.card {w : NonzeroPrime L // w.under (𝓞 K) = v} ≤ Module.finrank (𝓞 K) (𝓞 L) := by
  have hfin : (v.asIdeal.primesOver (𝓞 L)).Finite := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)
  have := hfin.fintype
  rw [← Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 K) v.asIdeal (𝓞 L)]
  calc Nat.card {w : NonzeroPrime L // w.under (𝓞 K) = v} ≤ Nat.card (v.asIdeal.primesOver (𝓞 L)) :=
        Nat.card_le_card_of_injective
          (fun w => (⟨w.1.asIdeal, w.1.isPrime,
            ⟨(congrArg (fun u : NonzeroPrime K => u.asIdeal) w.2).symm⟩⟩ : v.asIdeal.primesOver (𝓞 L)))
          fun a b h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
    _ = ∑ q : v.asIdeal.primesOver (𝓞 L), 1 := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Finset.sum_le_sum fun q _ => by
        have := q.2.1
        exact Nat.mul_pos (q.1.ramificationIdx_pos (𝓞 K)) (q.1.inertiaDeg_pos (𝓞 K))

theorem primeNorm_eq_under_pow_inertiaDeg (w : NonzeroPrime L) : primeNorm w = primeNorm (w.under (𝓞 K)) ^ (w.asIdeal.inertiaDeg (𝓞 K)) := by
  rw [primeNorm, primeNorm, ← Nat.cast_pow, Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal]

theorem valuation_algebraMap_eq_under_pow (w : NonzeroPrime L) (x : K) :
    w.valuation L (algebraMap K L x) = (w.under (𝓞 K)).valuation K x ^ (w.asIdeal.ramificationIdx (𝓞 K)) := by
  rw [← HeightOneSpectrum.valuation_liesOver L (w.under (𝓞 K)) w x,
    Ideal.ramificationIdx'_eq_ramificationIdx (w.under (𝓞 K)).asIdeal w.asIdeal (w.under (𝓞 K)).ne_bot]

lemma card_quotient_asIdeal_pow (v : NonzeroPrime K) (k : ℕ) :
    Nat.card (𝓞 K ⧸ v.asIdeal ^ k) = Ideal.absNorm v.asIdeal ^ k := by
  rw [← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem ramificationIdx_mul_inertiaDeg_dvd_finrank [IsGalois K L] (w : NonzeroPrime L) :
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) ∣ Module.finrank K L := by
  have := liesOver_under (K := K) w
  refine ⟨((w.under (𝓞 K)).asIdeal.primesOver (𝓞 L)).ncard, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank K L,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (w.under (𝓞 K)).asIdeal (𝓞 L) Gal(L/K),
    Ideal.ramificationIdxIn_eq_ramificationIdx (w.under (𝓞 K)).asIdeal w.asIdeal Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal Gal(L/K), mul_comm]

theorem exists_ramificationIdx_ne_one_of_not_isUnramifiedIn (v : NonzeroPrime K) (h : ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    ∃ w : NonzeroPrime L, w.under (𝓞 K) = v ∧ w.asIdeal.ramificationIdx (𝓞 K) ≠ 1 := by
  simpa [isUnramifiedIn_iff] using h

theorem natCast_notMem_of_not_under_dvd (k : ℕ) (w : NonzeroPrime L) (hv : ¬ (w.under (𝓞 K)).asIdeal ∣ Ideal.span {(k : 𝓞 K)}) :
    (k : 𝓞 L) ∉ w.asIdeal := by
  rw [Ideal.dvd_span_singleton] at hv
  intro h
  apply hv
  change algebraMap (𝓞 K) (𝓞 L) (k : 𝓞 K) ∈ w.asIdeal
  rwa [map_natCast]

end AlgebraicNumberTheory
