import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.FixedFieldPrimes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.SplittingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.RamificationStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  [IsGalois L L']

theorem fr_alg (hR : UnramifiedOffFiniteNorms) (hN : NormOfPrimeOver) (hD : DegreeOnePrimeBelow) (hC : SplitPrimeCount)
    (hG : CyclicSubgroupOfIndex) (hc : IsCyclic (L' ≃ₐ[L] L')) : fr_Alg L L' := by
  classical
  have hcard : Nat.card (L' ≃ₐ[L] L') = Module.finrank L L' := IsGalois.card_aut_eq_finrank L L'
  have hG' : ∀ d, d ∣ Module.finrank L L' → ∃ H : Subgroup (L' ≃ₐ[L] L'),
      Nat.card H = Module.finrank L L' / d ∧
      ∀ D : Subgroup (L' ≃ₐ[L] L'), D ≤ H ↔ Nat.card D ∣ Module.finrank L L' / d := by
    intro d hd
    have := hG _ hc d (hcard ▸ hd)
    rwa [hcard] at this
  let Hs : ℕ → Subgroup (L' ≃ₐ[L] L') := fun d =>
    if hd : d ∣ Module.finrank L L' then (hG' d hd).choose else ⊥
  have hHs : ∀ d, d ∣ Module.finrank L L' → Nat.card (Hs d) = Module.finrank L L' / d ∧
      ∀ D : Subgroup (L' ≃ₐ[L] L'), D ≤ Hs d ↔ Nat.card D ∣ Module.finrank L L' / d := by
    intro d hd
    simp only [Hs, dif_pos hd]
    exact (hG' d hd).choose_spec
  obtain ⟨S0, hS0, hR0⟩ := hR L L'
  refine ⟨S0, fun d => (FixedPoints.intermediateField (Hs d) : IntermediateField L L'),
    fun d => inferInstance, fun d => inferInstance, fun d => inferInstance,
    fun q => q.asIdeal.inertiaDegIn (𝓞 L'), hS0, ?_, ?_⟩
  · intro d _ w hw
    exact hD L _ w hw
  · intro q hq hqS
    have hram : ∀ Q : Ideal (𝓞 L'), Q.IsPrime → Q.LiesOver q.asIdeal →
        Q.ramificationIdx (𝓞 L) = 1 := fun Q h1 h2 => hR0 q Q h1 h2 hqS
    have hq2 : 2 ≤ Ideal.absNorm q.asIdeal := (show (Ideal.absNorm q.asIdeal).Prime from hq).two_le
    refine ⟨fun d hd => ?_, fun hf => ?_⟩
    · obtain ⟨hHc, hHle⟩ := hHs d hd
      have exists_place_above₆ := fun w h1 h2 => fr_fib (Hs d) d hHle q.asIdeal hram w h1 h2
      by_cases hdiv : q.asIdeal.inertiaDegIn (𝓞 L') ∣ Module.finrank L L' / d
      · rw [if_pos hdiv]
        have hall := hC L _ q (fun w h1 h2 => ⟨(exists_place_above₆ w h1 h2).1, (exists_place_above₆ w h1 h2).2.mpr hdiv⟩)
        rw [fr_deg (Hs d) d hd hHc] at hall
        convert hall using 2
        ext w
        simp only [Set.mem_ofPred_eq]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          have hwo : w.asIdeal.LiesOver q.asIdeal := ⟨h.symm⟩
          rw [hN L _ q w.asIdeal w.isPrime hwo, (exists_place_above₆ w.asIdeal w.isPrime hwo).2.mpr hdiv,
            pow_one]
      · have hempty : {w : HeightOneSpectrum
            (𝓞 (FixedPoints.intermediateField (Hs d) : IntermediateField L L')) |
            w.asIdeal.under (𝓞 L) = q.asIdeal ∧
            Ideal.absNorm w.asIdeal = Ideal.absNorm q.asIdeal} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun w hw => ?_
          obtain ⟨h, hn⟩ := hw
          have hwo : w.asIdeal.LiesOver q.asIdeal := ⟨h.symm⟩
          rw [hN L _ q w.asIdeal w.isPrime hwo, fr_pow_eq hq2] at hn
          exact hdiv ((exists_place_above₆ w.asIdeal w.isPrime hwo).2.mp hn)
        rw [if_neg hdiv]
        exact hempty ▸ Set.ncard_empty _
    · obtain ⟨⟨Q, hQp, hQo⟩⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L')))
      refine ⟨Q, hQp, (Ideal.over_def Q q.asIdeal).symm, ?_⟩
      rw [hN L L' q Q hQp hQo, ← Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q (L' ≃ₐ[L] L')]
      exact congrArg _ hf

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
