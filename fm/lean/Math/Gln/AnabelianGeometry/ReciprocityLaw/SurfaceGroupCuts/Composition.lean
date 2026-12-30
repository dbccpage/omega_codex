import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open NumberField Filter

namespace Join
variable {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem exists_prime_mem (v : Place K) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  refine ⟨ringChar (𝓞 K ⧸ v.asIdeal), CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]

theorem exists_place_mem (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∃ v : Place K, (p : 𝓞 K) ∈ v.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hm : (p : 𝓞 K) ∈ P := by simpa using h.over.le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, hP.isPrime, fun h => hp.ne_zero (by simpa [h] using hm)⟩, hm⟩

theorem hasModelNear {v : Place K} (h : v ∈ X.curvePlaces) : X.HasModelNear v :=
  ⟨v.adicCompletion K, _, _, .id _, inferInstance, inferInstance, h⟩

theorem periodic_nonempty (rigid : Rigidity) (periodic : PeriodicOfKept) (h : X.IsNodalCurve) {p : ℕ}
    (hp : p.Prime) : (X.periodic p).Nonempty := by
  obtain ⟨Γ, hΓ, -⟩ := h
  obtain ⟨e⟩ := hΓ.edge
  obtain ⟨y, hy, h₁, hp⟩ := (rigid _ Γ).exists_proP (.inl (e, false)) p hp
  exact ⟨y, hp, periodic K X Γ hΓ y ⟨e, 1, by simpa using hy⟩ h₁⟩

end Join
open Join

theorem keptOfDegenerate_of (periodic : PeriodicOfDegenerate) (cut : LocalCut) (kept : KeptCut) :
    KeptOfDegenerate := by
  intro K _ _ X ℓ _ hX hT hW hN
  obtain ⟨n, hn⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ (hT.and (eventually_cofinite_ne 2)))
  have hfin : ∀ᶠ v : Place K in cofinite, (n.factorial : 𝓞 K) ∉ v.asIdeal :=
    (Ideal.finite_factors (I := .span {(n.factorial : 𝓞 K)}) (by simp [n.factorial_ne_zero])).subset
      fun v hv => by simpa using hv
  have : Infinite (Place K) := by
    choose v hv using fun p : Nat.Primes => exists_place_mem K p.2
    refine .of_injective v fun p q h => Subtype.ext (by_contra fun hpq => ?_)
    obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes p.2 q.2).2 hpq).cast (R := 𝓞 K)
    exact (v p).isPrime.one_notMem
      (hab ▸ add_mem (Ideal.mul_mem_left _ a (hv p)) (Ideal.mul_mem_left _ b (h ▸ hv q)))
  obtain ⟨v, hv, hvn⟩ := (hW.and hfin).exists
  obtain ⟨p, hp, hpv⟩ := exists_prime_mem v
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpT, h₂⟩ := hn p (le_of_not_ge fun h =>
    hvn (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos h)) hpv))
  have hy := periodic K X ℓ p hX hT hW hN
  obtain ⟨Γ, hΓ, h⟩ := cut K X p v hX h₂ hpv hpT hv hy
  obtain ⟨Γ', h⟩ := kept K X p Γ hX h₂ hΓ hy h
  exact ⟨p, Γ', hp, h⟩

theorem nondegenerateOfCurvePlace_of (periodic : PeriodicOfDegenerate) (odd : NoPeriodicOdd) :
    NondegenerateOfCurvePlace := by
  intro K _ _ X ℓ _ hX hT hW v hv h₂
  obtain ⟨p, hp, hpv⟩ := exists_prime_mem v
  have : Fact p.Prime := ⟨hp⟩
  by_contra hN
  exact (periodic K X ℓ p hX hT hW hN).ne_empty
    (odd K X p v hX (by rintro rfl; exact h₂ hpv) hpv (hasModelNear hv))

theorem nodalOfDegenerate_of (periodic : PeriodicOfDegenerate) (kept : KeptOfDegenerate)
    (vertices : VertexNormalizers) : NodalOfDegenerate := by
  intro ℓ _ curve K _ _ X hX hT hW hN
  obtain ⟨p, Γ, hp, hΓ, hmax⟩ := kept K X ℓ hX hT hW hN
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Γ, hΓ, fun v => ?_⟩
  obtain ⟨L, _, _, _, X', hv, hX', hT', hW', h⟩ := vertices K X Γ hX hT hW hΓ v
  exact ⟨L, _, ‹_›, _, X', hv, curve L X' hX' hW' <| by_contra fun hN' =>
    (periodic L X' ℓ p hX' hT' hW' hN').ne_empty (h p hmax)⟩

theorem finiteOrbits_of (rigid : Rigidity) (periodic : PeriodicOfKept) (primary : PrimaryPeriodic)
    (odd : NoPeriodicOdd) (two : NoPeriodicTwo) (baseChange : Step.BaseChange) : FiniteOrbits := by
  intro K _ _ X hX
  refine ⟨fun h => (periodic_nonempty rigid periodic h Nat.prime_two).imp fun _ => And.right,
    fun M h => ?_⟩
  obtain ⟨p, hp, hy⟩ := primary K X hX h
  have : Fact p.Prime := ⟨hp⟩
  obtain rfl | h₂ := eq_or_ne p 2
  · exact hy.ne_empty (two K X hX M)
  · obtain ⟨v, hv⟩ := exists_place_mem K hp
    exact hy.ne_empty (odd K X p v hX h₂ hv (hasModelNear (baseChange K X hX M v)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
