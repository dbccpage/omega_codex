import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.GoodReduction
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.InertPrimes
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LocalCurves

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open NumberField Filter IsDedekindDomain

namespace Primes
variable {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem eventually_lt_prime (n : ℕ) :
    ∀ᶠ v : Place K in cofinite, ∀ q : ℕ, q.Prime → (q : 𝓞 K) ∈ v.asIdeal → n < q := by
  filter_upwards [((Set.finite_le_nat n).sep Nat.Prime).eventually_all.2
    fun q hq => @eventually_natCast_notMem K _ _ q ⟨hq.2⟩] with v hv q hq h
  exact not_le.1 fun hle => hv q ⟨hle, hq⟩ h

theorem hasDirichletDensity_goodReduction (layers : Step.LayersExist) (density : Step.Density)
    (good : Step.GoodReduction) (hX : X.IsClosedSurface) (hgood : X.HasGoodPlaces) (n : ℕ) :
    {v : Place K | ∃ (p : ℕ) (_ : Fact p.Prime) (C : LocalCurve X p),
      (p : 𝓞 K) ∈ v.asIdeal ∧ n < p ∧ C.HasGoodReduction}.HasDirichletDensity 1 := by
  obtain ⟨g, hg, htype⟩ := id hX
  obtain ⟨Y, m, hY⟩ := GoodReduction.exists_level layers hg htype
  obtain ⟨V⟩ := (layers K X hX.isHyperbolic).2 Y 2
  refine density.dirichlet K K _ _ (density.dirichlet_of_natural K _ (hgood Y V)) ?_
  filter_upwards [eventually_natCast_notMem K 2, eventually_lt_prime m, eventually_lt_prime n,
    ((eventually_cofinite.1 (good K X hX.isHyperbolic Y 2 V)).image
      fun w : Place Y.L => w.under (𝓞 K)).eventually_cofinite_notMem]
    with v h2 hm hn hbad ⟨v', ⟨hcurve, hV⟩, hover⟩
  obtain rfl : v' = v := HeightOneSpectrum.ext hover.over
  obtain ⟨p, hp, C, hC, hι⟩ := LocalCurves.exists_of_place hg htype hcurve h2
  refine ⟨p, hp, C, hι.prime_mem, hn p hp.out hι.prime_mem, hY p C _ hC hι hm fun w hw => ?_⟩
  by_contra h
  exact hbad ⟨w, fun h' => h (h' ⟨_, hcurve, hw⟩ (hV w hw)), HeightOneSpectrum.ext hw.over.symm⟩

end Primes

theorem primesExist_of (layers : Step.LayersExist) (density : Step.Density)
    (chebotarev : Step.Chebotarev) (good : Step.GoodReduction) : PrimesExist := by
  intro K _ _ X hX hc hgood
  have hS := Primes.hasDirichletDensity_goodReduction layers density good
    (LocalCurves.isClosedSurface hX hc) hgood
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_exists_inert_place chebotarev K)
  obtain ⟨_, _, ⟨ℓ, hℓ, C, -, hbℓ, -⟩, -⟩ := (chebotarev K _ (hS b)).nonempty
  refine ⟨ℓ, hℓ, ⟨C⟩, fun n => ?_⟩
  obtain ⟨v, ⟨p, hp, C', hpv, hlt, hC'⟩, hv⟩ := hb ℓ hbℓ.le hℓ.out _ (hS (n + ℓ))
  exact ⟨p, hp, C', by omega, hC', hv p hpv (by omega)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
