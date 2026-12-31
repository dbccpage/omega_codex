import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.PowerSeriesFramings
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness

open ArithmeticGroupCohomology ArithmeticGroupCohomology.Top CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation.ca1 PolarisedDeformation.ca2

theorem ArithmeticGroupCohomology.Top.topFinH_of (hP : PoincareDualityHomology₂) (hR : CompactCohomologyFinite) (hN : GeometricDatumNice) : TopFinH := by
  intro Γ 𝒢 _ _ ι K n X R _ _ hD r
  have hn := (hN Γ 𝒢 ι K n X).1
  refine ⟨?_, (hP (Cos ι K) X.D R Γ n hn hD r).1⟩
  by_cases h : r ≤ n
  · obtain ⟨e, -⟩ := (hP (Cos ι K) X.D R Γ n hn hD r).2 h
    have := hR Γ 𝒢 ι K n X R (n - r)
    exact Module.Finite.equiv e.symm
  · have := (hP (Cos ι K) X.D R Γ n hn hD r).1 (by omega)
    infer_instance

theorem DerivedPatching.CohomologyCoefficientDuality.noDiv_fin (F : Type) [Field F] [Finite F] : NoDiv F := fun u hu => by
  obtain ⟨v, rfl⟩ := hu (Nat.card Fˣ) Nat.card_pos
  exact pow_card_eq_one'

theorem ArithmeticGroupCohomology.topFin_of (hH : TopFinH) : ArithmeticGroupCohomology.TopFin := by
  intro Γ 𝒢 _ _ ι K n X Λ _ _ j
  obtain ⟨h1, h2⟩ := hH Γ 𝒢 ι K n X Λ (DerivedPatching.CohomologyCoefficientDuality.noDiv_fin Λ) j
  obtain ⟨u, hu⟩ := DerivedPatching.CohomologyCoefficientDuality.coh_dual (Λ := Λ) ι K j
  have h1' : Module.Finite Λ (groupHomology (DerivedPatching.permRep Λ ι K) j) := h1
  have := Module.finite_of_finite Λ (M := Module.Dual Λ (groupHomology (DerivedPatching.permRep Λ ι K) j))
  refine ⟨Finite.of_injective u hu, fun h => ?_⟩
  have : Subsingleton (groupHomology (DerivedPatching.permRep Λ ι K) j) := h2 h
  exact Function.Injective.subsingleton hu

theorem DerivedPatching.topH_of (hH : TopFinH) : DerivedPatching.GeometricHomologyFinitelyGenerated := by
  intro l _ E Γ 𝒢 _ _ ι K n X j hfd _
  have := noethO hfd
  exact (hH Γ 𝒢 ι K n X (OE E) (DerivedPatching.noDivM l E hfd) j).1
