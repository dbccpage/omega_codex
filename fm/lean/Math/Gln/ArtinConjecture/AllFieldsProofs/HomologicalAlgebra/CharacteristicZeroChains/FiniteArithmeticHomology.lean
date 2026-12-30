import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.CompactInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ThetaMeasures.EfAuto.ArithmeticHomologyFiniteness
open ArtinAllFields.Cx

theorem finiteArithW : ∀ (p N : ℕ) [Fact p.Prime] [NeZero N] (K : Type) [Field K] [NumberField K]
    (X : ArtinAllFields.Cx.Side p K) (R : Type) [CommRing R] [IsNoetherianRing R] (W : Type) [AddCommGroup W] [Module R W]
    (J : Subgroup (ArtinAllFields.Cx.GA K N)), IsOpen (J : Set (ArtinAllFields.Cx.GA K N)) → J ≤ ArtinAllFields.Cx.cong p K N →
    ∀ (𝒮 : Submodule R (ArtinAllFields.Cx.GA K N → W)), (∀ f ∈ 𝒮, ∀ g, (fun a => f (g * a)) ∈ 𝒮) →
    (∀ f ∈ 𝒮, (J : Set (ArtinAllFields.Cx.GA K N)).indicator f ∈ 𝒮) → (∀ f ∈ 𝒮, HasCompactSupport f) →
    (𝒮.map (LinearMap.funLeft R W (Subtype.val : J → ArtinAllFields.Cx.GA K N))).FG → ∀ (n : ℤ),
    ∃ L : Submodule R (X.sys 𝒮 ∅).Ch, L.FG ∧
      ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := (X.sys 𝒮 ∅).Ch) n, ArtinAllFields.Ch.d z = 0 → ∃ y, z - ArtinAllFields.Ch.d y ∈ L := by
  intro p N _ _ K _ _ X R _ _ W _ _ J op le 𝒮 left cut supp fg n
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have cpt : IsCompact (J : Set (ArtinAllFields.Cx.GA K N)) :=
    (ArtinAllFields.Cx.Lc.isCompact_cong (p := p) (K := K) (N := N)).of_isClosed_subset (J.isClosed_of_isOpen op) fun _ h => le h
  exact ArtinAllFields.EF.Sh.HomologyFiniteGeneration.finite_arith X op cpt left cut fg supp n

end ThetaMeasures.EfAuto.ArithmeticHomologyFiniteness
