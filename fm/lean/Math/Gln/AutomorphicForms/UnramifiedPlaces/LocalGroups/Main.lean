import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.GammaFactors
import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.OpenSubgroups
import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.WeightOne

open GaussianFoundations GaussianFoundations.Integers

namespace UnramifiedPlaces
variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow}

theorem weightTwoAll : WeightTwoAll := fun _ _ _ _ h _ _ _ _ k => hasSpin_none h k

theorem hasPlaces (h : LanglandsGroupTheory.Equipped L) (N : Integers.Cover Θ Z) : HasPlaces N := (weightTwoAll.localMaps h N).places

theorem infinite (N : Integers.Cover Θ Z) (h : LanglandsGroupTheory.Equipped L) : ∃ ι, FiniteCoverTheory.IsInfinite N ι := (weightTwoAll.localMaps h N).infinite

end UnramifiedPlaces

open GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone QuaternionForms.Translations LanglandsGroupTheory Filter MeasureTheory in
theorem UnramifiedPlaces.exists_places {L : Lin} [World L] [Large L] {Z : Flow} {Θ : Theta L} {N : Cover Θ Z}
    (h : Equipped L) (_a : IsAbsolute N) :
    ∃ (ι : WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, haveI := Fact.mk p.2; WeilGroup p × Lie.S3 →ₜ* Z),
      (∀ w, Z.pos (ι w) = WeilReal.pos w) ∧
      (∀ p g, haveI := Fact.mk p.2; Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p) ∧
      (∀ (M : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M] (f : Z →ₜ* M),
        Galois.NoSmallSubgroups M → ∀ᶠ p : Nat.Primes in cofinite, haveI := Fact.mk p.2
          (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob N p)) (f (j p g))) ∧
      ∀ (ρ : URep Z) (gamma : ℂ → ℂ) (M : Nat.Primes → ℂ → ℂ), FactorOf WeilReal.Basic (fun x => ρ.char (ι x)) gamma →
        (∀ p : Nat.Primes, haveI := Fact.mk p.2; FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) (M p)) →
          ∃ r, HasEquation gamma M r :=
  UnramifiedPlaces.hasPlaces h N
