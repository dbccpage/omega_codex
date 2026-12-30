import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs

open CategoryTheory Ideal PadicHodge AlgebraicGeometry

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
def PerfectTestObject.zp (c : PerfectTestObject p) (ζ : PadicComplexIntegers₃ p) {n : ℕ} (a : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) : c.A :=
  c.lc c.θ (fun b : ZMod (p ^ n) => c.o ζ ^ b.val) a
abbrev ZModPowOnTestObjects (n : ℕ) : TestObjectOverScheme ι f ⥤ ModuleCat.{0} ℤ_[p] := CategoryOfElements.π _ ⋙ Lam p n
def IsKap {R : Type} [CommRing R] (v : Spec (CommRingCat.of R) ⟶ X) {d : ℕ} (T : Fin d → R) (n : ℕ)
    (x : FunctorExtGroup (FreeAbelianFunctor.obj (fib ι f v)) (ZModPowOnTestObjects ι f n) d) : Prop :=
  ∃ (ζ : PadicComplexIntegers₃ p) (h₀ : TestObjectOverScheme ι f ⥤ Type) (u : h₀ ⟶ fib ι f v) (hu : ∀ c, Function.Surjective (u.app c))
    (ρ : ∀ c : TestObjectOverScheme ι f, h₀.obj c → Fin d → c.1.A) (e : ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).E 0 d),
    ζ ^ p ^ n = 1 ∧
    (∀ {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') z i, ρ c' (h₀.map a z) i = a.1.g (ρ c z i)) ∧
    (∀ c z i, ρ c z i ^ p ^ n = (u.app c z).1 (T i)) ∧
    ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).D d 0 d (zero_add d) e = x ∧
    ∀ (c : TestObjectOverScheme ι f) (z : (cechNerveTuples u d).obj c),
      ∃ a : Matrix (Fin d) (Fin d) (LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n))),
        (∀ j i, ρ c (z.1 j.succ) i = ρ c (z.1 0) i * c.1.zp ζ (a j i)) ∧
        FunctorExtGroup.ev (h := cechNerveTuples u d ⋙ CategoryTheory.uliftFunctor.{1}) c (ULift.up z)
          (((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).r 0 d e) = a.det
variable (p) in
def T.TopClassNotTorsion : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
  (d : ℕ), Base ι → UnitarySimilitudeShimura.SP d f → IsIntegral X → ∀ P : FiniteMapToProjectiveSpace f d, P.Indep →
  ∀ (ha : ∀ J : Finset (Fin (d + 1)), J.Nonempty → IsAffineOpen (P.ChartIntersection J))
    {R' : Type} [CommRing R'] (v₀ : Spec (CommRingCat.of R') ⟶ X), Etale v₀ →
  ∀ (q : ∀ j, R' →+* P.W {j}),
    (∀ j, UnitarySimilitudeShimura.spectrumMap₂ (q j) ≫ v₀ = (ha {j} (Finset.singleton_nonempty j)).fromSpec) →
  ∀ (u : fib ι f v₀ ⟶ (Functor.const _).obj PUnit) (hu : ∀ c, Function.Surjective (u.app c))
    (g : fib ι f (R := P.W Finset.univ) (ha _ Finset.univ_nonempty).fromSpec ⟶ cechNerveTuples u d),
    (∀ c y j, ((g.app c y).1 j).1 = y.1.comp ((P.ρ (Finset.subset_univ {j})).toRingHom.comp (q j))) →
  ∃ c : ℕ, ∀ (n k : ℕ) (ξ : ((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).E d d),
    IsKap ι f (R := P.W Finset.univ) (ha _ Finset.univ_nonempty).fromSpec
      (fun i : Fin d => P.coordinateRatio (Finset.mem_univ 0) i.succ) n
      (FunctorExtGroup.pb (FreeAbelianFunctor.map g) (((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).r d d ξ)) →
    (p : ℤ_[p]) ^ k • (((nerve u hu).resolutionCouple (ZModPowOnTestObjects ι f n)).D d d (d + d) rfl ξ : ZModPowCohomology ι f (d + d) n) = 0 →
    n ≤ k + c
end
end PerfectRingCohomology
