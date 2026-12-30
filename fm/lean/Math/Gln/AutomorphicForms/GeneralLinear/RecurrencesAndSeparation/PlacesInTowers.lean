import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.Defs

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers

def gU {F K M : Type} [Field F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] (g : K →ₐ[F] M) (u : Pl M) : Pl K :=
  letI := g.toRingHom.toAlgebra; u.under (𝓞 K)
def gF {F K M : Type} [Field F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] (g : K →ₐ[F] M) (u : Pl M) : ℕ :=
  letI := g.toRingHom.toAlgebra; u.asIdeal.inertiaDeg (𝓞 K)

def PlacesOverLevelProperties : Prop := ProductsFromTransfers.PlaceSetsOverLevel
def St_pt : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  (∀ v : Pl F, ∃ w : Pl K, w.under (𝓞 F) = v) ∧
  (∀ w : Pl K, Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 F)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 F) ∧ 0 < w.asIdeal.inertiaDeg (𝓞 F)) ∧
  (∀ w : Pl K, (Ideal.absNorm w.asIdeal).Prime → w.asIdeal.inertiaDeg (𝓞 F) = 1) ∧
  ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] [Algebra K M] [IsScalarTower F K M] (u : Pl M),
    (u.under (𝓞 K)).under (𝓞 F) = u.under (𝓞 F) ∧
    u.asIdeal.inertiaDeg (𝓞 F) = (u.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * u.asIdeal.inertiaDeg (𝓞 K)
def InfinitelyManyPrimeNormPlaces : Prop := ∀ (F : Type) [Field F] [NumberField F], {v : Pl F | (Ideal.absNorm v.asIdeal).Prime}.Infinite
def St_em1 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M] (N : ℕ) (S : Finset (Pl M)), OvN N S →
  ∀ u ∉ S, ∀ u' : Pl M, u'.under (𝓞 F) = u.under (𝓞 F) → u'.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ u'.asIdeal.inertiaDeg (𝓞 F) = u.asIdeal.inertiaDeg (𝓞 F)
def St_em : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M] (_ : K →ₐ[F] M)
  (N : ℕ) (S : Finset (Pl M)), OvN N S → ∀ u ∉ S, HasResidueDegreeOne F u →
  Set.BijOn (fun g : K →ₐ[F] M => gU g u) Set.univ {w : Pl K | w.under (𝓞 F) = u.under (𝓞 F)} ∧ (∀ g : K →ₐ[F] M, gF g u = 1) ∧ ∀ w : Pl K, w.under (𝓞 F) = u.under (𝓞 F) → HasResidueDegreeOne F w
def CyclotomicDiscriminantPrimes : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K K'] (p : ℕ), p.Prime →
  ¬ (p : ℤ) ∣ discr K → ¬ p ∣ m → ¬ (p : ℤ) ∣ discr K'
def CyclotomicPlaceDegrees : Prop := ∀ (F K F' K' : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field F'] [NumberField F'] [Field K'] [NumberField K'] [Algebra F F'] [Algebra K K'] [Algebra F' K']
  (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} F F'] [IsCyclotomicExtension {m} K K'] (N : ℕ) (S : Finset (Pl K)), OvN N S → ∀ v ∉ S, Ideal.absNorm v.asIdeal = m + 1 →
  ∀ v' : Pl K', v'.under (𝓞 K) = v → v'.asIdeal.inertiaDeg (𝓞 K) = 1 ∧ v'.asIdeal.inertiaDeg (𝓞 F') = 1 ∧ ((N * (discr K').natAbs : ℕ) : 𝓞 K') ∉ v'.asIdeal
def St_s4 : Prop := Group.IsSolvable (Equiv.Perm (Fin 4))
def St_M : Prop := ProductsFromTransfers.I_M
def GaloisStepEmbedding : Prop := ∀ d ≤ 4, ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], IsSolubleOrLowDegreeStep d F K → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M),
  IsGalois F M ∧ IsSolubleOrLowDegreeStep d F M ∧ Nonempty (K →ₐ[F] M) ∧ ∀ g : K →ₐ[F] M, @IsSolubleOrLowDegreeStep d K M _ _ _ _ g.toRingHom.toAlgebra
def St_cs : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ (m : ℕ) [NeZero m], ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K'), IsCyclotomicExtension {m} K K') ∧
  ∀ (d : ℕ) (T : Set ℕ) (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] [IsCyclotomicExtension T K K'], IsSolubleOrLowDegreeStep d K K'
def St_sq1 : Prop := ∀ (T : Set ℕ) (k L L' : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra k L] [Algebra L L'] [Algebra k L'] [IsScalarTower k L L'],
  IsCyclotomicExtension T L L' → ∃ (k' : Type) (_ : Field k') (_ : NumberField k') (_ : Algebra k k') (_ : Algebra k' L'), IsCyclotomicSquare T k L k' L' ∧ Submodule.span k' (Set.range (algebraMap L L')) = ⊤
def St_sq : Prop := ProductsFromTransfers.I_sq
def CyclotomicDegreeOnePlaceExists : Prop := ProductsFromTransfers.CyclotomicDegreeOnePlace

end GeneralLinearForms.RecurrencesAndSeparation
