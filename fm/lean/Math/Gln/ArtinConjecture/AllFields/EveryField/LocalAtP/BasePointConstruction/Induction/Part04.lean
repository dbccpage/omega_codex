import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.BasePoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Part01
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Part05
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Part02
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Part03
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem step3 (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (e : D.K.Prime → Fin (n + 1) → R0 O n)
    (he : ∀ (v : TamePrime D.K) i, e v.1 i = rootCharts O s h a n v i)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set)
    (hTS : ∀ v ∈ s.S.primes, ¬ Wild v → ∃ w ∈ T, w.place.prime s.F' = v.place.prime s.F')
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    {R : Type} [CommRing R] [IsDomain R] [Algebra (FirstStepSeriesRing O n T) R] (cnl : IsCNL R) (𝔮 : Ideal R) [𝔮.IsPrime]
    (σ : R →+* PowerSeries (ResidueField O))
    (inj : Function.Injective ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))
    (keep : ∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w)) =
      1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w)) - 1) ^ i.1)
    (other : ∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ η : Fin (n + 1) → R,
      (∀ i, ¬ IsUnit (η i)) ∧ ∀ x,
      algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w')) = 1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w')) - 1) ^ i.1)
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮)
    (σloc : IsLocalHom σ) (σsurj : Function.Surjective σ) (σY : σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X none)) = PowerSeries.X)
    (σU : ∀ xv, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X (some xv))) = 0)
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (hE : ∀ x y, x ≠ y → E x y 1 = 0 ∧
      (∀ g ∈ D.F ⊓ D.E.E, ∀ k ∈ D.F ⊓ D.E.E, E x y (g * k) = algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) * E x y k + E x y g * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k)) ∧
      IsCont R (fun g : D.F.toSubgroup => E x y g.1) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y g = 0) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y g.1.1 = z v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) =
        zc v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y g.1.1 = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      ∀ c : FractionRing (R ⧸ 𝔮), ∃ g ∈ D.Γ, algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E x y g)) ≠
        c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))) :
    ∃ (𝔓 𝔩 𝔣 : Ideal (PlainUniversalRing O D Unit n)) (Φ : PlainUniversalRing O D Unit n →ₐ[O] PowerSeries (ResidueField O)),
      IsPBase (disc n) A 𝔓 (quiet D (a + n)) ∧ 𝔩.IsPrime ∧ 𝔩 ≤ RingHom.ker ((rootPt O s l h a n).hom O) ∧ 𝔩 ≤ 𝔓 ∧
      𝔣.IsPrime ∧ 𝔣 ≤ 𝔓 ∧ 𝔣 ≤ RingHom.ker Φ ∧ IsSumPt O s Φ ∧
      ∀ᶠ S in far A, conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S ≤ 𝔩 ⊓ 𝔣 := by
  letI : Algebra O R := algebraViaPowerSeriesRing O n T R
  letI : Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := baseAlgebraQuotientPowerSeries O n T R 𝔮
  letI : Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) := coeffAlgebraQuotientPowerSeries O n T R 𝔮
  haveI : IsScalarTower O (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hQ, hFQ⟩ := ptQ_pre s l h a n e he T hT hTS γ hγ cnl 𝔮 σ inj keep other hq hX σloc σsurj σY σU σC E z zc hE
  obtain ⟨𝔩, l1, l2, l3, l4⟩ := exists_L s l h a n e he T hT hTS γ hγ cnl 𝔮 σ inj keep other hq hX σloc σsurj σY σU σC E z zc hE
  obtain ⟨Φ, hΦ, hFΦ⟩ := exists_Phi s l h a n e he T hT hTS γ hγ cnl 𝔮 σ inj keep other hq hX σloc σsurj σY σU σC E z zc hE
  have hF := deformationFamily_solution s l h a n e he T hT hTS γ hγ cnl 𝔮 σ inj keep other hq hX σloc σsurj σY σU σC E z zc hE
  exact ⟨RingHom.ker ((quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).hom O), 𝔩, RingHom.ker ((deformationFamily O s a n (RootBound₂ O s h a n) T γ R E z zc).hom O), Φ, base_of_pre s h hQ, l1, l2, l3,
    RingHom.ker_isPrime _, hFQ, hFΦ, hΦ, by filter_upwards [hF, l4] with S a1 a2 using le_inf a2 a1⟩

end ArtinAllFieldsProofs.GrowthAtP
