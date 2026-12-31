import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.BoundedSummands
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.UnitaryIsobaricSum
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par ArtinGalois.Aut Matrix
open LocalCorrespondence (lf WD)

theorem sph_all {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    {t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ} {SK : RamanujanSelberg.RealIsobaricSum K} (hBC : ArtinGalois.EntirenessBoundedConductor.IsBC hkK t SK) :
    ∀ i, Sph (SK.f i).φ := by
  letI := ArtinGalois.alg hkK
  intro i
  have hfin := over_finite (k := k) (K := K) S
  refine (hBC.and hfin.eventually_cofinite_notMem).mono fun w ⟨hw1, hw2⟩ => ?_
  obtain ⟨b, hb, -⟩ := hw1 ⟨w.under (𝓞 k), hw2⟩ rfl
  exact ⟨b i, hb i⟩

theorem isobaric_unitary_of_isBC_of_memBC (htemperedMember : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K]
    [NumberField L] (hS : Setting k k' L K) (Tw : Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) (ht : IsMemberWithWeakBaseChange hS Tw e t)
    (SK : RamanujanSelberg.RealIsobaricSum K) (hBC : ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK) : SK.Unitary := by
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hfin := over_finite (k := k) (K := K) Tw.S
  have : Infinite (RamanujanSelberg.Pl K) := ArtinGaloisProofs.e_e51.infinite_places₄ K
  obtain ⟨w, hw1, hw2⟩ := (hBC.and hfin.eventually_cofinite_notMem).exists
  have hw3 : w.under (𝓞 k) ∉ Tw.S := hw2
  refine ArtinGaloisProofs.BaseChangeExactness.unitary_of_sat SK (hw1 ⟨w.under (𝓞 k), hw3⟩ rfl) fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_pow, htemperedMember k Tw e t ht.1 _ y hy, one_pow]

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem cast_iso {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (X : WD x m) : (h ▸ (h.symm ▸ X : WD x n) : WD x m).Iso X := by
  subst h
  exact iso_refl X

theorem isSum_recast {x : LocalCorrespondence.LF} {k n : ℕ} {d d' : Fin k → ℕ} (h : ∀ i, d' i = d i) {P : ∀ i, WD x (d i)}
    {s : Fin k → ℂ} {U : WD x n} (hP : WD.IsSum P s U) :
    WD.IsSum (fun i => ((h i).symm ▸ P i : WD x (d' i))) s U := by
  have e : d' = d := funext h
  subst e
  exact hP

theorem sum_fam (hSubgroupTreeOfCharts : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {K : Type} [Field K] [NumberField K] (SK : RamanujanSelberg.RealIsobaricSum K) (hsph : ∀ i, Sph (SK.f i).φ) :
    ∃ (Ψ : Fam K) (θ : Fin SK.r → Fam K), (∀ i, OfForm r (SK.f i) (θ i)) ∧
      (∀ u, WD.IsSum (fun i => (θ i).fin u) (fun i => (SK.x i : ℂ)) (Ψ.fin u)) ∧
      ∀ u, IsobaricHasFiniteParameter r u SK (Ψ.fin u) := by
  obtain ⟨Ψ, θ, hθ, hsum, -, -⟩ := (hM.comp a ε r hL K SK hsph).1
  refine ⟨Ψ, θ, hθ, hsum, fun u => ?_⟩
  choose hn hP using fun i => (hSubgroupTreeOfCharts.compF a ε r hL K (SK.f i) (hsph i)).2.2 (θ i) (hθ i)
  refine ⟨fun i => ((hn i).symm ▸ (θ i).fin u : WD (lf u) (SK.f i).n), fun i => ?_, isSum_recast hn (hsum u)⟩
  exact (hP i u _).2 (cast_iso (hn i) _)

end ArtinGaloisProofs.entLocA
