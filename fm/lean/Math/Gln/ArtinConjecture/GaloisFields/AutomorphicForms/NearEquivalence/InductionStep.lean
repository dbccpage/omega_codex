import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NearEquivalence.Hypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NearEquivalence.RegroupSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NearEquivalence.UnitarySums
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.nearT
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf WD)

theorem step (hM : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (opsex : ArtinGalois.E.OpsEx) (opskeep : ArtinGalois.E.OpsKeep) (ranks : ArtinGalois.FamilyRanksAndTraces.Ranks)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hTC : IsTotallyComplex F) (hGal : IsGalois F K) (hDegreeOnePlacePrimes : (Module.finrank F K).Prime)
    (u : RamanujanSelberg.Form K) (α : Fin (Module.finrank F K) → RamanujanSelberg.Form F) (huS : Sph u.φ) (huAE : EqAtAlmostAllPlaces (cuspFormDatum u) 1)
    (hα : ∀ j, ArtinGalois.InducedDatumApproximation.FinChar (α j)) (φu : Fam K) (θu : Fam F) (hφu : OfForm r u φu) (hIsInducedFromSmooth : Ind φu θu)
    (hθu : OfSum r ⟨Module.finrank F K, α, fun _ => 0⟩ θu) (c : Fin (Module.finrank F K) → Fam F)
    (hc : ∀ j, OfForm r (α j) (c j))
    (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (X : Fam K) (hA : IsSum A) (hA' : IsSum A')
    (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A))) (hφ : OfSum r A φ) (hX : OfSum r A' X) :
    ∃ (B : RamanujanSelberg.RealIsobaricSum F) (Φ θ : Fam F) (ζ : Fin (Module.finrank F K) → Fam F), IsSum B ∧ OfSum r B Φ ∧ Ind X θ ∧
        ArtinGalois.Par.Near θ Φ ∧ X.n = φ.n ∧ (∀ j, IsTensorFamily₃ φ (c j) (ζ j)) ∧ ∀ v, WD.IsSum (fun j => (ζ j).fin v) 0 (Φ.fin v) := by
  haveI := hGal
  have OE := opsex a ε r hL F K
  have OK := opskeep a ε r hL F K
  have comp := hM.comp a ε r hL F
  choose g hgS hgn hgAE using fun (i : Fin A.r) (j : Fin (Module.finrank F K)) =>
    (hB.tw F).1 (A.f i) (α j) (hA.2 i) (hα j).2.1 (hα j).1
  let e : Fin A.r × Fin (Module.finrank F K) ≃ Fin (A.r * Module.finrank F K) := finProdFinEquiv
  let B : RamanujanSelberg.RealIsobaricSum F := ⟨A.r * Module.finrank F K, fun k => g (e.symm k).1 (e.symm k).2, fun _ => 0⟩
  have hBf : ∀ i j, B.f (e (i, j)) = g i j := fun i j => by simp [B]
  have hIntegralCosetSumBound : IsSum B := ⟨fun _ => rfl, fun k => hgS _ _⟩
  obtain ⟨⟨Φ, hΦ⟩, hBu⟩ := comp B hIntegralCosetSumBound.2
  obtain ⟨θ', hθ'f, hθ'sum, -, -⟩ := id hΦ
  obtain ⟨θA, hθA, hθAsum, -, -⟩ := id hφ
  choose ζ hζ using fun j => (OE.1 φ (c j)).1
  obtain ⟨θ, hθ⟩ := OE.2.1 X
  have hTen : ∀ i j, IsTensorFamily₃ (θA i) (c j) (θ' (e (i, j))) := by
    intro i j
    obtain ⟨η, hη⟩ := (OE.1 (θA i) (c j)).1
    have hgη : OfForm r (g i j) η :=
      (hM.compTw a ε r hL F (A.f i) (g i j) (θA i) η (hθA i) (hgS i j)).2 (α j) (c j) (hα j).1 (hc j) hη (hgAE i j)
    have hs := comp (single (g i j)) (fun _ => hgS i j)
    have h1 : OfSum r (single (g i j)) η := (OE.2.2.2.2.2 (g i j) η).2 hgη
    have h2 : OfSum r (single (g i j)) (θ' (e (i, j))) := by
      refine (OE.2.2.2.2.2 (g i j) _).2 ?_
      have := hθ'f (e (i, j))
      rwa [hBf] at this
    have hF : IsLocallyIsomorphicFamily η (θ' (e (i, j))) := (hs.2 η h1).2.2.2 _ h2
    exact ((OE.2.2.1 (θA i) (c j) η (θ' (e (i, j)))).1 hη).1.2 hF
  have hsum : ∀ v, WD.IsSum (fun j => (ζ j).fin v) 0 (Φ.fin v) := by
    intro v
    have hU : WD.IsSum (fun i => (θA i).fin v) 0 (φ.fin v) := by
      have h := hθAsum v
      rw [show (fun i => ((A.x i : ℝ) : ℂ)) = 0 from funext fun i => by simp [hA.1 i]] at h
      exact h
    have hV : WD.IsSum (fun k => (θ' k).fin v) 0 (Φ.fin v) := by
      have h := hθ'sum v
      rw [show (fun k => ((B.x k : ℝ) : ℂ)) = 0 from funext fun k => by simp [B]] at h
      exact h
    exact regroup e hV fun j => isSum_tensor hU ((hζ j).1 v) fun i => (hTen i j).1 v
  have hXn : X.n = φ.n := by
    obtain ⟨φK, hφK⟩ := (OE.1 φ φ).2.2.2.2
    have hs := hM.split a ε r hL F K hTC hGal hDegreeOnePlacePrimes A A' φ φK X hA hA' hAE hφ hφK hX
    haveI := hTC
    haveI : IsTotallyComplex K := NumberField.isTotallyComplex_of_algebra F K
    let w : InfinitePlace K := Classical.arbitrary _
    have hw : w.IsComplex := IsTotallyComplex.isComplex w
    obtain ⟨hn, -⟩ := hφK
    rw [hn, ← X.dimC w hw, ← φK.dimC w hw, hs.1.2]
  have hXdat : HasDat X (isobaricSumDatum A') := ((hM.comp a ε r hL K A' hA'.2).2 X hX).2.1
  have hθdat : HasDat θ (ind F (isobaricSumDatum A')) := (OK.1 X θ hθ).2.2.2 _ hXdat
  have hΦdat : HasDat Φ (isobaricSumDatum B) := (hBu Φ hΦ).2.1
  have hφn : φ.n = A.rank := ((comp A hA.2).2 φ hφ).1
  have hΦn : Φ.n = B.rank := (hBu Φ hΦ).1
  have hθn : θ.n = Module.finrank F K * X.n := ranks.1 F K X θ hθ
  have hsu := hM.comp a ε r hL K (single u) (fun _ => huS)
  have hφudat : HasDat φu (isobaricSumDatum (single u)) :=
    (hsu.2 φu (((opsex a ε r hL K K).2.2.2.2.2 u φu).2 hφu)).2.1
  have hθudat1 : HasDat θu (ind F (isobaricSumDatum (single u))) := (OK.1 φu θu hIsInducedFromSmooth).2.2.2 _ hφudat
  have hθudat2 : HasDat θu (isobaricSumDatum ⟨Module.finrank F K, α, fun _ => 0⟩) :=
    ((comp ⟨Module.finrank F K, α, fun _ => 0⟩ (fun j => (hα j).2.1)).2 θu hθu).2.1
  have hu3 : EqAtAlmostAllPlaces (ind F (isobaricSumDatum (single u))) (isobaricSumDatum ⟨Module.finrank F K, α, fun _ => 0⟩) :=
    ((OK.2.2.2.2.2 θu θu _ _ hθudat1 hθudat2).1 (Filter.Eventually.of_forall fun _ => rfl)).2
  have hsingle : ∀ v m, isobaricSumDatum (single u) v m = cuspFormDatum u v m := by
    intro v m
    rw [isobaricDatum_eq_sum_of_unitary₂ (fun _ => rfl)]
    exact Fin.sum_univ_one (fun _ => cuspFormDatum u v m)
  have hu2 : EqAtAlmostAllPlaces (ind F (1 : Dat K)) (ind F (isobaricSumDatum (single u))) := by
    apply ind_ae
    exact (ae_symm huAE).mono fun v hv m hm => by rw [hv m hm, hsingle]
  have hAdj := (hB.adj F K).2.2.2.1
  refine ⟨B, Φ, θ, ζ, hIntegralCosetSumBound, hΦ, hθ, (OK.2.2.2.2.2 θ Φ _ _ hθdat hΦdat).2 ⟨?_, ?_⟩, hXn, fun j => hζ j, hsum⟩
  · rw [hθn, hΦn, hXn, hφn]
    show _ = ∑ k, (B.f k).n
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [hBf, hgn]
    simp [RamanujanSelberg.RealIsobaricSum.rank, Finset.mul_sum]
  · unfold EqAtAlmostAllPlaces
    filter_upwards [ind_ae hAE, hu2, hu3, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hgAE i j]
      with v h1 h2 h3 h4 m hm
    calc ind F (isobaricSumDatum A') v m = ind F (res K (isobaricSumDatum A)) v m := h1 m hm
      _ = ind F (1 * res K (isobaricSumDatum A)) v m := by rw [one_mul]
      _ = ind F 1 v m * isobaricSumDatum A v m := hAdj 1 (isobaricSumDatum A) v m hm
      _ = isobaricSumDatum ⟨Module.finrank F K, α, fun _ => 0⟩ v m * isobaricSumDatum A v m := by rw [h2 m hm, h3 m hm]
      _ = isobaricSumDatum B v m := by
        rw [isobaricDatum_eq_sum_of_unitary₂ (fun _ => rfl), isobaricDatum_eq_sum_of_unitary₂ hA.1, isobaricDatum_eq_sum_of_unitary₂ hIntegralCosetSumBound.1, ← e.sum_comp, Fintype.sum_prod_type,
          Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hBf, h4 i j m hm, Pi.mul_apply, Pi.mul_apply, mul_comm]

end ArtinGaloisProofs.nearT
