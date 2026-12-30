import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.ConjugatePlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_conj
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)

theorem hom_cast {x : LocalCorrespondence.LF} {n n' m : ℕ} (h : n = n') (V : WD x n) (U : WD x m) :
    ArtinGalois.EL.hom (h ▸ V : WD x n') U = ArtinGalois.EL.hom V U := by
  subst h; rfl

theorem homOn_univ {x : LocalCorrespondence.LF} {n m : ℕ} (V : WD x n) (U : WD x m) :
    Module.finrank ℂ (HomOn Set.univ V U) = ArtinGalois.EL.hom V U := by
  have : HomOn Set.univ V U = ArtinGalois.EL.Hom V U :=
    Submodule.ext fun M => ⟨fun h g => h g (Set.mem_univ g), fun h g _ => h g⟩
  rw [this]
  rfl

theorem clause2 {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks)
    (hA : ArtinGalois.EL.WDa) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hG : IsGalois F K) {v : RamanujanSelberg.Pl F} {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (e' : LocalCorrespondence.Ext (lf v) (lf w'))
    (he : e.Over) (he' : e'.Over) {m : ℕ} {Z : WD (lf v) m} {Y : WD (lf w) m} {Y' : WD (lf w') m}
    (hY : WD.IsRes e Z Y) (hY' : WD.IsRes e' Z Y') (A' : RamanujanSelberg.RealIsobaricSum K) (a0 : Dat F) (X : Fam K)
    (hS : IsSum A') (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K a0)) (hX : OfSum r A' X) :
    ArtinGalois.EL.hom (X.fin w) Y = ArtinGalois.EL.hom (X.fin w') Y' := by
  have hL := H.main.llc
  obtain ⟨s, c, hc, hsur, hYc⟩ := conj_ext hL hG e e' he he'
  have hYY := hYc Z Y Y' hY hY'
  have hu : pu s w' = w := @ArtinGaloisProofs.e_r1.under_of_over K K _ _ _ _ (algS s) w w' c hc
  subst hu
  have hone := H.main.one
  choose g hg using fun i => @hone K K _ _ _ _ (algS s) (fr_one s) (A'.f i) (hS.2 i)
  have hex := fun i => (hg i).2 a ε r H.isl
  choose φ θ hφ hres hθ using hex
  have hθ' : ∀ i, OfForm r (g i) (θ i) := fun i => ((H.ops.1 a ε r H.isl K K).2.2.2.2.2 (g i) (θ i)).1 (hθ i)
  have hdd := fun i => @ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.spherical_and_ae_res_of_exactBaseChange_single K K _ _ _ _ (algS s) H.base.dict _ _ (hS.2 i) (hg i)
  have hSph : ∀ i, Sph (g i).φ := fun i => (hdd i).1
  have hdat : ∀ i, ∀ᶠ u in cofinite, ∀ m, 0 < m → cuspFormDatum (g i) u m = cuspFormDatum (A'.f i) (pu s u) m := fun i =>
    (hdd i).2.mono fun u hu m hm => (hu m hm).trans (res_s s _ u m)
  have hAEsum : EqAtAlmostAllPlaces (fun u m => ∑ i, cuspFormDatum (A'.f i) u m) (fun u m => ∑ i, cuspFormDatum (g i) u m) := by
    have h1 := dat_conj hG s A' a0 hAE
    have hall := eventually_all.2 hdat
    filter_upwards [h1, hall] with u h1u hallu m hm
    rw [← ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_apply_eq_sum_of_unitary hS.1 u m, ← h1u m hm, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_apply_eq_sum_of_unitary hS.1]
    exact Finset.sum_congr rfl fun i _ => (hallu i m hm).symm
  obtain ⟨htrX, -, -⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.sum_form H.isl H.main.comp H.ops.1 hR hS.1 hX φ hφ
  have htr' : ∀ g₀ : (lf w').W, ∑ i, ((φ i).fin w').tr g₀ = ∑ i, ((θ i).fin w').tr g₀ := by
    intro g₀
    let G : RamanujanSelberg.Form K → ℂ := fun f => if h : ∃ ψ, OfForm r f ψ then ((Classical.choose h).fin w').tr g₀ else 0
    have hGf : ∀ f, Sph f.φ → ∀ ψ, OfForm r f ψ → G f = (ψ.fin w').tr g₀ := by
      intro f hf ψ hψ
      have h : ∃ ψ, OfForm r f ψ := ⟨ψ, hψ⟩
      simp only [G, dif_pos h]
      rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam_tr H f hf (Classical.choose_spec h) hψ]
    have hGn : ∀ a b : RamanujanSelberg.Form K, Sph a.φ → Sph b.φ → ArtinGalois.Pair.Near a b → G a = G b := by
      intro a b ha hb hab
      obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H a ha
      have hψb := (H.base.nearPar _ _ _ H.isl K a ψ hψ).1 b hb hab
      rw [hGf a ha ψ hψ, hGf b hb ψ hψb]
    have := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.sum_eq_of_ae_eq_of_near_invariant H.base.smo A'.f g hS.2 hSph hAEsum G hGn
    rw [Finset.sum_congr rfl fun i _ => hGf _ (hS.2 i) _ (hφ i),
      Finset.sum_congr rfl fun i _ => hGf _ (hSph i) _ (hθ' i)] at this
    exact this
  have hw := (hA (lf (pu s w'))).2.2.2.1 1 A'.r m (fun _ => X.n) (fun i => (φ i).n) (fun _ => X.fin (pu s w'))
    (fun i => (φ i).fin (pu s w')) Y (by rw [Fin.sum_univ_one, htrX])
  have hw' := (hA (lf w')).2.2.2.1 1 A'.r m (fun _ => X.n) (fun i => (θ i).n) (fun _ => X.fin w')
    (fun i => (θ i).fin w') Y' (by
      rw [Fin.sum_univ_one, htrX]
      funext g₀
      rw [Finset.sum_apply, Finset.sum_apply]
      exact htr' g₀)
  rw [Fin.sum_univ_one] at hw hw'
  rw [hw, hw']
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hn, hr1, -⟩ := hres i
  have hri : WD.IsRes c (hn ▸ (φ i).fin (pu s w')) ((θ i).fin w') := hr1 w' c hc
  have hs : ∀ g₀ : (lf w').W, ∃ h, c.Im g₀ h := fun g₀ => (hL.2.1.2.1 _ _ c g₀).exists
  have hHs : WeilGroupImageSet c = Set.univ := Set.eq_univ_of_forall hsur
  rw [hom_res c hs hri hYY, hHs, homOn_univ, hom_cast]

end ArtinGaloisProofs.e_conj
