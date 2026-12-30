import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.AbelianRestriction
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.SolvableCase
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL
open LocalCorrespondence (lf WD)

section tower
variable {A B C : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Field C] [NumberField C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

theorem under_tr (w : RamanujanSelberg.Pl C) : (w.under (𝓞 B)).under (𝓞 A) = w.under (𝓞 A) :=
  HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 A) (B := 𝓞 B) w.asIdeal)

theorem deg_tr (w : RamanujanSelberg.Pl C) : w.asIdeal.inertiaDeg (𝓞 A) =
    (w.under (𝓞 B)).asIdeal.inertiaDeg (𝓞 A) * w.asIdeal.inertiaDeg (𝓞 B) :=
  haveI : w.asIdeal.LiesOver (w.under (𝓞 B)).asIdeal := ⟨rfl⟩
  Ideal.inertiaDeg_tower (R := 𝓞 A) (S := 𝓞 B) (w.under (𝓞 B)).asIdeal w.asIdeal

theorem res_res (d : Dat A) : res C (res B d) = res C d := by
  funext w m
  simp only [res]
  rw [under_tr (A := A) (B := B) w, deg_tr (A := A) (B := B) w, Nat.mul_assoc]
end tower

section step
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
variable {F₁ F₂ : Type} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂] [Algebra F₁ F₂]

def cat {k : ℕ} (S : Fin k → RamanujanSelberg.RealIsobaricSum F₂) : RamanujanSelberg.RealIsobaricSum F₂ :=
  ⟨∑ i, (S i).r, fun j => (S (finSigmaFinEquiv.symm j).1).f (finSigmaFinEquiv.symm j).2, fun _ => 0⟩

theorem cat_sum {k : ℕ} {S : Fin k → RamanujanSelberg.RealIsobaricSum F₂} (h : ∀ i, IsSum (S i)) : IsSum (cat S) :=
  ⟨fun _ => rfl, fun j => (h _).2 _⟩

theorem reindexM {M : Type} [AddCommMonoid M] {k : ℕ} {d : Fin k → ℕ} (f : ∀ i, Fin (d i) → M) :
    ∑ i, ∑ j, f i j = ∑ j, f (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 := by
  rw [← Fintype.sum_sigma' f]
  exact (finSigmaFinEquiv.symm.sum_comp fun p : Σ i, Fin (d i) => f p.1 p.2).symm

theorem cat_dat {k : ℕ} {S : Fin k → RamanujanSelberg.RealIsobaricSum F₂} (h : ∀ i, IsSum (S i)) (v : RamanujanSelberg.Pl F₂) (m : ℕ) :
    isobaricSumDatum (cat S) v m = ∑ i, isobaricSumDatum (S i) v m := by
  rw [ArtinGaloisProofs.SolvableBaseChangeClauses.isobaric_data_of_isSum (cat_sum h)]
  simp only [ArtinGaloisProofs.SolvableBaseChangeClauses.isobaric_data_of_isSum (h _)]
  exact (reindexM fun i j => cuspFormDatum ((S i).f j) v m).symm

theorem exact_step (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hC : Comp) (hD : WeakTransferIffDataEq) (hS : LocalCorrespondence.LocalDataNonempty)
    (hEx : ∀ f : RamanujanSelberg.Form F₁, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F₂, ExB f S) {A : RamanujanSelberg.RealIsobaricSum F₁} (hA : IsSum A) :
    ∃ A' : RamanujanSelberg.RealIsobaricSum F₂, IsSum A' ∧ EqAtAlmostAllPlaces (isobaricSumDatum A') (res F₂ (isobaricSumDatum A)) ∧
      ∀ (Y : Fam F₁) (Y' R' : Fam F₂), OfSum r A Y → OfSum r A' Y' → Res Y R' →
        ∀ w, (Y'.fin w).tr = (R'.fin w).tr := by
  choose S hS' using fun j => hEx (A.f j) (hA.2 j)
  have hSs : ∀ j, IsSum (S j) := fun j => (hD F₁ F₂).2.2.2 _ _ (hS' j).1
  have hSd : ∀ j, EqAtAlmostAllPlaces (isobaricSumDatum (S j)) (res F₂ (cuspFormDatum (A.f j))) := fun j =>
    ((hD F₁ F₂).2.1 _ _ (hA.2 j) (hSs j)).1 (hS' j).1
  choose φ θ hφ hRes hθ using fun j => (hS' j).2 a ε r hL
  refine ⟨cat S, cat_sum hSs, ?_, ?_⟩
  · filter_upwards [eventually_all.2 hSd] with w hw m hm
    rw [cat_dat hSs]
    simp only [res]
    rw [ArtinGaloisProofs.SolvableBaseChangeClauses.isobaric_data_of_isSum hA]
    exact Finset.sum_congr rfl fun j _ => hw j m hm
  · intro Y Y' R' hY hY' hR' w
    choose ϑ hϑ using fun j => hθ j
    have h1 := sum_tr hL hR hOE hC hY' (fun _ => rfl) (cat_sum hSs).2
      (fun k => ϑ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) (fun k => (hϑ _).1 _) w
    have h2 : ∀ j, ((θ j).fin w).tr = ∑ i, ((ϑ j i).fin w).tr := fun j =>
      sum_tr hL hR hOE hC (hθ j) (hSs j).1 (hSs j).2 (ϑ j) (fun i => (hϑ j).1 i) w
    have h3 := sum_tr hL hR hOE hC hY hA.1 hA.2 φ hφ (w.under (𝓞 F₁))
    have h1' : (Y'.fin w).tr = ∑ j, ∑ i, ((ϑ j i).fin w).tr :=
      h1.trans (reindexM (fun j i => ((ϑ j i).fin w).tr)).symm
    obtain ⟨e, he⟩ := hS.2.2 F₁ F₂ w
    funext x'
    obtain ⟨x, hx, -⟩ := hS.2.1 _ _ e x'
    rw [h1', res_tr_fam hR' w e he hx, h3]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← res_tr_fam (hRes j) w e he hx, h2 j, Finset.sum_apply]
end step

def Inv (r : LocalCorrespondence.Rec) {B : Type} [Field B] [NumberField B] (Φ : Fam B) (d : Dat B) (Q : RamanujanSelberg.Pl ℚ → Prop)
    (E : Type) [Field E] [NumberField E] [Algebra B E] : Prop :=
  ∃ A : RamanujanSelberg.RealIsobaricSum E, IsSum A ∧ EqAtAlmostAllPlaces (isobaricSumDatum A) (res E d) ∧ ∀ Y R : Fam E, OfSum r A Y → Res Φ R →
    ∀ w : RamanujanSelberg.Pl E, Q (w.under (𝓞 ℚ)) → (Y.fin w).tr = (R.fin w).tr

section inv
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hC : Comp)
  (hD : WeakTransferIffDataEq) (hS : LocalCorrespondence.LocalDataNonempty)
variable {B : Type} [Field B] [NumberField B] {Φ : Fam B} {d : Dat B} {Q : RamanujanSelberg.Pl ℚ → Prop}
include hL hR hOE hC hD hS

theorem inv_base {E : Type} [Field E] [NumberField E] [Algebra B E]
    (hEx : ∀ f : RamanujanSelberg.Form B, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum E, ExB f S) {A₀ : RamanujanSelberg.RealIsobaricSum B} (hA₀ : IsSum A₀)
    (hΦ : OfSum r A₀ Φ) : Inv r Φ (isobaricSumDatum A₀) Q E := by
  obtain ⟨A', h1, h2, h3⟩ := exact_step hL hR hOE hC hD hS hEx hA₀
  exact ⟨A', h1, h2, fun Y R hY hR w _ => h3 Φ Y R hΦ hY hR w⟩

variable {E₁ E₂ : Type} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂] [Algebra B E₁] [Algebra E₁ E₂]
  [Algebra B E₂] [IsScalarTower B E₁ E₂]

theorem inv_exact (hOP : OpsProj) (hEx : ∀ f : RamanujanSelberg.Form E₁, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum E₂, ExB f S)
    (h : Inv r Φ d Q E₁) : Inv r Φ d Q E₂ := by
  obtain ⟨A, hA, hAd, hAt⟩ := h
  obtain ⟨A', hA', hA'd, hA't⟩ := exact_step hL hR hOE hC hD hS hEx hA
  refine ⟨A', hA', ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans hA'd ?_, ?_⟩
  · rw [← res_res (A := B) (B := E₁) (C := E₂) d]; exact ArtinGaloisProofs.SolvableBaseChangeClauses.ae_res hAd
  · intro Y' R'' hY' hR'' w hw
    obtain ⟨Y, hY⟩ := (hC a ε r hL E₁ A hA.2).1
    obtain ⟨R₁, hR₁⟩ := ((hOE a ε r hL B E₁).1 Φ Φ).2.2.2.2
    obtain ⟨R', hR'⟩ := ((hOE a ε r hL E₁ E₂).1 Y Y).2.2.2.2
    obtain ⟨R₂, hR₂⟩ := ((hOE a ε r hL E₁ E₂).1 R₁ R₁).2.2.2.2
    have hw' : Q ((w.under (𝓞 E₁)).under (𝓞 ℚ)) := by rwa [under_tr]
    have t2 := res_eq hS hR' hR₂ w (hAt Y R₁ hY hR₁ _ hw')
    have hT : Res Φ R₂ := ((hOP B E₁).2.2.2.2 E₂ Φ R₁ R₂).1 hR₁ hR₂
    have hF := ((hOE a ε r hL B E₂).2.2.2.2.1 Φ R₂ R'' hT).1 hR''
    rw [hA't Y Y' R' hY hY' hR' w, t2, finite_trace_eq_of_family_iso hF w]

theorem inv_l2 (hOP : OpsProj) (ha : WDa) (hL2 : L2c) [IsGalois E₁ E₂] (hp : (Module.finrank E₁ E₂).Prime)
    (hAb : ∀ u : RamanujanSelberg.Pl B, Q (u.under (𝓞 ℚ)) → Abel (Φ.fin u)) {A' : RamanujanSelberg.RealIsobaricSum E₂} (hA' : IsSum A')
    (hA'd : EqAtAlmostAllPlaces (isobaricSumDatum A') (res E₂ d)) (h : Inv r Φ d Q E₁) : Inv r Φ d Q E₂ := by
  obtain ⟨A, hA, hAd, hAt⟩ := h
  refine ⟨A', hA', hA'd, ?_⟩
  intro Y' R'' hY' hR'' w hw
  obtain ⟨Y, hY⟩ := (hC a ε r hL E₁ A hA.2).1
  obtain ⟨R₁, hR₁⟩ := ((hOE a ε r hL B E₁).1 Φ Φ).2.2.2.2
  obtain ⟨θ, hθ⟩ := ((hOE a ε r hL E₁ E₂).1 Y Y).2.2.2.2
  obtain ⟨R₂, hR₂⟩ := ((hOE a ε r hL E₁ E₂).1 R₁ R₁).2.2.2.2
  have hw' : Q ((w.under (𝓞 E₁)).under (𝓞 ℚ)) := by rwa [under_tr]
  have htr := hAt Y R₁ hY hR₁ _ hw'
  have hab : Abel (Y.fin (w.under (𝓞 E₁))) := abel_of_tr ha htr
    (res_abel hS hR₁ _ (hAb _ (by rwa [under_tr])))
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res E₂ (isobaricSumDatum A)) := ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans hA'd (by
    rw [← res_res (A := B) (B := E₁) (C := E₂) d]; exact ArtinGaloisProofs.SolvableBaseChangeClauses.ae_res (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_symm hAd))
  have t1 := hL2 a ε r hL E₁ E₂ inferInstance hp A A' Y θ Y' w hA hA' hAE hY hθ hY' hab
  have t2 := res_eq hS hθ hR₂ w htr
  have hT : Res Φ R₂ := ((hOP B E₁).2.2.2.2 E₂ Φ R₁ R₂).1 hR₁ hR₂
  have hF := ((hOE a ε r hL B E₂).2.2.2.2.1 Φ R₂ R'' hT).1 hR''
  rw [t1, t2, finite_trace_eq_of_family_iso hF w]
end inv
end ArtinGaloisProofs.AbelianParameterLocalExtension
