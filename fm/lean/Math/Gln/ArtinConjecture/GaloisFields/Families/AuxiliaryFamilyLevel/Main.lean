import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyLevel.IsLevel
set_option autoImplicit false
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FamilyLevelEulerPolynomial
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor Lies PlaceLiesAbove)

theorem level_main (hF : ArtinGalois.ZZ.FIn) {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (L : ArtinSoluble.LimitField J.p)
    (hL : ∀ g, g ∈ L ↔ ArtinSoluble.toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) :
    ∃ (S₀ : Set (ArtinSoluble.Place J.p)) (H : ArtinSoluble.Place J.p → Polynomial 𝓕.HeckeRingScalarExtension), ArtinSoluble.IsLevel L S₀ ∧
      (∀ w, ∀ g ∈ L, H (g • w) = H w) ∧
      ∀ (v : ℕ → ArtinSoluble.QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ m, (v m).ideal.under (𝓞 D.K) = (w m).asIdeal) →
        (ArtinSoluble.Place.ofSeq J.p v ∉ S₀ ↔ ArtinGalois.Fam.Off D w) ∧
        (ArtinGalois.Fam.Off D w → H (ArtinSoluble.Place.ofSeq J.p v) = (𝓕.FamilyHeckePolynomial w).map 𝓕.toW) := by
  have key : ∀ (g1 g2 : ArtinSoluble.𝔾 J.p) (v1 v2 : ℕ → ArtinSoluble.QPlace) (w1 w2 : ℕ → RamanujanSelberg.Pl D.K), g1 ∈ L → g2 ∈ L →
      g1 • ArtinSoluble.Place.ofSeq J.p v1 = g2 • ArtinSoluble.Place.ofSeq J.p v2 →
      (∀ n, (v1 n).ideal.under (𝓞 D.K) = (w1 n).asIdeal) →
      (∀ n, (v2 n).ideal.under (𝓞 D.K) = (w2 n).asIdeal) → 𝓕.FamilyHeckePolynomial w1 = 𝓕.FamilyHeckePolynomial w2 :=
    fun g1 g2 v1 v2 w1 w2 h1 h2 he hw1 hw2 => HT_congr hF 𝓕 ((wd ((hL g1).1 h1) ((hL g2).1 h2) he).mono
      fun n hn => IsDedekindDomain.HeightOneSpectrum.ext ((hw1 n).symm.trans (hn.trans (hw2 n))))
  let P : ArtinSoluble.Place J.p → Prop := fun x => ∃ (v : ℕ → ArtinSoluble.QPlace) (w : ℕ → RamanujanSelberg.Pl D.K),
    ArtinGalois.Fam.Off D w ∧ (∃ g ∈ L, x = g • ArtinSoluble.Place.ofSeq J.p v) ∧ ∀ n, (v n).ideal.under (𝓞 D.K) = (w n).asIdeal
  refine ⟨FamilyThroughAnchor.SR D, fun x => if h : P x then (𝓕.FamilyHeckePolynomial (Classical.choose (Classical.choose_spec h))).map 𝓕.toW else 0,
    levelPlaces_isLevel D L hL, ?_, ?_⟩
  · intro x g hg
    by_cases hPx : P x
    · have hPg : P (g • x) := by
        obtain ⟨v, w, hv, ⟨g0, hg0, hx⟩, hw⟩ := hPx
        exact ⟨v, w, hv, ⟨g * g0, mul_mem hg hg0, by rw [hx, mul_smul]⟩, hw⟩
      simp only [dif_pos hPx, dif_pos hPg]
      obtain ⟨-, ⟨g1, hg1, hx1⟩, hw1⟩ := Classical.choose_spec (Classical.choose_spec hPg)
      obtain ⟨-, ⟨g2, hg2, hx2⟩, hw2⟩ := Classical.choose_spec (Classical.choose_spec hPx)
      refine congrArg _ (key _ _ _ _ _ _ hg1 (mul_mem hg hg2) ?_ hw1 hw2)
      rw [← hx1, mul_smul, ← hx2]
    · have hPg : ¬ P (g • x) := fun ⟨v, w, hv, ⟨g0, hg0, hx⟩, hw⟩ => hPx
        ⟨v, w, hv, ⟨g⁻¹ * g0, mul_mem (inv_mem hg) hg0, by rw [mul_smul, ← hx, inv_smul_smul]⟩, hw⟩
      simp only [dif_neg hPx, dif_neg hPg]
  · intro v w hw
    refine ⟨⟨off_of_not_mem_levelPlaces D v w hw, fun hoff hin => not_off_of_mem_levelPlaces D v w hw hin hoff⟩, fun hoff => ?_⟩
    have hP : P (ArtinSoluble.Place.ofSeq J.p v) := ⟨v, w, hoff, ⟨1, one_mem _, (one_smul _ _).symm⟩, hw⟩
    simp only [dif_pos hP]
    obtain ⟨-, ⟨g, hg, hx⟩, hw'⟩ := Classical.choose_spec (Classical.choose_spec hP)
    exact congrArg _ (key _ _ _ _ _ _ hg (one_mem _) (hx.symm.trans (one_smul _ _).symm) hw' hw)

end ArtinGaloisProofs.FamilyLevelEulerPolynomial

theorem ArtinGalois.FamilyRingLevelEuler.pLevel_holds : ArtinGalois.FamilyRingLevelEuler.PLevel := by
  unfold ArtinGalois.FamilyRingLevelEuler.PLevel
  intro hF J B D c 𝔊 φ0 𝓕 L _ hL
  exact ArtinGaloisProofs.FamilyLevelEulerPolynomial.level_main hF 𝓕 L hL
