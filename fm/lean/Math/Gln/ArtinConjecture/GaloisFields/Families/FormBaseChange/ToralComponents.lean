import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_form
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
variable {B : Base}

theorem n_pos (B : Base) : 0 < B.p := by have := B.h7; omega

theorem unramified_baseChange₂ (hT : BaseChangeTowerProperties) {D D' : Datum B} (hS0 : ContainsBadPlacesAbove D D') (hr : Reach D.K D'.K) (n : ℕ)
    (hR : n ≠ 0 → ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', v' = D'.q i' n) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hF : IsForm n χ φ) (hbc : IsCuspidalBaseChange₃ φ φ') (w' : RamanujanSelberg.Pl D'.K)
    (hw : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w') : ArtinGalois.Aut.Unr w' φ' := by
  have := tcK D
  have hK := reach_le hr
  obtain ⟨-, ψ, hψ, hψ0, a, ha⟩ := hF.2.2.2.1 _ (out_of hS0 hK n hR w' hw)
  obtain ⟨f, hf⟩ := exists_liesOverWithResidueDegree_below hK w'
  obtain ⟨ψ', h1, h2, h3⟩ := (hT B D.K D'.K D.N (n_pos B) hr φ φ' hbc).1 w' _ f a hf ⟨ψ, hψ, hψ0, ha⟩
  exact ⟨hbc.2.2.2.1, ψ', h1, h2, _, h3⟩

theorem toral_baseChange (hT : BaseChangeTowerProperties) {D D' : Datum B} (hr : Reach D.K D'.K) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (htor : ∀ w, Toral w φ) (hbc : IsCuspidalBaseChange₃ φ φ') (w' : RamanujanSelberg.Pl D'.K) : Toral w' φ' := by
  have := tcK D
  have hK := reach_le hr
  exact ((hT B D.K D'.K D.N (n_pos B) hr φ φ' hbc).2.2.1 hK w' (AutomorphicTensorProduct.und hK w') (place_liesOver_placeBelow hK w') (htor _)).1

theorem join : N_join := by
  intro hO hBk hLv hI _ hIns hS hT B D D' L hS0 hOK hyp227
  obtain ⟨nn, hnn, hle, hok, hU⟩ := hLv B D D' L hS0 hOK hyp227 hIns hS hT
  have hO' := hO B D (D'.lv nn hnn) (lvL L nn hnn) (lvS hS0 nn hnn) hOK hok hIns hS hT
  have hB' := hBk B D (D'.lv nn hnn) (lvL L nn hnn) (lvS hS0 nn hnn) hOK hok hIns hS hT
  have hR : ∀ᶠ n in NatHyperfilter₂ ⊔ pure 0, n ≠ 0 → ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', v' = D'.q i' n := by
    rw [Filter.eventually_sup]
    refine ⟨L.hR.mono fun n hn _ i v' hv => (hn.2.1 i v' hv).imp fun _ h => h.2, ?_⟩
    simp
  refine ⟨nn, hnn, hle, hok, ?_⟩
  filter_upwards [hO', hB', hU, hR] with n hOn hBn hUn hRn
  intro χ φ φ' hμ hF htor hbc
  have hsit : ToralFormBaseChangeSetting n χ φ φ' := ⟨hμ, hF, htor, hbc⟩
  obtain ⟨χ', hpull, hlev⟩ := pull_ex hS (lvL L nn hnn) χ hμ
  refine ⟨χ', φ', hbc, hpull.1, ?_, toral_baseChange hT L.reach htor hbc,
    fun hg hg' hinv => hI B D (D'.lv nn hnn) (lvL L nn hnn) (lvS hS0 nn hnn) hIns hT φ φ' hbc hg hg' hinv⟩
  exact ⟨hbc.2.1, hlev n hF.2.1, hasWeight_baseChange hT (lvL L nn hnn) (m_zero hS χ hμ) hpull.2 hF.2.2.1 hbc,
    unramified_baseChange₂ hT (lvS hS0 nn hnn) L.reach n hRn hF hbc, hUn χ φ φ' hsit, hOn χ φ φ' χ' hsit hpull,
    fun i w hn hw => hBn χ φ φ' χ' hsit hpull hF.2.1 i w hn hw⟩
end ArtinGaloisProofs.F8T_form
