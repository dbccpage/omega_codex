import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.AutomorphismOnPlaces

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob qN)
open ArtinGalois.Fam

variable {L L' L'' : Fld} [NumberField L] [NumberField L'] [NumberField L''] {n : ℕ}

def pr (φ : RamanujanSelberg.G L n → ℂ) (w : RamanujanSelberg.Pl L) : Multiset ℂ := if h : ∃ a, RamanujanSelberg.Sat w φ a then h.choose else 0

theorem satakeParameter_eq {φ : RamanujanSelberg.G L n → ℂ} (hc : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl L} {a : Multiset ℂ} (h : RamanujanSelberg.Sat w φ a) : pr φ w = a := by
  unfold pr
  rw [dif_pos ⟨a, h⟩]
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hc.1.ne (Exists.choose_spec ⟨a, h⟩) h

theorem eventually_satake_pr {φ : RamanujanSelberg.G L n → ℂ} (hc : IsAlmostSphericalCuspForm φ) : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w φ (pr φ w) :=
  hc.2.mono fun w ⟨a, h⟩ => by rwa [satakeParameter_eq hc h]

def Eqv (φ ψ : RamanujanSelberg.G L n → ℂ) : Prop := ∀ᶠ w in cofinite, pr φ w = pr ψ w

theorem Eqv.symm {φ ψ : RamanujanSelberg.G L n → ℂ} (h : Eqv φ ψ) : Eqv ψ φ := h.mono fun _ e => e.symm

theorem Eqv.trans {φ ψ ξ : RamanujanSelberg.G L n → ℂ} (h : Eqv φ ψ) (h' : Eqv ψ ξ) : Eqv φ ξ := by
  filter_upwards [h, h'] with w a b using a.trans b

def ee (E : Fld) (g : AbsGaloisRat) (a : Multiset ℂ) : Multiset ℂ := if g ∈ Gal E then a else a.map (·⁻¹)

def HasConjugateParameters (E : Fld) (g : AbsGaloisRat) (φ ψ : RamanujanSelberg.G L n → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ P w', Lies P w → Lies (g • P) w' → pr ψ w' = ee E g (pr φ w)

def HasTwistedParameters (χ : Gal L →* ℂˣ) (φ ψ : RamanujanSelberg.G L n → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ P (f : Gal L), Lies P w → IsFrob L P f → pr ψ w = (pr φ w).map (· * (χ f⁻¹ : ℂ))

def HasBaseChangeParameters (φ : RamanujanSelberg.G L n → ℂ) (ψ : RamanujanSelberg.G L' n → ℂ) : Prop :=
  ∀ᶠ w' in cofinite, ∀ w f, LiesOverWithResidueDegree w' w f → pr ψ w' = (pr φ w).map (· ^ f)

theorem exists_place_under_degree (le : L ≤ L') (w' : RamanujanSelberg.Pl L') : ∃ (w : RamanujanSelberg.Pl L) (f : ℕ), LiesOverWithResidueDegree w' w f := by
  letI := ArtinGaloisProofs.F8B_loc.alg le
  exact ⟨_, ArtinGaloisProofs.F8_pol.liesOver_degree_under le w'⟩

theorem eventually_forall_liesOver (le : L ≤ L') {Q : RamanujanSelberg.Pl L → Prop} (h : ∀ᶠ w in cofinite, Q w) :
    ∀ᶠ w' : RamanujanSelberg.Pl L' in cofinite, ∀ w, PlaceLiesAbove w' w → Q w := by
  filter_upwards [ArtinGaloisProofs.DescentsExistUnique.ev_up (K' := L') h] with w' e w ⟨P, hP, h1, h2⟩
  exact e P w ⟨hP, h1⟩ ⟨hP, h2⟩

theorem bb_of_baseChange {φ : RamanujanSelberg.G L n → ℂ} {ψ : RamanujanSelberg.G L' n → ℂ} (le : L ≤ L') (h : IsCuspidalBaseChange₃ φ ψ) : HasBaseChangeParameters φ ψ := by
  obtain ⟨c, c', s, s', h⟩ := h
  filter_upwards [h, eventually_forall_liesOver le (eventually_satake_pr ⟨c, s⟩)] with w' h1 h2 w f ho
  exact satakeParameter_eq ⟨c', s'⟩ (h1 w f _ ho (h2 w ho.1))

theorem baseChange_of_bb {φ : RamanujanSelberg.G L n → ℂ} {ψ : RamanujanSelberg.G L' n → ℂ} (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm ψ) (h : HasBaseChangeParameters φ ψ) : IsCuspidalBaseChange₃ φ ψ := by
  refine ⟨c.1, c'.1, c.2, c'.2, ?_⟩
  filter_upwards [h, eventually_satake_pr c'] with w' h1 h2 w f a ho ha
  rwa [h1 w f ho, satakeParameter_eq c ha] at h2

theorem eqv_of_hasBaseChangeParameters (le : L ≤ L') {φ : RamanujanSelberg.G L n → ℂ} {ψ ψ' : RamanujanSelberg.G L' n → ℂ} (h : HasBaseChangeParameters φ ψ) (h' : HasBaseChangeParameters φ ψ') : Eqv ψ ψ' := by
  filter_upwards [h, h'] with w' a b
  obtain ⟨w, f, ho⟩ := exists_place_under_degree le w'
  rw [a w f ho, b w f ho]

theorem hasBaseChangeParameters_of_eqv {φ : RamanujanSelberg.G L n → ℂ} {ψ ψ' : RamanujanSelberg.G L' n → ℂ} (h : HasBaseChangeParameters φ ψ) (e : Eqv ψ ψ') : HasBaseChangeParameters φ ψ' := by
  filter_upwards [h, e] with w' a b w f ho
  rw [← b, a w f ho]

theorem hasBaseChangeParameters_trans (le : L ≤ L') (le' : L' ≤ L'') {φ : RamanujanSelberg.G L n → ℂ} {θ : RamanujanSelberg.G L' n → ℂ} {ψ : RamanujanSelberg.G L'' n → ℂ}
    (h : HasBaseChangeParameters φ θ) (h' : HasBaseChangeParameters θ ψ) : HasBaseChangeParameters φ ψ := by
  filter_upwards [h', eventually_forall_liesOver le' h] with v a b w f ho
  obtain ⟨w', f', ho'⟩ := exists_place_under_degree le' v
  obtain ⟨u, f'', hu⟩ := exists_place_under_degree le w'
  obtain ⟨P, hP, h1, h2⟩ := ho.1
  have hPv : Lies P v := ⟨hP, h1⟩
  letI := ArtinGaloisProofs.F8B_loc.alg le'
  letI := ArtinGaloisProofs.F8B_loc.alg le
  have e1 : w' = v.under (𝓞 L') := HeightOneSpectrum.ext (ArtinGaloisProofs.F8B_loc.under_of_liesOver le' ho'.1).symm
  have l1 : Lies P w' := e1 ▸ ArtinGaloisProofs.F8_pol.under_lies le' hPv
  have e2 : u = w'.under (𝓞 L) := HeightOneSpectrum.ext (ArtinGaloisProofs.F8B_loc.under_of_liesOver le hu.1).symm
  have l2 : Lies P u := e2 ▸ ArtinGaloisProofs.F8_pol.under_lies le l1
  obtain rfl : u = w := ArtinGaloisProofs.DescentsExistUnique.lies_unique l2 ⟨hP, h2⟩
  have hf : f = f'' * f' := by
    have x := ho.2
    rw [ho'.2, hu.2, ← pow_mul] at x
    exact (Nat.pow_right_injective (by rw [ArtinGaloisProofs.DescentsExistUnique.norm_lies l2]; exact ArtinGaloisProofs.DescentsExistUnique.one_lt_residueCard_of_lies l2) x).symm
  rw [a w' f' ho', b w' ho'.1 u f'' hu, Multiset.map_map, hf]
  simp only [Function.comp_def, pow_mul]

theorem ee_map_pow (E : Fld) (g : AbsGaloisRat) (a : Multiset ℂ) (f : ℕ) : ee E g (a.map (· ^ f)) = (ee E g a).map (· ^ f) := by
  unfold ee
  split_ifs
  · rfl
  · simp [Multiset.map_map, Function.comp_def, inv_pow]

theorem lies_ex (g : AbsGaloisRat) {P : Ideal Zb} (hP : P.IsMaximal) : ∃ w : RamanujanSelberg.Pl L, Lies (g • P) w :=
  haveI := ArtinGaloisProofs.F8_pol.smul_max g hP
  ⟨ArtinGaloisProofs.DescentsExistUnique.plU L (g • P), ArtinGaloisProofs.DescentsExistUnique.lies_place_under _⟩

theorem pres_back {g : AbsGaloisRat} (hg : ∀ x ∈ L, g x ∈ L) {Q : RamanujanSelberg.Pl L → Prop} (h : ∀ᶠ w in cofinite, Q w) :
    ∀ᶠ u : RamanujanSelberg.Pl L in cofinite, ∀ P w, Lies P u → Lies (g⁻¹ • P) w → Q w :=
  ArtinGaloisProofs.F8_pol.cof_image (ArtinGaloisProofs.F8_pol.pres_inv hg) h

theorem ac_det {E : Fld} {g : AbsGaloisRat} (hg : ∀ x ∈ L, g x ∈ L) {φ ψ ψ' : RamanujanSelberg.G L n → ℂ} (h : HasConjugateParameters E g φ ψ) (h' : HasConjugateParameters E g φ ψ') :
    Eqv ψ ψ' := by
  filter_upwards [pres_back hg (h.and h')] with u hu
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies u
  obtain ⟨w, hw⟩ := lies_ex (L := L) g⁻¹ hP.1
  have hu' : Lies (g • (g⁻¹ • P)) u := by rwa [smul_inv_smul]
  rw [(hu P w hP hw).1 _ u hw hu', (hu P w hP hw).2 _ u hw hu']

theorem ac_eqv_left {E : Fld} {g : AbsGaloisRat} {φ φ' ψ : RamanujanSelberg.G L n → ℂ} (h : HasConjugateParameters E g φ ψ) (e : Eqv φ φ') : HasConjugateParameters E g φ' ψ := by
  filter_upwards [h, e] with w a b P w' hP hP'
  rw [← b, a P w' hP hP']

theorem ac_eqv_right {E : Fld} {g : AbsGaloisRat} (hg : ∀ x ∈ L, g x ∈ L) {φ ψ ψ' : RamanujanSelberg.G L n → ℂ} (h : HasConjugateParameters E g φ ψ)
    (e : Eqv ψ ψ') : HasConjugateParameters E g φ ψ' := by
  filter_upwards [h, ArtinGaloisProofs.F8_pol.cof_image hg e] with w a b P w' hP hP'
  rw [← b P w' hP hP', a P w' hP hP']

theorem ac_comp {E : Fld} (hE : ∀ a b : AbsGaloisRat, a * b ∈ Gal E ↔ (a ∈ Gal E ↔ b ∈ Gal E)) {g h : AbsGaloisRat}
    (hh : ∀ x ∈ L, h x ∈ L) {φ ψ ξ : RamanujanSelberg.G L n → ℂ}
    (a : HasConjugateParameters E h φ ψ) (b : HasConjugateParameters E g ψ ξ) : HasConjugateParameters E (g * h) φ ξ := by
  filter_upwards [a, ArtinGaloisProofs.F8_pol.cof_image hh b] with w a b P w' hP hP'
  obtain ⟨v, hv⟩ := lies_ex (L := L) h hP.1
  rw [mul_smul] at hP'
  rw [b P v hP hv _ w' hv hP', a P v hP hv]
  unfold ee
  by_cases h1 : g ∈ Gal E <;> by_cases h2 : h ∈ Gal E <;>
    simp [hE, h1, h2, Multiset.map_map, Function.comp_def]

theorem ac_triv {E : Fld} {g : AbsGaloisRat} (hL : g ∈ Gal L) (hgE : g ∈ Gal E) (φ : RamanujanSelberg.G L n → ℂ) : HasConjugateParameters E g φ φ :=
  Eventually.of_forall fun w P w' hP hP' => by
    have : w' = w := HeightOneSpectrum.ext (by rw [← hP'.2, ← hP.2]; exact ArtinGaloisProofs.F8_pol.under_smul_fix hL P)
    rw [this, ee, if_pos hgE]

theorem hasBaseChangeParameters_conjugate (le : L ≤ L') {E : Fld} {g : AbsGaloisRat} (hg : ∀ x ∈ L, g x ∈ L) (hg' : ∀ x ∈ L', g x ∈ L')
    {φ ψ : RamanujanSelberg.G L n → ℂ} {φ' ψ' : RamanujanSelberg.G L' n → ℂ} (a : HasConjugateParameters E g φ ψ) (a' : HasConjugateParameters E g φ' ψ') (b : HasBaseChangeParameters φ φ') :
    HasBaseChangeParameters ψ ψ' := by
  filter_upwards [pres_back hg' ((a'.and b).and (ArtinGaloisProofs.DescentsExistUnique.ev_up (K' := L') a))] with u' hu u f ho
  obtain ⟨P, hP, h1, h2⟩ := ho.1
  obtain ⟨w', hw'⟩ := lies_ex (L := L') g⁻¹ hP
  obtain ⟨w, hw⟩ := lies_ex (L := L) g⁻¹ hP
  have hu' : Lies (g • (g⁻¹ • P)) u' := by rw [smul_inv_smul]; exact ⟨hP, h1⟩
  have hu0 : Lies (g • (g⁻¹ • P)) u := by rw [smul_inv_smul]; exact ⟨hP, h2⟩
  obtain ⟨⟨x, y⟩, z⟩ := hu P w' ⟨hP, h1⟩ hw'
  have hd : LiesOverWithResidueDegree w' w f := ⟨⟨_, hw.1, hw'.2, hw.2⟩, by
    rw [← ArtinGaloisProofs.F8_pol.lies_norm hg' hw' hu', ← ArtinGaloisProofs.F8_pol.lies_norm hg hw hu0]; exact ho.2⟩
  rw [x _ u' hw' hu', y w f hd, z _ w hw' hw _ u hw hu0, ee_map_pow]

theorem span_eq_of_eqv {φ ψ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm ψ) (h : Eqv φ ψ) : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan ψ := by
  have half : ∀ {φ ψ : RamanujanSelberg.G L n → ℂ}, IsAlmostSphericalCuspForm φ → IsAlmostSphericalCuspForm ψ → Eqv φ ψ → ArtinGalois.Aut.SatakeSpan φ ≤ ArtinGalois.Aut.SatakeSpan ψ := by
    intro φ ψ c c' h
    refine Submodule.span_mono ?_
    rintro ξ ⟨-, hc, hs⟩
    refine ⟨c'.2, hc, ?_⟩
    filter_upwards [hs, h, eventually_satake_pr c] with w h1 h2 h3 a ha
    exact h1 a (satakeParameter_eq c' ha ▸ h2 ▸ h3)
  exact le_antisymm (half c c' h) (half c' c h.symm)

end ArtinGaloisProofs.InvariantCyclicDescent
