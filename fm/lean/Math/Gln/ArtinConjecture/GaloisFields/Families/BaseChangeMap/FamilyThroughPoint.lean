import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.SatakeComparison
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.FamilyAtLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumComparison
open ArtinGalois.Fam ArtinGalois.Fam.ShiftedDatumTransfer
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)

variable {B : Base}

def re [CanP] {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (x : 𝓕.TT →+* Ql B.p) (hA : Anchor χ φ) (hx : 𝓕.Appr χ x fun _ => φ)
    (hO : ∀ u, x u ∈ Oof B c.Ep) (hico : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ) : FamilyThroughAnchor 𝔊 φ where
  toCmp := 𝓕.toCmp
  can := 𝓕.can
  ok := 𝓕.ok
  inj := 𝓕.inj
  fin := 𝓕.fin
  good := 𝓕.good
  χ0 := χ
  anc := hA
  ico := hico
  x0 := x.comp (algebraMap 𝓕.A 𝓕.TT)
  hx0 := ⟨⟨hA.2.1, hx.2.1⟩, fun _ => hO _⟩

def arithCharacterOfMovedPrimes {D : Datum B} {S'' : Finset (RamanujanSelberg.Pl D.F)} {h'' : D.S0 ⊆ S''} {σ : ℕ → ℕ} {hσ : Function.Injective σ}
    {hle : ∀ n, n ≤ σ n} {hq'' : ∀ i n, D.q i (σ n) ∉ S''} (χ : Arith (sq D S'' h'' σ hσ hle hq'')) : Arith D :=
  { μ := χ.μ, δ := χ.δ, cμ := χ.cμ, cδ := χ.cδ, fδ := χ.fδ, χ := χ.χ, fχ := χ.fχ, m := χ.m, m0 := χ.m0, eq := χ.eq }

set_option maxHeartbeats 800000 in
theorem core [CanP] (hUp : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (hAF : FamilyThroughAnchorTheorems) (h91 : FamilyBaseChangeTheorem) (h92 : FamilyChangeOfDatum)
    {D' : Datum B} {c : Coef B} {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0')
    (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ) (hA : Anchor χ' φ')
    (hx : 𝓕'.Appr χ' x' fun _ => φ') (hO : ∀ u, x' u ∈ Oof B c.Ep)
    (S'' : Finset (RamanujanSelberg.Pl D'.F)) (h'' : D'.S0 ⊆ S'') (σ : ℕ → ℕ) (hσ : Function.Injective σ) (hle : ∀ n, n ≤ σ n)
    (hq'' : ∀ i n, D'.q i (σ n) ∉ S'') (hev : ∀ᶠ n in NatHyperfilter₂, σ n = n) (hOK : (sq D' S'' h'' σ hσ hle hq'').SatisfiesStandingConditions)
    (hU : HasLevelFixedVector (sq D' S'' h'' σ hσ hle hq'') φ')
    (𝔊'' : Loci (sq D' S'' h'' σ hσ hle hq'') c) (hcan : Canon 𝔊'') (𝓕'' : FamilyThroughAnchor 𝔊'' φ')
    (hμ : ∀ g, 𝓕''.χ0.μ g = χ'.μ g) :
    ∃ E : 𝓕'.TT →+* 𝓕''.TT,
      (∀ s : WeightDiamondIwasawaAlgebra D' c, E (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT s) = algebraMap (WeightDiamondIwasawaAlgebra (sq D' S'' h'' σ hσ hle hq'') c) 𝓕''.TT s) ∧
      (∀ w : ℕ → RamanujanSelberg.Pl D'.K, (∀ᶠ n in NatHyperfilter₂, ¬ D'.LiesAbovePlaceSet₂ ↑S'' (w n)) → (𝓕'.FamilyHeckePolynomial w).map E = 𝓕''.FamilyHeckePolynomial w) ∧
      (∀ y, 𝓕''.LiesOverAnchor y → y.comp E = x') ∧
      ∃ h0 : 𝓕''.A, 𝓕''.x0 h0 ≠ 0 ∧ ∀ χ y Fs, 𝓕''.Appr χ y Fs → y (algebraMap _ _ h0) ≠ 0 →
        ∃ χ1 Fs1, 𝓕'.Appr χ1 (y.comp E) Fs1 ∧
          ∀ᶠ n in NatHyperfilter₂, ∀ (K : Fld) [NumberField K] (ψ : RamanujanSelberg.G K B.p → ℂ), IsCuspidalBaseChange₃ ψ (Fs n) → IsCuspidalBaseChange₃ ψ (Fs1 n) := by
  have hico : ∀ w : RamanujanSelberg.Pl D'.K, D'.LiesAbovePlaceSet₂ (↑D'.S0 \ D'.P) w → IcO c w φ' :=
    fun w ⟨v, hv, ho⟩ => 𝓕''.ico w ⟨v, ⟨h'' hv.1, hv.2⟩, ho⟩
  obtain ⟨H, C, rfl, h0C, -⟩ := hUp.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  let 𝓕3 : FamilyThroughAnchor C.loci φ' := re 𝓕' χ' φ' x' hA hx hO hico
  have hCu : IsAlmostSphericalCuspForm φ' := ⟨hA.2.1.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hA.2.1.1⟩
  have hbc : IsCuspidalBaseChange₃ φ' φ' := ArtinGaloisProofs.UnramifiedAnchorFamily.baseChange_self₂ hCu
  let L := shiftedDatumLiesOver D' S'' h'' σ hσ hle hq'' hev
  have hunr : ∀ w, ¬ (sq D' S'' h'' σ hσ hle hq'').LiesAbovePlaceSet₂ (sq D' S'' h'' σ hσ hle hq'').S0 w → ArtinGalois.Aut.Unr w φ' := by
    intro w hw
    refine hA.2.1.1.2.2.2.1 w fun ⟨v, hv, ho⟩ => hw ⟨v, ?_, ho⟩
    rcases hv with hv | hv
    · exact h'' hv
    · simp [Datum.AuxiliaryPlaceSet₂] at hv
  obtain ⟨-, h91b⟩ := h91 B D' c C.loci φ' 𝓕3 (sq D' S'' h'' σ hσ hle hq'') L (badPrimes_le_subsequence D' S'' h'' σ hσ hle hq'') hOK
    𝓕''.ok.2 φ' hbc hU hunr hA.2.2.2.2.1
  obtain ⟨f, hf, -⟩ := (h91b 𝔊'' hcan).2 𝓕'' fun g => hμ g
  have hb : Function.Bijective f :=
    (h92 B D' c C.loci φ' 𝓕3).1 (sq D' S'' h'' σ hσ hle hq'') L 𝔊'' φ' 𝓕'' f rfl rfl
      (badPrimes_le_subsequence D' S'' h'' σ hσ hle hq'') hbc hf
  obtain ⟨H2, C2, rfl, h0C2, -⟩ := hUp.spec B (sq D' S'' h'' σ hσ hle hq'') c 𝔊'' hOK hcan
  let e1 : 𝓕3.TT ≃+* 𝓕''.TT := (RingEquiv.ofBijective f hb).symm
  let x3 : 𝓕3.TT →+* Ql B.p := x'
  have hfe : ∀ u, f (e1 u) = u := fun u => (RingEquiv.ofBijective f hb).apply_symm_apply u
  have hef : ∀ v, e1 (f v) = v := fun v => (RingEquiv.ofBijective f hb).symm_apply_apply v
  have hsr : ∀ s : WeightDiamondIwasawaAlgebra D' c, e1 (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕3.TT s) =
      algebraMap (WeightDiamondIwasawaAlgebra (sq D' S'' h'' σ hσ hle hq'') c) 𝓕''.TT s := fun s => by
    have e := hf.1.1 s
    rw [shiftedDatumLiesOver_sm] at e
    exact (congrArg e1 e.symm).trans (hef _)
  have hat : 𝓕''.LiesOverAnchor (x3.comp f) := hf.2.2.1 x3 rfl
  refine ⟨e1.toRingHom, hsr, fun w hw => ?_, fun y hy => ?_, ?_⟩
  · by_cases hoff : Off (sq D' S'' h'' σ hσ hle hq'') w
    · have hoff' : Off D' w := by
        filter_upwards [hoff, hev] with n hn hσn
        rintro ⟨v, hv, ho⟩
        refine hn ⟨v, ?_, ho⟩
        rcases hv with hv | hv
        · exact Or.inl (h'' hv)
        · refine Or.inr ?_
          show v ∈ (if n = 0 then ∅ else Set.range fun i => D'.q i (σ n))
          rw [hσn]
          exact hv
      have e := ArtinGaloisProofs.UnramifiedAnchorFamily.powRoots_one (hf.1.2 w w 1 hoff hoff'
        (Filter.Eventually.of_forall fun n => ⟨ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D'.K) (w n), (pow_one _).symm⟩))
      show (𝓕3.FamilyHeckePolynomial w).map e1.toRingHom = _
      rw [e, Polynomial.map_map]
      have h1 : e1.toRingHom.comp f = RingHom.id _ := RingHom.ext hef
      rw [h1, Polynomial.map_id]
    · have hin : ∀ᶠ n in NatHyperfilter₂, (sq D' S'' h'' σ hσ hle hq'').LiesAbovePlaceSet₂ (↑S'' ∪ (sq D' S'' h'' σ hσ hle hq'').AuxiliaryPlaceSet₂ n) (w n) :=
        (Ultrafilter.eventually_not.2 hoff).mono fun n hn => not_not.1 hn
      have hin' : ∀ᶠ n in NatHyperfilter₂, D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) (w n) := by
        filter_upwards [hin, hw, hev] with n hn hnS hσn
        obtain ⟨v, hv, ho⟩ := hn
        rcases hv with hv | hv
        · exact absurd ⟨v, hv, ho⟩ hnS
        · refine ⟨v, Or.inr ?_, ho⟩
          have hv' : v ∈ (if n = 0 then ∅ else Set.range fun i => D'.q i (σ n)) := hv
          rw [hσn] at hv'
          exact hv'
      rw [ArtinGaloisProofs.UnramifiedAnchorFamily.ht_one D' 𝓕' w hin', ArtinGaloisProofs.UnramifiedAnchorFamily.ht_one _ 𝓕'' w hin]
      exact Polynomial.map_one e1.toRingHom
  · obtain ⟨-, -, -, -, hgx2, -, -, -, hlift2, -⟩ := (hAF B _ c H2 C2 hcan h0C2).2 φ' 𝓕''
    have e := (hlift2 (Ql B.p) 𝓕''.x0 hgx2).unique hy hat
    subst e
    refine RingHom.ext fun u => ?_
    exact congrArg x3 (hfe u)
  · obtain ⟨h21, -, -, -, hgx, -⟩ := (hAF B D' c H C 𝓕'.can h0C).2 φ' 𝓕3
    obtain ⟨-, -, -, -, -, -, ⟨J, -, -, hJg, -⟩, -, hc3, -⟩ := h21
    obtain ⟨a, haJ, hxa⟩ := (hJg (Ql B.p) 𝓕3.x0).1 hgx
    obtain ⟨hb0, hxb, hbb⟩ := hf.2.2.2
    obtain ⟨h0, hx0, hh0⟩ := transfer hUp hAF 𝓕'' (e1 (algebraMap 𝓕3.A 𝓕3.TT (a * hb0))) (x3.comp f) hat (by
      show x3 (f (e1 _)) ≠ 0
      rw [hfe, map_mul, map_mul]
      exact mul_ne_zero hxa hxb)
    refine ⟨h0, hx0, fun χ y Fs hy hyh => ?_⟩
    let xx : 𝓕3.TT →+* Ql B.p := y.comp e1.toRingHom
    have hxxab : xx (algebraMap 𝓕3.A 𝓕3.TT (a * hb0)) ≠ 0 := hh0 y hyh
    rw [map_mul, map_mul] at hxxab
    have hgood : C.Good ((xx.comp (algebraMap 𝓕3.A 𝓕3.TT)).comp 𝓕3.π) :=
      (hJg (Ql B.p) _).2 ⟨a, haJ, left_ne_zero_of_mul hxxab⟩
    have hsr' : xx.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕3.TT) = y.comp (algebraMap (WeightDiamondIwasawaAlgebra (sq D' S'' h'' σ hσ hle hq'') c) 𝓕''.TT) :=
      RingHom.ext fun s => congrArg y (hsr s)
    have hev1 : EvSr (arithCharacterOfMovedPrimes χ) (xx.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕3.TT)) := by
      rw [hsr']
      exact hy.1.2.2
    have hcls : 𝓕3.toCmp.Cls C (arithCharacterOfMovedPrimes χ) (xx.comp (algebraMap 𝓕3.A 𝓕3.TT)) := ⟨hgood, hy.1.2.1, hev1⟩
    obtain ⟨Fs1, hFs1⟩ := (hc3 (arithCharacterOfMovedPrimes χ) _ hcls).1
    have happr : 𝓕3.Appr (arithCharacterOfMovedPrimes χ) xx Fs1 := ⟨⟨hgood, hy.1.2.1, hev1⟩, hFs1.1, hFs1.2.mono fun _ h => h.2⟩
    obtain ⟨χ2, Fs2, h2, hbc2⟩ := hbb (arithCharacterOfMovedPrimes χ) xx Fs1 happr (right_ne_zero_of_mul hxxab)
    have hxf : xx.comp f = y := RingHom.ext fun v => by
      show y (e1 (f v)) = y v
      rw [hef]
    rw [hxf] at h2
    exact ⟨arithCharacterOfMovedPrimes χ, Fs1, happr, sat_cmp hUp hI hS hAF 𝓕'' hy h2 hbc2⟩

end ArtinGaloisProofs.ShiftedDatumComparison
