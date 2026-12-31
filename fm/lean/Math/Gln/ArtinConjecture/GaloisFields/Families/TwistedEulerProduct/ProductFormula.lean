import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.InertiaAction
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.HeckePolynomialPowers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomials₂
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
open ArtinGalois.Fam.TwistedEulerPolynomials₂ (LocalEulerProductAtRamifiedPlace TwistedEulerPolynomialUnique AnchorIsClassical UnramifiedEulerPolynomial ChK)

theorem plain_limit_congr {p : ℕ} [Fact p.Prime] {P P' : ℕ → (Ql p)[X]} {Q : (Ql p)[X]} (h : PolynomialTendsto P Q)
    (he : ∀ᶠ n in NatHyperfilter₂, P n = P' n) : PolynomialTendsto P' Q := fun i =>
  Filter.Tendsto.congr' (he.mono fun n hn => by show (P n).coeff i = (P' n).coeff i; rw [hn]) (h i)

theorem natDegree_eq_of_twistedEuler [CanP] {B : Base} {D1 : Datum B} {c : Coef B} {𝔊1 : Loci D1 c} {φ : RamanujanSelberg.G D1.K D1.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊1 φ) {ι : Type} (ηv : ι → Gal D1.K →* ℂˣ) (w : RamanujanSelberg.Pl D1.K) (hUniq : TwistedEulerPolynomialUnique) (hIns : AutomorphicInputs)
    (hCu : IsAlmostSphericalCuspForm φ) (hpw : (B.p : 𝓞 D1.K) ∉ w.asIdeal) (xa : 𝓕.TT →+* Ql B.p)
    (hxa : 𝓕.Appr 𝓕.χ0 xa (fun _ => φ)) (H : ι → 𝓕.TT[X])
    (hB : ∀ η, ∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ P : ℕ → (Ql B.p)[X],
      (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) (ηv η) (P n)) ∧ PolynomialTendsto P ((H η).map x))
    (hlc : ∀ η, IsUnit (H η).leadingCoeff) :
    ∀ η P, EulTw B w φ (ηv η) P → (H η).natDegree = P.natDegree := by
  intro η P hP
  obtain ⟨Pn, hev, hlim⟩ := hB η _ _ _ hxa
  have hN : 0 < D1.N := by have := B.h7; unfold Datum.N; omega
  have h1 : (H η).map xa = P := plain_limit_ev hlim (hev.mono fun n hn => hUniq B D1.K D1.N w φ (ηv η) _ _ hN hIns hCu hpw hn hP)
  rw [← h1, natDegree_map_of_leadingCoeff_ne_zero]
  exact ((hlc η).map xa).ne_zero

theorem join (hLoc : LocalEulerProductAtRamifiedPlace) (hUniq : TwistedEulerPolynomialUnique) (hAnc : AnchorIsClassical) (hUnr : UnramifiedEulerPolynomial) : ArtinGalois.Fam.FixedComponentDescentParts.PProd := by
  unfold ArtinGalois.Fam.FixedComponentDescentParts.PProd
  intro inst hHyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSeed hSeed' hOm hBCm hSpl hfk g Q hg hQ hQa hgQ S h hq hS hO
    χ' x' φ' hanc' happr' hQx' hx'O φ hinv hbc nn hnn hok hanc hnnS hunr 𝔊1 hcan 𝓕 t hHM hker hfrac hBCP
    w w' hpw hov hram hpar
  obtain ⟨hUp, hIns, hCoefficientRingProperties, hWeightRingProperties, hPartsDef4, hFamilyThroughAnchor, hTow, -, -, -, -, -, -, -, -, -, hEul⟩ := hHyp
  have hN : 0 < D.N := by have := B.h7; unfold Datum.N; omega
  have hf0 : f ≠ 0 := by obtain ⟨k, rfl⟩ := hfk; exact pow_ne_zero _ B.fp.out.ne_zero
  haveI : IsTotallyComplex D.K := isTotallyComplex_K D
  haveI : Finite Y.Ch := finite_cyclic_characters Y.cK hf0
  haveI : Fintype Y.Ch := Fintype.ofFinite _
  obtain ⟨hIC, hDen, -, hOff⟩ := exists_satake_limit_heckePolynomial hUp hFamilyThroughAnchor 𝓕
  obtain ⟨-, -, -, hOff'⟩ := exists_satake_limit_heckePolynomial hUp hFamilyThroughAnchor 𝓕'
  obtain ⟨xa, hxa, hxa0⟩ := hAnc B _ c 𝔊1 φ 𝓕 hUp hIns hCoefficientRingProperties hWeightRingProperties hFamilyThroughAnchor
  have hpw' : (B.p : 𝓞 D'.K) ∉ w'.asIdeal := fun hh => hpw ((ArtinGaloisProofs.DescentLocalUnramified.natCast_mem_asIdeal_iff_of_over hov B.p).1 hh)
  have hOffw' : Off D' (fun _ => w') := off_const D' w' fun v' hv' hS0 =>
    hpw' ((ArtinGaloisProofs.DescentLocalUnramified.natCast_mem_asIdeal_iff_of_over hv' B.p).2 ((hSeed'.2.1 v').1 hS0))
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hbc.1, hbc.2.2.1⟩
  obtain ⟨v₀, hov₀⟩ : ∃ v₀ : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v₀ := ⟨_, ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow D.hFK w⟩
  suffices hmain : ∃ H : Y.Ch → 𝓕.TT[X], (𝓕'.FamilyHeckePolynomial fun _ => w').map t = ∏ᶠ η, H η ∧ (∀ η,
      (∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ P : ℕ → (Ql B.p)[X],
        (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) η.1 (P n)) ∧ PolynomialTendsto P ((H η).map x))) ∧ ∀ η, IsUnit (H η).leadingCoeff by
    obtain ⟨H, hA, hB, hlc⟩ := hmain
    exact ⟨H, hA, fun η => ⟨hB η, natDegree_eq_of_twistedEuler 𝓕 (fun η : Y.Ch => η.1) w hUniq hIns hCu hpw xa hxa H hB hlc η⟩⟩
  by_cases hvS : v₀ ∈ S
  · have hpv₀ : (B.p : 𝓞 D.F) ∉ v₀.asIdeal := fun hh => hpw ((ArtinGaloisProofs.DescentLocalUnramified.natCast_mem_asIdeal_iff_of_over hov₀ B.p).2 hh)
    have hIn : (D.lev S h hq nn hnn).LiesAbovePlaceSet₂ (D.lev S h hq nn hnn).S0 w := ⟨v₀, hvS, hov₀⟩
    have hnnv : ∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ (D.lev S h hq nn hnn).nn ≤ v.asIdeal := ⟨v₀, hov₀, hnnS v₀ hvS hpv₀⟩
    have hroots : ∀ z : Ql B.p, z ^ f = 1 → ∃ t', 𝓕.x0 t' = z := by
      intro z hz
      refine ⟨algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c) 𝓕.A (algebraMap c.O _ ⟨z, hO z hz⟩), ?_⟩
      have h1 := hxa.1.2.2.1 ⟨z, hO z hz⟩
      rw [← hxa0]
      exact h1
    have hE : ∀ η : Y.Ch, ∃ (H0 : 𝓕.TT[X]) (v : 𝓕.TT), v ≠ 0 ∧ H0.coeff 0 = v ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs →
        ∃ (P : ℕ → (Ql B.p)[X]) (H' : 𝓕.TT[X]) (s : 𝓕.TT), x s ≠ 0 ∧ C s * H0 = C v * H' ∧
          (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) η.1 (P n)) ∧ PolynomialTendsto P (C (x s)⁻¹ * H'.map x) := fun η =>
      hEul B (D.lev S h hq nn hnn) c 𝔊1 φ 𝓕 w η.1 f hpw hIn hnnv (Nat.pos_of_ne_zero hf0)
        (MonoidHom.ext fun g => by rw [MonoidHom.pow_apply, MonoidHom.one_apply]; exact character_pow_degree_eq_one Y.cK η g)
        (ker_open η) hroots (parameter_inertia_pow_eq_one Y.cK w φ hpar)
    choose H0 vv hvv h0v hH0 using hE
    set gT := (𝓕'.FamilyHeckePolynomial fun _ => w').map t with hgT
    have hg0 : gT.coeff 0 = 1 := by rw [hgT, coeff_map, ht_coeff_zero, map_one]
    set d : 𝓕.TT := ∏ η, vv η with hd
    have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun η _ => hvv η
    obtain ⟨h₀, hx0h, hBCh⟩ := hBCP
    have hh0 : algebraMap 𝓕.A 𝓕.TT h₀ ≠ 0 := fun hz => hx0h (by rw [← hxa0, RingHom.comp_apply, hz, map_zero])
    have hprodE : C d * gT = ∏ η, H0 η := by
      by_contra hne
      obtain ⟨k, hk⟩ : ∃ k, (C d * gT - ∏ η, H0 η).coeff k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (sub_eq_zero.1 (Polynomial.ext fun k => by rw [hall k, coeff_zero]))
      obtain ⟨χ, x, Fs, hap, hx⟩ := hDen (_ * algebraMap 𝓕.A 𝓕.TT h₀ * d) (mul_ne_zero (mul_ne_zero hk hh0) hd0)
      rw [map_mul, map_mul] at hx
      have hxk : x ((C d * gT - ∏ η, H0 η).coeff k) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
      have hxh : x (algebraMap 𝓕.A 𝓕.TT h₀) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
      obtain ⟨χ'', Fs', hap', hbcF⟩ := hBCh χ x Fs hap hxh
      obtain ⟨a', hsat', hlim'⟩ := hOff' χ'' (x.comp t) Fs' (fun _ => w') hap' hOffw'
      choose P H' s hs hsH hev hlim using fun η => hH0 η χ x Fs hap
      have hloc : ∀ᶠ n in NatHyperfilter₂, hp B (a' n) = ∏ η, P η n := by
        filter_upwards [hsat', hbcF, Filter.eventually_all.2 hev] with n h1 h2 h3
        rw [hLoc B D.K D'.K f Y.cK hIns hTow w w' hpw hov hram D.N hN (Fs n) (Fs' n) h2 (a' n) h1
          (fun η => P η n) h3, finprod_eq_prod_of_fintype]
      have hlimP := plain_limit_prod Finset.univ (fun η _ => hlim η)
      have hE1 : gT.map x = ∏ η, C (x (s η))⁻¹ * (H' η).map x := by
        have h2 := hlim'
        rw [show (𝓕'.FamilyHeckePolynomial fun _ => w').map (x.comp t) = gT.map x by rw [hgT, Polynomial.map_map]] at h2
        exact plain_limit_unique h2 (plain_limit_congr hlimP (hloc.mono fun n hn => hn.symm))
      have hfac : ∀ η, C (x (vv η)) * (C (x (s η))⁻¹ * (H' η).map x) = (H0 η).map x := by
        intro η
        have e := congrArg (Polynomial.map x) (hsH η)
        simp only [Polynomial.map_mul, Polynomial.map_C] at e
        rw [← mul_assoc, mul_comm (C (x (vv η))), mul_assoc, ← e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (hs η),
          C_1, one_mul]
      have hall : (C d * gT).map x = (∏ η, H0 η).map x := by
        rw [Polynomial.map_mul, Polynomial.map_C, hE1, hd, map_prod x, map_prod (C : Ql B.p →+* (Ql B.p)[X]),
          ← Finset.prod_mul_distrib, Polynomial.map_prod]
        exact Finset.prod_congr rfl fun η _ => hfac η
      exact hxk (by rw [← coeff_map, Polynomial.map_sub, hall, sub_self, coeff_zero])
    haveI := hIC
    have hinj : Function.Injective (algebraMap 𝓕.TT (FractionRing 𝓕.TT)) := IsFractionRing.injective _ _
    let R : Y.Ch → (FractionRing 𝓕.TT)[X] := fun η =>
      C (algebraMap 𝓕.TT (FractionRing 𝓕.TT) (vv η))⁻¹ * (H0 η).map (algebraMap 𝓕.TT (FractionRing 𝓕.TT))
    have hR0 : ∀ η ∈ Finset.univ, (R η).coeff 0 = 1 := fun η _ => by
      simp only [R, coeff_C_mul, coeff_map, h0v η]
      exact inv_mul_cancel₀ ((map_ne_zero_iff _ hinj).2 (hvv η))
    have hRp : ∏ η ∈ Finset.univ, R η = gT.map (algebraMap 𝓕.TT (FractionRing 𝓕.TT)) := by
      have had : algebraMap 𝓕.TT (FractionRing 𝓕.TT) d ≠ 0 := (map_ne_zero_iff _ hinj).2 hd0
      simp only [R]
      rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib,
        ← map_prod (algebraMap 𝓕.TT (FractionRing 𝓕.TT)), ← hd, ← Polynomial.map_prod, ← hprodE,
        Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul, inv_mul_cancel₀ had, C_1, one_mul]
    choose! Hf hHf using gauss (R := 𝓕.TT) (K := FractionRing 𝓕.TT) Finset.univ gT hg0 R hR0 hRp
    have hA : gT = ∏ η, Hf η := Polynomial.map_injective _ hinj (by
      rw [Polynomial.map_prod, Finset.prod_congr rfl (fun η _ => hHf η (Finset.mem_univ η)), hRp])
    have hH0f : ∀ η, H0 η = C (vv η) * Hf η := fun η => Polynomial.map_injective _ hinj (by
      rw [Polynomial.map_mul, Polynomial.map_C, hHf η (Finset.mem_univ η)]
      simp only [R]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ((map_ne_zero_iff _ hinj).2 (hvv η)), C_1, one_mul])
    refine ⟨Hf, ?_, ?_, ?_⟩
    · rw [finprod_eq_prod_of_fintype]
      exact hA
    · intro η χ x Fs hap
      obtain ⟨P, H', s, hs, hsH, hev, hlim⟩ := hH0 η χ x Fs hap
      refine ⟨P, hev, ?_⟩
      have e1 : C s * Hf η = H' := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.2 (hvv η))
        rw [← hsH, hH0f η]
        ring
      have e2 := congrArg (Polynomial.map x) e1
      rw [Polynomial.map_mul, Polynomial.map_C] at e2
      rw [← e2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul] at hlim
      exact hlim
    · have hu : IsUnit (gT.coeff D.N) := by
        rw [hgT, coeff_map]
        exact (ht_lc_unit hUp hFamilyThroughAnchor 𝓕' hOffw').map t
      have hdg : gT.natDegree ≤ D.N := natDegree_map_le.trans (ht_natDegree 𝓕' _)
      have hlcg : IsUnit gT.leadingCoeff := by
        rw [leadingCoeff, le_antisymm hdg (le_natDegree_of_ne_zero hu.ne_zero)]
        exact hu
      rw [hA, leadingCoeff_prod] at hlcg
      intro η
      exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun i => (Hf i).leadingCoeff) (Finset.mem_univ η)) hlcg
  · have hnot : ∀ P, Lies P v₀ → Ine P ⊓ Gal D.F ≤ Gal D'.F := by
      intro P hP
      by_contra hc
      exact hvS ((hS v₀).2 (Or.inr ⟨P, hP, hc⟩))
    obtain ⟨P₀, hP₀m, hP₀w, hP₀v⟩ := hov₀
    have hle : Gal D.K ≤ Gal D'.K := by
      intro s hs
      obtain ⟨s', hs', hs's⟩ := hram P₀ ⟨hP₀m, hP₀w⟩ s hs
      have hs'F : s' ∈ Gal D'.F :=
        hnot P₀ ⟨hP₀m, hP₀v⟩ ⟨hs'.1, IntermediateField.fixingSubgroup_le D.hFK hs'.2⟩
      have hs'K : s' ∈ Gal D'.K := by
        show s' ∈ D'.K.fixingSubgroup
        rw [Y.hK, IntermediateField.fixingSubgroup_sup]
        exact ⟨hs'.2, hs'F⟩
      have := (Gal D'.K).mul_mem hs'K hs's
      simpa using this
    have hKK : D'.K = D.K := eq_of_gal_le Y.cK hle
    have hdeg : LiesOverWithResidueDegree w' w 1 := ⟨hov, by rw [pow_one]; exact absNorm_of_eq hKK hov⟩
    have hoffw : Off (D.lev S h hq nn hnn) (fun _ => w) := off_const (D.lev S h hq nn hnn) w fun v hv hvS' => by
      have e := liesOver_unique₂ D.hFK hv ⟨P₀, hP₀m, hP₀w, hP₀v⟩
      rw [e] at hvS'
      exact hvS hvS'
    have hPR := hHM.2 (fun _ => w') (fun _ => w) 1 hOffw' hoffw (Filter.Eventually.of_forall fun _ => hdeg)
    have hPR' : PowRoots (D.lev S h hq nn hnn).N 1 (𝓕.FamilyHeckePolynomial fun _ => w) (𝓕.FamilyHeckePolynomial fun _ => w) := fun L _ _ y => by
      obtain ⟨α, h1, -⟩ := hPR L y
      exact ⟨α, h1, by simpa using h1⟩
    have heq : (𝓕'.FamilyHeckePolynomial fun _ => w').map t = 𝓕.FamilyHeckePolynomial fun _ => w := ArtinGaloisProofs.F9o_uniq.unique hPR hPR'
    have hch : ∀ η : Y.Ch, η.1 = 1 := fun η => one_of_le hle η
    let η₀ : Y.Ch := ⟨1, fun _ _ => rfl⟩
    have hsub : ∀ η : Y.Ch, η = η₀ := fun η => Subtype.ext (hch η)
    refine ⟨fun _ => 𝓕.FamilyHeckePolynomial fun _ => w, ?_, ?_, ?_⟩
    · rw [heq, finprod_eq_single _ η₀ (fun η hη => absurd (hsub η) hη)]
    · intro η χ x Fs hap
      obtain ⟨an, hsat, hlim⟩ := hOff χ x Fs (fun _ => w) hap hoffw
      refine ⟨fun n => hp B (an n), ?_, hlim⟩
      obtain ⟨fn, hfn, -⟩ := hap.2.1
      filter_upwards [hsat, hfn] with n hn1 hn2
      rw [hch η]
      exact hUnr B D.K D.N w (Fs n) (an n) hN hIns hn2.1.1 hn1
    · intro η
      have hu := ht_lc_unit hUp hFamilyThroughAnchor 𝓕 hoffw
      have hd := ht_natDegree 𝓕 (fun _ => w)
      have hdeg' : (𝓕.FamilyHeckePolynomial fun _ => w).natDegree = D.N := le_antisymm hd (le_natDegree_of_ne_zero hu.ne_zero)
      rw [leadingCoeff, hdeg']
      exact hu

end ArtinGaloisProofs.TwistedEulerPolynomials₂
