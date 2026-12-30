import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.SameSatakeParameters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam

theorem unrAt_iff {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) (hI : AutomorphicInputs) {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {ar ε r} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {V} (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) : UnrAt w φ ↔ V.Unr := by
  obtain ⟨-, -, hd⟩ := (hI.smo K n φ hn h).1 ar ε r hL w
  refine ⟨fun ⟨a, ha⟩ => ((hd V a hV).1 ha).1, fun hu => ?_⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 := (ArtinGaloisProofs.l3b.llc.2.1.1 (LocalCorrespondence.lf w)).2.2
  refine ⟨(V.ρ Φ).charpoly.roots, (hd V _ hV).2 ⟨hu, fun Ψ hΨ => ?_⟩⟩
  have h0 := ((ArtinGaloisProofs.LocalParameterResInd.unr_iff V).1 hu).2 (Φ⁻¹ * Ψ) (by
    show -LocalCorrespondence.LF.deg Φ + LocalCorrespondence.LF.deg Ψ = 0
    rw [hΦ, hΨ]; rfl)
  rw [show V.ρ Ψ = V.ρ Φ * V.ρ (Φ⁻¹ * Ψ) by rw [← map_mul, mul_inv_cancel_left], h0, mul_one]

theorem satAt_unique {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) (hI : AutomorphicInputs) {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a b : Multiset ℂ} (ha : SatAt w φ a) (hb : SatAt w φ b) : a = b := by
  obtain ⟨-, -, ψ, -, hψ, hall⟩ := hI.smo K n φ hn h
  exact ArtinGaloisProofs.DescentRationality.sat_unique (ne_zero_of_cuspidal hψ) (hall w a ha) (hall w b hb)

variable [CanP] {B : Base} {D : Datum B}

theorem under_place {A : Fld} [NumberField A] {P : Ideal Zb} (hP : P.IsMaximal) : ∃ w : RamanujanSelberg.Pl A, Lies P w := by
  have : Algebra.IsIntegral (𝓞 A) Zb := Algebra.IsIntegral.tower_top (R := ℤ)
  have hm : (P.under (𝓞 A)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField A)⟩, hP, rfl⟩

theorem smax' (g : AbsGaloisRat) {P : Ideal Zb} (h : P.IsMaximal) : (g • P).IsMaximal := by
  haveI := h
  exact Ideal.map_isMaximal_of_equiv (p := P) (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g)

theorem smul_under {g : AbsGaloisRat} (hg : GalK D g) (P Q : Ideal Zb) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 D.K) = Q.under (𝓞 D.K)) : (g • P).under (𝓞 D.K) = (g • Q).under (𝓞 D.K) := by
  obtain ⟨k, hk, rfl⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F D.K P Q h
  rw [show g • k • P = (g * k * g⁻¹) • (g • P) by simp [smul_smul]]
  refine (ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul ((ArtinGaloisProofs.LevelGaloisStability.mem_gal).2 fun x hx => ?_) _).symm
  obtain ⟨y, hy⟩ := ArtinGaloisProofs.LevelGaloisStability.gRes_surj hg (⟨x, hx⟩ : D.K)
  have hy' : g (y : Qb) = x := congrArg Subtype.val hy
  have hi : g⁻¹ x = y := by rw [← hy']; exact g.symm_apply_apply _
  show g (k (g⁻¹ x)) = x
  rw [hi, (ArtinGaloisProofs.LevelGaloisStability.mem_gal).1 hk _ y.2, hy']

theorem eventually_exists_lies_smul {g : AbsGaloisRat} (hg : GalK D g) {p : RamanujanSelberg.Pl D.K → Prop} (hp : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ w' : RamanujanSelberg.Pl D.K in cofinite, ∃ w P, p w ∧ Lies P w ∧ Lies (g • P) w' := by
  have hex : ∀ w' : RamanujanSelberg.Pl D.K, ∃ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb), Lies P w ∧ Lies (g • P) w' := fun w' => by
    obtain ⟨Q, hQ, e⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w'
    obtain ⟨w, hw⟩ := under_place (A := D.K) (smax' g⁻¹ hQ)
    exact ⟨w, g⁻¹ • Q, hw, by rw [smul_inv_smul]; exact ⟨hQ, e⟩⟩
  choose f P h1 h2 using hex
  have hinj : Function.Injective f := fun a b e => by
    have := (h1 a).1.isPrime
    have := (h1 b).1.isPrime
    refine HeightOneSpectrum.ext ?_
    rw [← (h2 a).2, ← (h2 b).2]
    exact smul_under hg _ _ (by rw [(h1 a).2, (h1 b).2, e])
  refine ((hinj.tendsto_cofinite).eventually hp).mono fun w' h => ⟨f w', P w', h, h1 w', h2 w'⟩

theorem dual_unr {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) (hI : AutomorphicInputs) {φ φ' : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ)
    (h' : IsAlmostSphericalCuspForm φ') (hd : IsContragredientForm φ φ') {w : RamanujanSelberg.Pl K} (hu : UnrAt w φ) : UnrAt w φ' := by
  obtain ⟨ar, ε, r, hL⟩ := ArtinGaloisProofs.l3b.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -⟩ := (hI.smo K n φ hn h).1 ar ε r hL w
  obtain ⟨V', hV', hdu⟩ := ((hI.tw K n φ h).2.2.2.2.1 φ' h' hd).2 ar ε r hL w V hV
  exact (unrAt_iff hn hI h' hL hV').2 (ArtinGaloisProofs.LocalParameterResInd.unr_dual hdu ((unrAt_iff hn hI h hL hV).1 hu))

theorem unr_move (hI : AutomorphicInputs) (hG : D.IsGal) {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsAlmostSphericalCuspForm φ) (hinv : IsInv φ) {v : RamanujanSelberg.Pl D.F}
    {w w' : RamanujanSelberg.Pl D.K} (hw : PlaceLiesAbove w v) (hw' : PlaceLiesAbove w' v) (hu : UnrAt w φ) : UnrAt w' φ := by
  have hn : 0 < D.N := (Fact.out : B.p.Prime).pos
  obtain ⟨P, hP, hPw, hPv⟩ := hw
  obtain ⟨Q, hQ, hQw, hQv⟩ := hw'
  have := hP.isPrime
  have := hQ.isPrime
  obtain ⟨g, hg, rfl⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F D.F P Q (show P.under (𝓞 D.F) = Q.under (𝓞 D.F) from hPv.trans hQv.symm)
  have hgK : GalK D g := ⟨hg, hG g hg⟩
  obtain ⟨-, hcj, -, -, -, hpar⟩ := hI.tw D.K D.N φ h
  obtain ⟨φ', h', hφ'⟩ := hcj g hgK.2
  let s : D.K ≃+* D.K := RingEquiv.ofBijective (gRes D g hgK)
    ⟨RingHom.injective _, ArtinGaloisProofs.LevelGaloisStability.gRes_surj hgK⟩
  have hu' : UnrAt w' φ' := by
    obtain ⟨ar, ε, r, hL⟩ := ArtinGaloisProofs.l3b.llc.2.2.1
    obtain ⟨⟨V, hV⟩, -⟩ := (hI.smo D.K D.N φ hn h).1 ar ε r hL w
    obtain ⟨e, V', -, -, hV', hres⟩ := (hpar g s φ' (fun x => rfl) h' hφ').2 ar ε r hL w w' P V ⟨hP, hPw⟩ ⟨hQ, hQw⟩ hV
    exact (unrAt_iff hn hI h' hL hV').2 (ArtinGaloisProofs.LocalParameterResInd.unr_res hres ((unrAt_iff hn hI h hL hV).1 hu))
  have hev : ∀ᶠ u' : RamanujanSelberg.Pl D.K in cofinite, ∀ a', RamanujanSelberg.Sat u' φ' a' →
      SatAt u' φ (if g ∈ DworkFamily.St.Gal B.E then a' else a'.map (·⁻¹)) := by
    refine (eventually_exists_lies_smul hgK (hφ'.and ((hinv g hgK).and h.2))).mono fun u' hu' a' ha' => ?_
    obtain ⟨u, R, ⟨h1, h2, a, ha⟩, hR, hR'⟩ := hu'
    obtain rfl : a' = a := ArtinGaloisProofs.DescentRationality.sat_unique (ne_zero_of_cuspidal h') ha' (h1 R u' a hR hR' ha)
    exact h2 u' a' ⟨R, hR.1, hR.2, hR'.2⟩ (ArtinGaloisProofs.DescentRationality.satAt_of_sat h ha)
  by_cases hE : g ∈ DworkFamily.St.Gal B.E
  · have e : ArtinGalois.Aut.SatakeSpan φ' = ArtinGalois.Aut.SatakeSpan φ := ArtinGaloisProofs.DescentsExistUnique.sp_eq h' h (hev.mono fun u hu1 a a' ha ha' => by
      have := hu1 a ha
      rw [if_pos hE] at this
      exact satAt_unique hn hI h this (ArtinGaloisProofs.DescentRationality.satAt_of_sat h ha'))
    exact hu'.imp fun a ⟨ψ, hψ, h0, hs⟩ => ⟨ψ, e ▸ hψ, h0, hs⟩
  · obtain ⟨φd, hd, hdu⟩ := (hI.tw D.K D.N φ' h').2.2.1
    have e : ArtinGalois.Aut.SatakeSpan φd = ArtinGalois.Aut.SatakeSpan φ := ArtinGaloisProofs.DescentsExistUnique.sp_eq hd h ((hev.and (hdu.and h'.2)).mono
      fun u ⟨hu1, hu2, a0, ha0⟩ a a' ha ha' => by
      have := hu1 a0 ha0
      rw [if_neg hE] at this
      rw [ArtinGaloisProofs.DescentRationality.sat_unique (ne_zero_of_cuspidal hd) ha (hu2 a0 ha0)]
      exact satAt_unique hn hI h this (ArtinGaloisProofs.DescentRationality.satAt_of_sat h ha'))
    exact (dual_unr hn hI h' hd hdu hu').imp fun a ⟨ψ, hψ, h0, hs⟩ => ⟨ψ, e ▸ hψ, h0, hs⟩

end ArtinGaloisProofs.F9_two
