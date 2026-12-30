import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.InertiaLift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.InductionBaseChangeParameters

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticDescentOffP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem isGalois_of {K K2 : Fld} [NumberField K] [NumberField K2] (h : K ≤ K2)
    (hnorm : ∀ g ∈ Gal K, ∀ x ∈ K2, g x ∈ K2) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K K2 := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional K K2 := Module.Finite.of_restrictScalars_finite ℚ K K2
  haveI : Normal K K2 := by
    let E : IntermediateField K Qb := IntermediateField.extendScalars h
    haveI : Normal K E := IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      rintro y ⟨x, hx, rfl⟩
      exact hnorm (σ.restrictScalars ℚ) ((IntermediateField.mem_fixingSubgroup_iff K _).2 fun a ha => σ.commutes ⟨a, ha⟩) x hx
    exact Normal.of_algEquiv (AlgEquiv.ofRingEquiv (f := (RingEquiv.refl _ : E ≃+* K2)) fun _ => rfl)
  exact {}

theorem weak_baseChange_of_baseChange {K K2 : Fld} [NumberField K] [NumberField K2] (h : K ≤ K2) {n : ℕ} (hn : 0 < n)
    {φ : RamanujanSelberg.G K n → ℂ} {φ2 : RamanujanSelberg.G K2 n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ2) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ArtinGalois.Aut.WeakBC (mkF hn φ hb.1) ⟨1, fun _ => mkF hn φ2 hb.2.1, fun _ => 0⟩ := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  refine ⟨hb.2.2.1, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, mkF], ?_⟩
  filter_upwards [hb.2.2.2.2] with w hw a ha
  have hs : RamanujanSelberg.Sat w φ2 (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 K))) :=
    hw _ _ a (ArtinGaloisProofs.F8B_loc.ovDeg_under h w) ha
  exact ⟨fun _ => a.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)), fun _ => hs, by simp⟩

set_option maxHeartbeats 800000 in
theorem unr_down (hI : AutomorphicInputs) {K K2 : Fld} [NumberField K] [NumberField K2] (hc : ArtinGalois.Data.CycExt 2 K K2) {n : ℕ}
    (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} {φ2 : RamanujanSelberg.G K2 n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ2) {P : Ideal Zb} {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K2}
    (hP : Lies P w) (hP' : Lies P w') {k : ℕ} (hk : 0 < k) (hd : LiesOverWithResidueDegree w' w k)
    (hur : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 K) = w.asIdeal → Ine P ⊓ Gal K ≤ Gal K2)
    (hu : UnrAt w' φ2) : UnrAt w φ := by
  letI := (IntermediateField.inclusion hc.1).toRingHom.toAlgebra
  haveI : IsScalarTower K K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) (𝓞 K2) Zb := IsScalarTower.of_algebraMap_eq fun x => RingOfIntegers.ext rfl
  obtain rfl : w'.under (𝓞 K) = w := HeightOneSpectrum.ext (by
    show w'.asIdeal.under (𝓞 K) = w.asIdeal
    rw [← hP'.2, ← hP.2, Ideal.under_under])
  obtain ⟨e, he⟩ := hI.llc.2.1.2.2 K K2 w'
  obtain ⟨a0, ε0, r0, hL0⟩ := hI.llc.2.2.1
  have cφ : IsAlmostSphericalCuspForm φ := ⟨hb.1, hb.2.2.1⟩
  have cφ2 : IsAlmostSphericalCuspForm φ2 := ⟨hb.2.1, hb.2.2.2.1⟩
  have hq : (lf w').q = (lf (w'.under (𝓞 K))).q ^ k := hd.2
  obtain ⟨b, hb'⟩ := hu
  have unr2 : ∀ {ar ε r}, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w' φ2 V → V.Unr := fun hL V hV =>
    (((hI.smo K2 n φ2 hn cφ2).1 _ _ _ hL w').2.2 V b hV |>.1 hb').1
  have tor2 : Toral w' φ2 := fun ar ε r hL V hV => by
    obtain ⟨z, hz⟩ := sum_of_unr hI.llc V (unr2 hL V hV)
    exact ⟨_, hz⟩
  have hfin : Module.finrank K K2 = 2 := ArtinGaloisProofs.b1_b91.finrank_cyc hc
  obtain ⟨t1, t2⟩ := hI.l3a K K2 hc.1 n hn φ φ2 hb.1 hb.2.1 (Module.Finite.of_restrictScalars_finite ℚ K K2)
    (isGalois_of hc.1 hc.2.2.2.1) (hfin.symm ▸ Nat.prime_two) (weak_baseChange_of_baseChange hc.1 hn hb) w' e he
  have tor1 : IsToralAt (w'.under (𝓞 K)) φ := t1.2 ⟨hI.tor K2 n φ2 w' cφ2 tor2, fun ar ε r hL V hV => by
    obtain ⟨z, hz⟩ := sum_of_unr hI.llc V (unr2 hL V hV)
    exact ⟨_, hz, fun j => char_ext hI.llc e hq hk (z j)⟩⟩
  obtain ⟨⟨V1, hV1⟩, -, hsat⟩ := (hI.smo K n φ hn cφ).1 _ _ _ hL0 (w'.under (𝓞 K))
  obtain ⟨⟨V2, hV2⟩, -, -⟩ := (hI.smo K2 n φ2 hn cφ2).1 _ _ _ hL0 w'
  obtain ⟨U1, hU1, -⟩ := tor1 _ _ _ hL0 V1 hV1
  obtain ⟨z, hz⟩ := sum_of_unr hI.llc V2 (unr2 hL0 V2 hV2)
  obtain ⟨σ, hσ⟩ := t2 tor1 _ _ _ hL0 V1 V2 hV1 hV2 U1 _ hU1 hz
  have hlift : ∀ x, LocalCorrespondence.LF.deg x = 0 → ∃ x', LocalCorrespondence.LF.deg x' = 0 ∧ e.Im x' x := fun x hx =>
    lift_deg0 hc.2.2.2.1 hI.llc hur e he hq hk hx
  have hV : V1.Unr := unr_of_sum hU1 fun i => unr_of_res e hlift (hσ i) (uW_unramified _)
  obtain ⟨Φ, hΦ⟩ := (hI.llc.2.1.1 (lf (w'.under (𝓞 K)))).2.2
  refine ⟨(V1.ρ Φ).charpoly.roots, (hsat V1 _ hV1).2 ⟨hV, fun Ψ hΨ => ?_⟩⟩
  have h0 : LocalCorrespondence.LF.deg (Φ⁻¹ * Ψ) = 0 := by
    simp only [LocalCorrespondence.LF.deg, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv] at *
    omega
  have e1 : V1.ρ Ψ = V1.ρ Φ := by
    rw [show Ψ = Φ * (Φ⁻¹ * Ψ) by group, map_mul, DegreeOneTowerBaseChange.rho_one hV.2 h0, mul_one]
  rw [e1]

end ArtinGaloisProofs.QuadraticDescentOffP
