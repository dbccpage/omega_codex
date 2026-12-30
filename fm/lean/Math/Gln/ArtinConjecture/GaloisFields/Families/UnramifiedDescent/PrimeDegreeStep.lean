import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.PrimePowerTower
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine)
open LocalCorrespondence (lf)

theorem unr_step (hI : AutomorphicInputs) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2) {n : ℕ} (hn : 0 < n)
    {φ1 : RamanujanSelberg.G K1 n → ℂ} {φ2 : RamanujanSelberg.G K2 n → ℂ} (h1 : RamanujanSelberg.IsCuspForm φ1) (h2 : RamanujanSelberg.IsCuspForm φ2)
    (hd : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      FiniteDimensional K1 K2 ∧ IsGalois K1 K2 ∧ (Module.finrank K1 K2).Prime)
    (hbc : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ArtinGalois.Aut.WeakBC (mkF hn φ1 h1) ⟨1, fun _ => mkF hn φ2 h2, fun _ => 0⟩)
    (hs2 : ArtinGalois.Aut.Sph φ2) {P : Ideal Zb} {w : RamanujanSelberg.Pl K1} {w' : RamanujanSelberg.Pl K2} (hP : Lies P w) (hP' : Lies P w')
    (hur : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 K1) = w.asIdeal → Ine P ⊓ Gal K1 ≤ Gal K2)
    (hu : UnrAt w' φ2) : UnrAt w φ1 := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K1 K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K1) (𝓞 K2) Zb := IsScalarTower.of_algebraMap_eq fun x => RingOfIntegers.ext rfl
  obtain rfl : w'.under (𝓞 K1) = w := HeightOneSpectrum.ext (by
    show w'.asIdeal.under (𝓞 K1) = w.asIdeal
    rw [← hP'.2, ← hP.2, Ideal.under_under])
  have hd' := ArtinGaloisProofs.F8B_loc.ovDeg_under h w'
  have hk : 0 < w'.asIdeal.inertiaDeg (𝓞 K1) := ArtinGaloisProofs.F8T_tower.residueDegree_pos₄ h w'
  obtain ⟨e, he⟩ := hI.llc.2.1.2.2 K1 K2 w'
  obtain ⟨a0, ε0, r0, hL0⟩ := hI.llc.2.2.1
  have cφ : IsAlmostSphericalCuspForm φ1 := ⟨h1, hbc.1⟩
  have cφ2 : IsAlmostSphericalCuspForm φ2 := ⟨h2, hs2⟩
  have hq : (lf w').q = (lf (w'.under (𝓞 K1))).q ^ (w'.asIdeal.inertiaDeg (𝓞 K1)) := hd'.2
  obtain ⟨b, hb'⟩ := hu
  have unr2 : ∀ {ar ε r}, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w' φ2 V → V.Unr := fun hL V hV =>
    (((hI.smo K2 n φ2 hn cφ2).1 _ _ _ hL w').2.2 V b hV |>.1 hb').1
  have tor2 : Toral w' φ2 := fun ar ε r hL V hV => by
    obtain ⟨z, hz⟩ := ArtinGaloisProofs.QuadraticDescentOffP.sum_of_unr hI.llc V (unr2 hL V hV)
    exact ⟨_, hz⟩
  obtain ⟨t1, t2⟩ := hI.l3a K1 K2 h n hn φ1 φ2 h1 h2 hd.1 hd.2.1 hd.2.2 hbc w' e he
  have tor1 : IsToralAt (w'.under (𝓞 K1)) φ1 := t1.2 ⟨hI.tor K2 n φ2 w' cφ2 tor2, fun ar ε r hL V hV => by
    obtain ⟨z, hz⟩ := ArtinGaloisProofs.QuadraticDescentOffP.sum_of_unr hI.llc V (unr2 hL V hV)
    exact ⟨_, hz, fun j => ArtinGaloisProofs.QuadraticDescentOffP.char_ext hI.llc e hq hk (z j)⟩⟩
  obtain ⟨⟨V1, hV1⟩, -, hsat⟩ := (hI.smo K1 n φ1 hn cφ).1 _ _ _ hL0 (w'.under (𝓞 K1))
  obtain ⟨⟨V2, hV2⟩, -, -⟩ := (hI.smo K2 n φ2 hn cφ2).1 _ _ _ hL0 w'
  obtain ⟨U1, hU1, -⟩ := tor1 _ _ _ hL0 V1 hV1
  obtain ⟨z, hz⟩ := ArtinGaloisProofs.QuadraticDescentOffP.sum_of_unr hI.llc V2 (unr2 hL0 V2 hV2)
  obtain ⟨σ, hσ⟩ := t2 tor1 _ _ _ hL0 V1 V2 hV1 hV2 U1 _ hU1 hz
  have hlift : ∀ x, LocalCorrespondence.LF.deg x = 0 → ∃ x', LocalCorrespondence.LF.deg x' = 0 ∧ e.Im x' x := fun x hx =>
    ArtinGaloisProofs.QuadraticDescentOffP.lift_deg0 (galois_step_stable h hd.2.1) hI.llc hur e he hq hk hx
  have hV : V1.Unr := ArtinGaloisProofs.QuadraticDescentOffP.unr_of_sum hU1 fun i =>
    ArtinGaloisProofs.QuadraticDescentOffP.unr_of_res e hlift (hσ i) (ArtinGaloisProofs.QuadraticDescentOffP.uW_unramified _)
  obtain ⟨Φ, hΦ⟩ := (hI.llc.2.1.1 (lf (w'.under (𝓞 K1)))).2.2
  refine ⟨(V1.ρ Φ).charpoly.roots, (hsat V1 _ hV1).2 ⟨hV, fun Ψ hΨ => ?_⟩⟩
  have h0 : LocalCorrespondence.LF.deg (Φ⁻¹ * Ψ) = 0 := by
    simp only [LocalCorrespondence.LF.deg, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv] at *
    omega
  have e1 : V1.ρ Ψ = V1.ρ Φ := by
    rw [show Ψ = Φ * (Φ⁻¹ * Ψ) by group, map_mul, ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one hV.2 h0, mul_one]
  rw [e1]

end ArtinGaloisProofs.CyclicDescentUnramified
