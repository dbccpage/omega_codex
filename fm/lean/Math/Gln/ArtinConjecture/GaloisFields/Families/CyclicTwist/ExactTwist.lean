import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.PointStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.TwistInvariantSatake
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.RestrictionOfSums
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.InertiaFromWeil
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TwistExactness
open ArtinGalois.Fam
open DworkFamily.St (Fld Gal AbsGaloisRat Qb Zb Ine IsFrob)
open LocalCorrespondence (lf WD)

theorem rho_one {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (h : V.inv = ⊤) {u : x.W} (hu : LocalCorrespondence.LF.deg u = 0) :
    V.ρ u = 1 := by
  refine sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun i => ?_)
  have hm : (Pi.single i 1 : Fin n → ℂ) ∈ V.inv := h ▸ Submodule.mem_top
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hm
  rw [Matrix.zero_mulVec]
  exact hm u hu

theorem tw_exact (hI : AutomorphicInputs) {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) {φ φ' : RamanujanSelberg.G K n → ℂ} {η : Gal K →* ℂˣ}
    (hop : IsOpen (η.ker : Set (Gal K))) (hc : IsAlmostSphericalCuspForm φ) (hc' : IsAlmostSphericalCuspForm φ') (ht : Tw η φ φ') {w : RamanujanSelberg.Pl K} {P : Ideal Zb}
    {f : Gal K} {a a' : Multiset ℂ} (hP : Lies P w) (hf : IsFrob K P f) (ha : SatAt w φ a) (ha' : SatAt w φ' a') :
    a' = a.map (· * (η f⁻¹ : ℂ)) := by
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hI.smo K n φ hn hc).1 ar ε r hL w
  obtain ⟨-, -, hsat'⟩ := (hI.smo K n φ' hn hc').1 ar ε r hL w
  obtain ⟨V', hV', -, hρ⟩ := ((hI.tw K n φ hc).2.2.2.1 η φ' hop hc' ht).2 ar ε r hL w V hV
  obtain ⟨hu, hr⟩ := (hsat V a hV).1 ha
  obtain ⟨hu', hr'⟩ := (hsat' V' a' hV').1 ha'
  obtain ⟨i₀, hi₀, -, hlift⟩ := ArtinGaloisProofs.InertiaWeilLift.loc_lift P hP.1 w hP.2.symm
  have hin : ∀ h : Gal K, h.1 ∈ Ine P → η h = 1 := by
    intro h hh
    obtain ⟨u, hud, hui⟩ := hlift h.1 ⟨hh, h.2⟩
    have e := hρ i₀ u h hi₀ hui
    rw [rho_one V hu.2 hud, rho_one V' hu'.2 hud] at e
    have e' := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
    exact Units.ext (by simpa using e'.symm)
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.F8T_tower.exists_frob hL.1 (lf w)
  obtain ⟨i, g, hi, hg, hgf⟩ := ArtinGaloisProofs.F8T_tower.frob_img hP hf hΦ
  have h1 := hr Φ hΦ
  have h2 := hr' Φ hΦ
  rw [hρ i Φ g hi hg, ArtinGaloisProofs.F8T_tower.roots_smul _ (η g).ne_zero, h1] at h2
  have e : η g = η f⁻¹ := by
    rw [map_inv, eq_inv_iff_mul_eq_one, ← map_mul]
    exact hin (g * f) hgf
  rw [e] at h2
  exact h2.symm

end ArtinGaloisProofs.TwistExactness

theorem ArtinGalois.Fam.TwistedPointSystem.twExact_holds : ArtinGalois.Fam.TwistedPointSystem.TwExact := by
  unfold ArtinGalois.Fam.TwistedPointSystem.TwExact
  intro hI K _ n φ φ' η hn hop hc hc' ht w P f a a' hP hf ha ha'
  exact ArtinGaloisProofs.TwistExactness.tw_exact hI hn hop hc hc' ht hP hf ha ha'
