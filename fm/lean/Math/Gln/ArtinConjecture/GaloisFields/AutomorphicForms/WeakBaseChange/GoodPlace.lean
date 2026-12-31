import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.FrobeniusPowers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.PlacesAndDegrees
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.UltrafilterReindexing
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open NumberField DworkFamily.St Polynomial
open LocalCorrespondence (lf)
namespace ArtinGaloisProofs.BaseChangeSatake

theorem sat_at (hSR : ArtinGalois.TopN.SatRec) (hLE : ArtinGalois.TopN.LocExists) (hLLC : LocalCorrespondence.LLC) {p : ℕ} [Fact p.Prime]
    {k K : Fld} [NumberField k] [NumberField K] (hk : k ≤ K) {ι : Ql p ≃+* ℂ} {f : RamanujanSelberg.Form k}
    {ρ : Rep p f.n} (hbel : ArtinGalois.Aut.Belongs ι f ρ) (S : RamanujanSelberg.RealIsobaricSum K) (hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ)
    {w : RamanujanSelberg.Pl K} (hw : ∀ i, ∃ c, RamanujanSelberg.Sat w (S.f i).φ c) {P : Ideal Zb} (hP : P.IsMaximal)
    (hPw : P.under (𝓞 K) = w.asIdeal) (hp : (p : Zb) ∉ P) (hM : ArtinGalois.Aut.Matches ι S ρ P w)
    (v : RamanujanSelberg.Pl k) (hv : letI := ArtinGalois.alg hk; w.under (𝓞 k) = v) {a : Multiset ℂ} (hsat : RamanujanSelberg.Sat v f.φ a) :
    letI := ArtinGalois.alg hk; S.HasIsobaricSatakeParameters w (a.map fun z => z ^ w.asIdeal.inertiaDeg (𝓞 k)) := by
  letI := ArtinGalois.alg hk
  have hvP : P.under (𝓞 k) = v.asIdeal := by
    rw [← hv, ← under_under hk P, hPw]; rfl
  obtain ⟨a', ε, r, hL⟩ := hLLC.2.2.1
  obtain ⟨hsph, -, -, hloc⟩ := hbel
  obtain ⟨σ, hσ⟩ := hLE k f.n f.φ v f.cusp hsph
  obtain ⟨hVU, hroots⟩ := hSR k f.n f.φ v a f.cusp hsph hsat a' ε r hL (r _ _ σ)
    ⟨σ, hσ, ArtinGaloisProofs.UnipotentCharpolySatake.iso_refl _⟩
  obtain ⟨i, θ, hov, himg, hdeg, -⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model k v P hP hvP
  have hpv : (p : 𝓞 k) ∉ v.asIdeal := by
    rw [← hvP, Ideal.under, Ideal.mem_comap, map_natCast]; exact hp
  have hb := (hloc a' ε r hL v σ i hσ hov).1 hpv
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.SplitUltrafilterReindexing.frobEx K P hP
  have hdg : WeilDeligneTheory.IsDeg k P g (w.asIdeal.inertiaDeg (𝓞 k)) := isDeg_of_frob hk hg (residueCard_pow hk w hPw)
  have e1 := frob_pow hP θ himg hdeg hVU hroots hb hdg
  obtain ⟨-, -, -, -, b, hsb, hfr⟩ := hM
  have e2 := hfr g hg
  rw [e1] at e2
  have e3 := Polynomial.map_injective _ ι.symm.injective e2
  have e4 : b = a.map fun z => z ^ w.asIdeal.inertiaDeg (𝓞 k) := by
    have := congrArg Polynomial.roots e3
    rw [Polynomial.roots_multiset_prod_X_sub_C] at this
    have hm : (a.map fun z => X - C (z ^ w.asIdeal.inertiaDeg (𝓞 k))) =
        (a.map fun z => z ^ w.asIdeal.inertiaDeg (𝓞 k)).map (fun z => X - C z) := by
      rw [Multiset.map_map]; rfl
    rw [← this, hm, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← e4]
  exact sat_of_ssat_of_sph S hS hw hsb

end ArtinGaloisProofs.BaseChangeSatake
