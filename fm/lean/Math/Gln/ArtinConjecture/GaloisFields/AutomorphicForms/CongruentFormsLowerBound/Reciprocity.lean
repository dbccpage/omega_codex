import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.SplitPlaces
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData

namespace ArtinGaloisProofs.B3low

theorem place_ext₃ {K : Type} [Field K] [NumberField K] {v w : RamanujanSelberg.Pl K} (h : v.asIdeal = w.asIdeal) : v = w :=
  IsDedekindDomain.HeightOneSpectrum.ext h

section loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem self_mem_span_of_cuspForm {φ : RamanujanSelberg.G K n → ℂ} (hs : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hs, hc, Filter.Eventually.of_forall fun _ _ h => h⟩

theorem unr_of_sat {φ : RamanujanSelberg.G K n → ℂ} {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (hs : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ)
    (h : RamanujanSelberg.Sat v φ a) : ArtinGalois.Aut.Unr v φ :=
  ⟨hs, φ, self_mem_span_of_cuspForm hs hc, hc.ne, a, h⟩

theorem satOf_of_sat {φ : RamanujanSelberg.G K n → ℂ} {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (hs : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ)
    (h : RamanujanSelberg.Sat v φ a) : SatOf v φ a :=
  ⟨φ, self_mem_span_of_cuspForm hs hc, hc.ne, h⟩

end loc

theorem regAlgTw_of {K : Type} [Field K] [NumberField K] {f : RamanujanSelberg.Form K} {b : ℕ} (hn : f.n = 2 * b + 1)
    (h : UnitaryTraceFormula.RegAlg f) : UnitaryTraceFormula.RegAlgTw f ((f.n : ℤ) - 1) := by
  intro τ
  obtain ⟨l, hl, hnd, hz⟩ := h τ
  refine ⟨l, hl, hnd, fun z hz' => ?_⟩
  obtain ⟨m, hm⟩ := hz z hz'
  refine ⟨m + b, ?_⟩
  rw [hm, hn]; push_cast; ring

theorem rec_parts (h : RegularReciprocity.St.ReciprocityCompatibleEverywhere) : RegularReciprocity.St.GaloisRepExistsAlmostEverywhere ∧ RegularReciprocity.St.LocalGlobalFull ∧ RegularReciprocity.St.LocalGlobalFullAtP ∧ RegularReciprocity.St.LocalComponentsWellDefined :=
  ⟨h.1.1.2.1.2.2.1, h.2.2.1, h.1.2.1, h.1.1.2.2.2.1.2.2.2.2⟩

theorem belongs_of {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ)
    (hLG : RegularReciprocity.St.LocalGlobalFull) (hLGP : RegularReciprocity.St.LocalGlobalFullAtP) (f : RamanujanSelberg.Form F) (hsph : ArtinGalois.Aut.Sph f.φ)
    (hra : UnitaryTraceFormula.RegAlgTw f ((f.n : ℤ) - 1)) (ρ : Rep p f.n) (hrep : IsRep F ρ) (hss : RegularReciprocity.St.IsSemisimpleOver F ρ)
    (hatt : RegularReciprocity.St.AttachedAlmostEverywhere ι f.φ ((f.n : ℤ) - 1) ρ) : ArtinGalois.Aut.Belongs ι f ρ := by
  have hs : ((1 : ℂ) - (f.n : ℂ) + (((f.n : ℤ) - 1 : ℤ) : ℂ)) / 2 = 0 := by push_cast; ring
  refine ⟨hsph, hrep, hss, fun a ε rc hL v σ i hloc hov => ⟨fun hpv => ?_, fun hpv => ?_⟩⟩
  · have := hLG p F ι f ((f.n : ℤ) - 1) (Or.inr inferInstance) hra hsph ρ hrep hss hatt a ε rc hL v σ i hloc.2 hov hpv
    rwa [hs] at this
  · have := hLGP p F ι f ((f.n : ℤ) - 1) (Or.inr inferInstance) hra hsph ρ hrep hss hatt a ε rc hL v σ i hloc.2 hov hpv
    rwa [hs] at this

end ArtinGaloisProofs.B3low
