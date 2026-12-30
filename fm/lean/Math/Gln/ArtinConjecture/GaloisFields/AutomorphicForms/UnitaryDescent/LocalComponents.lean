import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SmoothVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St

namespace ArtinGaloisProofs.UnitaryDescentSetup

theorem good_of_iso {H : Type} [Group H] [TopologicalSpace H] {ρ ρ' : AutomorphicComparison.Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (g : ρ.Good) :
    ρ'.Good := by
  obtain ⟨e, he⟩ := h
  obtain ⟨hsm, hnt, hirr⟩ := g
  refine ⟨fun ξ => ?_, ?_, fun W hW => ?_⟩
  · have : {h | ρ'.π h ξ = ξ} = {h | ρ.π h (e.symm ξ) = e.symm ξ} := by
      ext h
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hh; apply e.injective; rw [he, e.apply_symm_apply, hh]
      · intro hh; have := congrArg e hh; rwa [he, e.apply_symm_apply] at this
    rw [this]; exact hsm _
  · obtain ⟨x, y, hxy⟩ := hnt
    exact ⟨e x, e y, fun h => hxy (e.injective h)⟩
  · rcases hirr (W.comap e.toLinearMap) (fun h ξ hξ => by
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hξ ⊢
      rw [he]; exact hW h _ hξ) with h0 | h1
    · left
      rw [eq_bot_iff]; intro x hx
      have : e.symm x ∈ W.comap e.toLinearMap := by simpa using hx
      rw [h0, Submodule.mem_bot] at this
      simpa using congrArg e this
    · right
      rw [eq_top_iff]; intro x _
      have : e.symm x ∈ W.comap e.toLinearMap := by rw [h1]; trivial
      simpa using this

section pi
variable {k : Fld} [NumberField k]

theorem cuspidal_of_spherical (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) : ArtinGalois.Fam.IsAlmostSphericalCuspForm f.φ := ⟨f.cusp, hs⟩

theorem cuspidal_of_mem_span_of_ne_zero (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 → ArtinGalois.Fam.IsAlmostSphericalCuspForm ψ :=
  fun ψ hψ h0 => (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds k f.n f.φ f.pos (cuspidal_of_spherical f hs) ψ hψ h0).1

theorem pi_sat (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (P : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hL : RamanujanSelberg.Link f.φ P) (w : RamanujanSelberg.Pl k)
    (a : Multiset ℂ) (h : ArtinGalois.AutomorphyLiftingGlobalData.SatOf w f.φ a) : (P.loc w).Sph ∧ AutomorphicTensorProduct.sat (P.loc w) = a :=
  ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd f.pos (cuspidal_of_spherical f hs) (cuspidal_of_mem_span_of_ne_zero f hs) P hL w a h

theorem pi_sph (f : RamanujanSelberg.Form k) (P : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hL : RamanujanSelberg.Link f.φ P) (w : RamanujanSelberg.Pl k)
    (h : ArtinGalois.Aut.Unr w f.φ) : (P.loc w).Sph := by
  obtain ⟨hs, ψ, hψ, h0, a, ha⟩ := h
  exact (pi_sat f hs P hL w a ⟨ψ, hψ, h0, ha⟩).1

theorem pi_sc (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (P : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hL : RamanujanSelberg.Link f.φ P) (w : RamanujanSelberg.Pl k)
    (h : ArtinGalois.Aut.IsSupercuspidalAt w f.φ) : AutomorphicRepresentationsGL.SC (P.loc w) := by
  obtain ⟨σ, hσ, hsc⟩ := h
  have e := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds f.pos hs hσ.2 P hL
  have h1 : AutomorphicRepresentationsGL.SC (ArtinGaloisProofs.SplitInversionFormula.rp σ) := ArtinGaloisProofs.SplitInversionFormula.supercuspidal_rep_of_supercuspidal f.pos hsc
  exact ⟨h1.1, good_of_iso e h1.2.1, RamanujanSelberg.CompletionIsometryTransport.sc_iso e h1.2.2⟩

end pi
end ArtinGaloisProofs.UnitaryDescentSetup
