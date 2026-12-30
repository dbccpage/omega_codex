import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWeilDeligneSum
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def rp0 {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) : Rp (GLv (Fin n) v) := ⟨σ.V, σ.π⟩

theorem stab_open {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ))
    (hTe : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) (y0 : σ.V) :
    IsOpen {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g} := by
  let S : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
    { carrier := {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  let Sb : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
    { carrier := {k | σ.π k y0 = y0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc σ.π a⁻¹ y0 = σ.π a⁻¹ (σ.π a y0) := by rw [ha]
          _ = y0 := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hle : Sb ≤ S := fun k hk g => by
    have e1 : σ.π k y0 = y0 := hk
    show T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g
    rw [← hTe, e1]
  exact Subgroup.isOpen_mono (H₂ := S) hle (σ.smooth y0)

theorem component_iso_local_of_linked (hn : 0 < n) {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ)
    (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (hL : RamanujanSelberg.Link φ π) : AutomorphicRepresentationsGL.IsIsomorphicRep (rp0 σ) (π.loc v) := by
  obtain ⟨hf, T, hT0, hTe, hTc⟩ := h
  obtain ⟨y0, hy0⟩ : ∃ y0, T y0 ≠ 0 := by
    by_contra c; push Not at c; exact hT0 (LinearMap.ext c)
  obtain ⟨hc, hs⟩ := hTc y0 hy0
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp F (Fin n), π'.Unitary ∧ RamanujanSelberg.Link (T y0) π' := RamanujanSelberg.down F ⟨n, hn, T y0, hc⟩
  obtain ⟨y, hy, hA⟩ := hL'.1 v (stab_open σ T hTe y0)
  obtain ⟨e, he⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π (π'.loc v).π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) (RamanujanSelberg.satakeLocalComponentProperties_holds F n π' v).1.2 y0 y hy
    fun ι _ c g hz => hA ι c g fun x => by
      have := congrArg (fun z => T z x) hz
      simpa [map_sum, Finset.sum_apply, hTe] using this
  have hsat : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hf, hs] with u ha h1
    obtain ⟨a, ha⟩ := ha
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n (T y0) π' u hL').1 a (h1 a ha)).2,
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π u hL).1 a ha).2]
  exact RegularReciprocity.WeilDeligneComparison₂.repIso_trans ⟨e, he⟩ (RamanujanSelberg.strongMultiplicityOneSatake_holds F n π' π hn hsat v).1

theorem sph_of_unr (hn : 0 < n) {w : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hu : ArtinGalois.Aut.Unr w φ)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hσ : ArtinGalois.Aut.Loc w φ σ) : (rp0 σ).Sph := by
  obtain ⟨hs, ψ, hψ, hψ0, a, ha⟩ := hu
  have hcψ : RamanujanSelberg.IsCuspForm ψ := (ArtinGaloisProofs.F8B_cen.cen_main hc hs hψ hψ0).1.1
  obtain ⟨π, -, hL⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin n), π.Unitary ∧ RamanujanSelberg.Link φ π := RamanujanSelberg.down F ⟨n, hn, φ, hc⟩
  obtain ⟨π', -, hL'⟩ : ∃ π' : AutomorphicRepresentationsGL.Cusp F (Fin n), π'.Unitary ∧ RamanujanSelberg.Link ψ π' := RamanujanSelberg.down F ⟨n, hn, ψ, hcψ⟩
  have d' := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π' w hL').1 a ha
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [hs, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_span hψ] with u hb h2
    obtain ⟨b, hb⟩ := hb
    exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π u hL).1 b hb).2.trans
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π' u hL').1 b (h2 b hb)).2.symm
  obtain ⟨y, hy0, hy⟩ : (π.loc w).Sph := (RamanujanSelberg.strongMultiplicityOneSatake_holds F n π π' hn hsat w).2.1.2 d'.1
  obtain ⟨e, he⟩ := component_iso_local_of_linked hn hσ π hL
  refine ⟨e.symm y, by simpa using hy0, fun k hk => e.injective ?_⟩
  rw [he, e.apply_symm_apply, hy k hk]

theorem unr_of_sph {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {v : RamanujanSelberg.Pl F}
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (hs : (rp0 σ).Sph) : (r _ n σ).Unr := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (LocalCorrespondence.lf v)
  have h1 := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL _ M).2.2 n σ
  have pU := WeilDeligneDictionary.Fin1.pUnr (LocalCorrespondence.lf v) M n (r _ n σ)
  have good : (AutomorphicRepresentationsGL.Ld.pull M.c (rp0 σ)).Good := by
    refine ⟨fun y => ?_, ?_⟩
    · exact (σ.smooth y).preimage M.tp.gcont
    · obtain ⟨hne, hW⟩ := RegularReciprocity.WeilDeligneComparison₂.irred_of σ
      refine ⟨hne, fun W hW' => hW W fun g u hu => ?_⟩
      obtain ⟨g', rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
      exact hW' g' u hu
  have sph : (AutomorphicRepresentationsGL.Ld.pull M.c (rp0 σ)).Sph := by
    obtain ⟨y, hy0, hy⟩ := hs
    exact ⟨y, hy0, fun k hk => hy _ (M.tp.map_mem_integralGL_iff₃.2 hk)⟩
  have cas := AutomorphicRepresentationsGL.LocalGLRepresentationTheorems.cas (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) M.pt (Fin n) (AutomorphicRepresentationsGL.Ld.pull M.c (rp0 σ)) good
  refine pU.1.2 ?_
  rw [h1]
  exact cas.1 sph

end ArtinGaloisProofs.UnramifiedWeilDeligneSum
