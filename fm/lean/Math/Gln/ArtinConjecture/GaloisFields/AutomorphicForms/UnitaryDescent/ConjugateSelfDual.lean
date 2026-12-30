import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.LocalComponents
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistPoleCount
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St

namespace ArtinGaloisProofs.UnitaryDescentSetup

theorem icc_eq (b : ℕ) : (Finset.univ : Finset (Fin (2 * b + 1))).val.map (fun i => (i.val : ℤ) - b) =
    (Finset.Icc (-(b : ℤ)) b).val := by
  rw [Multiset.Nodup.ext]
  · intro x
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩; have := i.isLt; omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(x + b).toNat, by omega⟩, ?_⟩
      simp only; omega
  · refine Multiset.Nodup.map (fun i j h => ?_) Finset.univ.nodup
    exact Fin.ext (by omega)
  · exact (Finset.Icc _ _).nodup

section wt
variable {k : Fld} [NumberField k] [IsCMField k]

theorem pi_wt (hSI : ArtinGalois.AutomorphyLiftingGlobalData.StepInf) (f : RamanujanSelberg.Form k) (b κ : ℕ) (hn : f.n = 2 * b + 1)
    (polarization_condition : ArtinGalois.Aut.Polarised f) (hst : ArtinGalois.Aut.Step (κ : ℤ) f) (P : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hL : RamanujanSelberg.Link f.φ P)
    (τ : k →+* ℂ) : P.inf τ = (ArtinGalois.Data.stepWeights b κ).map (fun a : ℤ => (a : ℂ)) := by
  obtain ⟨l, hl, -⟩ := polarization_condition.2.1 τ
  rw [hL.2 τ l hl]
  exact (hSI k f b κ hn polarization_condition.1).2 hst τ l hl

end wt

section ConjugatePlace₂
variable {k : Fld} [NumberField k] [IsCMField k]

theorem isConjugatePlace_complexConj (v : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace v (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv v) := by
  intro x y hxy
  have e : RingOfIntegers.mapRingEquiv (IsCMField.complexConj k).toRingEquiv y = x := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.mapRingEquiv_apply, hxy]
    simp [IsCMField.complexConj_apply_apply]
  simp only [AutomorphicRepresentationsGL.plE, IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv]
  show x ∈ v.asIdeal ↔ RingOfIntegers.mapRingEquiv (IsCMField.complexConj k).toRingEquiv y ∈ v.asIdeal
  rw [e]

theorem conjSelfDual_of_polarised (f : RamanujanSelberg.Form k) (polarization_condition : ArtinGalois.Aut.Polarised f) (P : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (hU : P.Unitary)
    (hL : RamanujanSelberg.Link f.φ P) : UnitaryBaseChange.IsConjugateSelfDual₂ P := by
  have hs := polarization_condition.1
  have hsat : ∀ v a, RamanujanSelberg.Sat v f.φ a → (P.loc v).Sph ∧ AutomorphicTensorProduct.sat (P.loc v) = a := fun v a h =>
    pi_sat f hs P hL v a ⟨f.φ, Submodule.subset_span ⟨hs, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩,
      f.cusp.ne, h⟩
  have key : ∀ᶠ v in Filter.cofinite, RamanujanSelberg.satR (P.cj (IsCMField.complexConj k).toRingEquiv)
      (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv v) =
      RamanujanSelberg.satR P.dual (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv v) := by
    filter_upwards [polarization_condition.2.2] with v hv
    obtain ⟨a, ha, hc⟩ := hv
    obtain ⟨s1, e1⟩ := hsat v a ha
    obtain ⟨s2, e2⟩ := hsat _ _ (hc _ (isConjugatePlace_complexConj v))
    have c1 := BaseChangeAndInduction.TwistActionPoleCount.satake_conj_loc BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds (IsCMField.complexConj k).toRingEquiv P f.pos hU v s1
    have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds P f.pos hU _ s2).2
    show AutomorphicTensorProduct.sat _ = AutomorphicTensorProduct.sat _
    rw [c1, d1, e2, e1, Multiset.map_map]
    simp
  have key2 : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR (P.cj (IsCMField.complexConj k).toRingEquiv) u = RamanujanSelberg.satR P.dual u := by
    have := (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv).symm.injective.tendsto_cofinite.eventually key
    simpa using this
  exact BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ k f.n _ _ (Filter.Eventually.of_forall fun v => (RamanujanSelberg.strongMultiplicityOneSatake_holds k f.n _ _ f.pos key2 v).1)

end ConjugatePlace₂
end ArtinGaloisProofs.UnitaryDescentSetup
