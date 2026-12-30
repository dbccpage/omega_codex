import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.LocalVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RegularWeightCohomologyOccurrence
open ArtinGalois.ZCoh ArtinGaloisProofs.HeckeLevelConjugation

theorem wt_tw {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (π : AutomorphicRepresentationsGL.Cusp E (Fin N))
    (wt : (E →+* ℂ) → Fin N → ℤ) (hwt : ∀ τ, Antitone (wt τ)) (x : ℝ)
    (hi : ∀ τ, π.inf τ = Finset.univ.val.map fun j : Fin N => ((-wt τ j + j.val - ((N : ℤ) - 1) / 2 : ℤ) : ℂ) - x)
    (hodd : Odd N) : (π.twAbs (x : ℂ)).Wt wt := by
  intro τ
  refine ⟨hwt τ, ?_⟩
  rw [ArtinGaloisProofs.HarmonicModuleWeight.inf_twist_abs_ofReal, hi, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  obtain ⟨m, hm⟩ := hodd
  subst hm
  rw [show (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) by omega]
  simp only [Function.comp_apply, AutomorphicRepresentationsGL.rhoB]
  push_cast
  ring

theorem main (L : NumberFieldOddRank) [IsTotallyComplex L.K] (hA : ArtinGalois.RCt.A2i) (wt : (L.K →+* ℂ) → Fin L.N → ℤ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin L.N) L.K) V) (hwt : ArtinGalois.RCt.IsWt wt σ)
    (U : Subgroup (FiniteAdelicGL₁₂ L)) (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) (S : Set (RamanujanSelberg.Pl L.K))
    (φ : RamanujanSelberg.G L.K L.N → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (x : ℝ) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (hLev : Lev L U Uw S)
    (hi : ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (Finset.univ.val.map fun j : Fin L.N => ((-wt τ j + j.val - ((L.N : ℤ) - 1) / 2 : ℤ) : ℂ) - x))
    (hs : ∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w φ a ∧ A w = shift L w x a)
    (hf : ∀ h g, ArtinGalois.GLnCohomologyOccurrence.fin L.K L.N h ∈ U → Matrix.GeneralLinearGroup.map (RingHom.fst _ _) h = 1 → φ (g * h) = φ g) :
    ∃ i, GeneralisedEigenspace L U σ S A i ≠ ⊥ := by
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down L.K ⟨L.N, L.odd.pos, φ, hc⟩
  obtain ⟨g, hg, hLev', hKO, hback⟩ := lev_conj σ U Uw S A hLev
  apply hback
  obtain ⟨⟨hP, -⟩, -, hout, hoc, -⟩ := hLev
  have hloc : ∀ w, ∀ z ∈ Uw w, ∀ a, φ (a * RamanujanSelberg.finitePlaceEmbedding w z) = φ a := by
    intro w z hz a
    refine hf (RamanujanSelberg.finitePlaceEmbedding w z) a ((hP _).2 fun v => ?_) ?_
    · by_cases hv : v = w
      · subst hv
        exact ⟨z, hz, funext fun a => funext fun b => ((ArtinGaloisProofs.NonzeroLocalFixedVectors.jFin_entry v z a b).2.1).symm⟩
      · exact ⟨1, one_mem _, funext fun a => funext fun b =>
          (Matrix.one_apply).trans ((ArtinGaloisProofs.NonzeroLocalFixedVectors.jFin_entry w z a b).2.2 v hv).symm⟩
    · refine Units.ext (Matrix.ext fun a b => ?_)
      exact ((ArtinGaloisProofs.NonzeroLocalFixedVectors.jFin_entry w z a b).1).trans (Matrix.one_apply).symm
  choose y hy0 hyf using fun w => fix_vec π hL w (Uw w) (hoc w).1 (hloc w)
  have hy1 : ∀ w, (π.loc w).π (cw w g) (y w) ≠ 0 := fun w h => hy0 w (by
    have := congrArg ((π.loc w).π (cw w g)⁻¹) h
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this)
  choose y' hy'0 hy'f hy'e using fun w => tw_vec π w x _ (hy1 w)
  refine exists_generalizedEigenspace_ne_bot₂ L hA ArtinGalois.CuspidalCohomologyInputs.sphEx2_holds wt σ hwt (cj g U) _ S A hLev' hKO (π.twAbs (x : ℂ))
    (wt_tw π wt (by obtain ⟨l, -, e, -⟩ := hwt; exact fun τ => e ▸ l.anti τ) x (fun τ => hL.2 τ _ (hi τ)) L.odd) y' hy'0 (fun w z hz => ?_)
    (fun w hw j _ hj => ?_)
  · refine hy'f w z (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (v := w) (n := L.N) ▸ hKO w hz) ?_
    have h1 := congrArg ((π.loc w).π (cw w g)) (hyf w _ (mem_conjSubgroup_iff₁₃.1 hz))
    rw [← Module.End.mul_apply, ← map_mul] at h1
    rw [← Module.End.mul_apply, ← map_mul]
    convert h1 using 3
    group
  · obtain ⟨a, ha, hAa⟩ := hs w hw
    have hgw : cw w g = 1 := hg w hw
    obtain ⟨hsph, hsat⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds L.K L.N φ π w hL).1 a ha
    obtain ⟨-, -, hiff, hval⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds L.K L.N π w
    obtain ⟨α, hα⟩ := hiff.1 hsph
    rw [hAa, shift_esymm, ← hsat, hval α hα]
    refine hy'e w j hj _ ?_
    rw [hgw, map_one, Module.End.one_apply]
    exact ArtinGaloisProofs.FixedLocalEigenvectors.hecke_eig w (π.loc w) α hα (y w)
      (fun k hk => hyf w k ((hout w hw).symm ▸ (RamanujanSelberg.hkL L.K L.N w).1.symm ▸ hk)) j hj

end ArtinGaloisProofs.RegularWeightCohomologyOccurrence

open ArtinGalois.GLnCohomologyOccurrence in
theorem ArtinGalois.GLnCohomologyOccurrence.occurrenceSomeDegreeTotallyComplex_holds : ArtinGalois.GLnCohomologyOccurrence.OccurrenceSomeDegreeTotallyComplex := by
  unfold ArtinGalois.GLnCohomologyOccurrence.OccurrenceSomeDegreeTotallyComplex ArtinGalois.GLnCohomologyOccurrence.OccurrenceSomeDegree
  intro L _ hA _ wt V _ _ σ hwt U Uw S f x A hn hLev _ hi hs hf
  obtain ⟨n, hpos, φ, hc⟩ := f
  dsimp only at hn
  subst hn
  exact ArtinGaloisProofs.RegularWeightCohomologyOccurrence.main L hA wt σ hwt U Uw S φ hc x A hLev hi hs hf
