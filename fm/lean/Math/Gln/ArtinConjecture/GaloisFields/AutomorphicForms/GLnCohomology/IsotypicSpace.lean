import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IsotypicSpace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.StabiliserAlgebra
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Wigner
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Weight
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.Existence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.IsotypicSpace
open ArtinGalois.ZCoh

theorem cast_gen (L : NumberFieldOddRank) (P : ∀ m : ℕ, (RamanujanSelberg.G L.K m → ℂ) → Prop) :
    ∀ (m : ℕ) (h : m = L.N) (φ : RamanujanSelberg.G L.K m → ℂ), P m φ → P L.N (h ▸ φ) := by
  intro m h φ hφ
  subst h
  exact hφ

theorem loc_emb (L : NumberFieldOddRank) (w : RamanujanSelberg.Pl L.K) (g : GL (Fin L.N) (w.adicCompletion L.K)) :
    ∃ t : FiniteAdelicGL₁₂ L, comp L t w = g.val ∧ ∀ w', w' ≠ w → comp L t w' = 1 := by
  refine ⟨ArithmeticGroupCohomology.localToAdelicGL w g, ?_, fun w' h => ?_⟩
  · funext a b
    show (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w g)).val a b = _
    rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc]
  · funext a b
    show (ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w g)).val a b = _
    rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc_ne h]
    rfl

theorem fix_fd (hIn : ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath) (L : NumberFieldOddRank) (U : Subgroup (FiniteAdelicGL₁₂ L))
    (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) (S : Set (RamanujanSelberg.Pl L.K))
    (f : RamanujanSelberg.Form L.K) (hn : f.n = L.N) (σw : ∀ w : RamanujanSelberg.Pl L.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N) (hLev : Lev L U Uw S)
    (hSph : ArtinGalois.Aut.Sph f.φ) (hloc : ∀ w, ArtinGalois.Aut.Loc w (hn ▸ f.φ) (σw w)) (w : RamanujanSelberg.Pl L.K) :
    FiniteDimensional ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)) :=
  (hIn.2 L.K L.N (hn ▸ f.φ) Uw σw (cast_gen L (fun _ φ => RamanujanSelberg.IsCuspForm φ) f.n hn f.φ f.cusp)
    (cast_gen L (fun _ φ => ArtinGalois.Aut.Sph φ) f.n hn f.φ hSph) hloc
    (fun w => (hLev.2.2.2.1 w).1) hLev.1.2).2 w

theorem regAlgConjugateOver_of_heckeOperatorExists (L : NumberFieldOddRank) [IsTotallyComplex L.K] (hC : Core2L L) (hSL : SphLineL L) (hLI : ArtinGalois.CuspidalOccurrence.LocIrr)
    (hLE : LocExL L) (hBu : ArtinGalois.CuspidalOccurrence.BurnsideSubalgebraEqTop) (hHE : HeckeOperatorExists L) (hIn : ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath) : UntwistedCohomologyOver L := by
  intro wt V _ _ σ hσ U Uw S f A hn hLev hSph hReg hSat hocc
  have hS : S.Finite := hLev.2.1
  obtain ⟨hlow, hiso⟩ := hC hIn wt σ hσ U Uw S f A hn hS hLev hSph
    ⟨f, hSph, Eventually.of_forall (fun _ _ h => h), hReg⟩ hSat hocc
  refine ⟨hlow, ?_, ?_⟩
  · rintro d ⟨σw, hloc, rfl⟩
    obtain ⟨e, -⟩ := hiso σw hloc
    haveI := fun w => fix_fd hIn L U Uw S f hn σw hLev hSph hloc w
    rw [e.finrank_eq, ArtinGaloisProofs.p2.finrank_tens, finprod_eq_prod_of_mulSupport_subset (s := hS.toFinset)]
    · exact Finset.prod_coe_sort hS.toFinset (fun w => Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)))
    · intro w hw
      rw [Set.Finite.coe_toFinset]
      by_contra hwS
      apply hw
      show Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)) = 1
      rw [hLev.2.2.1 w hwS]
      exact hSL f hn w (A w) (σw w) hSph (hSat w hwS) (hloc w)
  · intro W hW hstab
    choose σw hloc using hLE f hn hSph
    obtain ⟨e, he⟩ := hiso σw hloc
    haveI := fun w => fix_fd hIn L U Uw S f hn σw hLev hSph hloc w
    let X : Submodule ℂ (⨂[ℂ] w : hS.toFinset, ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)) :=
      (W.comap (GeneralisedEigenspace L U σ S A (β L)).subtype).map e.toLinearMap
    have hHk : ∀ (i : hS.toFinset) tw Tw, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw i) (Uw i) tw Tw → Tw ∈ ArtinGaloisProofs.p2.stabAlg X i := by
      intro i tw Tw hT y hy
      obtain ⟨g, hg, rfl⟩ := hy
      obtain ⟨t, ht1, ht2⟩ := loc_emb L i.1 tw
      obtain ⟨φ, hφ⟩ := hHE σ U Uw S hLev t
      have hTS : HkS L U σ S (β L) (CohomologyEndomorphism₃ L U σ φ (β L)) :=
        ⟨t, φ, fun w hw => ht2 w (by rintro rfl; exact hw (hS.mem_toFinset.1 i.2)), hφ, rfl⟩
      have h1 := he i t tw φ Tw ht2 ht1 hφ hT (e g)
      rw [LinearEquiv.symm_apply_apply] at h1
      refine ⟨e.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i Tw) (e g)), ?_, by simp⟩
      show (GeneralisedEigenspace L U σ S A (β L)).subtype (e.symm _) ∈ W
      rw [Submodule.subtype_apply, ← h1]
      exact hstab _ hTS _ hg
    have hall : ∀ (i : hS.toFinset) (T : Module.End ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σw i) (Uw i))),
        T ∈ ArtinGaloisProofs.p2.stabAlg X i := by
      intro i T
      have hirr : ∀ Wi : Submodule ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σw i) (Uw i)),
          (∀ a ∈ ArtinGaloisProofs.p2.stabAlg X i, ∀ y ∈ Wi, a y ∈ Wi) → Wi = ⊥ ∨ Wi = ⊤ :=
        fun Wi hWi => hLI _ _ (σw i) (Uw i) (hLev.2.2.2.1 i).1 (hLev.2.2.2.1 i).2 Wi
          (fun t Tw hT y hy => hWi Tw (hHk i t Tw hT) y hy)
      rw [hBu _ (ArtinGaloisProofs.p2.stabAlg X i) hirr]
      trivial
    rcases ArtinGaloisProofs.p2.tens_irr X (fun i T => hall i T) with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have hxG := hW hx
      have hm : e ⟨x, hxG⟩ ∈ X := ⟨⟨x, hxG⟩, hx, rfl⟩
      rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
      rw [Submodule.mem_bot]
      exact congrArg Subtype.val hm
    · right
      refine le_antisymm hW fun x hx => ?_
      have hm : e ⟨x, hx⟩ ∈ X := h ▸ Submodule.mem_top
      obtain ⟨y, hy, hye⟩ := hm
      have hyx : (y : HcV L U σ (β L)) = x := congrArg Subtype.val (e.injective hye)
      rw [← hyx]
      exact hy

end ArtinGaloisProofs.IsotypicSpace

theorem ArtinGalois.ZCoh.isotypicSpaceOfSphericalLine_holds : ArtinGalois.ZCoh.IsotypicSpaceOfSphericalLine := by
  intro hC hSL hLE hHE hLI hBu L _ hA hFr hPD hL1
  exact ArtinGaloisProofs.IsotypicSpace.regAlgConjugateOver_of_heckeOperatorExists L (hC L) (hSL L) hLI (hLE L) hBu (hHE L)
    ⟨⟨⟨hA, hFr, hPD, hL1, ArtinGalois.ArchimedeanStandardDatum.gNEx_holds, ArtinGalois.ArchimedeanStandardDatum.cohN_holds, ArtinGalois.ArchimedeanStandardDatum.archN_holds, ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds,
      ArtinGalois.ArchimedeanStandardDatum.psiN_holds⟩, ArtinGalois.RCt.hWD_holds, ArtinGalois.ArchimedeanStandardDatum.cuspN_holds, ArtinGalois.ArchimedeanStandardDatum.vecN_holds, ArtinGalois.ArchimedeanStandardDatum.wtN_holds,
      ArtinGalois.CuspidalCohomologyInputs.sphEx2_holds⟩, ArtinGalois.CuspidalCohomologyInputs.flathOpenLevel_holds⟩
