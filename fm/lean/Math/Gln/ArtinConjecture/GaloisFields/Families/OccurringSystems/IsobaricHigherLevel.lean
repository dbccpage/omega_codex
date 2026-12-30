import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.ParameterUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.FiniteOrderExponents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IsobaricFromComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem evF_of_hecke_eigenvalues {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
    (hS : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ)
    (hN : 0 < D.N) (hsat : ∀ w : PlaceOutsideLevel D n, RamanujanSelberg.Sat w.1 φ (A w.1))
    (hev : ∀ (w : PlaceOutsideLevel D n) (j : ℕ), 0 < j → j ≤ D.N → f (T D c n w j) = B.iC.symm (ArtinGalois.CohomologicalHeckeSystems.ev D w.1 j (A w.1))) :
    EvF n χ φ f := by
  refine ⟨hS, fun w i a hi hiN ha => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := ha
  rw [hev w i hi hiN, satake_eq_of_mem_span ⟨D.N, hN, φ, hc⟩ hs h1 h2 h3 (hsat w)]
  rfl

theorem exists_form (S : RamanujanSelberg.RealIsobaricSum D.K) (hr : S.r = 1) (hrk : S.rank = D.N) (hs : ∀ j, ArtinGalois.Aut.Sph (S.f j).φ)
    (hx : ∀ j, S.x j = 0) : ∃ φ : RamanujanSelberg.G D.K D.N → ℂ, 0 < D.N ∧ RamanujanSelberg.IsCuspForm φ ∧ ArtinGalois.Aut.Sph φ ∧
      ∀ w a, S.HasIsobaricSatakeParameters w a → RamanujanSelberg.Sat w φ a := by
  let i : Fin S.r := ⟨0, by omega⟩
  have hn : (S.f i).n = D.N := by
    rw [← hrk]
    show (S.f i).n = ∑ j, (S.f j).n
    refine (Finset.sum_eq_single (s := Finset.univ) (f := fun j => (S.f j).n) i (fun j _ hj => absurd (Fin.ext ?_) hj)
      (fun h => absurd (Finset.mem_univ _) h)).symm
    have := j.2; show j.val = 0; omega
  have key : ∀ (g : RamanujanSelberg.Form D.K), g.n = D.N → ArtinGalois.Aut.Sph g.φ → (∀ w a, S.HasIsobaricSatakeParameters w a → RamanujanSelberg.Sat w g.φ a) →
      ∃ φ : RamanujanSelberg.G D.K D.N → ℂ, 0 < D.N ∧ RamanujanSelberg.IsCuspForm φ ∧ ArtinGalois.Aut.Sph φ ∧ ∀ w a, S.HasIsobaricSatakeParameters w a → RamanujanSelberg.Sat w φ a := by
    rintro ⟨m, hm, φ, hc⟩ e h1 h2
    dsimp only at e
    subst e
    exact ⟨φ, hm, hc, h1, h2⟩
  exact key (S.f i) hn (hs i) fun w a h => sat_member S hr h i (hx i)

theorem isobaric_higherLevel_of_inputs (hOcc : OccursInAlgebraicCohomology) (hAlg : AlgCenInV) (hF : SpecializedCohomologyLowDegrees) (hL : ∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) :
    ComplexIsobaricProperty := by
  intro B D c W0 C hOK hC n χ f hLev hμ hS hO
  have hm := m_eq_zero χ hμ
  obtain ⟨wt, V, iA, iM, σ, U, Uw, S, A, hwt, hlev, hSiff, hA, hGE, hev⟩ := hOcc B D c W0 C hOK hC n χ f hLev hμ hm hS hO
  obtain ⟨Sb, hSb⟩ := hL B D wt σ hwt U Uw S A D.β hlev (fun w hw => (hA w hw).1) hGE
  have hfin : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, w ∉ S := hlev.2.1.compl_mem_cofinite
  have hout : ∀ w : RamanujanSelberg.Pl D.K, w ∉ S → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun w hw h => hw ((hSiff w).2 h)
  refine ⟨Sb, hSb.1, hAlg B D wt σ hwt U Uw S A D.β Sb hlev hGE hSb, ?_, fun hr => ?_⟩
  · refine hfin.mono fun w hw => ⟨A w, hSb.2.2 w hw, fun j hj hjN => ?_⟩
    show f ((prT D c n) (heckeOperatorFamily w j)) = _
    rw [show (prT D c n) (heckeOperatorFamily w j) = T D c n ⟨w, hout w hw⟩ j from dif_pos (hout w hw)]
    exact hev ⟨w, hout w hw⟩ j hj hjN
  · obtain ⟨w0, hw0⟩ := hfin.exists
    have hx : ∀ j, Sb.x j = 0 := fun j => exp_eq_zero Sb hr (hSb.2.2 w0 hw0) (hA w0 hw0).2 j
    obtain ⟨φ, hN, hc, hs, hsat⟩ := exists_form Sb hr hSb.1 hSb.2.1 hx
    have hE : EvF n χ φ f := evF_of_hecke_eigenvalues f A hS hc hs hN
      (fun w => hsat _ _ (hSb.2.2 w.1 fun h => w.2 ((hSiff w.1).1 h))) hev
    refine ⟨φ, ?_, hs, hE⟩
    by_contra hno
    exact dimH2_ne_zero_of_occ C n f D.β hO
      ((hF B D c W0 C hOK.2 hOK.1 hC n χ f φ hμ hm hLev hc hs hE).2 hno D.β le_rfl)

end ArtinGaloisProofs.IsobaricFromComparison

theorem ArtinGalois.Fam.isobaric_higherLevel_holds : ArtinGalois.Fam.IsobaricReduction := by
  unfold ArtinGalois.Fam.IsobaricReduction
  exact ArtinGaloisProofs.IsobaricFromComparison.isobaric_higherLevel_of_inputs
