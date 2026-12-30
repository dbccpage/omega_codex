import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.AssociatedFormParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CuspidalOrIsobaric
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.WeightConventionPairing
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} {D : Datum B}


theorem same {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ} (hn : 0 < n) (π π' : AutomorphicRepresentationsGL.Cusp E (Fin n))
    (h : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (π.loc v) = AutomorphicTensorProduct.sat (π'.loc v)) : π = π' := by
  have := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds CyclicBaseChange.Top.inn E {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π' hn} (h.mono fun v hv => by simpa [AutomorphicTensorProduct.satI] using hv)
  have e := Multiset.singleton_inj.1 this
  have e' := congrArg Subtype.val e
  exact eq_of_heq (Sigma.mk.inj e').2

theorem par_eq (lam : RegularWeightTuple D) (π : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) (hN : 0 < D.N) (hu : π.Unitary) (hW : π.Wt (coefficientHighestWeight lam))
    (w : InfinitePlace D.K) (hw : w.IsComplex) (τ : D.F →+* DworkFamily.St.Ql B.p) :
    (D.Above (pe w.embedding) τ → π.parC ⟨w, hw⟩ = parOf lam τ) ∧
    (D.Above (pe (ComplexEmbedding.conjugate w.embedding)) τ →
      π.parC ⟨w, hw⟩ = (parOf lam τ).map fun x => (-x.1, x.2)) := by
  have hb : ∀ x ∈ π.parC ⟨w, hw⟩, |x.2.re| < 1 / 2 :=
    (RankinSelbergTheory.H.MS_holds D.K D.N π hN hu).2 ⟨w, hw⟩ _ ((((LocalHarmonicAnalysis.locAll.2.1 D.K D.N π).2 ⟨w, hw⟩).1 _).2 rfl)
  have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun h =>
    (InfinitePlace.isComplex_iff.1 hw) (ComplexEmbedding.isReal_iff.2 h)
  have hr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hw
  have m1 : InfinitePlace.mk w.embedding = w := InfinitePlace.mk_embedding w
  have m2 : InfinitePlace.mk (ComplexEmbedding.conjugate w.embedding) = w := by
    rw [InfinitePlace.mk_conjugate_eq]; exact m1
  have i1 : π.inf w.embedding = AutomorphicRepresentationsGL.pz (π.parC ⟨w, hw⟩) := by
    unfold AutomorphicRepresentationsGL.Cusp.inf
    rw [dif_neg (by rw [m1]; exact hr), if_pos (by rw [m1])]
    simp only [m1]
  have i2 : π.inf (ComplexEmbedding.conjugate w.embedding) = AutomorphicRepresentationsGL.antiholomorphicExponents (π.parC ⟨w, hw⟩) := by
    unfold AutomorphicRepresentationsGL.Cusp.inf
    rw [dif_neg (by rw [m2]; exact hr), if_neg (by rw [m2]; exact hne)]
    simp only [m2]
  have pu : ∀ e : D.K →+* ℂ, (embeddingEquivFactor D e).Up → (embeddingEquivFactor D e).tau = τ →
      π.inf e = Finset.univ.val.map fun i => (lam.a τ i : ℂ) := by
    intro e hu ht
    rw [(hW e).2]
    simp only [coefficientHighestWeight, hwt, if_pos hu, ht, RegularWeightTuple.a, AutomorphicRepresentationsGL.rhoB]
    conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have hp : (D.N : ℤ) = 2 * B.b + 1 := by exact_mod_cast (show D.N = 2 * B.b + 1 from B.hp)
    have hi : ((Fin.rev i).val : ℤ) = (D.N : ℤ) - 1 - i.val := by
      have := i.isLt
      rw [Fin.val_rev]; omega
    simp only [Function.comp_apply, Fin.revPerm_apply]
    have hpC : (D.N : ℂ) = 2 * B.b + 1 := by exact_mod_cast hp
    rw [show ((Fin.rev i).val : ℤ) = 2 * (B.b : ℤ) - i.val from by omega]
    push_cast
    rw [hpC]
    ring
  have pd : ∀ e : D.K →+* ℂ, ¬ (embeddingEquivFactor D e).Up → (embeddingEquivFactor D e).tau = τ →
      π.inf e = Finset.univ.val.map fun i => -(lam.a τ i : ℂ) := by
    intro e hu ht
    rw [(hW e).2]
    simp only [coefficientHighestWeight, hwt, if_neg hu, ht, RegularWeightTuple.a, AutomorphicRepresentationsGL.rhoB]
    refine Multiset.map_congr rfl fun i _ => ?_
    have hpC : (D.N : ℂ) = 2 * B.b + 1 := by exact_mod_cast (show D.N = 2 * B.b + 1 from B.hp)
    push_cast
    rw [hpC]
    ring
  constructor
  · intro h
    obtain ⟨hu', ht⟩ := up_of_above h
    rw [pair (lam.a τ) hb (i1.symm.trans (pu _ hu' ht))
      (i2.symm.trans (pd _ (not_up_conjugate_of_up _ hu') ((tau_conj _).trans ht)))]
    rfl
  · intro h
    obtain ⟨hu', ht⟩ := up_of_above h
    have hd : ¬ (embeddingEquivFactor D w.embedding).Up := by
      have := not_up_conjugate_of_up _ hu'
      rwa [ComplexEmbedding.conjugate, star_star] at this
    rw [pair (fun i => -lam.a τ i) hb ((i1.symm.trans (pd _ hd ((tau_conj _).symm.trans ht))).trans (by simp))
      ((i2.symm.trans (pu _ hu' ht)).trans (by simp))]
    simp [parOf, Function.comp_def, mul_neg]

theorem hasWt_of (lam : RegularWeightTuple D) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (hs : ArtinGalois.Aut.Sph f.φ) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
    (hA : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w f.φ (A w)) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) (hW : Pi.Wt (coefficientHighestWeight lam))
    (hPi : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (Pi.loc v) = A v) : HasWt lam (hn ▸ f.φ) := by
  have hN : 0 < D.N := by show 0 < B.p; exact B.fp.out.pos
  obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down D.K f
  obtain ⟨n, pos, φ, cuspCondition₂⟩ := f
  change n = D.N at hn
  subst hn
  dsimp only at *
  have e : Pi = π := same hN _ _ ((hPi.and hA).mono fun v h => h.1.trans
    ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K D.N φ π v hl).1 _ h.2).2.symm)
  subst e
  intro w hw τ
  obtain ⟨h1, h2⟩ := par_eq lam Pi hN hu hW w hw τ
  exact ⟨fun h => h1 h ▸ complexParameter_of_linked hs Pi hN hu hl w hw, fun h => h2 h ▸ complexParameter_of_linked hs Pi hN hu hl w hw⟩
end ArtinGaloisProofs.WeightConventionPairing
