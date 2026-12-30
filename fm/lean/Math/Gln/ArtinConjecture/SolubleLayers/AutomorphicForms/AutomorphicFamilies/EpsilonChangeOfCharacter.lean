import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.LocalProduct
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.ComplexPlace
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonSize
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.EpsilonUnramifiedFactor
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.ChangeOfAdditiveCharacter
open NumberField ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces ArtinGaloisProofs.EpsilonGammaBounds
open scoped Classical
namespace ArtinSoluble.X.Fr
namespace EpsChg
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k)

theorem localEpsilon_pair_eq (T : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {f h : RamanujanSelberg.Form k} (hf : ArtinGalois.Aut.Sph f.φ) (hh : ArtinGalois.Aut.Sph h.φ) {φ ψ η w Φ}
    (h1 : OfForm r f φ) (h2 : OfForm r h ψ) (h3 : IsTensorFamily₃ φ ψ η) (d : LocalCorrespondence.LF.deg (x := LocalCorrespondence.lf (F := k) w) Φ = -1) (s) :
    localEpsilonPair g f h w s = (η.fin w).eps ε Φ ((g.Z 1).ψl w) s := by
  unfold localEpsilonPair
  split_ifs with ex
  · exact (ex.choose_spec a ε r L φ ψ η Φ _ h1 h2 h3 d fun y => by rw [← g.hψ.1 1]; rfl).symm
  obtain ⟨δ, n, e⟩ := L7.AdditiveCharacterChange₄.exists_delta (g.Z 1)
  obtain ⟨D, hD⟩ := (T.llc.2.1.1 (LocalCorrespondence.lf w)).2.1 ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w).mulShift (algebraMap k (LocalCorrespondence.lf w).K δ))
    ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w).comp (continuous_const_mul _)) (AddChar.IsPrimitive.of_ne_one (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w) ((map_ne_zero _).2 n))
  refine (ex ⟨(η.fin w).eps ε Φ D.ψ s, fun a' ε' r' L' φ' ψ' η' Φ' χ k1 k2 k3 d' hχ => ?_⟩).elim
  obtain rfl : χ = D.ψ := AddChar.ext _ _ fun y => by rw [hχ, hD, ← g.hψ.1 1]; exact e w y
  rw [eps_indep T.llc L' L, eps_phi _ (d'.trans d.symm)]
  exact ArtinGaloisProofs.FamilyEpsilonFactor.eps_par (k3.1 w) (h3.1 w) ((ArtinGaloisProofs.LocalParameterResInd.family_iso_iff.1 (fIso_of_ofForm T.comp L hf (ofForm_r T.llc L' L k1) h1)).2.2 w)
    ((ArtinGaloisProofs.LocalParameterResInd.family_iso_iff.1 (fIso_of_ofForm T.comp L hh (ofForm_r T.llc L' L k2) h2)).2.2 w) _ _ _ _

theorem one (P : ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises) (Tw : ArtinGalois.FieldTowers.Tower2 k) (π : ArtinGalois.PW.Form k) : ∃ C : ℂ → ℂ, Continuous C ∧ (∀ s, C s ≠ 0) ∧ ∀ i,
    ∃ S : Finset (RamanujanSelberg.Pl k), (∀ v ∉ S, ∀ s, localEpsilonDesignatedMember Tw g i π v s = 1) ∧ ∀ s, ∏ v ∈ S, localEpsilonDesignatedMember Tw g i π v s = C s * ArtinGalois.AsaiFamilyMasses.eps Tw i π s := by
  obtain ⟨a, ε, r, L⟩ := P.1.llc.2.2.1
  have sph : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  obtain ⟨χ, hχ⟩ := ofForm_ex P.1.comp L sph
  obtain ⟨C, ct, ne, h⟩ := L7.eps_psi P (ArtinGaloisProofs.CentralCharacterComplexPlace.main P.1.conductorInfCharCompat₂) L Tw (g.Z 1) sph hχ
  refine ⟨fun s => C (1 / 2 + s), by fun_prop, fun _ => ne _, fun i => ?_⟩
  have ex := fam_mem P.1 i
  have m := ex.choose_spec.2.choose_spec
  obtain ⟨φ, hφ⟩ := ofForm_ex P.1.comp L (member_sph m)
  obtain ⟨η, ten⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ χ
  obtain ⟨Φ, d⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) P.1
  obtain ⟨S, off, eq⟩ := h _ _ _ φ η Φ m hφ ten d
  have e v s : localEpsilonDesignatedMember Tw g i π v s = _ := (dif_pos ex).trans (localEpsilon_pair_eq g P.1 L (member_sph m) sph hφ hχ ten (d v) _)
  exact ⟨S, fun v n s => (e v s).trans (off v n _), fun s => by rw [ArtinGalois.AsaiFamilyMasses.eps, dif_pos ex]; simp only [e, eq]⟩

end EpsChg

theorem EpsChgG_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces.EpsChgG := by
  intro _ P _ _ _ k _ _ k' L K _ _ hS T gc _ g R
  refine ⟨0, fun n _ O => ⟨0, fun _ _ => ⟨0, fun _ _ Tw _ _ M _ _ _ r _ c => ?_⟩⟩⟩
  choose C ct ne S off eq using fun a => EpsChg.one g P Tw (c.2.1 a)
  refine ⟨fun t => ∏ a, C a (ArtinGalois.AsaiFamilyMasses.line M t a), fun t => Finset.prod_ne_zero_iff.2 fun a _ => ne a _,
    continuous_finsetProd _ fun a _ => (ct a).comp (by unfold ArtinGalois.AsaiFamilyMasses.line; fun_prop), fun i => ⟨⟨Finset.univ.biUnion (S · i),
      fun w n t => Finset.prod_eq_one fun a m => off a i w (fun h => n (Finset.mem_biUnion.2 ⟨a, m, h⟩)) _⟩, fun t => ?_⟩⟩
  have sub a s : Function.mulSupport (localEpsilonDesignatedMember Tw g i (c.2.1 a) · s) ⊆ S a i := Function.mulSupport_subset_iff'.2 fun v n => off a i v n s
  rw [finprod_prod_comm _ _ fun a _ => (S a i).finite_toSet.subset (sub a _), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => (finprod_eq_prod_of_mulSupport_subset _ (sub a _)).trans (eq a i _)

end ArtinSoluble.X.Fr
