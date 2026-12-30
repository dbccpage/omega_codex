import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.SplitStrongMultiplicityOne₂
open CharactersWithLocalConditions (Fld Qb Gal)

theorem real_sub (k : Fld) [NumberField k] [IsCMField k] : ∃ F : SymmetricPowerDeduction.TotallyRealSubfield, F.K ≤ k ∧
    ∀ x : k, x ∈ maximalRealSubfield k → (x : Qb) ∈ F.K := by
  let R : IntermediateField ℚ k := (maximalRealSubfield k).toIntermediateField fun x φ => by simp
  let e := IntermediateField.equivMap R k.val
  have tr : IsTotallyReal R := inferInstanceAs (IsTotallyReal (maximalRealSubfield k))
  have le : R.map k.val ≤ k := by rintro _ ⟨x, -, rfl⟩; exact x.2
  exact ⟨⟨R.map k.val, e.toLinearEquiv.finiteDimensional, IsTotallyReal.ofRingEquiv e.toRingEquiv⟩, le,
    fun x hx => ⟨x, hx, rfl⟩⟩

theorem sigma_eq {k : Fld} [NumberField k] [IsCMField k] (σ : k ≃+* k)
    (hf : ∀ x : k, x ∈ maximalRealSubfield k → σ x = x) (hne : ∃ x : k, σ x ≠ x) :
    σ = (IsCMField.complexConj k).toRingEquiv := by
  let τ : k ≃ₐ[maximalRealSubfield k] k := AlgEquiv.ofRingEquiv (f := σ) fun x => hf _ x.2
  have hc : Nat.card (k ≃ₐ[maximalRealSubfield k] k) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield k) k]
  obtain ⟨z, -, hu⟩ := (Nat.card_eq_two_iff' (1 : k ≃ₐ[maximalRealSubfield k] k)).1 hc
  have hτ : τ ≠ 1 := fun h => hne.elim fun x hx => hx (congrArg (fun g => g x) h)
  have e : τ = IsCMField.complexConj k := (hu τ hτ).trans (hu _ (IsCMField.complexConj_ne_one k)).symm
  exact RingEquiv.ext fun x => congrArg (fun g => g x) e

theorem cyc_cm (k : Fld) [NumberField k] [IsCMField k] : ∃ (E : Fld) (_ : NumberField E) (s : CharactersWithLocalConditions.G)
    (η : AutomorphicRepresentationsGL.Hecke E), TotallyRealFunctoriality.IsTotallyRealOrCM₂ E ∧ AutomorphicRepresentationsGL.CycExt E k 2 s (IsCMField.complexConj k).toRingEquiv η := by
  obtain ⟨E, le, i, mx⟩ := AutomorphicRepresentationsGL.CM.exists_plus k
  obtain ⟨F, hF, hR⟩ := real_sub k
  obtain ⟨s, σ, η, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) le i
  have hfix : ∀ x : k, x ∈ maximalRealSubfield k → σ x = x := fun x hx => Subtype.ext
    ((C.res x).trans (CharactersWithLocalConditions.mem_Gal.1 C.mem _ (mx F hF (hR x hx))))
  have hne : ∃ x : k, σ x ≠ x := by
    by_contra! hall
    obtain ⟨ξ, hk, h1⟩ := C.hom
    have hs : s ∈ Gal k := CharactersWithLocalConditions.mem_Gal.2 fun x hx =>
      (C.res ⟨x, hx⟩).symm.trans (congrArg Subtype.val (hall ⟨x, hx⟩))
    rw [(hk ⟨s, C.mem⟩).2 hs] at h1
    exact absurd h1 (by decide)
  rw [sigma_eq σ hfix hne] at C
  exact ⟨E.K, inferInstance, s, η, Or.inl E.tr, C⟩

theorem placeEquiv_refl_symm {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) : AutomorphicRepresentationsGL.plE (RingEquiv.refl F).symm v = v :=
  HeightOneSpectrum.ext (Ideal.ext fun a => AutomorphicRepresentationsGL.over_placeTransport (RingEquiv.refl F).symm v a)

theorem isConjugatePlace_conjugate {F : Fld} [NumberField F] [IsCMField F] (v : RamanujanSelberg.Pl F) : UnitaryTraceFormula.IsConjugatePlace v (AutomorphicTensorProduct.cv v) := by
  intro x y hy
  rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]
  have e : RingOfIntegers.mapRingHom (IsCMField.complexConj F).toRingEquiv.toRingHom y = x :=
    RingOfIntegers.ext (by
      show IsCMField.complexConj F (y : F) = (x : F)
      rw [hy, IsCMField.complexConj_apply_apply])
  rw [e]

theorem conj_eq {F : Fld} [NumberField F] [IsCMField F] {v v' : RamanujanSelberg.Pl F} (h : UnitaryTraceFormula.IsConjugatePlace v v') : v' = AutomorphicTensorProduct.cv v := by
  refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
  rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]
  exact (h _ y (IsCMField.complexConj_apply_apply F (y : F)).symm).symm

theorem main (hS : CyclicBaseChange.A.SplitStrongMultiplicityOne₃) {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k)
    (H : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w f.φ a ∧
      ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w ≠ w' → RamanujanSelberg.Sat w' f.φ (a.map (·⁻¹))) : UnitaryTraceFormula.ConjSelfDual f := by
  obtain ⟨π, hU, hs0, -⟩ := UnitaryTraceFormula.WeakGaloisSubfieldModel.model1 (RingEquiv.refl k) f
  have hs : ∀ v a, RamanujanSelberg.Sat v f.φ a → (π.loc v).Sph ∧ AutomorphicTensorProduct.sat (π.loc v) = a := fun v a h => by
    have := hs0 v a h
    rwa [placeEquiv_refl_symm] at this
  have hn := f.pos
  have inj : Function.Injective (AutomorphicTensorProduct.cv (k := k)) :=
    Function.Involutive.injective (DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF)
  set c := (IsCMField.complexConj k).toRingEquiv with hc
  have du : ∀ v, (π.loc v).Sph → AutomorphicTensorProduct.sat (π.dual.loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map (·⁻¹) := fun v h =>
    (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hU v h).2
  have cj : ∀ v, (π.loc (AutomorphicTensorProduct.cv v)).Sph → AutomorphicTensorProduct.sat ((π.cj c).loc v) = AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.cv v)) := fun v h => by
    have d := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hU c _ h).2
    rwa [show AutomorphicTensorProduct.below c.toRingHom (AutomorphicTensorProduct.cv v) = v from DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF v] at d
  obtain ⟨E, _, s, η, ht, C⟩ := cyc_cm k
  have key : π.cj c = π.dual := by
    refine PolarisedDeformation.kb2.cusp_injective_isobaric_singleton (congrArg (fun x : AutomorphicTensorProduct.CF k => ({x} : AutomorphicTensorProduct.Isob k)) (hS E k s c η C ht (AutomorphicTensorProduct.cf (π.cj c) hn) (AutomorphicTensorProduct.cf π.dual hn)
      (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hU _) hU.dual ?_))
    filter_upwards [H] with w hw hne
    obtain ⟨a, ha, h2⟩ := hw
    have hb := h2 _ (isConjugatePlace_conjugate w) (fun e => hne e.symm)
    obtain ⟨s1, e1⟩ := hs w a ha
    obtain ⟨s2, e2⟩ := hs _ _ hb
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    show AutomorphicTensorProduct.sat ((π.cj c).loc w) = AutomorphicTensorProduct.sat (π.dual.loc w)
    rw [cj w s2, du w s1, e2, e1]
  filter_upwards [H, inj.tendsto_cofinite.eventually H] with v hv hv'
  obtain ⟨a, ha, -⟩ := hv
  obtain ⟨b, hb, -⟩ := hv'
  refine ⟨a, ha, fun v' h => ?_⟩
  obtain rfl := conj_eq h
  obtain ⟨s1, e1⟩ := hs v a ha
  obtain ⟨s2, e2⟩ := hs _ _ hb
  have hba : a.map (·⁻¹) = b := by
    rw [← e1, ← du v s1, ← key, cj v s2, e2]
  rw [hba]
  exact hb

end ArtinGaloisProofs.SplitStrongMultiplicityOne₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodPieces.xSm_holds : ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodPieces.XSm := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodPieces.XSm
  intro hI _ _ _ _ k _ _ f _ H
  exact ArtinGaloisProofs.SplitStrongMultiplicityOne₂.main hI.rs.splitStrongMultiplicityOne₄ f H
