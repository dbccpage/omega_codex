import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.BaseChangeComposition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memCondJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem isGalois_and_prime_finrank_of_equiv {F E F' E' : Type} [Field F] [Field E] [Field F'] [Field E'] [Algebra F E] [Algebra F' E']
    (f : F ≃+* F') (g : E ≃+* E') (hcomp : (algebraMap F' E').comp f.toRingHom = g.toRingHom.comp (algebraMap F E))
    (hg : IsGalois F E) (hp : (Module.finrank F E).Prime) :
    IsGalois F' E' ∧ (Module.finrank F' E').Prime := by
  refine ⟨IsGalois.of_equiv_equiv (f := f) (g := g) hcomp, ?_⟩
  rwa [← Algebra.finrank_eq_of_equiv_equiv f g hcomp]

section chain
variable {K K'' : Type} [Field K] [NumberField K] [Field K''] [NumberField K''] [Algebra K K'']

abbrev incAlg {E E' : IntermediateField K K''} (h : E ≤ E') : Algebra E E' :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

def extendScalarsRingEquiv {E E' : IntermediateField K K''} (h : E ≤ E') : IntermediateField.extendScalars h ≃+* E' where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def extendScalarsTopRingEquiv {E E' : IntermediateField K K''} (h : E ≤ E') (hE' : E' = ⊤) : IntermediateField.extendScalars h ≃+* K'' :=
  RingEquiv.ofBijective (IntermediateField.extendScalars h).val.toRingHom
    ⟨Subtype.val_injective, fun y => ⟨⟨y, by rw [IntermediateField.mem_extendScalars, hE']; trivial⟩, rfl⟩⟩

theorem gal_mid {E E' : IntermediateField K K''} (h : E ≤ E') (hg : IsGalois E (IntermediateField.extendScalars h))
    (hp : (Module.finrank E (IntermediateField.extendScalars h)).Prime) :
    letI := incAlg h; IsGalois E E' ∧ (Module.finrank E E').Prime :=
  letI := incAlg h; isGalois_and_prime_finrank_of_equiv (RingEquiv.refl E) (extendScalarsRingEquiv h) (RingHom.ext fun _ => Subtype.ext rfl) hg hp

theorem bot_comp {E' : IntermediateField K K''} (h : ⊥ ≤ E') :
    (algebraMap K E').comp (IntermediateField.botEquiv K K'').toRingEquiv.toRingHom =
      (extendScalarsRingEquiv h).toRingHom.comp (algebraMap (⊥ : IntermediateField K K'') (IntermediateField.extendScalars h)) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (IntermediateField.botEquiv K K'').symm.surjective x
  apply Subtype.ext
  simp [extendScalarsRingEquiv]

theorem gal_bot {E' : IntermediateField K K''} (h : ⊥ ≤ E')
    (hg : IsGalois (⊥ : IntermediateField K K'') (IntermediateField.extendScalars h))
    (hp : (Module.finrank (⊥ : IntermediateField K K'') (IntermediateField.extendScalars h)).Prime) :
    IsGalois K E' ∧ (Module.finrank K E').Prime :=
  isGalois_and_prime_finrank_of_equiv (IntermediateField.botEquiv K K'').toRingEquiv (extendScalarsRingEquiv h) (bot_comp h) hg hp

theorem gal_top {E E' : IntermediateField K K''} (h : E ≤ E') (hE' : E' = ⊤)
    (hg : IsGalois E (IntermediateField.extendScalars h))
    (hp : (Module.finrank E (IntermediateField.extendScalars h)).Prime) :
    IsGalois E K'' ∧ (Module.finrank E K'').Prime :=
  isGalois_and_prime_finrank_of_equiv (RingEquiv.refl E) (extendScalarsTopRingEquiv h hE') (RingHom.ext fun _ => rfl) hg hp

theorem isGalois_and_prime_finrank_of_bot_top {E' : IntermediateField K K''} (h : ⊥ ≤ E') (hE' : E' = ⊤)
    (hg : IsGalois (⊥ : IntermediateField K K'') (IntermediateField.extendScalars h))
    (hp : (Module.finrank (⊥ : IntermediateField K K'') (IntermediateField.extendScalars h)).Prime) :
    IsGalois K K'' ∧ (Module.finrank K K'').Prime := by
  refine isGalois_and_prime_finrank_of_equiv (IntermediateField.botEquiv K K'').toRingEquiv (extendScalarsTopRingEquiv h hE') (RingHom.ext fun x => ?_) hg hp
  obtain ⟨y, rfl⟩ := (IntermediateField.botEquiv K K'').symm.surjective x
  simp [extendScalarsTopRingEquiv]

theorem isTotallyComplex_intermediateField [IsTotallyComplex K] (E : IntermediateField K K'') : IsTotallyComplex E :=
  NumberField.isTotallyComplex_of_algebra (F := K) E

theorem chainD {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp)
    (hEx : ArtinGalois.BoundedStepLemmas.StepEx) (hCd : ArtinGalois.BoundedStepLemmas.StepCond) [htc : IsTotallyComplex K] (hT : SolubleTowers.IsTower K K'')
    (hne : (⊥ : IntermediateField K K'') ≠ ⊤) : HasBaseChangeWithConductorBound ε r K K'' := by
  unfold SolubleTowers.IsTower at hT
  suffices key : ∀ T, Relation.ReflTransGen (fun E E' : IntermediateField K K'' => ∃ h : E ≤ E',
      IsGalois E (IntermediateField.extendScalars h) ∧
        (Module.finrank E (IntermediateField.extendScalars h)).Prime) ⊥ T →
      (T = ⊥ ∨ HasBaseChangeWithConductorBound ε r K T) ∧ (T = ⊤ → HasBaseChangeWithConductorBound ε r K K'') from (key ⊤ hT).2 rfl
  intro T hT'
  induction hT' with
  | refl => exact ⟨Or.inl rfl, fun h => absurd h hne⟩
  | @tail E E' _ hst ih =>
    obtain ⟨h, hg, hp⟩ := hst
    refine ⟨Or.inr ?_, fun hE' => ?_⟩
    · by_cases hE : E = ⊥
      · subst hE
        obtain ⟨g1, p1⟩ := gal_bot h hg hp
        exact step hL hEx hCd htc g1 p1
      · have h1 := ih.1.resolve_left hE
        letI := incAlg h
        haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        obtain ⟨g1, p1⟩ := gal_mid h hg hp
        exact comp hL hC h1 (step hL hEx hCd (isTotallyComplex_intermediateField E) g1 p1)
    · by_cases hE : E = ⊥
      · subst hE
        obtain ⟨g1, p1⟩ := isGalois_and_prime_finrank_of_bot_top h hE' hg hp
        exact step hL hEx hCd htc g1 p1
      · have h1 := ih.1.resolve_left hE
        obtain ⟨g1, p1⟩ := gal_top h hE' hg hp
        exact comp hL hC h1 (step hL hEx hCd (isTotallyComplex_intermediateField E) g1 p1)

end chain
end ArtinGaloisProofs.memCondJ
