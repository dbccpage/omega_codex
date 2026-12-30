import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.PrimeDegreeStep
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL

theorem gal_top (K : Type) [Field K] : IsGalois (⊤ : Subfield K) K :=
  IsGalois.of_equiv_equiv (F := K) (E := K) (f := Subfield.topEquiv.symm) (g := RingEquiv.refl K) (by ext; rfl)

theorem sub_top (K : Type) [Field K] : Subsingleton Gal(K/(⊤ : Subfield K)) := by
  constructor
  intro s t
  ext x
  have h1 : s (algebraMap (⊤ : Subfield K) K ⟨x, Subfield.mem_top x⟩) = t (algebraMap (⊤ : Subfield K) K ⟨x, Subfield.mem_top x⟩) := by
    rw [s.commutes, t.commutes]
  exact h1

theorem adm (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : SolubleTowers.Admissible K := by
  haveI := sub_top K
  exact ⟨⊤, K, inferInstance, inferInstance, Algebra.id K, isTotallyReal_top_iff.2 inferInstance, gal_top K,
    inferInstance⟩

theorem chain {F M : Type} [Field F] [Field M] [Algebra F M] (P : IntermediateField F M → Prop) (h0 : P ⊥)
    (hs : ∀ (E E' : IntermediateField F M) (h : E ≤ E'), IsGalois E (IntermediateField.extendScalars h) →
      (Module.finrank E (IntermediateField.extendScalars h)).Prime → P E → P E') (ht : SolubleTowers.IsTower F M) : P ⊤ := by
  unfold SolubleTowers.IsTower at ht
  suffices key : ∀ T, Relation.ReflTransGen (fun E E' : IntermediateField F M => ∃ h : E ≤ E',
      IsGalois E (IntermediateField.extendScalars h) ∧ (Module.finrank E (IntermediateField.extendScalars h)).Prime) ⊥ T →
      P T from key ⊤ ht
  intro T hT
  induction hT with
  | refl => exact h0
  | tail _ hst ih => obtain ⟨h, hg, hp⟩ := hst; exact hs _ _ h hg hp ih

theorem cyc {E E' : Type} [Field E] [Field E'] [Algebra E E'] [FiniteDimensional E E'] [IsGalois E E']
    (hp : (Module.finrank E E').Prime) : IsCyclic Gal(E'/E) := by
  haveI := Fact.mk hp
  exact isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank E E')

section ext
variable {F M : Type} [Field F] [Field M] [Algebra F M] {E E' : IntermediateField F M} (h : E ≤ E')

abbrev incAlg : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra

def extEquiv : letI := incAlg h; IntermediateField.extendScalars h ≃ₐ[E] E' :=
  letI := incAlg h
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun x => ⟨x.1, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

theorem ext_galois (hg : IsGalois E (IntermediateField.extendScalars h)) : letI := incAlg h; IsGalois E E' :=
  letI := incAlg h; (extEquiv h).transfer_galois.1 hg

theorem ext_finrank : letI := incAlg h;
    Module.finrank E (IntermediateField.extendScalars h) = Module.finrank E E' :=
  letI := incAlg h; (extEquiv h).toLinearEquiv.finrank_eq
end ext

instance nf_ext {C : Type} [Field C] [NumberField C] {E E' : IntermediateField ℚ C} {h : E ≤ E'} :
    NumberField (IntermediateField.extendScalars h) := (inferInstance : NumberField E')

section partA
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem invariant_of_prime_degree (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hOP : OpsProj) (hC : Comp) (hD : WeakTransferIffDataEq)
    (hS : LocalCorrespondence.LocalDataNonempty) (hM : Main) {C : Type} [Field C] [NumberField C] [IsTotallyReal C] {X₀ : Fam ℚ} {d : Dat ℚ}
    (E E' : IntermediateField ℚ C) (h : E ≤ E') (hg : IsGalois E (IntermediateField.extendScalars h))
    (hp : (Module.finrank E (IntermediateField.extendScalars h)).Prime)
    (hE : Inv r X₀ d (fun _ => True) E) : Inv r X₀ d (fun _ => True) E' := by
  letI := incAlg h
  haveI : IsScalarTower ℚ E E' := IsScalarTower.of_algebraMap_eq fun x => by simp
  haveI := ext_galois h hg
  have hp' : (Module.finrank E E').Prime := ext_finrank h ▸ hp
  have hc := hM.cycAdm E E' (adm E) (adm E') inferInstance (cyc hp')
  exact inv_exact (E₁ := E) (E₂ := E') hL hR hOE hC hD hS hOP (fun f hf => hc.1 f hf) hE

theorem oneEx (hM : Main) {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
    (h1 : Module.finrank E E' = 1) (f : RamanujanSelberg.Form E) (hf : Sph f.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum E', ExB f S := by
  obtain ⟨g, hg⟩ := hM.one E E' h1 f hf
  exact ⟨_, hg⟩

theorem invariant_of_isSolvable (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hOP : OpsProj) (hC : Comp) (hD : WeakTransferIffDataEq)
    (hS : LocalCorrespondence.LocalDataNonempty) (hM : Main) (hTw : Towers) {C : Type} [Field C] [NumberField C] [IsTotallyReal C] [IsGalois ℚ C]
    (hsol : Group.IsSolvable Gal(C/ℚ)) {P : RamanujanSelberg.RealIsobaricSum ℚ} (hP : IsSum P) {X₀ : Fam ℚ} (hX : OfSum r P X₀) :
    Inv r X₀ (isobaricSumDatum P) (fun _ => True) C := by
  have ht : SolubleTowers.IsTower ℚ C := (hTw ℚ C C).2 hsol
  have hb : Module.finrank ℚ (⊥ : IntermediateField ℚ C) = 1 := IntermediateField.finrank_bot
  have hx := oneEx (E := ℚ) (E' := (⊥ : IntermediateField ℚ C)) hM hb
  have h0 := inv_base (B := ℚ) (Φ := X₀) (Q := fun _ => True) (E := (⊥ : IntermediateField ℚ C)) (A₀ := P)
    hL hR hOE hC hD hS hx hP hX
  have hT := chain (fun E : IntermediateField ℚ C => Inv r X₀ (isobaricSumDatum P) (fun _ => True) E) h0
    (fun E E' h hg hp hE => invariant_of_prime_degree hL hR hOE hOP hC hD hS hM E E' h hg hp hE) ht
  have htop : Module.finrank (⊤ : IntermediateField ℚ C) C = 1 := IntermediateField.finrank_top
  have hy := oneEx (E := (⊤ : IntermediateField ℚ C)) (E' := C) hM htop
  exact inv_exact (B := ℚ) (Φ := X₀) (d := isobaricSumDatum P) (Q := fun _ => True) (E₁ := (⊤ : IntermediateField ℚ C)) (E₂ := C)
    hL hR hOE hC hD hS hOP hy hT
end partA
end ArtinGaloisProofs.AbelianParameterLocalExtension
