import Gln.ArtinConjecture.GaloisFields.Families.Patching.LevelProperties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.FamilyLevelPatching

def ExistsFamilyComplexes : Prop := FIn → TensoredComplexIsLevel → LocWell → AvatarLocalAgreement → ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J)
  (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (L : LimitField J.p), FitsZ B →
  (∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) →
  ∀ (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), C.Spec2 W0 → 𝔊 = C.loci → ∀ Λ : WeightsAndLatticeBasis B c W0,
  ∀ X : Family B L 𝓕.HeckeRingScalarExtension, IsFakeZ 𝓕 X → ∀ (star : Bool) (Mx : Set QPlace) (S : Set (Place J.p)) (S' T' : ℕ → Set QPlace),
  IsMixedPlaceSet D Mx → IsLevel L S → X.S₀ ⊆ S → IsSetSeq S S' →
  (∀ᶠ m in NatHyperfilter, B.IsModulus star D.K.fixingSubgroup (S' m) (T' m)) →
  ∃ cx : FamilyComplexes X star Mx S' T', ∀ m, ∃ (n k : ℕ) (S₁ : Set QPlace) (le : D.K.fixingSubgroup ≤ B.E) (odd : Odd D.N)
    (mod : B.IsModulus star D.K.fixingSubgroup S₁ (T' k)) (o : IsO (CoefficientSubring c)),
    cx.G m = complexGeometryAtModulus Λ (C.rk n) star Mx S₁ (T' k) le odd mod o

theorem reduce (hC : ExistsFamilyComplexes) : ArtinGalois.ZZ.PatFN := by
  unfold ArtinGalois.ZZ.PatFN
  intro hIn hLat hLev hLW hAv
  unfold ArtinGalois.ZZ.PatF AllFake
  intro J B D c 𝔊 φ0 𝓕 L hB hL X hX
  have hcan := 𝓕.can
  obtain ⟨W0, C, hSp, h𝔊⟩ := hcan
  obtain ⟨Λ, hΛ⟩ := hLat J B D c W0 hB
  have hle : D.K.fixingSubgroup ≤ B.E := fun h hh => by
    have := X.le_E (ofAbsGaloisRat J.p h) ((hL _).2 (by simpa using hh))
    simpa using this
  have hfs : IsFieldSeq L.toSubgroup (fun _ => D.K.fixingSubgroup) := fun s =>
    (hL _).trans (toGQ_ofSeq_mem_iff_eventually ⟨D.K.fixingSubgroup, D.K.fixingSubgroup_isOpen⟩ s)
  refine ⟨?_, ?_⟩
  · intro star S G S' T' hlev hS0 hG hSS hmod
    have hmod' : ∀ᶠ m in NatHyperfilter, B.IsModulus star D.K.fixingSubgroup (S' m) (T' m) :=
      (hmod.and (IsFieldSeq.unique hfs hG)).mono fun m h => h.2 ▸ h.1
    obtain ⟨cx, -⟩ := hC hIn hLev hLW hAv J B D c 𝔊 φ0 𝓕 L hB hL W0 C hSp h𝔊 Λ X hX star ∅ S S' T'
      (fun v hv => (Set.notMem_empty v hv).elim) hlev hS0 hSS hmod'
    exact ⟨cx⟩
  · intro F hk hMx res hres
    obtain ⟨l, hlN, g, nd, e, V, M, M', hlat, hloc, hM, hMM, hMM', hVM⟩ := hΛ F res hres hk
    refine ⟨l, g, e, fun S S' hlev hS0 hSS => ?_⟩
    have hfin := IsSetSeq.isFinPl hSS hfs hlev.toIsPrimeSet
    have hp : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = J.p → v ∈ S' m := los_eventually_forall fun s hs =>
      (hSS s).1 (hlev.pPlaces_subset (by
        show (Place.ofSeq _ s).char = _
        rw [Place.char_ofSeq]
        exact Filter.Germ.coe_eq.2 hs))
    have hmod : ∀ᶠ m in NatHyperfilter, B.IsModulus false D.K.fixingSubgroup (S' m) (B.P false) :=
      (hfin.and hp).mono fun m h => B.isModulus false hle h.1 h.2
    obtain ⟨cx, hcx⟩ := hC hIn hLev hLW hAv J B D c 𝔊 φ0 𝓕 L hB hL W0 C hSp h𝔊 Λ X hX false F.mixed S S'
      (fun _ => B.P false) hMx hlev hS0 hSS hmod
    refine ⟨cx, Filter.Eventually.of_forall fun m => ?_⟩
    obtain ⟨n, k, S₁, le, odd, mod, o, hG⟩ := hcx m
    rw [hG]
    exact ⟨nd, V, hlat, M, M', ⟨rfl, hlN, hloc⟩, hM, hMM, hMM', hVM⟩
end ArtinGalois.FamilyLevelPatching
