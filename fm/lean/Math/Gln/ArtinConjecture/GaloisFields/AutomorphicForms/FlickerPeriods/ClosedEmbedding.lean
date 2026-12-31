import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.AdelicBaseChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Topology Matrix IsDedekindDomain
open ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints
noncomputable section
namespace ArtinGaloisProofs.ConjugationFixedRationalPoints
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem jG_fwd_eq_generalLinearGroup_map {F : Type} [Field F] [NumberField F] (x : RamanujanSelberg.G F n) :
    jG (RamanujanSelberg.AdelicModelIsomorphism.fwd x) = GeneralLinearGroup.map (ps (F := F)) x := Units.ext (Matrix.ext fun _ _ => rfl)

theorem ι_fwd (E : CMBaseChange.Emb (maximalRealSubfield k) k) (x : RamanujanSelberg.G (maximalRealSubfield k) n) :
    E.ι (RamanujanSelberg.AdelicModelIsomorphism.fwd x) = RamanujanSelberg.AdelicModelIsomorphism.fwd (GeneralLinearGroup.map ArtinGaloisProofs.HeckeCharacterRestriction.adMap x) := by
  apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
  rw [RankinSelbergTheory.AsC.jG_iota_eq_map, jG_fwd_eq_generalLinearGroup_map, jG_fwd_eq_generalLinearGroup_map]
  exact Units.ext (Matrix.ext fun a b => A_ps E _)

theorem e_fwd (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e) (y : RamanujanSelberg.G k n) : e y = RamanujanSelberg.AdelicModelIsomorphism.fwd y :=
  Prod.ext (Prod.ext (funext fun w => (he y).1 w) (funext fun w => (he y).2.1 w)) (he y).2.2

theorem Φ_eq (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e) (E : CMBaseChange.Emb (maximalRealSubfield k) k)
    (g : AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n)) :
    Φ e E g = GeneralLinearGroup.map ArtinGaloisProofs.HeckeCharacterRestriction.adMap (RamanujanSelberg.AdelicModelIsomorphism.bw g.1) := by
  have h1 : E.ι g.1 = e (GeneralLinearGroup.map ArtinGaloisProofs.HeckeCharacterRestriction.adMap (RamanujanSelberg.AdelicModelIsomorphism.bw g.1)) := by
    rw [e_fwd e he, ← ι_fwd E, RamanujanSelberg.AdelicModelIsomorphism.productModel_rightInverse]
  show e.symm (E.ι g.1) = _
  rw [h1, e.symm_apply_apply]

theorem Φ_closed (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e) (E : CMBaseChange.Emb (maximalRealSubfield k) k) :
    IsClosedEmbedding (Φ e E) := by
  have : T2Space (RamanujanSelberg.Ad (maximalRealSubfield k)) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing (maximalRealSubfield k) ×
      FiniteAdeleRing (𝓞 (maximalRealSubfield k)) (maximalRealSubfield k)))
  have hf : (Φ e E : AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n) → RamanujanSelberg.G k n) =
      (GeneralLinearGroup.map ArtinGaloisProofs.HeckeCharacterRestriction.adMap) ∘
        ((RamanujanSelberg.AdelicModelIsomorphism.e (K := maximalRealSubfield k) (n := n)).symm.toHomeomorph ∘ Subtype.val) :=
    funext fun g => Φ_eq e he E g
  rw [hf]
  exact (ArtinGaloisProofs.FixedPointsIso.gl_closedEmb _ _ ArtinGaloisProofs.FixedPointsIso.adMap_closedEmb).comp
    ((RamanujanSelberg.AdelicModelIsomorphism.e).symm.toHomeomorph.isClosedEmbedding.comp AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal)

theorem Φ_range (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (E : CMBaseChange.Emb (maximalRealSubfield k) k) : Set.range (Φ e E) = ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Φ_eq e he E g]
      exact Units.ext (Matrix.ext fun a b => ArtinGaloisProofs.FixedPointsIso.c_adMap c hc _)
    · rw [ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_eq e he]
      show AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (e (e.symm (E.ι g.1)))) = 1
      rw [e.apply_symm_apply, idelicNorm_adelicDet_embedding, AutomorphicRepresentationsGL.mem_normOneSubgroup.1 g.2, one_pow]
  · rintro ⟨hy, hab⟩
    have hval : ∀ i j, c (y.val i j) = y.val i j := fun i j => congrArg (fun z : RamanujanSelberg.G k n => z.val i j) hy
    have hy' : ArtinGalois.AutomorphicHeckeAnalysis.Cd.bar c y⁻¹ = y⁻¹ := by
      show GeneralLinearGroup.map c.toRingHom y⁻¹ = y⁻¹
      rw [map_inv]
      exact congrArg _ hy
    have hinv : ∀ i j, c ((y⁻¹ : RamanujanSelberg.G k n).val i j) = (y⁻¹ : RamanujanSelberg.G k n).val i j := fun i j =>
      congrArg (fun z : RamanujanSelberg.G k n => z.val i j) hy'
    choose a ha using fun i j => ArtinGaloisProofs.FixedPointsIso.fixed_mem c hc _ (hval i j)
    choose b hb using fun i j => ArtinGaloisProofs.FixedPointsIso.fixed_mem c hc _ (hinv i j)
    have inj : Function.Injective (ArtinGaloisProofs.HeckeCharacterRestriction.adMap.mapMatrix :
        Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad (maximalRealSubfield k)) →+* Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) :=
      fun M M' h => Matrix.ext fun i j => ArtinGaloisProofs.FixedPointsIso.adMap_closedEmb.injective (congrFun (congrFun h i) j)
    have hA : ArtinGaloisProofs.HeckeCharacterRestriction.adMap.mapMatrix (Matrix.of a) = y.val := Matrix.ext fun i j => ha i j
    have hB : ArtinGaloisProofs.HeckeCharacterRestriction.adMap.mapMatrix (Matrix.of b) = (y⁻¹ : RamanujanSelberg.G k n).val := Matrix.ext fun i j => hb i j
    let x : RamanujanSelberg.G (maximalRealSubfield k) n := ⟨Matrix.of a, Matrix.of b,
      inj (by rw [map_mul, hA, hB, map_one]; exact Units.mul_inv y),
      inj (by rw [map_mul, hA, hB, map_one]; exact Units.inv_mul y)⟩
    have hx : GeneralLinearGroup.map ArtinGaloisProofs.HeckeCharacterRestriction.adMap x = y := Units.ext hA
    have hg : RamanujanSelberg.AdelicModelIsomorphism.fwd x ∈ AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n) := by
      rw [AutomorphicRepresentationsGL.mem_normOneSubgroup]
      have h1 : ArtinGalois.SliceCentralCharacter.ab y = 1 := hab
      rw [ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_eq e he, ← hx, e_fwd e he, ← ι_fwd E, idelicNorm_adelicDet_embedding] at h1
      exact (pow_eq_one_iff_of_nonneg (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le two_ne_zero).1 h1
    refine ⟨⟨_, hg⟩, ?_⟩
    rw [Φ_eq e he E, RamanujanSelberg.AdelicModelIsomorphism.ofProductModel_toProductModel, hx]

end ArtinGaloisProofs.ConjugationFixedRationalPoints
