import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.FixedPointsStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Topology NumberField Matrix
open ArtinGalois.AutomorphicHeckeAnalysis.PeriodTransferPoints
noncomputable section
namespace ArtinGaloisProofs.ConjugationFixedRationalPoints

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem e_rat (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e) (γ : GL (Fin n) k) :
    e (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ k (Fin n) γ := by
  obtain ⟨h1, h2, h3⟩ := he (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ)
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · rw [h1 w]
    refine Units.ext (Matrix.ext fun a b => ?_)
    exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe _ _
  · rw [h2 w]
    refine Units.ext (Matrix.ext fun a b => ?_)
    exact InfinitePlace.Completion.extensionEmbedding_coe _ _
  · rw [h3]
    exact Units.ext (Matrix.ext fun a b => rfl)

theorem ι_rat (E : CMBaseChange.Emb (maximalRealSubfield k) k) (γ : GL (Fin n) (maximalRealSubfield k)) :
    E.ι (AutomorphicRepresentationsGL.rationalToAdelicGL₄ (maximalRealSubfield k) (Fin n) γ) =
      AutomorphicRepresentationsGL.rationalToAdelicGL₄ k (Fin n) (GeneralLinearGroup.map (algebraMap (maximalRealSubfield k) k) γ) := by
  show LocalHarmonicAnalysis.FlathNumberField.tG (GeneralLinearGroup.map E.A (LocalHarmonicAnalysis.FlathNumberField.jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ (maximalRealSubfield k) (Fin n) γ))) = _
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  have hA : E.A.comp (LocalHarmonicAnalysis.FlathNumberField.φK (maximalRealSubfield k)) =
      (LocalHarmonicAnalysis.FlathNumberField.φK k).comp (algebraMap (maximalRealSubfield k) k) := RingHom.ext fun a => E.rat a
  rw [← LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (AutomorphicRepresentationsGL.rationalToAdelicGL₄ k (Fin n) _), LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  congr 1
  exact Units.ext (Matrix.ext fun a b => RingHom.congr_fun hA _)

theorem phi_eq_map_algebraMap_of_rational (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e) (E : CMBaseChange.Emb (maximalRealSubfield k) k)
    (g : AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n)) (γ : GL (Fin n) (maximalRealSubfield k))
    (hγ : AutomorphicRepresentationsGL.rationalToAdelicGL₄ (maximalRealSubfield k) (Fin n) γ = g.1) :
    Φ e E g = GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))
      (GeneralLinearGroup.map (algebraMap (maximalRealSubfield k) k) γ) := by
  show e.symm (E.ι g.1) = _
  rw [← hγ, ι_rat, ← e_rat e he, e.symm_apply_apply]

theorem Φ_rat (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (E : CMBaseChange.Emb (maximalRealSubfield k) k) :
    Φ e E '' (AutomorphicRepresentationsGL.Γ1 (maximalRealSubfield k) (Fin n) : Set _) ⊆ (ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n : Set (RamanujanSelberg.G k n)) := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨γ, hγ⟩ := (Subgroup.mem_subgroupOf.1 hg)
  rw [phi_eq_map_algebraMap_of_rational e he E g γ hγ]
  refine ⟨⟨_, rfl⟩, ?_⟩
  show GeneralLinearGroup.map c.toRingHom (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))
      (GeneralLinearGroup.map (algebraMap (maximalRealSubfield k) k) γ)) = GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))
      (GeneralLinearGroup.map (algebraMap (maximalRealSubfield k) k) γ)
  refine Units.ext (Matrix.ext fun a b => ?_)
  show c (algebraMap k (RamanujanSelberg.Ad k) (algebraMap (maximalRealSubfield k) k (γ.val a b))) =
    algebraMap k (RamanujanSelberg.Ad k) (algebraMap (maximalRealSubfield k) k (γ.val a b))
  rw [hc.2]
  exact congrArg (algebraMap k (RamanujanSelberg.Ad k)) (IsCMField.complexConj_apply_eq_self (K := k) (γ.val a b))

theorem rat_Φ (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (E : CMBaseChange.Emb (maximalRealSubfield k) k) :
    (ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n : Set (RamanujanSelberg.G k n)) ⊆ Φ e E '' (AutomorphicRepresentationsGL.Γ1 (maximalRealSubfield k) (Fin n) : Set _) := by
  rintro x ⟨⟨γ, rfl⟩, hx⟩
  have : Nontrivial (InfiniteAdeleRing k) := inferInstance
  have : Nontrivial (RamanujanSelberg.Ad k) := inferInstanceAs (Nontrivial (InfiniteAdeleRing k × IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))
  have hfix : ∀ a b, γ.val a b ∈ maximalRealSubfield k := by
    intro a b
    have h := congrArg (fun y : RamanujanSelberg.G k n => y.val a b) hx
    change c (algebraMap k (RamanujanSelberg.Ad k) (γ.val a b)) = algebraMap k (RamanujanSelberg.Ad k) (γ.val a b) at h
    rw [hc.2] at h
    exact (IsCMField.complexConj_eq_self_iff (K := k) _).1 ((algebraMap k (RamanujanSelberg.Ad k)).injective h)
  let M : Matrix (Fin n) (Fin n) (maximalRealSubfield k) := Matrix.of fun a b => ⟨γ.val a b, hfix a b⟩
  have hM : M.map (algebraMap (maximalRealSubfield k) k) = γ.val := Matrix.ext fun a b => rfl
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 := (algebraMap (maximalRealSubfield k) k).map_det M
    rw [h0, map_zero, RingHom.mapMatrix_apply, hM] at h1
    exact (GeneralLinearGroup.det γ).ne_zero h1.symm
  let γ' : GL (Fin n) (maximalRealSubfield k) := GeneralLinearGroup.mkOfDetNeZero M hdet
  have hγ' : GeneralLinearGroup.map (algebraMap (maximalRealSubfield k) k) γ' = γ :=
    Units.ext hM
  have hmem : AutomorphicRepresentationsGL.rationalToAdelicGL₄ (maximalRealSubfield k) (Fin n) γ' ∈ AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n) := by
    rw [AutomorphicRepresentationsGL.mem_normOneSubgroup, AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]
  let g : AutomorphicRepresentationsGL.G1 (maximalRealSubfield k) (Fin n) := ⟨_, hmem⟩
  refine ⟨g, Subgroup.mem_subgroupOf.2 ⟨γ', rfl⟩, ?_⟩
  rw [phi_eq_map_algebraMap_of_rational e he E g γ' rfl, hγ']

theorem pts_rat (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (E : CMBaseChange.Emb (maximalRealSubfield k) k) :
    Φ e E '' (AutomorphicRepresentationsGL.Γ1 (maximalRealSubfield k) (Fin n) : Set _) = (ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n : Set (RamanujanSelberg.G k n)) :=
  Set.Subset.antisymm (Φ_rat c hc e he E) (rat_Φ c hc e he E)

theorem exE : Nonempty (CMBaseChange.Emb (maximalRealSubfield k) k) :=
  CyclicBaseChange.embAll _ _ (Algebra.IsQuadraticExtension.finrank_eq_two _ _)

end ArtinGaloisProofs.ConjugationFixedRationalPoints
