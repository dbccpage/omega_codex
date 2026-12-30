import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.TorusCharacter
set_option autoImplicit false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateTorusFrobenius
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs ArtinGalois.CohomologicalHeckeSystems
variable {B : Base} (D : Datum B)

theorem rt_comp_symm_eq_mul_right (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (F : RamanujanSelberg.G D.K D.N → ℂ) (h : RamanujanSelberg.G D.K D.N) :
    SymplecticTransfer.rt (e h) (fun g => F (e.symm g)) = fun g => F (e.symm g * h) := by
  funext g
  show F (e.symm (g * e h)) = F (e.symm g * h)
  rw [map_mul, ContinuousMulEquiv.symm_apply_apply]

theorem stable (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (M : Submodule ℂ (RamanujanSelberg.G D.K D.N → ℂ)) (hM : IsKFiniteLevelSubspace D j U φ M)
    (t : AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ) (ht : ∀ w, t w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin D.N)) (F : RamanujanSelberg.G D.K D.N → ℂ) (hF : F ∈ M) :
    SymplecticTransfer.rt (tC t) (fun g => F (e.symm g)) ∈ M.map (LinearMap.funLeft ℂ ℂ e.symm) := by
  obtain ⟨hk, hh⟩ := stab D j e he t ht
  have : tC t = e (e.symm (tC t)) := (ContinuousMulEquiv.apply_symm_apply e _).symm
  rw [this, rt_comp_symm_eq_mul_right]
  exact ⟨_, hM.2.2.2 F hF _ _ hk hh, rfl⟩

theorem fin_CI (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (M : Submodule ℂ (RamanujanSelberg.G D.K D.N → ℂ)) (hM : IsKFiniteLevelSubspace D j U φ M)
    (F : RamanujanSelberg.G D.K D.N → ℂ) (hF : F ∈ M) :
    AutomorphicRepresentationsGL.IsRightTranslationFinite (UnitaryWhittaker.AdelicProductDensity.ArchimedeanMaximalCompact₅ D.K D.N : Set (AutomorphicRepresentationsGL.GA D.K (Fin D.N))) (fun g => F (e.symm g)) := by
  have : FiniteDimensional ℂ M := hM.2.1
  refine Submodule.finiteDimensional_of_le (S₂ := M.map (LinearMap.funLeft ℂ ℂ e.symm)) (Submodule.span_le.2 ?_)
  rintro _ ⟨c, hc, rfl⟩
  have hKA := AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hc.1
  have h2 : c.2 = 1 := hc.2
  have hct : c = tC c.1.2 := by
    refine Prod.ext (Prod.ext ?_ rfl) h2
    funext w; exact absurd (isComplex D w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)
  rw [hct]
  exact stable D j e he U φ M hM c.1.2 hKA.2.1 F hF

theorem exists_congruenceSubgroup_le_level (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (hL : Lev D U Uw S) :
    ∃ (S' : Finset (AdelicSymplecticBasics.Pl D.K)) (m : S' → ℕ), ∀ k ∈ UnitaryWhittaker.AdelicProductDensity.FiniteAdelicLevelAtS S' D.N m, k ∈ U := by
  obtain ⟨hP, hSf, hKO, hOC, -⟩ := hL
  have hm : ∀ v : hSf.toFinset, ∃ m, ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v.1 (Fin D.N) m, k ∈ (Uw v.1 : Set _) :=
    fun v => SymplecticTransfer.exists_principalCongruenceSubgroupGL ((hOC v.1).1.mem_nhds (one_mem _))
  choose m hm using hm
  refine ⟨hSf.toFinset, m, fun k hk => (hP.1 k).2 fun w => ⟨AutomorphicRepresentationsGL.Loc.cp w k, ?_, ?_⟩⟩
  · have hk1 := (Subgroup.mem_inf.1 hk).1
    have hk2 := (Subgroup.mem_inf.1 hk).2
    by_cases hw : w ∈ S
    · have hw' : w ∈ hSf.toFinset := hSf.mem_toFinset.2 hw
      exact hm ⟨w, hw'⟩ _ (Subgroup.mem_iInf.1 hk2 ⟨w, hw'⟩)
    · rw [hKO w hw, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
      exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 hk1 w
  · ext a b; rfl

theorem finPart (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e) (k : FiniteAdelicGL₁₁ D) :
    IsFinPartA D k (e.symm (((1 : (AutomorphicRepresentationsGL.RP D.K → GL (Fin D.N) ℝ) × (AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ)), k) :
      AutomorphicRepresentationsGL.GA D.K (Fin D.N))) := by
  set h := e.symm (((1 : (AutomorphicRepresentationsGL.RP D.K → GL (Fin D.N) ℝ) × (AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ)), k) : AutomorphicRepresentationsGL.GA D.K (Fin D.N))
  have heh : e h = ((1 : (AutomorphicRepresentationsGL.RP D.K → GL (Fin D.N) ℝ) × (AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ)), k) :=
    ContinuousMulEquiv.apply_symm_apply e _
  intro a b
  refine ⟨?_, ?_⟩
  · funext w
    have h1 := (he h).2.1 ⟨w, isComplex D w⟩
    rw [heh] at h1
    have h2 := congrArg (fun g : GL (Fin D.N) ℂ => (g : Matrix (Fin D.N) (Fin D.N) ℂ) a b) h1
    change (1 : Matrix (Fin D.N) (Fin D.N) ℂ) a b =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (isComplex D w)) ((h.val a b).1 w) at h2
    apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex (isComplex D w)).injective
    rw [← h2, Matrix.one_apply]
    split_ifs
    · exact (map_one (InfinitePlace.Completion.extensionEmbedding w)).symm
    · exact (map_zero (InfinitePlace.Completion.extensionEmbedding w)).symm
  · have h1 := (he h).2.2
    rw [heh] at h1
    have h2 := congrArg (fun g : GL (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) => (g : Matrix (Fin D.N) (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) a b) h1
    exact h2.symm

theorem mem_fin (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (hL : Lev D U Uw S) (φ : RamanujanSelberg.G D.K D.N → ℂ) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N))
    (hR : ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ Pi) (M : Submodule ℂ (RamanujanSelberg.G D.K D.N → ℂ)) (hM : IsKFiniteLevelSubspace D j U φ M)
    (F : RamanujanSelberg.G D.K D.N → ℂ) (hF : F ∈ M) : (fun g => F (e.symm g)) ∈ Pi.fin := by
  refine ⟨hR.1 F (hM.1 hF), ?_⟩
  obtain ⟨S', m, hS'⟩ := exists_congruenceSubgroup_le_level D U Uw S hL
  refine UnitaryWhittaker.AdelicProductDensity.finU_of_archimedean_of_level_invariant (S := S') (m := m) (fin_CI D j e he U φ M hM F hF) fun k hk => ?_
  have hku := hS' k hk
  have hfp := finPart D e he k
  rw [← ContinuousMulEquiv.apply_symm_apply e (((1 : (AutomorphicRepresentationsGL.RP D.K → GL (Fin D.N) ℝ) × (AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ)), k) :
      AutomorphicRepresentationsGL.GA D.K (Fin D.N)), rt_comp_symm_eq_mul_right]
  funext g
  exact hM.2.2.1 F hF k hku _ _ hfp

end ArtinGaloisProofs.ConjugateTorusFrobenius
