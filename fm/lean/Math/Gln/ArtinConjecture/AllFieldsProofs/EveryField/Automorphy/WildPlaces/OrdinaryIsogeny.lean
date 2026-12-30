import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.PatchedIsogeny
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EfAuto.fa
open CategoryTheory MonoidalCategory ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinAllFieldsProofs.EfAuto.AlgebraicModule ArtinAllFieldsProofs.EfAuto.S1OffOrdPGen

set_option maxHeartbeats 3200000 in
theorem S1OffOrd_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1OffOrd := by
  intro hOrd hAlg p _ D 𝔫 V S δ ρ L hC hS 𝒱' V' hV jB aa hord hT
  have hp : ¬ IsUnit (p : L.B) := by
    intro u
    obtain ⟨v, hv⟩ := u.exists_left_inv
    have h1 := congrArg L.b.f hv
    rw [map_mul, map_one, map_natCast] at h1
    have h2 := L.b.le v
    have h3 : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]
    have h4 := congrArg norm h1
    rw [norm_mul, h3, norm_one] at h4
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : ‖L.b.f v‖ = p := by field_simp at h4; linarith
    linarith
  have ok : L.y.st.Ok := L.small.ok hS hp
  have nil : ∀ j, IsNilpotent (p : Sh.TruncatedStageRing L.B j) := fun j => (ok.ring j).nil
  obtain ⟨c, hc⟩ := hOrd p D.N 𝔫.K V' V.𝒱 (kOff 𝔫 V V') 𝔫.X
  rw [hV] at hc
  choose f hf using fun i : Sh.StageIndex₂ => hc (Sh.TruncatedStageRing L.B i.1) (nil i.1)
    (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) (𝔫.stageCharacter₂ L.y.st i) (aa i) (hord i)
  have tT := Sh.IsTest.isTower 𝔫 (An.Places.isTest_alg V' V.𝒱 (kOff 𝔫 V V') 0 (R := fun n => Sh.TruncatedStageRing L.B n) nil
    (fun i u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) (fun i => V'.ordRoots V.𝒱 (aa i)))
  obtain ⟨⟨b, hb⟩, hm⟩ := tT
  have wsub : ArtinAllFields.Cx.wild p 𝔫.K \ V.set ⊆ ArtinAllFields.Cx.wild p 𝔫.K := Set.sdiff_subset
  have fin : (ArtinAllFields.Cx.wild p 𝔫.K \ V.set).Finite := (𝔫.isLev S 0).finite.subset (wsub.trans (𝔫.isLev S 0).wild)
  have sm (i : Sh.StageIndex₂) (k : Fin D.N) : IsLocallyConstant (⇑(𝔫.stageCharacter₂ L.y.st i k) ∘ ⇑(ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K \ V.set))) := by
    simpa only [Function.comp_def, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (wsub.trans (𝔫.isLev S i.2).wild)] using
      ((𝔫.isChar ok i).smooth k).comp_continuous (ArtinAllFields.Cx.Lc.continuous_part (T := ArtinAllFields.Cx.wild p 𝔫.K \ V.set))
  have tP := RankInduction₂.InductionComplexes.isTower_one (D := 𝔫) (R := fun n => Sh.TruncatedStageRing L.B n) (Q := ArtinAllFields.Cx.wild p 𝔫.K \ V.set)
    (V := fun i => Sh.ps 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K \ V.set) (𝔫.stageCharacter₂ L.y.st i))
    (fun i => Sh.isMod_ps 𝔫.X fin (nil i.1) (sm i))
  obtain ⟨⟨b', hb'⟩, hmP⟩ := tP
  set B := max b b'
  have hbB (i : Sh.StageIndex₂) : Sh.Within B (V'.test (V'.alg V.𝒱 (kOff 𝔫 V V') fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) 0
      (V'.ordRoots V.𝒱 (aa i))) := fun k h => hb i k (lt_of_le_of_lt (le_max_left b b') h)
  have hbB' (i : Sh.StageIndex₂) : Sh.Within B (Sh.one.obj (Sh.ps 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K \ V.set) (𝔫.stageCharacter₂ L.y.st i))) :=
    fun k h => hb' i k (lt_of_le_of_lt (le_max_right b b') h)
  have sV' : V'.set ⊆ ArtinAllFields.Cx.wild p 𝔫.K := by rw [hV]; exact wsub
  have hM (i : Sh.StageIndex₂) : Sh.IsMod (ArtinAllFields.Cx.wild p 𝔫.K)
      (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u))) :=
    isMod_mono (hAlg p D 𝔫 V S δ ρ L hC 𝒱' i.1) V.set_le
  have iso (i : Sh.StageIndex₂) : Sh.Isog (((p : Sh.TruncatedStageRing L.B i.1) ^ c) ^ (4 * B + 4))
      ((Sh.tot (Sh.chains 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.idRel D.N (Sh.TruncatedStageRing L.B i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).map ((Sh.onComplexes (tensorLeft (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u))))).map (f i))) := by
    have := ok.ring i.1
    rw [← tot_comp_map]
    exact Sh.ExactFreeChains.isog (isEx_tensor 𝔫.X _ _ _ (hM i)) (hbB i) (hbB' i)
      (fun k => ⟨isMod_mono (hm i k) sV', isMod_mono (hmP i k) wsub⟩) (hf i)
  have e1 (i : Sh.StageIndex₂) : TwTest 𝔫 S V L 𝒱' V' jB aa i = (Sh.onComplexes (tensorLeft (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u))))).obj (V'.test (V'.alg V.𝒱 (kOff 𝔫 V V') fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) 0 (V'.ordRoots V.𝒱 (aa i))) := by
    unfold TwTest; rfl
  have e2 (i : Sh.StageIndex₂) : TwWhole 𝔫 S V L 𝒱' i = Sh.one.obj ((V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u))) ⊗ (Sh.ps 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K \ V.set) (𝔫.stageCharacter₂ L.y.st i))) := by
    unfold TwWhole; rfl
  let F : TwTest 𝔫 S V L 𝒱' V' jB aa ⟶ TwWhole 𝔫 S V L 𝒱' := fun i =>
    eqToHom (e1 i) ≫ stageMap (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u))) (Sh.ps 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K \ V.set) (𝔫.stageCharacter₂ L.y.st i)) _ (f i) ≫ eqToHom (e2 i).symm
  have isoF (i : Sh.StageIndex₂) : Sh.Isog (((p : Sh.TruncatedStageRing L.B i.1) ^ c) ^ (4 * B + 4)) ((Sh.tot (Sh.chains 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.idRel D.N (Sh.TruncatedStageRing L.B i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).map (F i)) := by
    have h1 := Sh.ChartFlagComparison.isog_right (Sh.ChartFlagComparison.isog_right (iso i)
      ((Sh.tot (Sh.chains 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.idRel D.N (Sh.TruncatedStageRing L.B i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).mapIso ((HomologicalComplex.singleMapHomologicalComplex (tensorLeft (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u)))) (ComplexShape.up ℤ) 0).app (Sh.ps 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K \ V.set) (𝔫.stageCharacter₂ L.y.st i)))))
      (eqToIso (congrArg (Sh.tot (Sh.chains 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.idRel D.N (Sh.TruncatedStageRing L.B i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).obj (e2 i).symm))
    refine (Sh.ChartFlagComparison.isog_left (eqToIso (congrArg (Sh.tot (Sh.chains 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.idRel D.N (Sh.TruncatedStageRing L.B i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).obj (e1 i))) ?_).2 h1
    simp only [F, stageMap_eq, Functor.map_comp, eqToHom_map, eqToIso.hom, Functor.mapIso_hom, Category.assoc]
  have ae : Sh.FactorsThroughGerm (L.f.comp (Sh.lim L.B)) := (Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim L.B)).comp L.f
  have hI := isogeny_patch_map (L.f.comp (Sh.lim L.B)) ae _ (((p : Sh.StageRingProduct (Sh.TruncatedStageRing L.B)) ^ c) ^ (4 * B + 4)) isoF
  have un : IsUnit ((L.f.comp (Sh.lim L.B)) (((p : Sh.StageRingProduct (Sh.TruncatedStageRing L.B)) ^ c) ^ (4 * B + 4))) := by
    rw [map_pow, map_pow, map_natCast]
    exact ((isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow _).pow _
  have he : Sh.IsHomotopyEquivalence ((wildPatchedComplex 𝔫 (L.f.comp (Sh.lim L.B))).map F) := by
    unfold wildPatchedComplex
    rw [patch_map]
    exact Sh.Isog.isHomotopyEquivalence_of_isog_of_isUnit hI un
  exact absent_of_homotopyEquiv ((wildPatchedComplex 𝔫 (L.f.comp (Sh.lim L.B))).map F) he _ _
    (fun k => (NatTrans.naturality _ F)) _ hT

end ArtinAllFieldsProofs.EfAuto.fa
