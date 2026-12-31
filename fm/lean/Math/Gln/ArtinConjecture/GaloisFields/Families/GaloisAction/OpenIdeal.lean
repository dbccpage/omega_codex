import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LocalOperators
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part05
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part03
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.Invariance
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisPOperator
open ArtinGalois.Fam CategoryTheory
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

theorem core (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (hId : OpenId 𝔞) :
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc →
    ∀ (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
    ∀ (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
        (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ →
        (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))),
      (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w)) →
      (∀ w i, i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) →
      (∀ w i, i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) →
    ∀ (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) φ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ →
    ∃ σ : Equiv.Perm (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ⊕
        (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)))),
      (∀ u, (σ u).isLeft = u.isLeft) ∧ ∀ u, ∃ s : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ,
        galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ Sum.elim (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) (σ u) =
          (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • (Sum.elim (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM) u ≫
            galMapI D c W0 n 𝔞 cc γ hγ' φ) := by
  obtain ⟨c1, hc1⟩ := galoisNebentypusOfLocalNorm_holds adLoc_holds strSwap_holds locNorm_holds B D c n 𝔞 hId
  obtain ⟨c2, hc2⟩ := levelActionOnCoefficientsExistsAllBases_holds B D c W0 n 𝔞 hId
  refine ⟨max 1 (max c1 c2), fun cc hcc πU hπ ψU ψP ψM hU hP hM γ hγ hγ' φ hφ => ?_⟩
  obtain ⟨⟨a, ha⟩, -⟩ := adUniqEx_holds B D γ hγ
  obtain ⟨⟨P, hPerm, hPV⟩, -⟩ := permUniqEx_holds B D c W0 γ hγ
  have hsub : ∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc := fun u hu =>
    galStabIn_holds B D n cc γ hγ (le_of_max_le_left hcc) u hu a ha.1
  have X : Ctx c W0 n 𝔞 cc γ hγ a P :=
    ⟨⟨hId, le_of_max_le_left hcc, hc2 cc (le_of_max_le_right (le_of_max_le_right hcc))⟩, ha, hPerm,
      fun u => (galStab_holds B D n cc γ hγ a ha hsub u).symm,
      hc1 cc (le_of_max_le_left (le_of_max_le_right hcc)) γ hγ a ha hsub, hPV⟩
  have hf := hφ a P X.hP ha.1 ha.2 hPerm
  choose tgt ψw hm using fun w : RamanujanSelberg.Pl D.K => move_ex (hγ := hγ) ha w
  have hbij : ∀ (Z : Set (RamanujanSelberg.Pl D.F)), {w | D.LiesAbovePlaceSet₂ Z w}.Finite →
      ∃ e : Equiv.Perm {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w}, ∀ w, (e w).1 = tgt w.1 := by
    intro Z hZ
    haveI : Finite {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w} := hZ.to_subtype
    let f : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w} → {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w} :=
      fun w => ⟨tgt w.1, (ArtinGaloisProofs.LevelGaloisStability.In_iff (hm w.1).rel Z).2 w.2⟩
    have hinj : Function.Injective f := fun x y hxy => by
      have h0 : tgt x.1 = tgt y.1 := congrArg Subtype.val hxy
      have key : ∀ (v : RamanujanSelberg.Pl D.K) (φy : y.1.adicCompletion D.K ≃+* v.adicCompletion D.K),
          Move a γ hγ y.1 v φy → tgt x.1 = v → x.1 = y.1 := by
        intro v φy hy hv
        subst hv
        exact (hm x.1).src hy
      exact Subtype.ext (key _ _ (hm y.1) h0)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun w => rfl⟩
  obtain ⟨eP, heP⟩ := hbij D.P ((ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset fun w hw =>
    ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inl (Or.inr hv)) hw)
  obtain ⟨eR, heR⟩ := hbij (D.AuxiliaryPlaceSet₂ n) ((ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset fun w hw =>
    ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inr hv) hw)
  have mv : ∀ (w w' : RamanujanSelberg.Pl D.K), w' = tgt w → ∃ p, Move a γ hγ w w' p := by
    rintro w w' rfl
    exact ⟨_, hm w⟩
  have cP : ∀ w i, i ≤ B.b + 1 → galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (ψP (eR w) i) =
      cochainMapOfHom D (ψP w i) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ := fun w i hi => by
    obtain ⟨p, hp⟩ := mv w.1 _ (heR w)
    exact rn_op X hf hp w.2 i (hP w i hi).2 (hP (eR w) i hi).2
  have cM : ∀ w i, i ≤ B.b → galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D (ψM (eR w) i) =
      cochainMapOfHom D (ψM w i) ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ := fun w i hi => by
    obtain ⟨p, hp⟩ := mv w.1 _ (heR w)
    exact rn_op X hf hp w.2 _ (hM w i hi).2 (hM (eR w) i hi).2
  have hN : ∀ w, Ideal.absNorm (eR w).1.asIdeal = Ideal.absNorm w.1.asIdeal := fun w => by
    obtain ⟨p, hp⟩ := mv w.1 _ (heR w)
    exact absNorm_rel hp.rel
  refine ⟨Equiv.sumCongr (Equiv.sumCongr eP eR)
    (Equiv.sumCongr (Equiv.prodCongr eR (Equiv.refl _)) (Equiv.prodCongr eR (Equiv.refl _))),
    fun u => by rcases u with (_ | _) | (_ | _) <;> rfl, fun u => ?_⟩
  rcases u with (w | w) | (⟨w, i⟩ | ⟨w, i⟩)
  · obtain ⟨p, hp⟩ := mv w.1 _ (heP w)
    exact p_op X hf hp w.2 (hπ w) (hπ (eP w)) (hU w) (hU (eP w))
  · refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    exact cP w _ le_rfl
  · refine ⟨1, ?_⟩
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      id_eq, Sum.elim_inl, Sum.elim_inr, N3, Units.val_one, one_smul, hN]
    rw [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp,
      Linear.smul_comp, Category.comp_id, Category.id_comp, cP w i.val (Nat.lt_succ_iff.1 i.2)]
  · refine ⟨1, ?_⟩
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      id_eq, Sum.elim_inl, Sum.elim_inr, N3, Units.val_one, one_smul, hN]
    rw [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp,
      Linear.smul_comp, cP w _ le_rfl, cM w i.val (Nat.lt_succ_iff.1 i.2)]

end ArtinGaloisProofs.GaloisPOperator
