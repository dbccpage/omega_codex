import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus

noncomputable section

namespace PadicSections
namespace G
namespace TwistedConstantsFunctionField

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

abbrev twA (σ : k ≃+* k) : Algebra k L := ((algebraMap k L).comp (σ : k →+* k)).toAlgebra

theorem twistedAlgebra_algebraMap (σ : k ≃+* k) (c : k) : @algebraMap k L _ _ (twA σ) c = algebraMap k L (σ c) := rfl

def twistedConstantsPlace (σ : k ≃+* k) (V : HPlace k L) : @HPlace k L _ _ (twA σ) :=
  ⟨V.1, fun c => V.2.1 (σ c), V.2.2⟩

@[simp] theorem twistedConstantsPlace_val (σ : k ≃+* k) (V : HPlace k L) : (twistedConstantsPlace σ V).1 = V.1 := rfl

theorem twistedConstantsPlace_inj (σ : k ≃+* k) : Function.Injective (twistedConstantsPlace (L := L) σ) := fun _ _ h =>
  Subtype.ext (congrArg (fun P : @HPlace k L _ _ (twA σ) => P.1) h)

theorem overSet_iff (σ : k ≃+* k) (T : Set (HPlace k L)) (E : Type) [Field E] [Algebra L E]
    (W : ValuationSubring E) :
    @twOverSet k L _ _ (twA σ) (twistedConstantsPlace σ '' T) E _ _ W ↔ twOverSet k L T E W := by
  constructor
  · rintro ⟨V, ⟨V0, hV0, rfl⟩, h⟩
    exact ⟨V0, hV0, h⟩
  · rintro ⟨V0, hV0, h⟩
    exact ⟨twistedConstantsPlace σ V0, ⟨V0, hV0, rfl⟩, h⟩

theorem consts_iff (σ : k ≃+* k) (E : Type) [Field E] [Algebra L E] (W : ValuationSubring E) :
    (∀ c : k, algebraMap L E (@algebraMap k L _ _ (twA σ) c) ∈ W) ↔
      ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W := by
  constructor
  · intro h c
    have := h (σ.symm c)
    rwa [twistedAlgebra_algebraMap, RingEquiv.apply_symm_apply] at this
  · intro h c
    exact h (σ c)

theorem unram_iff (σ : k ≃+* k) (T : Set (HPlace k L)) (E : IntermediateField L A) :
    @twUnramOff k L A _ _ (twA σ) _ _ (twistedConstantsPlace σ '' T) E ↔ twUnramOff k L A T E := by
  unfold twUnramOff
  constructor
  · intro H W hW hc hno
    exact H W hW ((consts_iff σ E W).2 hc) (fun h => hno ((overSet_iff σ T E W).1 h))
  · intro H W hW hc hno
    exact H W hW ((consts_iff σ E W).1 hc) (fun h => hno ((overSet_iff σ T E W).2 h))

theorem tower_twistedConstants_eq (σ : k ≃+* k) (l : ℕ) (T : Set (HPlace k L)) :
    @twT k L A _ _ (twA σ) _ _ l (twistedConstantsPlace σ '' T) = twT k L A l T := by
  unfold twT
  apply le_antisymm
  · refine iSup_le fun E => le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1,
      (unram_iff σ T E.1).1 E.2.2.2.2⟩ le_rfl
  · refine iSup_le fun E => le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1,
      (unram_iff σ T E.1).2 E.2.2.2.2⟩ le_rfl

theorem range_tw {n : ℕ} (σ : k ≃+* k) (S : Fin n → HPlace k L) :
    Set.range (fun i => twistedConstantsPlace σ (S i)) = twistedConstantsPlace σ '' Set.range S := by
  rw [← Set.range_comp]; rfl

theorem isFunField_tw (σ : k ≃+* k) (h : IsFunField k L) : @IsFunField k L _ _ (twA σ) :=
  @UnivA.isFunField_transfer k L k L _ _ _ _ _ (twA σ) σ.symm (RingEquiv.refl L)
    (fun c => by rw [twistedAlgebra_algebraMap, RingEquiv.apply_symm_apply]; rfl) h

section Genus

variable {K F K' F' : Type} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']

theorem isGenus_transfer (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) {g : ℤ} (hg : IsGenus K F g) :
    IsGenus K' F' g := by
  have h' := UnivA.ringEquiv_symm_algebraMap eK eF h
  refine ⟨fun D' => ?_, ?_⟩
  · obtain ⟨hfin, hle⟩ := hg.1 (D'.mapDomain (UnivB.pmap eK.symm eF.symm h'))
    let j0 := UnivC.lequiv eK.symm eF.symm h' D'
    have hc0 : ∀ (r : K') (m : LSp D'), j0 (r • m) = eK.symm r • j0 m := fun r m =>
      Subtype.ext (UnivA.ringEquiv_map_smul_of_algebraMap_comm eK.symm eF.symm h' r (m : F'))
    have hc1 : ∀ (r : K) m, j0.symm (r • m) = eK r • j0.symm m := by
      intro r m
      apply j0.injective
      rw [hc0, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
    have hr := UnivA.finrank_semi eK.symm j0 hc0
    refine ⟨UnivA.finite_semi eK j0.symm hc1, ?_⟩
    rw [hr, ← UnivC.deg_map eK.symm eF.symm h' D']
    exact hle
  · obtain ⟨D, hD⟩ := hg.2
    refine ⟨D.mapDomain (UnivB.pmap eK eF h), ?_⟩
    have hc : ∀ (r : K) (m : LSp D), UnivC.lequiv eK eF h D (r • m) = eK r • UnivC.lequiv eK eF h D m :=
      fun r m => Subtype.ext (UnivA.ringEquiv_map_smul_of_algebraMap_comm eK eF h r (m : F))
    rw [UnivC.deg_map eK eF h, ← UnivA.finrank_semi eK (UnivC.lequiv eK eF h D) hc]
    exact hD

end Genus

theorem isGenus_tw_iff (σ : k ≃+* k) (g : ℤ) : @IsGenus k L _ _ (twA σ) g ↔ IsGenus k L g := by
  constructor
  · intro h
    exact @isGenus_transfer k L k L _ _ (twA σ) _ _ _ σ (RingEquiv.refl L) (fun c => rfl) g h
  · intro h
    exact @isGenus_transfer k L k L _ _ _ _ _ (twA σ) σ.symm (RingEquiv.refl L)
      (fun c => by rw [twistedAlgebra_algebraMap, RingEquiv.apply_symm_apply]; rfl) g h

theorem twHypS_tw (σ : k ≃+* k) (T : Set (HPlace k L)) (h : twHypS T) :
    @twHypS k L _ _ (twA σ) (twistedConstantsPlace σ '' T) := by
  refine ⟨h.1.image _, fun g hg => ?_⟩
  rw [Set.ncard_image_of_injective _ (twistedConstantsPlace_inj σ)]
  exact h.2 g ((isGenus_tw_iff σ g).1 hg)

theorem isHyperbolicCurveData_tw {n : ℕ} (σ : k ≃+* k) (g : ℕ) (S : Fin n → HPlace k L) (h : HR.IsHyperbolicCurveData k L A g S) :
    @HR.IsHyperbolicCurveData k L A _ _ (twA σ) _ _ n g (fun i => twistedConstantsPlace σ (S i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨isFunField_tw σ h1, (isGenus_tw_iff σ _).2 h2, fun i j hij => h3 (twistedConstantsPlace_inj σ hij), ?_, h5, h6⟩
  rw [range_tw]
  exact twHypS_tw σ _ h4

end TwistedConstantsFunctionField
end G
end PadicSections
