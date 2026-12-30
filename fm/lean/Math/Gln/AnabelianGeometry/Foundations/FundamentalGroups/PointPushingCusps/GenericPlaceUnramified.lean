import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushingCusps.CuspLifting
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumGalois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.CompositumUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.FrobeniusOnInertia

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField

theorem genericInertiaFixesLowerTower_top {K K' : Type} [Field K] [Field K'] (f : K →+* K') :
    (⊤ : ValuationSubring K').comap f = ⊤ := by
  ext a; simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top]

theorem genericInertiaFixesLowerTower_notS {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field F] [Algebra A F] [Algebra L F] (S : Set (HPlace k L)) (P : HPlace A F)
    (hP : ∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) :
    P ∉ ConstantPlacesOver k L A F S := by
  rintro ⟨V, -, hV⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun a _ => h a)
  apply ha
  rw [← hV, ValuationSubring.mem_comap]
  have h1 : algebraMap L F a - algebraMap A F (algebraMap L A a) ∈ P.1 :=
    (P.1.valuation_le_one_iff _).1 (hP a).le
  have h2 := P.1.add_mem _ _ h1 (P.2.1 (algebraMap L A a))
  rwa [sub_add_cancel] at h2


theorem genericInertiaFixesLowerTower_layer {k L A F AA : Type} [Field k] [Field L] [Algebra k L]
    [Field A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F]
    [Algebra L F] [Field AA]
    [Algebra F AA] [Algebra L AA] [IsScalarTower L F AA] [IsAlgClosed AA]
    (hagree : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (S : Set (HPlace k L)) (T : IntermediateField L A) (M : IntermediateField F AA)
    (io : T →+* M) (hio : ∀ a : L, io (algebraMap L T a) = algebraMap F M (algebraMap L F a))
    (P : HPlace A F)
    (hP : ∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1)
    (W : ValuationSubring M) (hWA : ∀ c : A, algebraMap F M (algebraMap A F c) ∈ W)
    (hWP : W.comap (algebraMap F M) = P.1) (σ : M ≃ₐ[F] M) (hin : σ ∈ galoisInertiaSet F M W)
    (E : IntermediateField L A) [FiniteDimensional L E] [IsGalois L E]
    (hE : twUnramOff k L A S E) (hET : E ≤ T) (x : A) (hx : x ∈ E) :
    σ (io ⟨x, hET hx⟩) = io ⟨x, hET hx⟩ := by
  let ιa : E →ₐ[L] AA :=
    { toRingHom := (M.val : M →+* AA).comp (io.comp (inclusion hET).toRingHom)
      commutes' := fun a => by
        change M.val (io ((inclusion hET) (algebraMap L E a))) = algebraMap L AA a
        rw [AlgHom.commutes, hio, IsScalarTower.algebraMap_apply L F AA]
        rfl }
  have hKM : adjoin F (Set.range ιa) ≤ M := by
    rw [adjoin_le_iff]
    rintro _ ⟨e, rfl⟩
    exact (io _).2
  obtain ⟨hfd, hgal⟩ := isGalois_adjoin_range_embedding (F := F) ιa
  have hunK := unramifiedOff_adjoin_range_embedding (k := k) (F := F) (AA := AA) hagree S E hE ιa
  let _ : Algebra (adjoin F (Set.range ιa)) M := (inclusion hKM).toRingHom.toAlgebra
  have : IsScalarTower F (adjoin F (Set.range ιa)) M :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  let σK := σ.restrictNormal (adjoin F (Set.range ιa))
  have hσK : ∀ y, algebraMap (adjoin F (Set.range ιa)) M (σK y) =
      σ (algebraMap (adjoin F (Set.range ιa)) M y) := fun y =>
    AlgEquiv.restrictNormal_commutes σ _ y
  let W0 := W.comap (algebraMap (adjoin F (Set.range ιa)) M)
  have hW0F : W0.comap (algebraMap F _) = P.1 := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hWP]
  have hW0 : W0 ≠ ⊤ := fun h => P.2.2 (by rw [← hW0F, h, genericInertiaFixesLowerTower_top])
  have hA0 : ∀ c : A, algebraMap F (adjoin F (Set.range ιa)) (algebraMap A F c) ∈ W0 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hWA c
  have hnS : ¬ twOverSet A F (ConstantPlacesOver k L A F S) _ W0 := by
    rintro ⟨V0, hV0, hV0e⟩
    apply genericInertiaFixesLowerTower_notS S P hP
    have : V0 = P := Subtype.ext (hV0e.symm.trans hW0F)
    exact this ▸ hV0
  have hinK : σK ∈ galoisInertiaSet F _ W0 := by
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hσK]
      exact hin.1 _
    · rw [valuation_comap_lt_one_iff₉, map_sub, hσK]
      exact hin.2 _ ha
  have h1 : σK = 1 := by
    have h := hunK W0 hW0 hA0 hnS
    rw [h] at hinK
    exact hinK
  have hxK : algebraMap (adjoin F (Set.range ιa)) M
      ⟨ιa ⟨x, hx⟩, subset_adjoin F _ ⟨⟨x, hx⟩, rfl⟩⟩ = io ⟨x, hET hx⟩ := Subtype.ext rfl
  rw [← hxK, ← hσK, h1]
  rfl


theorem genericInertiaFixesLowerTower_fix {L A F AA : Type} [Field L] [Field A] [Algebra L A] [Field F]
    [Field AA] [Algebra F AA] (T : IntermediateField L A) (M : IntermediateField F AA)
    (io : T →+* M) (hio : ∀ a : L, ∃ f : F, io (algebraMap L T a) = algebraMap F M f)
    (σ : M ≃ₐ[F] M) {ι : Type} (Es : ι → IntermediateField L A) (hEs : ∀ i, Es i ≤ T)
    (h : ∀ i (x : A) (hx : x ∈ Es i), σ (io ⟨x, hEs i hx⟩) = io ⟨x, hEs i hx⟩)
    (hT : T ≤ ⨆ i, Es i) (y : T) : σ (io y) = io y := by
  let Fx : IntermediateField L A :=
    { carrier := {a | ∃ h : a ∈ T, σ (io ⟨a, h⟩) = io ⟨a, h⟩}
      mul_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        refine ⟨T.mul_mem ha hb, ?_⟩
        have e : (⟨a * b, T.mul_mem ha hb⟩ : T) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [e, map_mul, map_mul, ea, eb]
      one_mem' := ⟨T.one_mem, by
        have e : (⟨1, T.one_mem⟩ : T) = 1 := rfl
        rw [e, map_one, map_one]⟩
      add_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        refine ⟨T.add_mem ha hb, ?_⟩
        have e : (⟨a + b, T.add_mem ha hb⟩ : T) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [e, map_add, map_add, ea, eb]
      zero_mem' := ⟨T.zero_mem, by
        have e : (⟨0, T.zero_mem⟩ : T) = 0 := rfl
        rw [e, map_zero, map_zero]⟩
      algebraMap_mem' := fun a => ⟨T.algebraMap_mem a, by
        have e : (⟨algebraMap L A a, T.algebraMap_mem a⟩ : T) = algebraMap L T a := rfl
        obtain ⟨f, hf⟩ := hio a
        rw [e, hf, AlgEquiv.commutes]⟩
      inv_mem' := by
        rintro a ⟨ha, ea⟩
        refine ⟨T.inv_mem ha, ?_⟩
        have e : (⟨a⁻¹, T.inv_mem ha⟩ : T) = (⟨a, ha⟩ : T)⁻¹ := rfl
        rw [e, map_inv₀, map_inv₀, ea] }
  have hle : T ≤ Fx := hT.trans (iSup_le fun i x hx => ⟨hEs i hx, h i x hx⟩)
  obtain ⟨hy, ey⟩ := hle y.2
  exact ey

theorem genericInertiaFixesLowerTower_main : GenericInertiaFixesLowerTower := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAl hl hl0 S hT io hio P hP W hWP σ hσ y
  have : IsAlgClosed AA := hAA
  let _ : Algebra L AA := ((algebraMap F AA).comp (algebraMap L F)).toAlgebra
  have : IsScalarTower L F AA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hl0A : (l : A) ≠ 0 := by
    intro h
    apply hl0
    apply (algebraMap k A).injective
    rw [map_natCast, h, map_zero]
  have hbase : twBase A F AA l :=
    ⟨hB.2.2.1, baseChangeCurveIsFunctionField_holds k L A F hB, hAA, hAl, hl, hl0A⟩
  have hin : σ ∈ galoisInertiaSet F _ W.1 := by
    have := stabilizerEqInertia_holds A F AA l (ConstantAndGenericPlaces k L A F S) hbase W
    rw [← this]
    exact hσ
  exact genericInertiaFixesLowerTower_fix _ _ io (fun a => ⟨_, hio a⟩) σ
    (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1)
    (fun E => le_iSup (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1) E)
    (fun E x hx => by
      have := E.2.1
      have := E.2.2.1
      exact genericInertiaFixesLowerTower_layer hB.2.2.2.2.1 S _ _ io hio P hP W.1 W.2.2 hWP σ hin
        E.1 E.2.2.2.2 _ x hx)
    le_rfl y

end G
end PadicSections
