import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Separability

noncomputable section

open Classical

namespace PadicSections.G.ConditionAscendsToExtension

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂ PadicSections.G.BaseChangeAdjoin PadicSections.G.BaseChangeTranscendenceDegree PadicSections.G.BaseChangeSeparable

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem condition_ascends_to_extension {p h : ℕ} (hU : IsUniversalDomain p K k Ω) (hk : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L)
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) : (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).IsThetaVariety p k h := by
  constructor
  case o1 => exact hT.o1
  case o2 => exact hT.o2
  case o3 => exact hT.o3
  case o4 =>
    intro σ
    obtain ⟨a, b, c⟩ := hT.o4 (restrictScalarsAutHom K k Ω σ)
    refine ⟨a, fun X => ?_, c⟩
    show IntermediateField.adjoin k (T.fl (restrictScalarsAutHom K k Ω σ • (show T.M from X)) : Set Ω) =
      (IntermediateField.adjoin k (T.fl X : Set Ω)).map σ.toAlgHom
    rw [b X, map_up]
  case o5a =>
    exact fun X => fg_up _ (hT.o5a X)
  case o5b =>
    intro X
    show Algebra.trdeg k (IntermediateField.adjoin k (T.fl X : Set Ω)) ≤ h
    rw [trdeg_up hU.2.1.isAlgebraic]; exact hT.o5b X
  case o5c =>
    intro y hy
    show IntermediateField.adjoin k (T.fl y : Set Ω) = ⊥
    rw [hT.o5c y hy, bot_up]
  case o5d =>
    intro X Y
    show IntermediateField.adjoin k (T.fl (X - Y) : Set Ω) ≤
      IntermediateField.adjoin k (T.fl X : Set Ω) ⊔ IntermediateField.adjoin k (T.fl Y : Set Ω)
    rw [le_up_iff]; exact le_trans (hT.o5d X Y) (sup_up _ _)
  case o5e =>
    exact fun X σ hσ => hT.o5e X (restrictScalarsAutHom K k Ω σ) (fun a ha => hσ a (IntermediateField.subset_adjoin k _ ha))
  case o5f =>
    exact fun X σ hσ => fix_adj σ _ (hT.o5f X (restrictScalarsAutHom K k Ω σ) hσ)
  case o5g =>
    intro X L hL
    obtain ⟨e, he⟩ := hT.o5g X (L.restrictScalars K)
      (fun a ha => hL a (IntermediateField.subset_adjoin k _ ha))
    exact ⟨e, (le_up_iff _ L).2 he⟩
  case o5h =>
    intro X
    obtain ⟨L, hL, hX⟩ := hT.o5h X
    refine ⟨ofK L (hk L hL), (cl_iff hU _).2 ?_, (fixed_algebraicBaseChange_iff T _ X).2 ?_⟩
    · rw [intermediateField_of_base_restrictScalars]; exact hL
    · rw [intermediateField_of_base_restrictScalars]; exact hX
  case o6a =>
    exact fun L hL X hX => hT.o6a (L.restrictScalars K) ((cl_iff hU L).1 hL) X ((fixed_algebraicBaseChange_iff T L X).1 hX)
  case o6b =>
    intro L hL X hX
    obtain ⟨y, hy, h2⟩ := hT.o6b (L.restrictScalars K) ((cl_iff hU L).1 hL) X ((le_up_iff _ L).1 hX)
    exact ⟨y, hy, (fixed_algebraicBaseChange_iff T L _).2 h2⟩
  case o6c =>
    intro L hL
    obtain ⟨X, hX⟩ := hT.o6c (L.restrictScalars K) ((cl_iff hU L).1 hL)
    exact ⟨X, (gen_iff T h L X).2 hX⟩
  case o6d =>
    intro L hL X hX
    obtain ⟨h1, h2⟩ := hT.o6d (L.restrictScalars K) ((cl_iff hU L).1 hL) X ((gen_iff T h L X).1 hX)
    refine ⟨h1, fun Y => ?_⟩
    obtain ⟨s, hs, h3, h4⟩ := h2 Y
    refine ⟨s, hs, h3, fun hY => ?_⟩
    obtain ⟨σ, hσ, h5⟩ := h4 ((gen_iff T h L Y).1 hY)
    have h0 : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (base_field_le_restrictScalars L hc)
    refine ⟨lft σ h0, fun a ha => hσ a ha, ?_⟩
    show restrictScalarsAutHom K k Ω (lft σ h0) • (show T.M from X) - (show T.M from Y) ∈ T.Λ
    rw [restrictScalarsAutHom_lift]; exact h5
  case o7 =>
    intro r X
    obtain ⟨⟨Q, hQ, h1⟩, h2⟩ := hT.o7 r X
    refine ⟨⟨Q, hQ, fun v => ?_⟩, fun s hs => h2 s ((ov_k0_self_iff s).1 hs)⟩
    have e := iSup_up (k := k) (fun j => T.fl (X j)) (h1 v)
    exact e
  case o8 =>
    intro s hs
    obtain ⟨h1, h2⟩ := hT.o8 s ((ov_k0_self_iff s).1 hs)
    exact ⟨h1, fun X L hL hb => (fixed_algebraicBaseChange_iff T L _).2 (h2 X (L.restrictScalars K) ((cl_iff hU L).1 hL) hb)⟩
  case o9 => exact hT.o9
  case o10 =>
    exact fun L A f hL hA hf => hT.o10 (L.restrictScalars K) A f ((cl_iff hU L).1 hL)
      ((fixed_algebraicBaseChange_iff T L A).1 hA) (by have e := sections_algebraicBaseChange_eq T L (show T.M from A); exact (Set.ext_iff.1 e f).1 hf)
  case o11 =>
    intro F N hN
    obtain ⟨A, hA, h1⟩ := hT.o11 F N hN
    exact ⟨A, (fx_upk_k0_iff T A).2 hA, h1⟩
  case o12 =>
    intro m hm X a ha
    show IsSeparable (IntermediateField.adjoin k (T.fl (m • X) : Set Ω)) a
    exact sep_adj _ _ (fun b hb => sep_up _ _ (le_up _) b (hT.o12 m hm X b hb)) a ha
  case o13 =>
    obtain ⟨C, hC⟩ := hT.o13
    refine ⟨C, fun L n A hL hA hn => ?_⟩
    have e := sec_eq T L n (show T.M from A)
    rw [e]
    exact hC (L.restrictScalars K) n A ((cl_iff hU L).1 hL) ((fixed_algebraicBaseChange_iff T L A).1 hA) hn

end PadicSections.G.ConditionAscendsToExtension
