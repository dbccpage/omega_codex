import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.GenericPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.ClosedExtension

noncomputable section

open Classical

namespace PadicSections.G.ExtensionFixedField

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UniversalDomainBaseChange PadicSections.G.ExtensionGenericPoints PadicSections.G.ExtensionSeparable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {K' : IntermediateField K Ω}

def fixedIntermediateField₂ (σ : Ω ≃ₐ[K'] Ω) : IntermediateField K' Ω :=
  { AlgHom.equalizer (σ : Ω →ₐ[K'] Ω) (AlgHom.id K' Ω) with
    inv_mem' := fun x hx => by
      have hx' : σ x = x := hx
      show σ x⁻¹ = x⁻¹
      rw [map_inv₀, hx'] }

theorem mem_fixedIntermediateField₂ {σ : Ω ≃ₐ[K'] Ω} {x : Ω} : x ∈ fixedIntermediateField₂ σ ↔ σ x = x := Iff.rfl

theorem adjoin_coe_adjoin_baseChange (t : Set Ω) :
    IntermediateField.adjoin K' ((IntermediateField.adjoin K t : IntermediateField K Ω) : Set Ω) =
      IntermediateField.adjoin K' t := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have : IntermediateField.adjoin K t ≤ (IntermediateField.adjoin K' t).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin K' t
    exact fun x hx => this hx
  · exact IntermediateField.adjoin.mono _ _ _ (IntermediateField.subset_adjoin K t)

theorem sub_adj (F : IntermediateField K Ω) : F ≤ (IntermediateField.adjoin K' (F : Set Ω)).restrictScalars K :=
  fun _ ha => IntermediateField.subset_adjoin K' (F : Set Ω) ha

theorem adj_bot : IntermediateField.adjoin K' (((⊥ : IntermediateField K Ω)) : Set Ω) = ⊥ := by
  rw [IntermediateField.adjoin_eq_bot_iff]
  intro x hx
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
  exact IntermediateField.mem_bot.mpr ⟨algebraMap K K' r, (IsScalarTower.algebraMap_apply K K' Ω r).symm⟩

theorem ok_baseChange_of_trdeg_lt_aleph0 (p : ℕ) {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hU : IsUniversalDomain p K k Ω) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hK : Algebra.trdeg K K' < Cardinal.aleph0) :
    (Bcd T K').IsThetaVariety p (algebraicClosure K' Ω) h := by
  have hk : IsAlgClosure K k := hU.2.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have cl : ∀ L : IntermediateField K' Ω, IsAlgClosedFiniteTrdeg L → IsAlgClosedFiniteTrdeg (L.restrictScalars K) := fun L hL =>
    (cl_iff hK L).mp hL
  have k0s : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K' (algebraicClosure K' Ω) Ω) → s.IsSpecializationOver (k0 K k Ω) :=
    fun s hs c hc => hs c (k0_le hk c hc)
  refine
    { o1 := hT.o1
      o2 := hT.o2
      o3 := hT.o3
      o4 := ?_
      o5a := ?_
      o5b := fun X => trdeg_adjoin_baseChange_le (T.fl X) h (hT.o5b X)
      o5c := ?_
      o5d := ?_
      o5e := fun X σ hσ => hT.o5e X (rsK K' σ) (fun a ha => hσ a (sub_adj (T.fl X) ha))
      o5f := ?_
      o5g := ?_
      o5h := ?_
      o6a := fun L hL X hX => hT.o6a (L.restrictScalars K) (cl L hL) X ((fixed_baseChange_iff T L X).mp hX)
      o6b := ?_
      o6c := ?_
      o6d := ?_
      o7 := ?_
      o8 := ?_
      o9 := hT.o9
      o10 := fun L A f hL hA hf => hT.o10 (L.restrictScalars K) A f (cl L hL) ((fixed_baseChange_iff T L A).mp hA)
        ((Set.ext_iff.mp (sections_baseChange_eq T L A) f).mp hf)
      o11 := ?_
      o12 := fun m hm X a ha => isSeparable_adjoin_baseChange (T.fl (m • X)) (T.fl X) (hT.o12 m hm X) a ha
      o13 := ?_ }
  · intro σ
    obtain ⟨a, b, Q, hQ, c⟩ := hT.o4 (rsK K' σ)
    refine ⟨a, fun (X : T.M) => ?_, Q, hQ, c⟩
    show IntermediateField.adjoin K' (T.fl (rsK K' σ • X) : Set Ω) =
      (IntermediateField.adjoin K' (T.fl X : Set Ω)).map σ.toAlgHom
    rw [b X, IntermediateField.adjoin_map, IntermediateField.coe_map]
    rfl
  · intro X
    obtain ⟨t, ht⟩ := hT.o5a X
    refine ⟨t, ?_⟩
    show IntermediateField.adjoin K' (t : Set Ω) = IntermediateField.adjoin K' (T.fl X : Set Ω)
    rw [← ht, adjoin_coe_adjoin_baseChange]
  · intro y hy
    show IntermediateField.adjoin K' (T.fl y : Set Ω) = ⊥
    rw [hT.o5c y hy, adj_bot]
  · intro X Y
    show IntermediateField.adjoin K' (T.fl (X - Y) : Set Ω) ≤
      IntermediateField.adjoin K' (T.fl X : Set Ω) ⊔ IntermediateField.adjoin K' (T.fl Y : Set Ω)
    rw [IntermediateField.adjoin_le_iff]
    have h1 : T.fl (X - Y) ≤ (IntermediateField.adjoin K' (T.fl X : Set Ω) ⊔
        IntermediateField.adjoin K' (T.fl Y : Set Ω)).restrictScalars K :=
      (hT.o5d X Y).trans (sup_le (fun b hb => (le_sup_left : IntermediateField.adjoin K' (T.fl X : Set Ω) ≤ _)
        (sub_adj (T.fl X) hb)) (fun b hb => (le_sup_right : IntermediateField.adjoin K' (T.fl Y : Set Ω) ≤ _)
        (sub_adj (T.fl Y) hb)))
    exact fun a ha => h1 ha
  · intro X σ hσ a ha
    have h1 := hT.o5f X (rsK K' σ) hσ
    have h2 : IntermediateField.adjoin K' (T.fl X : Set Ω) ≤ fixedIntermediateField₂ σ := by
      rw [IntermediateField.adjoin_le_iff]
      exact fun b hb => mem_fixedIntermediateField₂.mpr (h1 b hb)
    exact mem_fixedIntermediateField₂.mp (h2 ha)
  · intro X L hX
    obtain ⟨e, he⟩ := hT.o5g X (L.restrictScalars K) (fun a ha => hX a (sub_adj (T.fl X) ha))
    refine ⟨e, ?_⟩
    show IntermediateField.adjoin K' (T.fl (p ^ e • X) : Set Ω) ≤ L
    rw [IntermediateField.adjoin_le_iff]
    exact fun a ha => he ha
  · intro X
    obtain ⟨L, hL, hX⟩ := hT.o5h X
    obtain ⟨L', hL', hle⟩ := cl_ext hK hΩ L hL
    exact ⟨L', hL', (fixed_baseChange_iff T L' X).mpr (fun σ hσ => hX σ (fun c hc => hσ c (hle hc)))⟩
  · intro L hL X hX
    obtain ⟨y, hy, h2⟩ := hT.o6b (L.restrictScalars K) (cl L hL) X (fun a ha => hX (sub_adj (T.fl X) ha))
    exact ⟨y, hy, (fixed_baseChange_iff T L _).mpr h2⟩
  · intro L hL
    obtain ⟨X, hX⟩ := hT.o6c (L.restrictScalars K) (cl L hL)
    exact ⟨X, (gen_iff T L h X).mpr hX⟩
  · intro L hL X hX
    obtain ⟨h1, h2⟩ := hT.o6d (L.restrictScalars K) (cl L hL) X ((gen_iff T L h X).mp hX)
    refine ⟨h1, fun Y => ?_⟩
    obtain ⟨s, hs, hsY, hg⟩ := h2 Y
    refine ⟨s, hs, hsY, fun hY => ?_⟩
    obtain ⟨σ, hσ, hσX⟩ := hg ((gen_iff T L h Y).mp hY)
    have h' : ∀ c ∈ K', σ c = c := fun c hc => hσ c (le_res L hc)
    refine ⟨lf σ h', fun a ha => hσ a ha, ?_⟩
    show rsK K' (lf σ h') • (show T.M from X) - (show T.M from Y) ∈ T.Λ
    rw [restrictScalarsAut_lift]
    exact hσX
  · intro r X
    obtain ⟨⟨Q, hQ, h1⟩, h2⟩ := hT.o7 r X
    refine ⟨⟨Q, hQ, fun v => ?_⟩, fun s hs => h2 s (k0s s hs)⟩
    have hle : (⨆ j, T.fl (X j)) ≤
        (⨆ j, IntermediateField.adjoin K' (T.fl (X j) : Set Ω)).restrictScalars K :=
      iSup_le (fun j a ha => (le_iSup (fun j => IntermediateField.adjoin K' (T.fl (X j) : Set Ω)) j)
        (sub_adj (T.fl (X j)) ha))
    exact hle (h1 v)
  · intro s hs
    obtain ⟨h1, h2⟩ := hT.o8 s (k0s s hs)
    exact ⟨h1, fun X L hL hb => (fixed_baseChange_iff T L _).mpr (h2 X (L.restrictScalars K) (cl L hL) hb)⟩
  · intro F N hN
    obtain ⟨A, hA, h2⟩ := hT.o11 F N hN
    exact ⟨A, fun σ hσ => hA (rsK K' σ) (fun c hc => hσ c (k0_le hk c hc)), h2⟩
  · obtain ⟨C, hC⟩ := hT.o13
    refine ⟨C, fun L n A hL hA hn => ?_⟩
    have := hC (L.restrictScalars K) n A (cl L hL) ((fixed_baseChange_iff T L A).mp hA) hn
    have e : (Bcd T K').Sec L n A = T.Sec (L.restrictScalars K) n A := sec_eq T L n A
    rw [e]
    exact this

end PadicSections.G.ExtensionFixedField
