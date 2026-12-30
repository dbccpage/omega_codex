import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.TwistedField

noncomputable section

open Classical

namespace PadicSections.G.TwistedFieldLift

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv PadicSections.G.TwistedFieldSpan

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem eT_symm_alg (C : Cv k Ω) (τ : Ω ≃+* Ω) (a : Ω) :
    (eT C τ).symm (algebraMap Ω (TwF C τ) a) = algebraMap Ω C.F (τ a) := by
  rw [algebraMap_twistedField_apply, RingEquiv.symm_apply_apply]

def twistedLift (C : Cv k Ω) (τ : Ω ≃+* Ω) (σ : Ω ≃ₐ[k] Ω) : B.ConstantPreservingAut₃ Ω (TwF C τ) where
  σ := (eT C τ).symm.trans ((C.lift σ).σ.trans (eT C τ))
  keep := fun c => by
    obtain ⟨c', h⟩ := (C.lift σ).keep (τ c)
    refine ⟨τ.symm c', ?_⟩
    show eT C τ ((C.lift σ).σ ((eT C τ).symm (algebraMap Ω (TwF C τ) c))) = _
    rw [eT_symm_alg, h, eT_alg]
  keep_symm := fun c => by
    obtain ⟨c', h⟩ := (C.lift σ).keep_symm (τ c)
    refine ⟨τ.symm c', ?_⟩
    show eT C τ ((C.lift σ).σ.symm ((eT C τ).symm (algebraMap Ω (TwF C τ) c))) = _
    rw [eT_symm_alg, h, eT_alg]

abbrev tw (C : Cv k Ω) (τ : Ω ≃+* Ω) : Cv k Ω where
  F := TwF C τ
  F₀ := C.F₀.map (eT C τ).toRingHom
  g := C.g
  inf := hq (eT C τ) τ.symm (eT_alg C τ) C.inf
  κ := dm (eT C τ) τ.symm (eT_alg C τ) C.κ
  lift := twistedLift C τ

variable (C : Cv k Ω) (τ : Ω ≃+* Ω)

theorem mem_F₀ (y : (tw C τ).F) : y ∈ (tw C τ).F₀ ↔ (eT C τ).symm y ∈ C.F₀ := by
  show y ∈ C.F₀.map (eT C τ).toRingHom ↔ _
  rw [Subfield.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem lift_apply (σ : Ω ≃ₐ[k] Ω) (y : (tw C τ).F) :
    ((tw C τ).lift σ).σ y = eT C τ ((C.lift σ).σ ((eT C τ).symm y)) := rfl

theorem mem_twist_functionsOver_iff (L : IntermediateField k Ω) (hL : ∀ a, a ∈ L ↔ τ a ∈ L) (y : (tw C τ).F) :
    y ∈ (tw C τ).FunctionSubfieldOver L ↔ (eT C τ).symm y ∈ C.FunctionSubfieldOver L := by
  have hset : ((tw C τ).F₀ : Set (tw C τ).F) ∪ algebraMap Ω (tw C τ).F '' (L : Set Ω) =
      (eT C τ).toRingHom '' ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (L : Set Ω)) := by
    ext z
    constructor
    · rintro (hz | ⟨a, ha, rfl⟩)
      · exact ⟨(eT C τ).symm z, Or.inl ((mem_F₀ C τ z).1 hz), by simp⟩
      · exact ⟨algebraMap Ω C.F (τ a), Or.inr ⟨τ a, (hL a).1 ha, rfl⟩, rfl⟩
    · rintro ⟨x, hx | ⟨b, hb, rfl⟩, rfl⟩
      · exact Or.inl ((mem_F₀ C τ _).2 (by simpa using hx))
      · refine Or.inr ⟨τ.symm b, (hL _).2 (by simpa using hb), ?_⟩
        show algebraMap Ω (TwF C τ) (τ.symm b) = eT C τ (algebraMap Ω C.F b)
        rw [eT_alg]
  have h2 : (tw C τ).FunctionSubfieldOver L = (C.FunctionSubfieldOver L).map (eT C τ).toRingHom := by
    unfold Cv.FunctionSubfieldOver
    rw [RingHom.map_field_closure, ← hset]
  rw [h2, Subfield.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem Pt_iff (L : IntermediateField k Ω) (hL : ∀ a, a ∈ L ↔ τ a ∈ L) (V : C.CurvePlace₂) :
    (tw C τ).IsRationalPointOver L (hq (eT C τ) τ.symm (eT_alg C τ) V) ↔ C.IsRationalPointOver L V := by
  unfold Cv.IsRationalPointOver
  constructor
  · rintro ⟨⟨t, ht, hu⟩, h2⟩
    refine ⟨⟨(eT C τ).symm t, (mem_twist_functionsOver_iff C τ L hL t).1 ht, ?_⟩, fun f hf hfV => ?_⟩
    · rw [unif_iff (eT C τ) τ.symm (eT_alg C τ)]
      simpa using hu
    · obtain ⟨a, ha, hv⟩ := h2 (eT C τ f) ((mem_twist_functionsOver_iff C τ L hL _).2 (by simpa using hf))
        (by rw [hq_val_eq_comap, ValuationSubring.mem_comap]; simpa using hfV)
      rw [hq_val_eq_comap, comap_valuation_lt_one_iff₁₄, map_sub, eT_symm_alg, RingEquiv.symm_apply_apply] at hv
      refine ⟨τ a, (hL a).1 ha, hv⟩
  · rintro ⟨⟨t, ht, hu⟩, h2⟩
    refine ⟨⟨eT C τ t, (mem_twist_functionsOver_iff C τ L hL _).2 (by simpa using ht),
      (unif_iff (eT C τ) τ.symm (eT_alg C τ) V t).1 hu⟩, fun f hf hfV => ?_⟩
    have hfV' : (eT C τ).symm f ∈ V.1 := by
      rw [hq_val_eq_comap, ValuationSubring.mem_comap] at hfV; exact hfV
    obtain ⟨a, ha, hv⟩ := h2 _ ((mem_twist_functionsOver_iff C τ L hL f).1 hf) hfV'
    refine ⟨τ.symm a, (hL _).2 (by simpa using ha), ?_⟩
    rw [hq_val_eq_comap, comap_valuation_lt_one_iff₁₄, map_sub, eT_symm_alg, RingEquiv.apply_symm_apply]
    exact hv

end PadicSections.G.TwistedFieldLift
