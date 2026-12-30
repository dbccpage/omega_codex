import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.TwistedCurve
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FunctionFields
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PicardMap

noncomputable section

open Classical

namespace PadicSections.G.TwistPreservesModel

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv PadicSections.G.RiemannRochSpaceTransport PadicSections.G.TwistedFieldSpan
  PadicSections.G.TwistedFieldLift

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) (τ : Ω ≃+* Ω)

theorem twist_nInf_eq_divisorMap (N : ℤ) : (tw C τ).nInf N = dm (eT C τ) τ.symm (eT_alg C τ) (C.nInf N) := by
  ext W
  simp only [Cv.nInf, divisorMap_apply, Finsupp.smul_apply, Finsupp.single_apply]
  congr 1
  rw [Equiv.eq_symm_apply]

theorem mem_riemannRochSpace_divisorMap_iff (D : C.Dv) (y : TwF C τ) :
    y ∈ LSp (dm (eT C τ) τ.symm (eT_alg C τ) D) ↔ (eT C τ).symm y ∈ LSp D := by
  rw [mem_riemannRochSpace_iff_inL, mem_riemannRochSpace_iff_inL, inRiemannRochSpace_divisorMap_iff (eT C τ) τ.symm (eT_alg C τ), RingEquiv.apply_symm_apply]

theorem bot_iff (τk : k ≃+* k) (hτk : ∀ c, τ (algebraMap k Ω c) = algebraMap k Ω (τk c)) (a : Ω) :
    a ∈ (⊥ : IntermediateField k Ω) ↔ τ a ∈ (⊥ : IntermediateField k Ω) := by
  simp only [IntermediateField.mem_bot]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨τk c, (hτk c).symm⟩
  · rintro ⟨c, hc⟩
    refine ⟨τk.symm c, τ.injective ?_⟩
    rw [hτk, RingEquiv.apply_symm_apply, hc]

theorem isModel_twist (hC : C.IsCurveModel) (τk : k ≃+* k) (hτk : ∀ c, τ (algebraMap k Ω c) = algebraMap k Ω (τk c))
    (hc : ∀ σ : Ω ≃ₐ[k] Ω, ∀ a, σ (τ a) = τ (σ a)) : (tw C τ).IsCurveModel := by
  have he := eT_alg C τ
  have hek : ∀ c : k, (eT C τ).symm (algebraMap k (TwF C τ) c) = algebraMap k C.F (τk c) := by
    intro c
    rw [RingEquiv.symm_apply_eq, twistEquiv_algebraMap₂ C τ τk hτk, RingEquiv.symm_apply_apply]
  refine ⟨(PadicSections.G.FunctionFieldTransport.isFun_iff (eT C τ) τ.symm he).1 hC.1,
    (PadicSections.G.GenusTransportEquiv.genus_iff (eT C τ) τ.symm he _).1 hC.2.1, hC.2.2.1, fun c => ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [mem_F₀, hek]; exact hC.2.2.2.1 _
  · rw [eq_top_iff]
    intro y _
    rw [mem_twist_functionsOver_iff C τ ⊤ (fun _ => by simp), hC.2.2.2.2.1]; trivial
  · intro n x hx hli
    have h1 : LinearIndependent k (fun i => (eT C τ).symm (x i)) := linearIndependent_map_semilinearEquiv (eT C τ).symm τk hek x hli
    have h2 := hC.2.2.2.2.2.1 n _ (fun i => (mem_F₀ C τ _).1 (hx i)) h1
    have h3 := linearIndependent_map_semilinearEquiv (eT C τ) τ.symm he _ h2
    simpa using h3
  · intro σ
    refine ⟨fun a => ?_, fun f hf => ?_⟩
    · show eT C τ ((C.lift σ).σ ((eT C τ).symm (algebraMap Ω (TwF C τ) a))) = _
      rw [eT_symm_alg, (hC.2.2.2.2.2.2.1 σ).1, hc, algebraMap_twistedField_apply]
    · show eT C τ ((C.lift σ).σ ((eT C τ).symm f)) = f
      rw [(hC.2.2.2.2.2.2.1 σ).2 _ ((mem_F₀ C τ f).1 hf), RingEquiv.apply_symm_apply]
  · exact (Pt_iff C τ ⊥ (bot_iff τ τk hτk) C.inf).2 hC.2.2.2.2.2.2.2.1
  · intro V hV
    have hV' : (hq (eT C τ) τ.symm he).symm V ∈ C.κ.support := by
      rw [Finsupp.mem_support_iff] at hV ⊢
      exact hV
    have := (Pt_iff C τ ⊥ (bot_iff τ τk hτk) _).2 (hC.2.2.2.2.2.2.2.2.1 _ hV')
    simpa using this
  · show HDiv.deg (dm (eT C τ) τ.symm he C.κ) = _
    rw [PadicSections.G.GenusTransportEquiv.hdeg]; exact hC.2.2.2.2.2.2.2.2.2.1
  · intro N
    rw [twist_nInf_eq_divisorMap]
    ext y
    rw [mem_riemannRochSpace_divisorMap_iff]
    have hset : (LSp (dm (eT C τ) τ.symm he (C.nInf N)) : Set (TwF C τ)) ∩ (tw C τ).F₀ =
        (eT C τ) '' ((LSp (C.nInf N) : Set C.F) ∩ C.F₀) := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(eT C τ).symm z, ⟨(mem_riemannRochSpace_divisorMap_iff C τ _ z).1 h1, (mem_F₀ C τ z).1 h2⟩, by simp⟩
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        exact ⟨(mem_riemannRochSpace_divisorMap_iff C τ _ _).2 (by simpa using h1), (mem_F₀ C τ _).2 (by simpa using h2)⟩
    show _ ↔ y ∈ Submodule.span Ω ((LSp (dm (eT C τ) τ.symm he (C.nInf N)) : Set (TwF C τ)) ∩
      (tw C τ).F₀)
    rw [hset, span_iff (eT C τ) τ.symm he, ← hC.2.2.2.2.2.2.2.2.2.2 N]

theorem labelledCurveModuli_twist (hC : C.IsCurveModelWithThetaCharacteristic) (τk : k ≃+* k) (hτk : ∀ c, τ (algebraMap k Ω c) = algebraMap k Ω (τk c))
    (hc : ∀ σ : Ω ≃ₐ[k] Ω, ∀ a, σ (τ a) = τ (σ a)) : (tw C τ).IsCurveModelWithThetaCharacteristic := by
  refine ⟨isModel_twist C τ hC.1 τk hτk hc, ?_⟩
  show Module.finrank Ω (LSp (2 • dm (eT C τ) τ.symm (eT_alg C τ) C.κ)) = C.g
  rw [← PadicSections.G.DivisorClassMap.divisorMap_nsmul, finrank_riemannRochSpace_divisorMap]
  exact hC.2

end PadicSections.G.TwistPreservesModel
