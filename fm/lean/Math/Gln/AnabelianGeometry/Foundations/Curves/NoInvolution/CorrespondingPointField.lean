import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.FunctionFieldAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ThetaDivisorPush

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CorrespondingPointField

open FunctionFieldAutomorphism

def GenericPartnerFieldEq : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic → ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h →
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → I1 k C T π → ∀ (N : ℕ) (c : ZarhinThetaJacobians.ThetaQuotientGroup T), N ≠ 0 →
    (∀ V : C.CurvePlace₂, ∃ V' : C.CurvePlace₂, N • (π V + π V') = c) →
  ∀ P V' : C.CurvePlace₂, C.IsGenericPointOver (k0 k k Ω) P → C.IsGenericPointOver (k0 k k Ω) V' → N • (π P + π V') = c →
  ∀ σ : Ω ≃ₐ[k] Ω, (∀ a ∈ k0 k k Ω, σ a = a) → C.gp σ P = V' →
    C.ptF (k0 k k Ω) V' = C.ptF (k0 k k Ω) P

theorem invCore (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) (hExt : FieldMapExtensionStatement.Ext) (hA : GenericPartnerFieldEq) :
    CurveInvolutionExistence.InvCore := by
  intro p k Ω _ _ _ hp hU C hC hMd h T hT π hπ hI N c hN hc P V' hP hV' hPV σ hσ hσP
  have hAe := hA p k Ω hp hU C hC hMd h T hT π hπ hI N c hN hc P V' hP hV' hPV σ hσ hσP
  obtain ⟨w, hw⟩ := omega_ex hCf hGn hGv hp hU hC hP hV' hAe
  let ι : FunctionsOverBase C →+* C.F := (C.FunctionSubfieldOver (k0 k k Ω)).subtype
  have hF0 : ∀ f ∈ C.F₀, f ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun f hf => Subfield.subset_closure (Or.inl hf)
  have hFL0 : ∀ f ∈ C.FunctionSubfieldOver (k0 k k Ω), f ∈ C.F₀ := by
    intro f hf
    refine (Subfield.closure_le.2 ?_) hf
    rintro x (hx | ⟨a, ⟨c', rfl⟩, rfl⟩)
    · exact hx
    · change algebraMap Ω C.F (algebraMap k Ω c') ∈ C.F₀
      rw [← IsScalarTower.algebraMap_apply]
      exact hC.2.2.2.1 c'
  have hι : ∀ c : k, ι (algebraMap k (FunctionsOverBase C) c) = algebraMap Ω C.F (algebraMap k Ω c) := fun c => rfl
  have hcl : Subfield.closure (Set.range (algebraMap Ω C.F) ∪ Set.range ι) = ⊤ := by
    rw [eq_top_iff, ← hC.2.2.2.2.1]
    apply Subfield.closure_le.2
    rintro x (hx | ⟨a, -, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨⟨x, hF0 x hx⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  let ιL : FunctionsOverBase C →ₗ[k] C.F :=
    { toFun := ι, map_add' := fun x y => map_add ι x y,
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hι, RingHom.id_apply,
          IsScalarTower.algebraMap_apply k Ω C.F] }
  have hιL : Function.Injective ιL := (C.FunctionSubfieldOver (k0 k k Ω)).subtype.injective
  have hli : ∀ (n : ℕ) (x : Fin n → FunctionsOverBase C), LinearIndependent k x → LinearIndependent Ω (ι ∘ x) := by
    intro n x hx
    have h1 : LinearIndependent k (ιL ∘ x) := hx.map' ιL (LinearMap.ker_eq_bot.2 hιL)
    exact hC.2.2.2.2.2.1 n (ι ∘ x) (fun i => hFL0 _ (x i).2) h1
  obtain ⟨J, hJ1, hJ2⟩ := hExt k Ω C.F C.F (FunctionsOverBase C) (FunctionsOverBase C) ι ι hι hι hcl hli hli w.symm.toAlgHom
  have hJc : (J : C.F →+* C.F).comp ι = ι.comp (w.symm.toAlgHom : FunctionsOverBase C →+* FunctionsOverBase C) := (hJ1 J).2 rfl
  have hbij := hJ2 w.symm.bijective hcl
  let γ : C.F ≃ₐ[Ω] C.F := AlgEquiv.ofBijective J hbij
  have hγι : ∀ y : FunctionsOverBase C, γ (ι y) = ι (w.symm y) := fun y => congrArg (fun φ => φ y) hJc
  have hγinv : ∀ x : FunctionsOverBase C, γ.symm (ι x) = ι (w x) := by
    intro x
    apply γ.injective
    rw [γ.apply_symm_apply, hγι, w.symm_apply_apply]
  have hAu : γ ∈ RationalAutomorphisms k C := by
    intro f
    constructor
    · intro hf
      have := hγι ⟨f, hf⟩
      rw [show γ f = γ (ι ⟨f, hf⟩) from rfl, this]
      exact (w.symm ⟨f, hf⟩).2
    · intro hf
      have := hγinv ⟨γ f, hf⟩
      rw [show ι ⟨γ f, hf⟩ = γ f from rfl, γ.symm_apply_apply] at this
      rw [this]
      exact (w ⟨γ f, hf⟩).2
  refine ⟨γ, hAu, ?_⟩
  apply (hGn p k k Ω hp hU C hC).2.1
  intro f hf0 _
  set y : FunctionsOverBase C := ⟨f, hF0 f hf0⟩
  have hy : γ.symm f = ι (w y) := hγinv y
  refine ⟨?_, ?_⟩
  · rw [mem_place_push_iff, hy]
    exact gen_mem hGv hp hU hC hP (w y).2
  · rw [vl_push_eq_vl_symm, hy]
    exact hw y

end CorrespondingPointField

end PadicSections.G.Mv
