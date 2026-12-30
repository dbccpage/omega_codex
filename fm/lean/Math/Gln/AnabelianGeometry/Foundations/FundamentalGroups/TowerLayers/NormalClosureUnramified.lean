import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.NormalClosureDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramifiedOff_normalClosure {k L K A : Type} [Field k] [Field L] [Field K] [Field A] [Algebra k L]
    [Algebra L A] [Algebra K A] [Algebra L K] [Algebra k K] [Normal L A]
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y)
    (hkK : ∀ c : k, algebraMap k K c = algebraMap L K (algebraMap k L c))
    (S : Set (HPlace k L)) (SK : Set (HPlace k K))
    (hSK : ∀ V ∈ SK, ∃ V₀ ∈ S, V.1.comap (algebraMap L K) = V₀.1)
    (F : IntermediateField L A) (hF : ∀ x : K, algebraMap K A x ∈ F)
    (E : IntermediateField K A) [Normal K E] (hEu : twUnramOff k K A SK E)
    (C : IntermediateField L A) [Normal L C]
    (hFC : ∀ σ : A ≃ₐ[L] A, ∀ x ∈ F, σ x ∈ C)
    (hCM : C ≤ IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A)
    (hCu : twUnramOff k L A S C)
    [FiniteDimensional L (IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A)] :
    twUnramOff k L A S (IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A) := by
  set M := IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A with hMdef
  intro W hW hWk hWS
  have hWL : W.comap (algebraMap L M) ≠ ⊤ := comap_valuationSubring_ne_top W hW
  ext τ
  simp only [Set.mem_singleton_iff]
  constructor
  swap
  · rintro rfl
    exact ⟨fun a => Iff.rfl, fun a _ => by simp⟩
  intro hτ
  let τt := τ.liftNormal A
  have hcomm : ∀ x : M, τt (x : A) = (τ x : A) := fun x => AlgEquiv.liftNormal_commutes τ A x
  have hτC : ∀ x ∈ C, τt x = x := by
    let i : C →+* M := (IntermediateField.inclusion hCM).toRingHom
    let τC := τt.restrictNormal C
    have hc : ∀ a, i (τC a) = τ (i a) := by
      intro a
      apply Subtype.ext
      show algebraMap C A (τC a) = (τ (i a) : A)
      rw [AlgEquiv.restrictNormal_commutes, ← hcomm]
      rfl
    have hin := mem_inertia_comap τC τ i hc W hτ
    have hcomp : (W.comap i).comap (algebraMap L C) = W.comap (algebraMap L M) := by
      ext y; rfl
    have hne : W.comap i ≠ ⊤ := by
      intro h
      apply hWL
      rw [← hcomp, h, eq_top_iff]
      intro y _
      trivial
    have hk : ∀ c : k, algebraMap L C (algebraMap k L c) ∈ W.comap i := fun c => hWk c
    have hS' : ¬ twOverSet k L S C (W.comap i) := by
      rintro ⟨V, hV, hVe⟩
      exact hWS ⟨V, hV, by rw [← hVe, hcomp]⟩
    have h1 := hCu (W.comap i) hne hk hS'
    rw [h1] at hin
    have h2 : τC = 1 := hin
    intro x hx
    have := AlgEquiv.restrictNormal_commutes τt C ⟨x, hx⟩
    rw [show τt.restrictNormal C = τC from rfl, h2] at this
    exact this.symm
  have hσM : ∀ σ : A ≃ₐ[L] A, ∀ x ∈ E, σ x ∈ M := by
    intro σ x hx
    have : (restrictScalarsIntermediateField E hLK).map (σ : A →ₐ[L] A) ≤ M := by
      rw [hMdef, IntermediateField.normalClosure_def'']
      exact le_iSup (fun f : A ≃ₐ[L] A => (restrictScalarsIntermediateField E hLK).map (f : A →ₐ[L] A)) σ
    exact this ⟨x, hx, rfl⟩
  have key : ∀ σ : A ≃ₐ[L] A, ∀ x ∈ E, τt (σ x) = σ x := by
    intro σ x hx
    let ψ := σ⁻¹ * τt * σ
    have hψ : ∀ y : K, ψ (algebraMap K A y) = algebraMap K A y := by
      intro y
      show σ.symm (τt (σ (algebraMap K A y))) = _
      rw [hτC _ (hFC σ _ (hF y))]
      exact σ.symm_apply_apply _
    let χ := algEquivOverOfFixed ψ hψ
    let ψE := χ.restrictNormal E
    have hψE : ∀ a : E, (ψE a : A) = σ.symm (τt (σ a)) := fun a =>
      AlgEquiv.restrictNormal_commutes χ E a
    let iσ : E →+* M :=
      { toFun := fun a => ⟨σ a, hσM σ a a.2⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun a b => by apply Subtype.ext; simp
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun a b => by apply Subtype.ext; simp }
    have hiσ : ∀ a : E, (iσ a : A) = σ a := fun a => rfl
    have hc : ∀ a, iσ (ψE a) = τ (iσ a) := by
      intro a
      apply Subtype.ext
      rw [hiσ, hψE, AlgEquiv.apply_symm_apply, ← hcomm]
      rfl
    have hin := mem_inertia_comap ψE τ iσ hc W hτ
    have hL : ∀ y : L, iσ (algebraMap K E (algebraMap L K y)) = algebraMap L M y := by
      intro y
      apply Subtype.ext
      show σ (algebraMap K A (algebraMap L K y)) = algebraMap L A y
      rw [hLK, AlgEquiv.commutes]
    have hne : W.comap iσ ≠ ⊤ := by
      intro h
      apply hWL
      rw [eq_top_iff]
      intro y _
      show algebraMap L M y ∈ W
      rw [← hL]
      have : algebraMap K E (algebraMap L K y) ∈ W.comap iσ := by rw [h]; trivial
      exact this
    have hk : ∀ c : k, algebraMap K E (algebraMap k K c) ∈ W.comap iσ := by
      intro c
      show iσ (algebraMap K E (algebraMap k K c)) ∈ W
      rw [hkK, hL]
      exact hWk c
    have hS' : ¬ twOverSet k K SK E (W.comap iσ) := by
      rintro ⟨V, hV, hVe⟩
      obtain ⟨V₀, hV₀, hV₀e⟩ := hSK V hV
      apply hWS
      refine ⟨V₀, hV₀, ?_⟩
      rw [← hV₀e, ← hVe]
      ext y
      show algebraMap L M y ∈ W ↔ iσ (algebraMap K E (algebraMap L K y)) ∈ W
      rw [hL]
    have h1 := hEu (W.comap iσ) hne hk hS'
    rw [h1] at hin
    have h2 : ψE = 1 := hin
    have h3 := hψE ⟨x, hx⟩
    rw [h2] at h3
    have h4 := congrArg σ h3
    rw [AlgEquiv.apply_symm_apply] at h4
    exact h4.symm
  have hM := fixed_normalClosure_of_fixed_conjugates hLK E τt key
  ext x
  rw [← hcomm]
  exact hM _ x.2

end G
end PadicSections

end
