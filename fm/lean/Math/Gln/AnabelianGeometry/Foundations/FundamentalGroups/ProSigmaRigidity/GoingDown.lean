import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.FixedFieldLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.UnramifiedStabilisers

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR IntermediateField

def algEquivConj {K A : Type} [Field K] [Field A] [Algebra K A] (τ u : A ≃ₐ[K] A) : A ≃ₐ[K] A :=
  τ.trans (u.trans τ.symm)

theorem algEquivConj_apply {K A : Type} [Field K] [Field A] [Algebra K A] (τ u : A ≃ₐ[K] A) (x : A) :
    algEquivConj τ u x = τ.symm (u (τ x)) := rfl

theorem algEquivConj_pow {K A : Type} [Field K] [Field A] [Algebra K A] (τ u : A ≃ₐ[K] A) (n : ℕ)
    (x : A) : (algEquivConj τ u ^ n) x = τ.symm ((u ^ n) (τ x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih, algEquivConj_apply, AlgEquiv.apply_symm_apply,
      pow_succ, AlgEquiv.mul_apply]

theorem algEquivConj_fix {K A : Type} [Field K] [Field A] [Algebra K A] (E : IntermediateField K A)
    [Normal K E] (τ u : A ≃ₐ[K] A) (hu : ∀ y ∈ E, u y = y) : ∀ y ∈ E, algEquivConj τ u y = y := by
  intro y hy
  rw [algEquivConj_apply, hu _ (apply_mem_of_normal₂ E τ y hy), AlgEquiv.symm_apply_apply]

theorem apply_eq_of_twUnramOff_normal {k K A : Type} [Field k] [Field K] [Algebra k K] [Field A] [Algebra K A]
    [Algebra.IsAlgebraic K A] (SK : Set (HPlace k K)) (σ : A ≃ₐ[K] A) (O : ValuationSubring A) (hO : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap K A (algebraMap k K c) ∈ O) (hnot : ¬ twOverSet k K SK A O)
    (hσ : ∀ a, σ a ∈ O ↔ a ∈ O) (hres : ∀ a ∈ O, O.valuation (σ a - a) < 1)
    (E : IntermediateField K A) [Normal K E] (hE : twUnramOff k K A SK E) : ∀ x ∈ E, σ x = x := by
  have : Algebra.IsAlgebraic E A := Algebra.IsAlgebraic.tower_top (K := K) E
  set W : ValuationSubring E := O.comap (algebraMap E A) with hW
  have hWt : W ≠ ⊤ := comap_ne_top_of_isAlgebraic₂ O hO
  have hWk : ∀ c : k, algebraMap K E (algebraMap k K c) ∈ W := by
    intro c
    rw [hW, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hk c
  have hWn : ¬ twOverSet k K SK E W := by
    rintro ⟨V, hV, he⟩
    apply hnot
    refine ⟨V, hV, ?_⟩
    rw [← he, hW, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  let τ : E ≃ₐ[K] E := σ.restrictNormal E
  have hτc : ∀ a : E, algebraMap E A (τ a) = σ (algebraMap E A a) :=
    fun a => AlgEquiv.restrictNormal_commutes σ E a
  have hτ : τ ∈ galoisInertiaSet K E W := by
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · change algebraMap E A (τ a) ∈ O ↔ algebraMap E A a ∈ O
      rw [hτc]; exact hσ _
    · rw [valuation_comap_lt_one_iff₁₆ (algebraMap E A) O, map_sub, hτc]
      exact hres _ ha
  have h1 : τ = 1 := by
    have := hE W hWt hWk hWn
    rw [this] at hτ
    exact hτ
  intro x hx
  have := hτc ⟨x, hx⟩
  rw [h1] at this
  exact this.symm

def valuationSubringPullback {K A : Type} [Field K] [Field A] [Algebra K A] (τ : A ≃ₐ[K] A) (O : ValuationSubring A) :
    ValuationSubring A := O.comap (τ : A →+* A)

theorem valuationSubringPullback_mem {K A : Type} [Field K] [Field A] [Algebra K A] (τ : A ≃ₐ[K] A)
    (O : ValuationSubring A) (b : A) : b ∈ valuationSubringPullback τ O ↔ τ b ∈ O := Iff.rfl

theorem valuationSubringPullback_ne_top {K A : Type} [Field K] [Field A] [Algebra K A] (τ : A ≃ₐ[K] A)
    (O : ValuationSubring A) (hO : O ≠ ⊤) : valuationSubringPullback τ O ≠ ⊤ := by
  intro h
  apply hO
  rw [eq_top_iff]
  intro b _
  have : τ.symm b ∈ valuationSubringPullback τ O := by rw [h]; trivial
  rw [valuationSubringPullback_mem, AlgEquiv.apply_symm_apply] at this
  exact this

theorem valuationSubringPullback_comap {K A : Type} [Field K] [Field A] [Algebra K A] (τ : A ≃ₐ[K] A)
    (O : ValuationSubring A) : (valuationSubringPullback τ O).comap (algebraMap K A) = O.comap (algebraMap K A) := by
  ext b
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, valuationSubringPullback_mem, AlgEquiv.commutes]

theorem valuationSubringPullback_stab {K A : Type} [Field K] [Field A] [Algebra K A] (τ si : A ≃ₐ[K] A)
    (O : ValuationSubring A) (hsi : ∀ b, si b ∈ O ↔ b ∈ O) :
    ∀ b, algEquivConj τ si b ∈ valuationSubringPullback τ O ↔ b ∈ valuationSubringPullback τ O := by
  intro b
  rw [valuationSubringPullback_mem, valuationSubringPullback_mem, algEquivConj_apply, AlgEquiv.apply_symm_apply, hsi]

end ProSigmaTower
end G
end PadicSections
