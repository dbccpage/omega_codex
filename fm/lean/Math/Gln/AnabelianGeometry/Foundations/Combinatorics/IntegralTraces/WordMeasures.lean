import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.IntegralTraces.FewLetterChanges
import Gln.AnabelianGeometry.Foundations.Combinatorics.IntegralTraces.ParsevalBounds

noncomputable section

namespace PadicSections
namespace G

open Classical

structure PosFamK (Sg : Type) [Fintype Sg] (C : ℝ) (k : ℕ) : Type where
  mt : (s : ℕ) → (Fin s ↪o Fin k) → (Fin s → Sg) → ℤ
  marg : ∀ (s K : ℕ) (e : Fin s ↪o Fin K) (f : Fin K ↪o Fin k) (w : Fin s → Sg),
    ∑ w' ∈ Finset.univ.filter (fun w' : Fin K → Sg => w' ∘ e = w), mt K f w' = mt s (e.trans f) w
  sq : ∀ (s : ℕ) (f : Fin s ↪o Fin k), (∑ w, ((mt s f w : ℝ)) ^ 2) ≤ C * ((s : ℝ) + 1) ^ 2

def PosRamseyLeaf : Prop :=
  ∀ (Sg : Type) [Fintype Sg] [DecidableEq Sg] (C : ℝ) (F : (k : ℕ) → PosFamK Sg C k),
    ∃ ν : (K : ℕ) → (Fin K → Sg) → ℤ, (∀ K, ∃ (k : ℕ) (f : Fin K ↪o Fin k), ν K = (F k).mt K f) ∧
      ∀ (s K : ℕ) (e : Fin s ↪o Fin K) (w : Fin s → Sg),
        ∑ w' ∈ Finset.univ.filter (fun w' : Fin K → Sg => w' ∘ e = w), ν K w' = ν s w

def PosSuppLeaf : Prop :=
  ∀ (Sg : Type) [Fintype Sg] [DecidableEq Sg] (C : ℕ) (ν : (K : ℕ) → (Fin K → Sg) → ℤ),
    (∀ K, (∑ w, ((ν K w : ℝ)) ^ 2) ≤ C * ((K : ℝ) + 1) ^ 2) →
    (∀ (s K : ℕ) (e : Fin s ↪o Fin K) (w : Fin s → Sg),
        ∑ w' ∈ Finset.univ.filter (fun w' : Fin K → Sg => w' ∘ e = w), ν K w' = ν s w) →
    PosWordsHyp Sg (fun K => Finset.univ.filter (fun w => ν K w ≠ 0)) C

def PosSixFourLeaf : Prop :=
  ∀ (l : ℕ) [NeZero l], 2 ≤ l → ∀ (f : (Fin 6 → ZMod l) → ℤ) (B : ℝ),
    (∀ w, w 0 ≠ w 1 → w 2 ≠ w 3 → w 4 ≠ w 5 → f w = 0) →
    (∀ ψ : AddChar (Fin 6 → ZMod l) ℂ, ψ ≠ 1 → ‖∑ x, (f x : ℂ) * ψ x‖ ≤ B) →
    |((∑ x, f x : ℤ) : ℝ)| ≤ 7 * B

theorem posMid (hR : PosRamseyLeaf) (hS : PosSuppLeaf) (hW1 : LogarithmicLetterChanges)
    (hW2 : PosWordsSixLeaf) (hF : PosSixFourLeaf) (l : ℕ) [NeZero l] (hl : 2 ≤ l) (C : ℕ)
    (F : (k : ℕ) → PosFamK (Option (ZMod l)) C k) (B : ℝ)
    (hB : ∀ (k : ℕ) (f : Fin 6 ↪o Fin k), ∀ ψ : AddChar (Fin 6 → ZMod l) ℂ, ψ ≠ 1 →
      ‖∑ x, ((F k).mt 6 f (some ∘ x) : ℂ) * ψ x‖ ≤ B) :
    ∃ (k : ℕ) (f : Fin 6 ↪o Fin k),
      |((∑ x : Fin 6 → ZMod l, (F k).mt 6 f (some ∘ x) : ℤ) : ℝ)| ≤ 7 * B := by
  obtain ⟨ν, hν, hc⟩ := hR _ _ F
  have hsq : ∀ K, (∑ w, ((ν K w : ℝ)) ^ 2) ≤ (C : ℝ) * ((K : ℝ) + 1) ^ 2 := by
    intro K
    obtain ⟨k, f, hf⟩ := hν K
    rw [hf]; exact (F k).sq K f
  have hH := hS _ C ν hsq hc
  obtain ⟨k, f, hf⟩ := hν 6
  refine ⟨k, f, hF l hl (fun x => (F k).mt 6 f (some ∘ x)) B ?_ (hB k f)⟩
  intro w h1 h2 h3
  have hne := posWords_six hW1 hW2 _ _ C hH (some ∘ w)
  by_contra hz
  apply hne
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf]; exact hz
  · simp only [Function.comp]
    exact ⟨fun h => h1 (Option.some_injective _ h), fun h => h2 (Option.some_injective _ h),
      fun h => h3 (Option.some_injective _ h)⟩

end G
end PadicSections
