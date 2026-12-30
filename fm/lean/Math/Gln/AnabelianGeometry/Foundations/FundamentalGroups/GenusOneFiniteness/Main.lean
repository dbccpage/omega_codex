import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Isomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements

noncomputable section
open Pointwise

namespace PadicSections
namespace G
open B MultiplicityOne₂ Fin1

def KernelCentreTrivial : Prop :=
  ∀ (l g₀ n : ℕ), l.Prime → 1 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker),
    GenusFrobeniusHypotheses l g₀ S π c → ∀ z : π.ker, (∀ y : π.ker, z * y = y * z) → z = 1

def KernelCentreTrivialOf : Prop := TowerGroupProLFinitelyGenerated → KernelCentreTrivial

def Fin1OfC : Prop := GenusOneMatchedSubsequence → (∀ n, 1 ≤ n → MultiplicityOneOpenSubgroup n ∧ Fin1UpAt n) → KernelCentreTrivial → GenusOneFiniteness

theorem fin1OfC_holds : Fin1OfC := by
  intro hPm hRU hCz l n hl hn K _ _ S hS hL E _ _ _ _ _ _ π c hHy
  obtain ⟨H, φ, hH, hφ, hm⟩ := hPm l n hl hn K S hS hL E π c hHy
  obtain ⟨hRs, hUp⟩ := hRU n hn
  obtain ⟨W, hWn, hWo, hW⟩ := hRs l 1 hl K S hS (fun i => E (φ i)) (fun i => π (φ i)) (fun i => c (φ i))
    (fun i => hHy (φ i)) H hH hm
  obtain ⟨i, j, hij, ga, hKc, hMt⟩ := hUp l 1 hl K S hS (fun i => E (φ i)) (fun i => π (φ i))
    (fun i => c (φ i)) (fun i => hHy (φ i)) W hWn hWo hW
  refine ⟨φ i, φ j, hφ.injective.ne hij, ga, hKc, ?_⟩
  exact compatible_iso_holds (HE.GK K) (E (φ i)) (E (φ j)) (π (φ i)) (π (φ j)) (hHy (φ i)).1 (hHy (φ i)).2.1
    (hHy (φ j)).1 (hHy (φ j)).2.1 ga
    (fun e => by
      obtain ⟨e', h1, h2⟩ := hMt (π (φ i) e) e rfl
      exact ⟨e', h1, h2⟩)
    (hCz l 1 n hl hn K S hS (E (φ j)) (π (φ j)) (c (φ j)) (hHy (φ j)))

end G
end PadicSections
