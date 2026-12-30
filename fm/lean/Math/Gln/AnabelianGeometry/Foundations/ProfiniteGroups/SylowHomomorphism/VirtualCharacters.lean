import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements
import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.PermutationLemmas
import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.SeparationByFunctionals
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.RootsOfUnitySums

namespace PadicSections.G.VirtualCharFiniteStep

open Finset

theorem core (hT1 : PadicSections.G.FreeT1) (hT2 : PadicSections.G.FreeT2) {r n : ℕ} (hr : r.Prime) (h2 : 2 < r)
    (h4 : n ^ 4 < r) (hf : n.factorial ^ 2 < r) (h2n : 2 * n < r) (hn : 0 < n)
    {Pb : Type} [Group Pb] [Fintype Pb] (hcard : ∃ k : ℕ, Fintype.card Pb = r ^ k)
    {A : Type} [AddCommGroup A] [Module (ZMod r) A] [Finite A] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (R : Pb → Multiset A → Prop) (hRc : ∀ z M, R z M → Multiset.card M = n)
    (hRe : ∀ z, ∃ M, R z M)
    (hch : ∀ be : A →ₗ[ZMod r] ZMod r, ∃ (d₁ d₂ : ℕ) (ρ₁ : Pb →* GL (Fin d₁) ℂ)
      (ρ₂ : Pb →* GL (Fin d₂) ℂ), ∀ z M, R z M →
        (ρ₁ z : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ z : Matrix (Fin d₂) (Fin d₂) ℂ).trace =
          ((M.map be).map fun a => ζ ^ a.val).sum) :
    ∃ ka : Pb →* Multiplicative A, ∀ z M, R z M → Multiplicative.toAdd (ka z) ∈ M := by
  classical
  choose Mz hMz using hRe
  have hla : ∀ be : A →ₗ[ZMod r] ZMod r, ∃ la : Fin n → (Pb →* Multiplicative (ZMod r)),
      ∀ y, (Mz y).map be = (Finset.univ.val.map fun i => Multiplicative.toAdd (la i y)) := by
    intro be
    obtain ⟨d₁, d₂, ρ₁, ρ₂, htr⟩ := hch be
    have hyp : ∀ y : Pb, ∃ f : Fin n → ℕ,
        (ρ₁ y : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ y : Matrix (Fin d₂) (Fin d₂) ℂ).trace
          = ∑ i, ζ ^ f i := by
      intro y
      obtain ⟨g, hg⟩ := PadicSections.G.FreeT2Aux.exists_enum' ((Mz y).map be)
        (by rw [Multiset.card_map, hRc _ _ (hMz y)])
      refine ⟨fun i => (g i).val, ?_⟩
      rw [htr y _ (hMz y), hg, Multiset.map_map]
      rfl
    obtain ⟨la, hla⟩ := hT1 r n Pb hr h2 h4 hcard d₁ d₂ ρ₁ ρ₂ ζ hζ hyp
    refine ⟨la, fun y => ?_⟩
    apply PadicSections.G.RootOfUnitySumMultiset.sumMatch hr hζ
    · rw [Multiset.card_map, hRc _ _ (hMz y), Multiset.card_map, Finset.card_val,
        Finset.card_univ, Fintype.card_fin]; omega
    · rw [← htr y _ (hMz y), hla y, Multiset.map_map]
      rfl
  obtain ⟨ka, hka⟩ := hT2 r n Pb A hr hf (fun y => Mz y) (fun y => hRc _ _ (hMz y)) hla
  refine ⟨ka ⟨0, hn⟩, fun z M hM => ?_⟩
  have hMe : M = Mz z := by
    apply PadicSections.G.FreeT2Sep.sep hr M (Mz z) (by rw [hRc _ _ hM, hRc _ _ (hMz z)]; omega)
    intro be
    obtain ⟨d₁, d₂, ρ₁, ρ₂, htr⟩ := hch be
    apply PadicSections.G.RootOfUnitySumMultiset.sumMatch hr hζ
    · rw [Multiset.card_map, hRc _ _ hM, Multiset.card_map, hRc _ _ (hMz z)]; omega
    · rw [← htr z _ hM, ← htr z _ (hMz z)]
  rw [hMe, hka z]
  exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))

end PadicSections.G.VirtualCharFiniteStep
