import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Statement
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LargeOrderCharacters : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ (χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ) (J : Finset 𝒯.T'), orderOf χ = l ^ (2 * i) ∧
    𝒯.IsOrdinaryCharacter p l Ω χ ∧ ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ Sab 𝒯.d 𝒯.ρ' (J : Set 𝒯.T') → χ g = 1

theorem isGenus_unique₅ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (h : B.IsGenus K F g) (h' : B.IsGenus K F g') : g = g' := by
  obtain ⟨hA, D, hD⟩ := h
  obtain ⟨hA', D', hD'⟩ := h'
  have h1 := (hA' D).2
  have h2 := (hA D').2
  omega

theorem baseLevelCharacters_of_largeOrderCharacters (h1 : LargeOrderCharacters) : BaseLevelCharacters := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU hU'
  obtain ⟨i₀, hi⟩ := h1 p l K k hlp hfg 𝒯 hOK Ω hU hU'
  choose χ J hord hOr hJ using hi
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  let G₀ : ℕ := if h : ∃ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g then Classical.choose h else 0
  let I : Fin 4 → ℕ := fun j => i₀ + 1 + j
  have hI : ∀ j, I j ≥ i₀ := fun j => by simp [I]; omega
  let i₅ := i₀ + 1 + G₀ ^ 2
  have hi₅ : i₅ ≥ i₀ := by omega
  let J₀ : Finset 𝒯.T' := (Finset.univ.biUnion fun j => J (I j) (hI j)) ∪ J i₅ hi₅
  have hsub : ∀ j, (J (I j) (hI j) : Set 𝒯.T') ⊆ (J₀ : Set 𝒯.T') := fun j x hx => by
    simp only [Finset.mem_coe] at hx ⊢
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
  have hsub₅ : (J i₅ hi₅ : Set 𝒯.T') ⊆ (J₀ : Set 𝒯.T') := fun x hx => by
    simp only [Finset.mem_coe] at hx ⊢
    exact Finset.mem_union_right _ hx
  refine ⟨J₀, ⟨fun j => χ (I j) (hI j), fun j g hg => hJ _ _ g (levelStabilizer_antitone _ _ (hsub j) hg),
    fun j hj => ?_, fun a b hab => ?_, fun j => hOr _ _⟩, χ i₅ hi₅,
    fun g hg => hJ _ _ g (levelStabilizer_antitone _ _ hsub₅ hg), ?_⟩
  · have := hord (I j) (hI j)
    simp only at hj
    rw [hj, orderOf_one] at this
    have h3 : 1 < l ^ (2 * I j) := Nat.one_lt_pow (by simp [I]) (by omega)
    omega
  · rw [hord, hord] at hab
    have := Nat.pow_right_injective hl2 hab
    apply Fin.ext
    simp [I] at this
    omega
  · intro g hg
    rw [hord]
    have hex : ∃ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g := ⟨g, hg⟩
    have hG : g = G₀ := by
      have hc := Classical.choose_spec hex
      have := isGenus_unique₅ hg hc
      simp only [G₀, dif_pos hex]
      exact_mod_cast this
    rw [hG]
    have h4 : 2 * i₅ < 2 ^ (2 * i₅) := Nat.lt_two_pow_self
    have h5 : 2 ^ (2 * i₅) ≤ l ^ (2 * i₅) := Nat.pow_le_pow_left hl2 _
    have h6 : 2 * G₀ ^ 2 < 2 * i₅ := by simp only [i₅]; omega
    omega

end PadicSections.G.Mv
