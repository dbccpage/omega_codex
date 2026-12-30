import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}
  {Z : ZetaOperators h F O} {c : k} {μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)} {e : List (Name S) →₀ k}

theorem isGood_self : IsGood S S ρ χ :=
  ⟨⟨⟨le_refl _, fun _ hw hn => absurd hw hn⟩, fun _ hw hn => absurd hw hn⟩, fun _ hw hn => absurd hw hn⟩

theorem isGood_sup {T₁ T₂ : F.Lev} (h₁ : IsGood S T₁ ρ χ) (h₂ : IsGood S T₂ ρ χ) : IsGood S (T₁ ⊔ T₂) ρ χ := by
  refine ⟨⟨⟨le_sup_of_le_left h₁.le, fun w hw hn => ?_⟩, fun w hw hn => ?_⟩, fun w hw hn => ?_⟩
  · change w ∈ T₁.set ∪ T₂.set at hw
    rcases hw with hw | hw
    · exact h₁.deep w hw hn
    · exact h₂.deep w hw hn
  · change w ∈ T₁.set ∪ T₂.set at hw
    rcases hw with hw | hw
    · exact h₁.inf w hw hn
    · exact h₂.inf w hw hn
  · change w ∈ T₁.set ∪ T₂.set at hw
    rcases hw with hw | hw
    · exact h₁.euler w hw hn
    · exact h₂.euler w hw hn

theorem exists_good_above (s : Finset F.Lev) (hs : ∀ T ∈ s, IsGood S T ρ χ) : ∃ T₀ : F.Lev, IsGood S T₀ ρ χ ∧ ∀ T ∈ s, T ≤ T₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, isGood_self, fun T hT => absurd hT (Finset.notMem_empty T)⟩
  | insert T s hT ih =>
    obtain ⟨T₀, g₀, le₀⟩ := ih fun T' h' => hs T' (Finset.mem_insert_of_mem h')
    refine ⟨T ⊔ T₀, isGood_sup (hs T (Finset.mem_insert_self T s)) g₀, fun T' h' => ?_⟩
    rcases Finset.mem_insert.1 h' with rfl | h'
    · exact le_sup_left
    · exact le_sup_of_le_right (le₀ T' h')

theorem bound (H : Hyp S ρ χ g Z c μ e) : ∃ T₀ : F.Lev, IsGood S T₀ ρ χ ∧ ∀ w ∈ e.support, ∀ ν ∈ w, ν.T ≤ T₀ := by
  classical
  obtain ⟨T₀, g₀, le₀⟩ := exists_good_above (e.support.biUnion fun w => (w.map Name.T).toFinset) (by
    intro T hT
    obtain ⟨w, hw, hT⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hT)
    exact (H.idem.even w hw).2 ν hν)
  exact ⟨T₀, g₀, fun w hw ν hν => le₀ _ (Finset.mem_biUnion.2 ⟨w, hw, List.mem_toFinset.2 (List.mem_map_of_mem hν)⟩)⟩

end ArtinAllFieldsProofs.NoPoleAtZeros
