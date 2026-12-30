import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement

noncomputable section

namespace PadicSections
namespace G

theorem isConj_of_induced_characters (hF : FourierConjugateOfInducedCharacters) (hL : ConjugateOfFiniteQuotients)
    {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (x y : P)
    (h : ∀ (N : Subgroup P) [N.Normal], IsOpen (N : Set P) →
      ∀ ψ : Subgroup.zpowers (QuotientGroup.mk x : P ⧸ N) →* ℂˣ,
        inducedCharacterFromCyclic (QuotientGroup.mk x : P ⧸ N) ψ (QuotientGroup.mk x) =
          inducedCharacterFromCyclic (QuotientGroup.mk x : P ⧸ N) ψ (QuotientGroup.mk y)) :
    IsConj x y := by
  refine hL P x y (fun N _ hN => ?_)
  have := Subgroup.quotient_finite_of_isOpen N hN
  exact hF _ _ _ (h N hN)

theorem zpowers_conj_of_marks (hM : ZpowersConjugateOfMarks)
    {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] (x y : P)
    (N : Subgroup P) [N.Normal] (hN : IsOpen (N : Set P))
    (h : ∀ H : Subgroup (P ⧸ N),
      Nat.card (MulAction.fixedBy ((P ⧸ N) ⧸ H) (QuotientGroup.mk x : P ⧸ N)) =
        Nat.card (MulAction.fixedBy ((P ⧸ N) ⧸ H) (QuotientGroup.mk y : P ⧸ N))) :
    ∃ g : P ⧸ N, Subgroup.zpowers (g * (QuotientGroup.mk x) * g⁻¹) =
      Subgroup.zpowers (QuotientGroup.mk y : P ⧸ N) := by
  have := Subgroup.quotient_finite_of_isOpen N hN
  exact hM _ _ _ h

structure ConjugacyRelationDatum (G₁ G₂ : Type) [Group G₁] [Group G₂] where
  CC : Set (G₁ × G₂)
  pt₁ : ℕ → G₁ → G₁
  pt : ℕ → G₂ → G₂
  W : Type
  D : W → Subgroup G₂
  Pro : ℕ → G₂ → Prop

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]

structure ConjugacyRelationDatum.ConjugacyDatumHypotheses (d : ConjugacyRelationDatum G₁ G₂) (S : Set ℕ) : Prop where
  onto : ∀ g, ∃ x, (g, x) ∈ d.CC
  parts : ∀ r g x, (g, x) ∈ d.CC → (d.pt₁ r g, d.pt r x) ∈ d.CC
  comm : ∀ r s z, Commute (d.pt r z) (d.pt s z)
  self : ∀ r z, Commute (d.pt r z) z
  pro : ∀ r z, d.Pro r (d.pt r z)
  pro_conj : ∀ r z c, d.Pro r z → d.Pro r (c * z * c⁻¹)
  n2 : ∀ r ∈ S, ∀ z w y, d.Pro r z → z ≠ 1 → z ∈ d.D w → Commute y z → y ∈ d.D w

theorem unitaryCharDatum_h2 (d : ConjugacyRelationDatum G₁ G₂) {S : Set ℕ} (hd : d.ConjugacyDatumHypotheses S) {l r : ℕ} (hl : l ∈ S)
    (hr : r ∈ S) (ph ta : G₁) (x : G₂) (w : d.W)
    (hxCC : (ta, x) ∈ d.CC) (hxD : x ∈ d.D w) (hx1 : x ≠ 1) (hxl : d.Pro l x)
    (hpr : d.pt₁ r (d.pt₁ r ph * ta) = d.pt₁ r ph) (hpl : d.pt₁ l (d.pt₁ r ph * ta) = ta)
    (h1ta : ∀ y y', (ta, y) ∈ d.CC → (ta, y') ∈ d.CC → IsConj y y')
    (h1r : ∀ y y', (d.pt₁ r ph, y) ∈ d.CC → (d.pt₁ r ph, y') ∈ d.CC → IsConj y y')
    (hne : ∀ y, (d.pt₁ r ph, y) ∈ d.CC → y ≠ 1) :
    ∀ z, (ph, z) ∈ d.CC → ∃ c : G₂, c * z * c⁻¹ ∈ d.D w := by
  intro z hz
  have cc : ∀ (u a b : G₂), Commute a b → Commute (u * a * u⁻¹) (u * b * u⁻¹) := by
    intro u a b h
    show u * a * u⁻¹ * (u * b * u⁻¹) = u * b * u⁻¹ * (u * a * u⁻¹)
    calc u * a * u⁻¹ * (u * b * u⁻¹) = u * (a * b) * u⁻¹ := by group
      _ = u * (b * a) * u⁻¹ := by rw [h.eq]
      _ = u * b * u⁻¹ * (u * a * u⁻¹) := by group
  obtain ⟨z', hz'⟩ := hd.onto (d.pt₁ r ph * ta)
  have ha : (ta, d.pt l z') ∈ d.CC := by simpa [hpl] using hd.parts l _ _ hz'
  have hb : (d.pt₁ r ph, d.pt r z') ∈ d.CC := by simpa [hpr] using hd.parts r _ _ hz'
  obtain ⟨c, hc⟩ := isConj_iff.mp (h1ta _ _ hxCC ha)
  set u := c⁻¹ with hu
  have hux : u * d.pt l z' * u⁻¹ = x := by rw [← hc, hu]; group
  have hbD : u * d.pt r z' * u⁻¹ ∈ d.D w := by
    refine hd.n2 l hl x w _ hxl hx1 hxD ?_
    have := cc u _ _ (hd.comm r l z')
    rwa [hux] at this
  have hzr : (d.pt₁ r ph, d.pt r z) ∈ d.CC := hd.parts r _ _ hz
  obtain ⟨e, he⟩ := isConj_iff.mp (h1r _ _ hb hzr)
  refine ⟨u * e⁻¹, ?_⟩
  have hv : u * e⁻¹ * d.pt r z * (u * e⁻¹)⁻¹ = u * d.pt r z' * u⁻¹ := by rw [← he]; group
  refine hd.n2 r hr _ w _ (hd.pro_conj r _ _ (hd.pro r z)) ?_ (hv ▸ hbD) ?_
  · intro h0
    apply hne _ hzr
    have : d.pt r z = (u * e⁻¹)⁻¹ * (u * e⁻¹ * d.pt r z * (u * e⁻¹)⁻¹) * (u * e⁻¹) := by group
    rw [this, h0]; group
  · exact cc _ _ _ (hd.self r z).symm

end G
end PadicSections

end
