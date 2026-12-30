import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.NormReduction
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesOfFiniteExtension
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section GH
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mem_place_of_val₄ {W : HPlace k L} {f : L} {c : k} (h : ArtinSchreierPicard.Val W f c) : f ∈ W.1 := by
  have h1 : f - algebraMap k L c ∈ W.1 := (W.1.valuation_le_one_iff _).1 h.le
  simpa using W.1.add_mem _ _ h1 (W.2.1 c)

theorem place_valuation_algebraMap_eq_one₁₄ (W : HPlace k L) {c : k} (hc : c ≠ 0) : W.1.valuation (algebraMap k L c) = 1 := by
  have h3 := (W.1.valuation_le_one_iff _).2 (W.2.1 c)
  have h4 := (W.1.valuation_le_one_iff _).2 (W.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h4
  have hne : W.1.valuation (algebraMap k L c) ≠ 0 := by
    rw [_root_.Ne, Valuation.zero_iff]; exact (_root_.map_ne_zero _).2 hc
  exact le_antisymm h3 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h4)

theorem place_val_unique {W : HPlace k L} {f : L} {c1 c2 : k} (h1 : ArtinSchreierPicard.Val W f c1) (h2 : ArtinSchreierPicard.Val W f c2) :
    c1 = c2 := by
  by_contra hne
  have e : algebraMap k L (c2 - c1) = (f - algebraMap k L c1) - (f - algebraMap k L c2) := by
    rw [map_sub]; ring
  have hlt : W.1.valuation (algebraMap k L (c2 - c1)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  rw [place_valuation_algebraMap_eq_one₁₄ W (sub_ne_zero.2 (Ne.symm hne))] at hlt
  exact lt_irrefl _ hlt

theorem place_val_mul₂ {W : HPlace k L} {f g : L} {α β : k} (hf : ArtinSchreierPicard.Val W f α) (hg : ArtinSchreierPicard.Val W g β) :
    ArtinSchreierPicard.Val W (f * g) (α * β) := by
  have hgm := mem_place_of_val₄ hg
  have e : f * g - algebraMap k L (α * β) =
      (f - algebraMap k L α) * g + algebraMap k L α * (g - algebraMap k L β) := by rw [map_mul]; ring
  show W.1.valuation _ < 1
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc W.1.valuation (f - algebraMap k L α) * W.1.valuation g
        ≤ W.1.valuation (f - algebraMap k L α) * 1 := mul_le_mul' le_rfl ((W.1.valuation_le_one_iff _).2 hgm)
      _ < 1 := by rw [mul_one]; exact hf
  · rw [map_mul]
    calc W.1.valuation (algebraMap k L α) * W.1.valuation (g - algebraMap k L β)
        ≤ 1 * W.1.valuation (g - algebraMap k L β) :=
          mul_le_mul' ((W.1.valuation_le_one_iff _).2 (W.2.1 α)) le_rfl
      _ < 1 := by rw [one_mul]; exact hg

theorem place_val_inv_zero_of_not_mem₂ {W : HPlace k L} {f : L} (hf : f ∉ W.1) : ArtinSchreierPicard.Val W f⁻¹ 0 := by
  show W.1.valuation (f⁻¹ - algebraMap k L 0) < 1
  rw [map_zero, sub_zero, map_inv₀]
  have h : 1 < W.1.valuation f := by
    by_contra h; push Not at h; exact hf ((W.1.valuation_le_one_iff _).1 h)
  exact inv_lt_one_of_one_lt₀ h

end GH

section GF

theorem finite_places_valuation_lt_one₃ {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (hF : IsFunField k L)
    {f : L} (hf : f ≠ 0) : {W : HPlace k L | W.1.valuation f < 1}.Finite := by
  obtain ⟨x, hx, halg⟩ := hF.2.1
  letI : Algebra (RatFunc k) L := (PadicSections.V.CPBase_lift hx).toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) L :=
    IsScalarTower.of_algebraMap_eq fun c => ((PadicSections.V.CPBase_lift hx).commutes c).symm
  haveI : FiniteDimensional (RatFunc k) L := PadicSections.V.CPBase_findim hF (PadicSections.V.CPBase_lift_X hx) halg
  obtain ⟨D, hD⟩ := PadicSections.V.CPBase_div (k := k) (F := L) f hf
  refine D.support.finite_toSet.subset fun W hW => ?_
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF W
  have h := hD W t ht
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, zpow_zero] at h
  rw [Set.mem_ofPred_eq, h] at hW
  exact lt_irrefl _ hW

variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem finite_reduced_places_val_eq {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (β : κ) :
    {x : M.SpecialFibrePlace | ArtinSchreierPicard.Val x.2 (M.red x.1 u) β}.Finite := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hi : ∀ i, {W : HPlace κ (M.Fb i) | ArtinSchreierPicard.Val W (M.red i u) β}.Finite := by
    intro i
    have hne : M.red i u - algebraMap κ (M.Fb i) β ≠ 0 := by
      intro h0
      apply transcendental_red_chart M hu i
      rw [sub_eq_zero] at h0; rw [h0]; exact isAlgebraic_algebraMap β
    exact finite_places_valuation_lt_one₃ (M.rd i).1 hne
  have e : {x : M.SpecialFibrePlace | ArtinSchreierPicard.Val x.2 (M.red x.1 u) β} =
      ⋃ i, (Sigma.mk i) '' {W : HPlace κ (M.Fb i) | ArtinSchreierPicard.Val W (M.red i u) β} := by
    ext ⟨i, W⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro h; exact ⟨i, W, h, rfl⟩
    · rintro ⟨j, W', h, he⟩
      cases he
      exact h
  rw [e]
  exact Set.finite_iUnion fun i => (hi i).image _

end GF

end PadicSections.G.LocalCurveModels
