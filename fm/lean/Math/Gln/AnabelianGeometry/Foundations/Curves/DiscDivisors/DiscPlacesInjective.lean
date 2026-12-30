import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularityCriterion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem chart_disc_point_eq_inv (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) : M.ch (X.w j) = M.t⁻¹ := by
  unfold GaussModel.ch
  rw [if_neg]
  exact (X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩

theorem norm_lt_one_of_residue_eq_zero₅ (c : b.O) (hc : b.r c = 0) : ‖b.j c‖ < 1 := by
  have hO := b.ok.2.2.1
  have hle : ‖b.j c‖ ≤ 1 := (hO c.1).1 c.2
  refine lt_of_le_of_ne hle fun h1 => ?_
  have hc0 : (c : Ω) ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hinv : (c : Ω)⁻¹ ∈ b.O := (hO _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
  have hu : IsUnit c := isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hc0)⟩
  have := hu.map b.r
  rw [hc] at this
  exact not_isUnit_zero this

theorem exists_eq_discPlace_of_over (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (P : HPlace Ω F) (hP : M.PlaceReducesTo₂ P (X.w j)) :
    ∃ c : Ω, ‖b.j c‖ < 1 ∧ P = X.Q j c := by
  have hj := X.pl.2.2.2.2 j
  obtain ⟨c, hc1, hc2⟩ := hP (X.ta j) (by rw [chart_disc_point_eq_inv X j]; exact hj.2.1)
  have hu := hj.2.2.1
  have hr : b.r c = 0 := by
    by_contra hne
    have hv := place_valuation_algebraMap (X.w j).2 hne
    have e : algebraMap κ _ (b.r c) = M.red (X.w j).1 (X.ta j) - (M.red (X.w j).1 (X.ta j) - algebraMap κ _ (b.r c)) := by ring
    have hlt : ((X.w j).2.1).valuation (algebraMap κ _ (b.r c)) < 1 := by
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu.1 hc2)
    rw [hv] at hlt; exact lt_irrefl _ hlt
  have hs := norm_lt_one_of_residue_eq_zero₅ c hr
  exact ⟨c, hs, ((X.pt j c hs).1 P).2 ⟨hP, hc1⟩⟩

theorem coeff_neg_eq_zero_iff_regular_on_disc (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (a : F) :
    (∀ n < (0 : ℤ), C.co (X.ex a) j n = 0) ↔ ∀ z : Ω, ‖b.j z‖ < 1 → a ∈ (X.Q j z).1 := by
  rw [← ((X.xp.2.2 a).2.2.2 j).2.1]
  constructor
  · intro h z hz
    exact h _ (((X.pt j z hz).1 (X.Q j z)).1 rfl).1
  · intro h P hP
    obtain ⟨c, hc, rfl⟩ := exists_eq_discPlace_of_over X j P hP
    exact h c hc

theorem discPlace_injective (X : ModelInDiscsAtInfinity M τ C) {j j' : Fin (r + 1)} {z z' : Ω} (hz : ‖b.j z‖ < 1) (hz' : ‖b.j z'‖ < 1)
    (h : X.Q j z = X.Q j' z') : j = j' ∧ z = z' := by
  have h1 := ((X.pt j z hz).1 (X.Q j z)).1 rfl
  have h2 := ((X.pt j' z' hz').1 (X.Q j' z')).1 rfl
  rw [← h] at h2
  have hsm : M.SameChartValues (X.w j) (X.w j') := by
    intro a ha
    obtain ⟨c₁, hc₁, hc₁'⟩ := h1.1 a ha
    obtain ⟨c₂, hc₂, hc₂'⟩ := h2.1 a (by rw [chart_disc_point_eq_inv X j'] ; rw [chart_disc_point_eq_inv X j] at ha; exact ha)
    have e : c₁ = c₂ := Subtype.ext (place_value_unique₃ _ hc₁ hc₂)
    subst e
    exact ⟨_, hc₁', hc₂'⟩
  have hw := (X.pl.2.2.2.2 j).1.1 _ hsm
  have hjj : j = j' := (X.pl.2.2.1 hw).symm
  subst hjj
  exact ⟨rfl, place_value_unique₃ _ h1.2 h2.2⟩

end PadicSections.G.LocalCurveModels.Q.DeL
