import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.RegularTranslate
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)
section CHPf
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M M' : GaussModel b F} {k k' : FinitePadicSubfield l} {r r' : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {D' : PolarGapData r' (IntegerSubring₃ k')} {K K' : Type}
  [NormedCommRing K] [NormedCommRing K'] {C : PolarGapLaurentChart D ℂ_[l] K} {C' : PolarGapLaurentChart D' ℂ_[l] K'} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem norm_j_lt_one_of_r_eq_zero (c : b.O) (h : b.r c = 0) : ‖b.j c‖ < 1 := by
  have hle : ‖b.j c‖ ≤ 1 := (b.ok.2.2.1 c).1 c.2
  refine lt_of_le_of_ne hle fun heq => ?_
  have hne : (c : Ω) ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at heq; exact zero_ne_one heq
  have hinv : (c : Ω)⁻¹ ∈ b.O := by
    rw [b.ok.2.2.1, map_inv₀, norm_inv, heq, inv_one]
  have hu : IsUnit c := by
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ ?_
    apply Subtype.ext
    show (c : Ω) * (c : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ hne
  have hr := hu.map b.r
  rw [h] at hr
  exact not_isUnit_zero hr

theorem ov_Q_of_norm_lt_one (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) : M.PlaceReducesTo₂ (X.Q j z) (X.w j) :=
  (((X.pt j z hz).1 (X.Q j z)).1 rfl).1

theorem placeInDisc_le (X : ModelInDiscsAtInfinity M τ C) (X' : ModelInDiscsAtInfinity M' τ C')
    (hm : ∀ s, ∃ s', M.V (X.w s).1 = M'.V (X'.w s').1 ∧ ∀ Q, M.PlaceReducesTo₂ Q (X.w s) ↔ M'.PlaceReducesTo₂ Q (X'.w s')) : M.SameDiscClasses ≤ M'.SameDiscClasses := by
  rw [X.cls.2, AddSubgroup.closure_le]
  rintro _ ⟨j, z, hz, rfl⟩
  obtain ⟨s', -, hO⟩ := hm j
  have h0 : ‖b.j 0‖ < 1 := by rw [map_zero, norm_zero]; exact zero_lt_one
  exact AddSubgroup.subset_closure ⟨X.Q j z, X.Q j 0, X'.w s', (X'.pl.2.2.2.2 s').1,
    (hO _).1 (ov_Q_of_norm_lt_one X j z hz), (hO _).1 (ov_Q_of_norm_lt_one X j 0 h0), rfl⟩

theorem exists_eq_chart_point_of_ov (X' : ModelInDiscsAtInfinity M' τ C') (s' : Fin (r' + 1)) (Q : HPlace Ω F) (hQ : M'.PlaceReducesTo₂ Q (X'.w s')) :
    ∃ w, ‖b.j w‖ < 1 ∧ Q = X'.Q s' w := by
  have hch : M'.ch (X'.w s') = M'.t⁻¹ := by
    unfold GaussModel.ch
    rw [if_neg ((X'.pl.2.2.2.1 (X'.w s')).2 ⟨s', rfl⟩)]
  have hta := (X'.pl.2.2.2.2 s').2
  obtain ⟨c, hv, hv'⟩ := hQ (X'.ta s') (by rw [hch]; exact hta.1)
  have hrc : b.r c = 0 := by
    by_contra hne
    have h1 := place_valuation_algebraMap_eq_one₁₇ (X'.w s').2 hne
    have hu := hta.2.1.1
    have hv2 : (X'.w s').2.1.valuation (M'.red (X'.w s').1 (X'.ta s') - algebraMap κ _ (b.r c)) < 1 := hv'
    have : (X'.w s').2.1.valuation (algebraMap κ _ (b.r c)) < 1 := by
      have e : algebraMap κ (M'.Fb (X'.w s').1) (b.r c) =
          M'.red (X'.w s').1 (X'.ta s') - (M'.red (X'.w s').1 (X'.ta s') - algebraMap κ _ (b.r c)) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu hv2)
    rw [h1] at this
    exact lt_irrefl _ this
  have hc := norm_j_lt_one_of_r_eq_zero c hrc
  refine ⟨c.1, hc, ?_⟩
  exact ((X'.pt s' c.1 hc).1 Q).2 ⟨hQ, hv⟩
end CHPf
end PadicSections.G.LocalCurveModels
