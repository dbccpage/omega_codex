import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.FamilyStatements
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PointsFromFamily
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.CanonicalClassOverForm

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FrobeniusPowerFamilies PadicSections.G.FamilyStatements

theorem kc {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (p : ℕ) [CharP F p]
    (dr dr' : Derivation Ω F F) (t₀ t₁ : F) (h₁ : dr t₀ = 1) (h₁' : dr' t₁ = 1)
    (hsp : ∀ f : F, ∃ a : Fin p → F, f = ∑ i, a i ^ p * t₀ ^ (i : ℕ)) (K₀ K₀' : B.HDiv Ω F)
    (hK : ∀ (V : B.HPlace Ω F) (τ : F), B.IsUnif V τ → V.1.valuation (dr τ) = V.1.valuation τ ^ (-K₀ V))
    (hK' : ∀ (V : B.HPlace Ω F) (τ : F), B.IsUnif V τ → V.1.valuation (dr' τ) = V.1.valuation τ ^ (-K₀' V)) :
    K₀ - K₀' ∈ B.Prin Ω F := by
  set u := dr' t₀ with hu
  have hD : ∀ f, dr' f = u * dr f := by
    let D : Derivation Ω F F := dr' - u • dr
    have hDf : ∀ f, D f = dr' f - u * dr f := fun f => by
      simp [D, smul_eq_mul]
    have hDt : D t₀ = 0 := by rw [hDf, h₁, mul_one, hu, sub_self]
    have hDp : ∀ a : F, D (a ^ p) = 0 := by
      intro a
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    have hDti : ∀ i : ℕ, D (t₀ ^ i) = 0 := by
      intro i
      rw [Derivation.leibniz_pow, hDt, smul_zero, smul_zero]
    intro f
    obtain ⟨a, rfl⟩ := hsp f
    have h0 : D (∑ i, a i ^ p * t₀ ^ (i : ℕ)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Derivation.leibniz, hDp, hDti, smul_zero, smul_zero, add_zero]
    rw [hDf] at h0
    exact sub_eq_zero.1 h0
  have hu0 : u ≠ 0 := by
    intro hu0
    have := hD t₁
    rw [h₁', hu0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨u, hu0, fun V τ hτ => ?_⟩
  have hτ0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  have e1 := hK' V τ hτ
  rw [hD, map_mul, hK V τ hτ, zpow_neg, zpow_neg] at e1
  rw [Finsupp.sub_apply, zpow_sub₀ hτ0]
  calc V.1.valuation u = V.1.valuation u * (V.1.valuation τ ^ K₀ V)⁻¹ * V.1.valuation τ ^ K₀ V := by
        rw [inv_mul_cancel_right₀ (zpow_ne_zero _ hτ0)]
    _ = (V.1.valuation τ ^ K₀' V)⁻¹ * V.1.valuation τ ^ K₀ V := by rw [e1]
    _ = V.1.valuation τ ^ K₀ V / V.1.valuation τ ^ K₀' V := by rw [div_eq_mul_inv, mul_comm]

theorem jacobianFamily_of (hRa : PlaceDivisorFifthStatement) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hPv : PlaceDivisorSecondStatement) : CanonicalMultipleRationalOnForm := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hA F hF hFm c hc hcdeg hcan j v hv
  have : Fact p.Prime := ⟨hp⟩
  haveI hk : CharP k p := hU.1
  haveI hΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI hFp : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  obtain ⟨Δ, hΔ⟩ := hcan
  have hUj := PadicSections.G.InfiniteUnionOfPoints.um_powerSubfield hp hU L hL j
  have hMd := hv.1
  obtain ⟨Δ'⟩ := hDe p (Lpw p j L) k Ω hp hUj _ hMd
  obtain ⟨G, hG1, hG2, hG3⟩ := hRa p (Lpw p j L) k Ω hp hUj _ hMd (PowerSubfieldExtension p L j j le_rfl)
  have hK'G : Δ'.K₀ ∈ G := (hG1 _).2 ((hDe2 p _ k Ω hp hUj _ hMd Δ').2.2.2 (PowerSubfieldExtension p L j j le_rfl)).1
  have hvG : C.pnt v ∈ G := by
    refine hG2 v ?_
    have h5 := (hPv p _ k Ω hp hUj _ hMd ⊥ v).1 hMd.2.2.2.2.2.2.2.1
    exact (hPv p _ k Ω hp hUj _ hMd _ v).2 fun f hf hfV =>
      (bot_le : (⊥ : IntermediateField (Lpw p j L) Ω) ≤ _) (h5 f hf hfV)
  have hsp : ∀ f : C.F, ∃ a : Fin p → C.F, f = ∑ i, a i ^ p * Δ.t₀ ^ (i : ℕ) := fun f =>
    ((hDe2 p k k Ω hp hU C hC Δ).2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f).exists
  have hKK := kc p Δ.dr Δ'.dr Δ.t₀ Δ'.t₀ Δ.h₁ Δ'.h₁ hsp Δ.K₀ Δ'.K₀ Δ.hK Δ'.hK
  have hvdeg : (C.pnt v).deg = 1 := by
    have h10 : (((C.g : ℤ) - 1) • C.pnt v).deg = (C.g : ℤ) - 1 := hMd.2.2.2.2.2.2.2.2.2.1
    have h11 : (((C.g : ℤ) - 1) • C.pnt v).deg = ((C.g : ℤ) - 1) * (C.pnt v).deg :=
      (B.degHom Ω C.F).map_zsmul _ _
    have e : ((C.g : ℤ) - 1) * (C.pnt v).deg = ((C.g : ℤ) - 1) * 1 := by rw [mul_one, ← h11, h10]
    exact mul_left_cancel₀ (by omega) e
  have hXd : c - (C.g : ℤ) • C.pnt v ∈ B.DegreeZeroDivisors Ω C.F := by
    show (c - (C.g : ℤ) • C.pnt v).deg = 0
    have h1 : (c - (C.g : ℤ) • C.pnt v).deg = c.deg - (C.g : ℤ) * (C.pnt v).deg := by
      show B.degHom Ω C.F (c - (C.g : ℤ) • C.pnt v) = B.degHom Ω C.F c - (C.g : ℤ) * B.degHom Ω C.F (C.pnt v)
      rw [map_sub, map_zsmul, smul_eq_mul]
    rw [h1, hvdeg, hcdeg, mul_one, sub_self]
  refine ((hG3 _ ((B.DegreeZeroDivisors Ω C.F).zsmul_mem hXd _)).1.2 ⟨-((2 * (C.g : ℤ) - 2) • c - (C.g : ℤ) • Δ.K₀) -
    (C.g : ℤ) • (Δ.K₀ - (@id C.Dv Δ'.K₀)), (B.Prin Ω C.F).sub_mem ((B.Prin Ω C.F).neg_mem hΔ)
      ((B.Prin Ω C.F).zsmul_mem hKK _), ?_⟩)
  have e : (2 * (C.g : ℤ) - 2) • (c - (C.g : ℤ) • C.pnt v) +
      (-((2 * (C.g : ℤ) - 2) • c - (C.g : ℤ) • Δ.K₀) - (C.g : ℤ) • (Δ.K₀ - (@id C.Dv Δ'.K₀))) =
      (C.g : ℤ) • (@id C.Dv Δ'.K₀) - ((2 * (C.g : ℤ) - 2) * C.g) • C.pnt v := by
    module
  have hm : (C.g : ℤ) • (@id C.Dv Δ'.K₀) - ((2 * (C.g : ℤ) - 2) * C.g) • C.pnt v ∈ G :=
    G.sub_mem (G.zsmul_mem hK'G _) (G.zsmul_mem hvG _)
  exact (congrArg (fun D : C.Dv => D ∈ G) e).mpr hm

end PadicSections.G.CanonicalClassOverForm
