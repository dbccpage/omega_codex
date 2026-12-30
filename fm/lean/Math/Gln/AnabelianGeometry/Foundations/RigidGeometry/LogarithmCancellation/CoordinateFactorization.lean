import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.LeadingCoefficientUnit
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentFactorization
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S') (W : DoubleSeries S S')

theorem mem_B_of_powerSeries {T' : Subring S.K} {hT' : IsClosed (T' : Set S.K)} {x : CoeffSubringSeries W.C T' hT'}
    (hx : HasNoNegativeCoeffs (SubringBoundedLaurentRing W.C T' hT') x) : x.1 ∈ W.C.B := by
  refine ((W.C.ft x.1).2.1).2 ?_
  funext p
  show W.C.co x.1 p.1 (-(p.2 + 1 : ℤ)) = 0
  exact congrArg Subtype.val (hx p.1 (-(p.2 + 1 : ℤ)) (by omega))

theorem exists_factorization_coordinate_sub (T' : Subring S.K) (hT' : IsClosed (T' : Set S.K)) (hcT : ∀ c : ℂ_[l], S.C.c c ∈ T')
    (s : S.K) (hsT : s ∈ T') (hsP : s ∈ RationalSeriesSubring S) (hs : ‖s‖ ≤ 1)
    (hs0 : ∀ j, T.e j = 0 → ∃ v ∈ T', (s - S.C.c (S'.C.co T.x j 0)) * v = 1 ∧ ‖v‖ ≤ 1) :
    ∃ I β βi w y : W.K, (W.ψ T.x - W.C.c s) * I = 1 ∧
      W.ψ T.x - W.C.c s = DiscMonomial₃ W.C.toLr (fun j => -(2 * (T.e j : ℤ))) * β * w ∧
      I = DiscMonomial₃ W.C.toLr (-(fun j => -(2 * (T.e j : ℤ)))) * βi * y ∧
      β ∈ W.C.B ∧ βi ∈ W.C.B ∧ β * βi = 1 ∧ ‖β‖ ≤ 1 ∧ ‖βi‖ ≤ 1 ∧ ‖w - 1‖ ≤ ρ ∧ ‖y - 1‖ ≤ ρ ∧ w * y = 1 ∧
      w ∈ CoeffSubringSeries W.C T' hT' ∧ y ∈ CoeffSubringSeries W.C T' hT' := by
  have hρ0 := heightTwoPeriodRing_radius_nonneg P
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  set LT := SubringBoundedLaurentRing W.C T' hT'
  have ULT := isCompleteUltrametricRing_subring_series W.C T' hT'
  set z := W.ψ T.x - W.C.c s
  have hzT : z ∈ CoeffSubringSeries W.C T' hT' := by
    refine Subring.sub_mem _ (fun j n => ?_) (fun j n => ?_)
    · show W.C.co (W.ψ T.x) j n ∈ T'
      rw [coeff_psi_eq_const_coeff]; exact hcT _
    · show W.C.co (W.C.c s) j n ∈ T'
      rw [W.C.cs]; split_ifs
      · exact hsT
      · exact Subring.zero_mem _
  obtain ⟨-, hn, hl⟩ := psi_x_sub_const_leading_coeff_bounds T W s hsP hs (fun j hj => by
    obtain ⟨v, -, hv, hvn⟩ := hs0 j hj; exact ⟨v, hv, hvn⟩)
  have hd := exists_inv_leadingCoeff_coordinate_sub T W T' hcT s hs0
  obtain ⟨β, βi, w, he, hp, hpi, hb, hbn, hbin, hw⟩ := exists_monomial_unit_factorization LT ULT ⟨z, hzT⟩
    (fun j => -(2 * (T.e j : ℤ))) ρ hρ0 hρ1
    (fun j => by
      obtain ⟨v, hvT, hv, hvn⟩ := hd j
      exact ⟨⟨v, hvT⟩, Subtype.ext hv, hvn⟩) hn hl
  obtain ⟨y, hy, hyn⟩ := exists_inv_one_add_norm_le_one ULT (w - 1) (lt_of_le_of_lt hw hρ1)
  rw [add_sub_cancel] at hy
  haveI : IsUltrametricDist (CoeffSubringSeries W.C T' hT') := ULT.1
  have hyr : ‖y - 1‖ ≤ ρ := by
    have : y - 1 = -((w - 1) * y) := by linear_combination hy
    rw [this, norm_neg, mul_comm]; exact norm_mul_le_of_le_one_of_le₄ hyn hw
  set zi : CoeffSubringSeries W.C T' hT' := DiscMonomial₃ LT (-(fun j => -(2 * (T.e j : ℤ)))) * βi * y
  have hzi : (⟨z, hzT⟩ : CoeffSubringSeries W.C T' hT') * zi = 1 := by
    rw [he]
    have hm := discMonomial_mul_neg LT (fun j => -(2 * (T.e j : ℤ)))
    linear_combination (β * βi * (w * y)) * hm + (w * y) * hb + hy
  refine ⟨zi.1, β.1, βi.1, w.1, y.1, congrArg Subtype.val hzi, ?_, ?_, mem_B_of_powerSeries W hp, mem_B_of_powerSeries W hpi,
    congrArg Subtype.val hb, hbn, hbin, hw, hyr, congrArg Subtype.val hy, w.2, y.2⟩
  · have := congrArg Subtype.val he
    simp only [Subring.coe_mul] at this
    rw [coe_discMonomial_subring] at this
    exact this
  · show (DiscMonomial₃ LT _ * βi * y).1 = _
    simp only [Subring.coe_mul]
    rw [coe_discMonomial_subring]
end D

end PadicSections.G.LocalCurveModels
