import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.DistinctPoints
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

open ValuationOrderLemmas (ord)
section U2MC8
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem root_multiplicity_le_pullback_order (hE3 : E3) (U : TiltedModelCover X Y) (hY : LocalSeriesLemmaMu) {i : Fin M.n} {j : Fin (r + 1)} (hp : (X.w j).1 = i)
    {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hx : x ∈ IntegralOverChart b M.t) (hy : y ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ)
    (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e) (he : 0 < e j) {uL : PtL (algebraMap κ B a) (U.L i)}
    (hco : HasAffineCoordinates₂ uL (algebraMap _ (U.L i) (M.red i x)) (algebraMap _ (U.L i) (M.red i y))) (hN : IsNonconstantPoint (algebraMap κ B a) uL)
    {p₀ p₁ : Pt (algebraMap κ B a)} {x₀ y₀ x₁ y₁ : B} (h₀ : HasAffineCoordinates₂ p₀ x₀ y₀) (h₁ : HasAffineCoordinates₂ p₁ x₁ y₁) (hx01 : x₁ ≠ x₀)
    (hy01 : y₁ + y₀ ≠ 0) (hn0 : ‖x₀‖ ≤ 1) (hn1 : ‖x₁‖ ≤ 1)
    {ι : Type} (T : Finset ι) (mult : ι → ℕ) (pt : ι → B) (hT : ∀ q ∈ T, ‖pt q‖ < 1) {g : ℕ → B} (hg : ∀ n, ‖g n‖ ≤ 1)
    (hfac : PowerSeries.mk (fun n : ℕ => U.C.co (ChordNumerator U.C (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') x₀ y₀ x₁ y₁) j
      ((n : ℤ) - 3 * e j)) = (∏ q ∈ T, (PowerSeries.X - algebraMap B (PowerSeries B) (pt q)) ^ mult q) * PowerSeries.mk g)
    {q₀ : ι} (hq₀ : q₀ ∈ T) (hz0 : pt q₀ ≠ 0) :
    (mult q₀ : ℤ) ≤ LtL_E3_B.FibreDivisor₂ (algebraMap κ B a) uL (p₀ - p₁) (hp ▸ U.Q j (pt q₀)) := by
  subst hp
  set z := pt q₀
  have hz := hT q₀ hq₀
  have hXt := U.xt.1 (X.w j).1
  have hF : IsFunField B (U.L (X.w j).1) := hXt.2.2.2.2.2.2.1
  have : IsAlgClosed B := hXt.2.2.2.2.1
  have hok : IsLegendreParameter (algebraMap κ B a) := ok_algebraMap_of_ok E.ok.2.1.1
  set xL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)
  set yL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y)
  set mm := (y₁ + y₀) / (x₁ - x₀)
  set cc := -y₀ - mm * x₀
  have hx10 : x₁ - x₀ ≠ 0 := sub_ne_zero.2 hx01
  obtain ⟨hP0, rfl⟩ := h₀
  obtain ⟨hn0', hneg0⟩ := LtL_E3_D.neg_pt (algebraMap κ B a) hP0
  have hc0 : HasAffineCoordinates₂ (-(WeierstrassCurve.Affine.Point.some x₀ y₀ hP0 : Pt (algebraMap κ B a))) x₀ (-y₀) := ⟨hn0', hneg0⟩
  have hE := (hE3 B (U.L (X.w j).1) (algebraMap κ B a) hF hok uL hN).2.2.2 xL yL mm cc _ p₁ _ _ _ _ hco
    (LtL_E3_B.isPointPullback_fibreDivisor (algebraMap κ B a) hF hok hN _) (LtL_E3_B.isPointPullback_fibreDivisor (algebraMap κ B a) hF hok hN _) (LtL_E3_B.isPointPullback_fibreDivisor (algebraMap κ B a) hF hok hN _)
    (LtL_E3_B.isPointPullback_fibreDivisor (algebraMap κ B a) hF hok hN 0) x₀ (-y₀) x₁ y₁ hc0 h₁
  have hDv := hE.2 hx01.symm (by simp only [cc]; ring) (by simp only [cc, mm]; field_simp; ring)
  have hline := LtL_U2M_C6_line (L' := U.L (X.w j).1) xL yL hx01 hy01
  obtain ⟨hl0, hdiv⟩ := hDv
  have hdQ := (LtL_E3_A.isDivOf_iff hF hl0 _).1 hdiv (U.Q j z)
  obtain ⟨hot, hv0, hvp⟩ := point_ne_at_pole_disc_point U j hx hx' hy' hSh he hco hz hz0
  have e1 : LtL_E3_B.FibreDivisor₂ (algebraMap κ B a) uL (-(WeierstrassCurve.Affine.Point.some x₀ y₀ hP0 : Pt (algebraMap κ B a))) (U.Q j z) = 0 :=
    LtL_E3_B.EP_eq_zero_of_vp_ne (algebraMap κ B a) hF hok hN (hvp _ _ _ hc0 hn0)
  have e2 : LtL_E3_B.FibreDivisor₂ (algebraMap κ B a) uL p₁ (U.Q j z) = 0 := LtL_E3_B.EP_eq_zero_of_vp_ne (algebraMap κ B a) hF hok hN (hvp _ _ _ h₁ hn1)
  have e3 : LtL_E3_B.FibreDivisor₂ (algebraMap κ B a) uL 0 (U.Q j z) = 0 := LtL_E3_B.EP_eq_zero_of_vp_ne (algebraMap κ B a) hF hok hN hv0
  have hpq : -(-(WeierstrassCurve.Affine.Point.some x₀ y₀ hP0 : Pt (algebraMap κ B a)) + p₁) = WeierstrassCurve.Affine.Point.some x₀ y₀ hP0 - p₁ := by abel
  rw [hpq] at hdQ
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, e1, e2, e3, smul_zero, zero_add, sub_zero] at hdQ
  rw [hdQ, hline]
  have hmm : -mm ≠ 0 := neg_ne_zero.2 (div_ne_zero hy01 hx10)
  rw [hline] at hl0
  have hNL := right_ne_zero_of_mul hl0
  rw [ValuationOrderLemmas.ord_mul hF _ ((map_ne_zero _).2 hmm) hNL, LtL_E3_A.ord_cst hF _ hmm, zero_add]
  obtain ⟨-, -, hnegx, hnegy, -⟩ := expansion_coeff_bounds_of_pole_orders hx' hy' hSh j
  have hxV := mem_part_ring_of_integralOverChart M (X.w j).1 x hx
  have hyV := mem_part_ring_of_integralOverChart M (X.w j).1 y hy
  have hmx := ta_pow_mul_mem_discRegularFunctions (X := X) j (3 * e j) hxV (fun n hn => hnegx n (by push_cast at hn ⊢; omega))
  have hmy := ta_pow_mul_mem_discRegularFunctions (X := X) j (3 * e j) hyV (fun n hn => hnegy n (by push_cast at hn ⊢; omega))
  obtain ⟨sm, hs⟩ := exists_isDiscSeriesMap U j (hY _ _ _ k ρ _ _ _ _ B P b a ε E Y M τ S X U j)
  have hkx : ∀ j n, S.C.co x' j n ∈ k.1 := fun j n => ((hSh.2.2.2.2.2 j).1 n).1
  have hky : ∀ j n, S.C.co y' j n ∈ k.1 := fun j n => ((hSh.2.2.2.2.2 j).1 n).2.1
  have hser := series_clearedChordNumerator_eq_shift U j (e j) x₀ y₀ x₁ y₁ hs hmx hmy hx' hy' hkx hky hSh.2.2.1 hSh.2.2.2.1
  rw [hfac] at hser
  have hOw := clearedChordNumerator_mem_discRegularSpan U j (e j) x₀ y₀ ((x₁ - x₀) / (y₁ + y₀)) hmx hmy
  have ht0 := (LtL_E3_C.ord_unit hF _ (value_ta_at_disc_point U j hz) hz0).1
  have hhN := clearedChordNumerator_eq_pow_mul U j (e j) x₀ y₀ ((x₁ - x₀) / (y₁ + y₀)) hxV hyV
  have hh0 : ClearedChordNumerator U j (e j) x y x₀ y₀ ((x₁ - x₀) / (y₁ + y₀)) ≠ 0 := by
    rw [hhN]; exact mul_ne_zero (pow_ne_zero _ ht0) hNL
  have hlb := multiplicity_le_ord_at_disc_point U j hs hOw hh0 T mult pt hT hg hser hq₀
  rw [hhN, ValuationOrderLemmas.ord_mul hF _ (pow_ne_zero _ ht0) hNL, ord_pow₂ hF _ ht0, hot, mul_zero,
    zero_add] at hlb
  exact hlb
end U2MC8
end PadicSections.G.LocalCurveModels
