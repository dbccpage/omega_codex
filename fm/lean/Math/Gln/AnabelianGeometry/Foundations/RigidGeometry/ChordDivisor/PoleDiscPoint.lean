import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.PoleValue
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.LocalOrders
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.VerticalLineDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

open ValuationOrderLemmas (ord)
section U2MC5
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem ok_algebraMap_of_ok {K K' : Type} [Field K] [Field K'] [Algebra K K'] {a' : K} (h : IsLegendreParameter a') : IsLegendreParameter (algebraMap K K' a') := by
  obtain ⟨h2, h0, h1⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := (map_ne_zero (algebraMap K K')).2 h2; rwa [map_ofNat] at this
  · exact (map_ne_zero (algebraMap K K')).2 h0
  · intro h'; exact h1 ((algebraMap K K').injective (by rw [h', map_one]))

theorem ord_pow₂ {K L : Type} [Field K] [Field L] [Algebra K L] (hF : IsFunField K L) (Q : HPlace K L) {t : L}
    (ht : t ≠ 0) (n : ℕ) : ord Q (t ^ n) = n * ord Q t := by
  have := ValuationOrderLemmas.ord_zpow hF Q ht (n : ℤ)
  rwa [zpow_natCast] at this

theorem orders_at_pole_disc_centre (U : TiltedModelCover X Y) (hY : LocalSeriesLemmaMu) (j : Fin (r + 1)) {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ}
    (hx : x ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e) (he : 0 < e j)
    {uL : PtL (algebraMap κ B a) (U.L (X.w j).1)}
    (hco : HasAffineCoordinates₂ uL (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y))) :
    ord (U.Q j 0) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) = 1 ∧
    ord (U.Q j 0) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)) = -2 * (e j : ℤ) ∧
    algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x) ∉ (U.Q j 0).1 ∧
    ord (U.Q j 0) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x) / algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y)) = e j := by
  have hXt := U.xt.1 (X.w j).1
  have hF : IsFunField B (U.L (X.w j).1) := hXt.2.2.2.2.2.2.1
  have : IsAlgClosed B := hXt.2.2.2.2.1
  have hok : IsLegendreParameter (algebraMap κ B a) := ok_algebraMap_of_ok E.ok.2.1.1
  set tL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))
  set xL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)
  set yL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y)
  obtain ⟨s, hs⟩ := exists_isDiscSeriesMap U j (hY _ _ _ k ρ _ _ _ _ B P b a ε E Y M τ S X U j)
  have hun := hs.2.2.2.2.2.2.2.2.1 0 (by simp)
  rw [map_zero, sub_zero] at hun
  change IsUnif (U.Q j 0) tL at hun
  have ho1 : ord (U.Q j 0) tL = 1 := ValuationOrderLemmas.ord_unif hF _ hun
  have ht0 : tL ≠ 0 := fun h0 => Voc_unif_ne_zero _ hun (by rw [h0, map_zero])
  obtain ⟨hb, -, hneg, -, hlead⟩ := expansion_coeff_bounds_of_pole_orders hx' hy' hSh j
  have hxV := mem_part_ring_of_integralOverChart M (X.w j).1 x hx
  have hmem := ta_pow_mul_mem_discRegularFunctions (X := X) j (2 * e j) hxV (fun n hn => hneg n (by push_cast at hn ⊢; omega))
  have hv := (U.pt j 0 (by simp)).2 _ hmem.1 hmem.2
  have hs0 : (∑' n : ℕ, U.rd (S.C.co (X.ex (X.ta j ^ (2 * e j) * x)) j n) * (0 : B) ^ n) =
      U.rd (S.C.co (X.ex (X.ta j ^ (2 * e j) * x)) j ((0 : ℕ) : ℤ)) := by
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp
  rw [hs0] at hv
  obtain ⟨k', hk'⟩ := (X.xp.2.2 (X.ta j ^ (2 * e j) * x)).2.1
  have hg0 : ‖U.rd (S.C.co (X.ex (X.ta j ^ (2 * e j) * x)) j ((0 : ℕ) : ℤ))‖ = 1 := by
    refine (norm_rd_le_one_and_eq_one U (isAlgebraic_of_mem_finite_extension (hk' j 0)) ?_).2 ?_
    · rw [coeff_expansion_ta_pow_mul]; exact hb _
    · rw [coeff_expansion_ta_pow_mul]; convert hlead he using 3; push_cast; ring
  have hne : U.rd (S.C.co (X.ex (X.ta j ^ (2 * e j) * x)) j ((0 : ℕ) : ℤ)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hg0; exact zero_ne_one hg0
  obtain ⟨hg0', hord⟩ := LtL_E3_C.ord_unit hF _ hv hne
  have htV : X.ta j ∈ M.V (X.w j).1 := mem_part_ring_of_integralOverChart_inv _ _ (X.pl.2.2.2.2 j).2.1
  have e1 : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (2 * e j) * x)) = tL ^ (2 * e j) * xL := by
    rw [gaussModel_red_mul₃ M _ ((M.V _).pow_mem htV _) hxV, red_pow₂ _ htV, map_mul, map_pow]
  rw [e1] at hord hg0'
  have hx0 : xL ≠ 0 := right_ne_zero_of_mul hg0'
  rw [ValuationOrderLemmas.ord_mul hF _ (pow_ne_zero _ ht0) hx0, ord_pow₂ hF _ ht0, ho1] at hord
  have hox : ord (U.Q j 0) xL = -2 * (e j : ℤ) := by push_cast at hord; linarith
  have hxn : xL ∉ (U.Q j 0).1 := by
    rw [ValuationOrderLemmas.le_one_iff hF _ hx0, hox]; push Not; have := he; omega
  obtain ⟨-, -, -, hpx, -⟩ := LtL_E3_A.pole_ord hF _ hok (legendre_equation_of_coords hco) hxn
  exact ⟨ho1, hox, hxn, by linarith⟩

theorem rd_leading_coeff_y_ne_zero (U : TiltedModelCover X Y) (hY : LocalSeriesLemmaMu) (j : Fin (r + 1)) {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ}
    (hx : x ∈ IntegralOverChart b M.t) (hy : y ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e)
    (he : 0 < e j) {uL : PtL (algebraMap κ B a) (U.L (X.w j).1)}
    (hco : HasAffineCoordinates₂ uL (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y))) :
    U.rd (S.C.co (X.ex y) j (-(3 * e j : ℤ))) ≠ 0 := by
  have hXt := U.xt.1 (X.w j).1
  have hF : IsFunField B (U.L (X.w j).1) := hXt.2.2.2.2.2.2.1
  have : IsAlgClosed B := hXt.2.2.2.2.1
  have hok : IsLegendreParameter (algebraMap κ B a) := ok_algebraMap_of_ok E.ok.2.1.1
  obtain ⟨ho1, -, hxn, hxy⟩ := orders_at_pole_disc_centre U hY j hx hx' hy' hSh he hco
  set tL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))
  set yL := algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y)
  obtain ⟨-, hy0, -, -, hpy⟩ := LtL_E3_A.pole_ord hF _ hok (legendre_equation_of_coords hco) hxn
  rw [hxy] at hpy
  have ht0 : tL ≠ 0 := fun h0 => by
    rw [h0] at ho1
    obtain ⟨t, ht⟩ := ValuationOrderLemmas.exU hF (U.Q j 0)
    unfold ValuationOrderLemmas.ord at ho1
    rw [dif_neg] at ho1
    · omega
    · rintro ⟨n, hn⟩
      have := hn t ht
      rw [map_zero] at this
      exact zpow_ne_zero n (Voc_unif_ne_zero _ ht) this.symm
  obtain ⟨-, hby, -, hneg, -⟩ := expansion_coeff_bounds_of_pole_orders hx' hy' hSh j
  have hyV := mem_part_ring_of_integralOverChart M (X.w j).1 y hy
  have hmem := ta_pow_mul_mem_discRegularFunctions (X := X) j (3 * e j) hyV (fun n hn => hneg n (by push_cast at hn ⊢; omega))
  have hv := (U.pt j 0 (by simp)).2 _ hmem.1 hmem.2
  have hs0 : (∑' n : ℕ, U.rd (S.C.co (X.ex (X.ta j ^ (3 * e j) * y)) j n) * (0 : B) ^ n) =
      U.rd (S.C.co (X.ex (X.ta j ^ (3 * e j) * y)) j ((0 : ℕ) : ℤ)) := by
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp
  rw [hs0, coeff_expansion_ta_pow_mul] at hv
  have htV : X.ta j ∈ M.V (X.w j).1 := mem_part_ring_of_integralOverChart_inv _ _ (X.pl.2.2.2.2 j).2.1
  have e1 : algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j ^ (3 * e j) * y)) = tL ^ (3 * e j) * yL := by
    rw [gaussModel_red_mul₃ M _ ((M.V _).pow_mem htV _) hyV, red_pow₂ _ htV, map_mul, map_pow]
  rw [e1] at hv
  intro h0
  have h0' : U.rd (S.C.co (X.ex y) j ((0 : ℕ) - ((3 * e j : ℕ) : ℤ))) = 0 := by
    have e2 : ((0 : ℕ) : ℤ) - ((3 * e j : ℕ) : ℤ) = -(3 * e j : ℤ) := by push_cast; ring
    rw [e2, h0]
  rw [h0'] at hv
  have hpos := LtL_E3_A.ord_pos_of_val hF _ (mul_ne_zero (pow_ne_zero _ ht0) hy0) hv
  rw [ValuationOrderLemmas.ord_mul hF _ (pow_ne_zero _ ht0) hy0, ord_pow₂ hF _ ht0, ho1, hpy] at hpos
  push_cast at hpos; linarith

theorem chordNumerator_leading_coeff_ne_zero (U : TiltedModelCover X Y) (hY : LocalSeriesLemmaMu) (j : Fin (r + 1)) {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ}
    (hx : x ∈ IntegralOverChart b M.t) (hy : y ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e)
    (he : 0 < e j) {uL : PtL (algebraMap κ B a) (U.L (X.w j).1)}
    (hco : HasAffineCoordinates₂ uL (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y)))
    {x₀ y₀ x₁ y₁ : B} (hx01 : x₁ ≠ x₀) (hy01 : y₁ + y₀ ≠ 0) :
    U.C.co (ChordNumerator U.C (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') x₀ y₀ x₁ y₁) j (-(3 * e j : ℤ)) ≠ 0 := by
  have hkx : ∀ j n, S.C.co x' j n ∈ k.1 := fun j n => ((hSh.2.2.2.2.2 j).1 n).1
  have hky : ∀ j n, S.C.co y' j n ∈ k.1 := fun j n => ((hSh.2.2.2.2.2 j).1 n).2.1
  rw [coeff_chordNumerator_eq_add, tilt_series_coeff_eq_rd U hx' hkx hSh.2.2.1, tilt_series_coeff_eq_rd U hy' hky hSh.2.2.2.1, if_neg (by omega),
    mul_zero, add_zero]
  obtain ⟨hb, -, hneg, -, -⟩ := expansion_coeff_bounds_of_pole_orders hx' hy' hSh j
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  have h0 : U.rd (S.C.co (X.ex x) j (-(3 * e j : ℤ))) = 0 := by
    rw [rd_eq_of_norm_sub_lt_one U (isAlgebraic_of_mem_finite_extension (hk' j _)) (isAlgebraic_zero) (hb _) (by simp) (by
      rw [sub_zero]; exact hneg _ (by omega)), rd_zero₂]
  rw [h0, zero_add]
  refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero (sub_ne_zero.2 hx01) hy01)) ?_
  exact rd_leading_coeff_y_ne_zero U hY j hx hy hx' hy' hSh he hco

theorem point_ne_at_pole_disc_point (U : TiltedModelCover X Y) (j : Fin (r + 1)) {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ}
    (hx : x ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e) (he : 0 < e j)
    {uL : PtL (algebraMap κ B a) (U.L (X.w j).1)}
    (hco : HasAffineCoordinates₂ uL (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x)) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y)))
    {z : B} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    ord (U.Q j z) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) = 0 ∧
    vp (algebraMap κ B a) uL (U.Q j z) ≠ 0 ∧
    ∀ (p : Pt (algebraMap κ B a)) (x₀ y₀ : B), HasAffineCoordinates₂ p x₀ y₀ → ‖x₀‖ ≤ 1 → vp (algebraMap κ B a) uL (U.Q j z) ≠ p := by
  have hXt := U.xt.1 (X.w j).1
  have hF : IsFunField B (U.L (X.w j).1) := hXt.2.2.2.2.2.2.1
  have : IsAlgClosed B := hXt.2.2.2.2.1
  have hok : IsLegendreParameter (algebraMap κ B a) := ok_algebraMap_of_ok E.ok.2.1.1
  obtain ⟨ν, hν, hνn⟩ := exists_value_x_one_lt_norm U hx hx' hy' hSh j he hz hz0
  refine ⟨(LtL_E3_C.ord_unit hF _ (value_ta_at_disc_point U j hz) hz0).2, ?_, ?_⟩
  · obtain ⟨h, rfl⟩ := hco
    rw [_root_.Ne, LtL_E3_A.pointValue_eq_zero_iff_pole hF hok h]
    exact not_not.2 (LtL_E2_A.val_mem _ hν)
  · rintro p x₀ y₀ ⟨hP, rfl⟩ hx₀ hvp
    obtain ⟨h, rfl⟩ := hco
    have := (LtL_E3_C.val_of_vp_eq_some _ h hP _ hvp).1
    have := LtL_E2_A.val_unique _ hν this
    rw [this] at hνn
    linarith
end U2MC5
end PadicSections.G.LocalCurveModels
