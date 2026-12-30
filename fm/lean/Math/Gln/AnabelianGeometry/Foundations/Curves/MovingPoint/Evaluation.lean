import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.MovingFunctionOrder
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.LiftAtPlaceAbove
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.BadPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.ConstantResidue

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

open scoped Classical

theorem subsingleton_places_with_valuationSubring {k F : Type} [Field k] [Field F] [Algebra k F] (O : ValuationSubring F) :
    {V : HPlace k F | O = V.1}.Subsingleton :=
  fun _ hV _ hW => Subtype.ext (hV.symm.trans hW)

theorem pullbackSumPrincipal_holds : PullbackSumPrincipal := by
  intro k F _ _ _ p l n hs K₁ _ _ hK N m y₀ y z W₁ ph c bad hV
  obtain ⟨hAC, -, -, -, -, hF, -, -, -, hpn⟩ := hs
  have := hAC
  have hn1 : 1 ≤ n := by omega
  obtain ⟨-, hunifF, hdivF, -, hinfF, -, hΩ⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hunifK, hdivK, -, hinfK, -, -⟩ := PadicSections.V.CBaseT_base k K₁ hK
  have := hinfK
  have := hinfF
  have hresF : ∀ V : HPlace k F, VEvValEx V := fun V f hf => PadicSections.Y.exists_const_valuation_sub_lt_one₅ hF V hf
  have hresK : ∀ P : HPlace k K₁, VEvValEx P := fun P f hf => PadicSections.Y.exists_const_valuation_sub_lt_one₅ hK P hf
  obtain ⟨x, hxD⟩ := exists_D_ne_zero_of_finrank_eq_one (k := k) hΩ
  have := PadicSections.V.isSeparable_adjoin_of_differential_ne_zero hF hΩ hxD
  have ℓ : ∀ r, VEvLift (k := k) x (ph r) (n + 1) :=
    fun r => (vEvLift_ex (k := k) x (ph r) (n + 1)).some
  obtain ⟨-, hlin, -, hgood⟩ := hV
  set S₀ : Set (HPlace k F) := {V | x ∉ V.1} ∪ (⋃ r, {V | ph r ∉ V.1}) ∪
    (⋃ r, {V | V.1.valuation (vEvTayL_E (algebraMap k F) x (ph r) (derivative (ℓ r).M)) ≠ 1}) ∪
    {V | ¬ ∃ c0 : k, IsUnif V (x - algebraMap k F c0)} ∪ (↑W₁.support) ∪ {y₀} with hS₀d
  have hS₀ : S₀.Finite :=
    (((((PadicSections.V.finite_places_not_regular hunifF hdivF x).union
      (Set.finite_iUnion fun r => PadicSections.V.finite_places_not_regular hunifF hdivF (ph r))).union
      (Set.finite_iUnion fun r => PadicSections.V.finite_places_valuation_ne_one hunifF hdivF (ℓ r).hu)).union
      (PadicSections.V.finite_not_isUnif_sub_const PadicSections.V.CBaseT_base hF hxD)).union W₁.support.finite_toSet).union
      (Set.finite_singleton y₀)
  have hreg : ∀ V : HPlace k F, V ∉ S₀ → x ∈ V.1 ∧ (∀ r, ph r ∈ V.1) ∧
      (∀ r, V.1.valuation (vEvTayL_E (algebraMap k F) x (ph r) (derivative (ℓ r).M)) = 1) ∧
      ∃ c0 : k, IsUnif V (x - algebraMap k F c0) := by
    intro V hV
    refine ⟨?_, fun r => ?_, fun r => ?_, ?_⟩ <;> by_contra hc <;> apply hV
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨r, hc⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨r, hc⟩))))
    · exact Or.inl (Or.inl (Or.inr hc))
  have hreg2 : ∀ V : HPlace k F, V ∉ S₀ → W₁ V = 0 ∧ V ≠ y₀ := by
    intro V hV
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> apply hV
    · exact Or.inl (Or.inr (Finsupp.mem_support_iff.2 hc))
    · exact Or.inr hc
  have hord : ∀ (P : HPlace k K₁), P ∉ bad → ∀ V : HPlace k F, V ∉ S₀ →
      ∀ a : Fin m → k, (∀ r, VValAt P (c r) (a r)) → ∀ t : F, IsUnif V t →
      V.1.valuation (∑ r, algebraMap k F (a r) * ph r) = V.1.valuation t ^
        ((n : ℤ) * (if ∃ j, VBs (z j) P = V.1 then 1 else 0) +
          (if VBs y P = V.1 then 1 else 0)) := by
    intro P hP V hV a ha t ht
    obtain ⟨-, hzz, hzt, hyt, a', ha', hdf⟩ := hgood P hP
    have haa : a' = a := funext fun r => vEvVal_uniq P (ha' r) (ha r)
    subst haa
    exact valuation_moving_function_eq_zpow n y₀ y z W₁ ph P hzt hyt hzz a' hdf V (hreg2 V hV).1 (hreg2 V hV).2 t ht
  have hval : ∀ P : HPlace k K₁, P ∉ bad → ∃ a : Fin m → k, ∀ r, VValAt P (c r) (a r) := by
    intro P hP
    obtain ⟨-, -, -, -, a, ha, -⟩ := hgood P hP
    exact ⟨a, ha⟩
  have Hz : ∀ j, ∀ i < n, ∑ r, c r * z j (((ℓ r).a.coeff i : (ℓ r).R) : F) = 0 := by
    intro j
    refine jet_eq_zero_of_good_places hunifF hunifK hdivK hresF hresK ph ℓ c bad S₀ hS₀ hreg (z j) n (by omega)
      (fun P hP => (hgood P hP).2.2.1 j) hval ?_
    intro P hP hwS a ha c0 hs
    have := hord P hP _ hwS a ha _ hs
    rw [if_pos ⟨j, rfl⟩, if_neg (show ¬ (VBs y P = (placeBelowAlong (z j) P _).1) from
      ((hgood P hP).1 j).symm), mul_one, add_zero, zpow_natCast] at this
    exact this
  have Hy : ∀ i < 1, ∑ r, c r * y (((ℓ r).a.coeff i : (ℓ r).R) : F) = 0 := by
    refine jet_eq_zero_of_good_places hunifF hunifK hdivK hresF hresK ph ℓ c bad S₀ hS₀ hreg y 1 (by omega)
      (fun P hP => (hgood P hP).2.2.2.1) hval ?_
    intro P hP hwS a ha c0 hs
    have := hord P hP _ hwS a ha _ hs
    rw [if_neg (fun ⟨j, h⟩ => (hgood P hP).1 j h),
      if_pos (show VBs y P = (placeBelowAlong y P _).1 from rfl), mul_zero, zero_add,
      zpow_one] at this
    rw [pow_one]; exact this
  have hc0 : c ≠ 0 := by
    intro hc
    obtain ⟨P, hP⟩ := bad.finite_toSet.infinite_compl.nonempty
    obtain ⟨-, -, -, -, a, ha, hdf⟩ := hgood P hP
    have ha0 : ∀ r, a r = 0 := fun r => vEvVal_uniq P (ha r) (by rw [hc]; simp)
    obtain ⟨V⟩ : Nonempty (HPlace k F) := inferInstance
    obtain ⟨t, ht⟩ := hunifF V
    have := hdf V t ht
    rw [show ∑ r, a r • ph r = 0 from Finset.sum_eq_zero fun r _ => by rw [ha0 r, zero_smul],
      map_zero] at this
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) this.symm
  choose r0 hr0 SB hSB using fun P => linearCombinationValueOrder_holds k F K₁ hAC hF hK m ph c hlin hc0 P
  choose Dc hDc using fun P => hdivK (c (r0 P)) (hr0 P)
  set μ : HDiv k K₁ := ∑ P ∈ bad, Finsupp.single P (Dc P P) with hμd
  have hμ : ∀ P, μ P = if P ∈ bad then Dc P P else 0 := by
    intro P
    rw [hμd, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  set Sbb : Set (HPlace k F) := ⋃ P ∈ (↑bad : Set (HPlace k K₁)), (↑(SB P) : Set (HPlace k F))
  set Sb : Set (HPlace k F) := ⋃ P ∈ (↑bad : Set (HPlace k K₁)),
    ((⋃ j, {V : HPlace k F | VBs (z j) P = V.1}) ∪ {V : HPlace k F | VBs y P = V.1})
  have hSt : (S₀ ∪ Sbb ∪ Sb).Finite :=
    (hS₀.union (bad.finite_toSet.biUnion fun P _ => (SB P).finite_toSet)).union
      (bad.finite_toSet.biUnion fun P _ => (Set.finite_iUnion fun j =>
        (subsingleton_places_with_valuationSubring (VBs (z j) P)).finite).union (subsingleton_places_with_valuationSubring (VBs y P)).finite)
  refine ⟨μ, hSt.toFinset, ?_⟩
  intro w hw Dz Dy hDz hDy
  rw [Set.Finite.mem_toFinset] at hw
  have hw0 : w ∉ S₀ := fun h => hw (Or.inl (Or.inl h))
  have hwB : ∀ P ∈ bad, w ∉ SB P := fun P hP h =>
    hw (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hP) h)))
  have hwz : ∀ P ∈ bad, ∀ j, VBs (z j) P ≠ w.1 := fun P hP j h =>
    hw (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hP) (Or.inl (Set.mem_iUnion.2 ⟨j, h⟩))))
  have hwy : ∀ P ∈ bad, VBs y P ≠ w.1 := fun P hP h =>
    hw (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hP) (Or.inr h)))
  obtain ⟨hx, hph, hu, c0, hs⟩ := hreg w hw0
  have hc0x : vEvVal w (hresF w) ⟨x, hx⟩ = c0 := vEvVal_eq w (hresF w) ⟨x, hx⟩ hs.1
  have hTw : ∀ r i, (((ℓ r).a.coeff i : (ℓ r).R) : F) ∈ w.1 :=
    fun r i => vEvA2_T (ℓ r) w hx (hph r) (hu r) i
  have hX0 : ∀ ζz : F →ₐ[k] K₁, algebraMap k K₁ (vEvVal w (hresF w) ⟨x, hx⟩) - ζz x ≠ 0 := by
    intro ζz h0
    rw [sub_eq_zero, hc0x, ← AlgHom.commutes ζz] at h0
    have h1 := ζz.toRingHom.injective h0
    apply hxD
    rw [← h1]
    exact Derivation.map_algebraMap _ c0
  have hv : ∀ (ζz : F →ₐ[k] K₁) (P : HPlace k K₁),
      P.1.valuation (algebraMap k K₁ (vEvVal w (hresF w) ⟨x, hx⟩) - ζz x) =
        P.1.valuation (ζz (x - algebraMap k F c0)) := by
    intro ζz P
    rw [hc0x, map_sub ζz, AlgHom.commutes, Valuation.map_sub_swap]
  have hdg : IsDivOf k K₁ (∑ r, c r * algebraMap k K₁ (vEvVal w (hresF w) ⟨ph r, hph r⟩))
      ((n : ℤ) • ∑ j, Dz j + Dy + μ) := by
    intro P T hT
    have hT0 := Voc_unif_ne_zero P hT
    have hexp : ((n : ℤ) • ∑ j, Dz j + Dy + μ) P = (n : ℤ) * ∑ j, Dz j P + Dy P + μ P := by
      simp
    rw [hexp, zpow_mul_sum_add_add _ hT0, hμ]
    have hfz := fun j => valuation_zpow_pullback_point hunifF (z j) w (Dz j) (hDz j) P T hT
    have hfy := valuation_zpow_pullback_point hunifF y w Dy hDy P T hT
    by_cases hPb : P ∈ bad
    · rw [if_pos hPb, Finset.prod_eq_one (fun j _ => (hfz j).1 (hwz P hPb j)), one_pow, one_mul,
        hfy.1 (hwy P hPb), one_mul, ← hDc P P T hT]
      exact hSB P w (hwB P hPb) _ (fun r => vEvVal_spec w (hresF w) ⟨ph r, hph r⟩)
    · rw [if_neg hPb, zpow_zero, mul_one]
      obtain ⟨hzy, hzz, -, -, a, ha, -⟩ := hgood P hPb
      have hordw := hord P hPb w hw0 a ha _ hs
      by_cases hj : ∃ j0, VBs (z j0) P = w.1
      · obtain ⟨j0, hj0⟩ := hj
        have hyne : VBs y P ≠ w.1 := fun h => hzy j0 (hj0.trans h.symm)
        rw [Finset.prod_eq_single j0 (fun j _ hj => (hfz j).1 (fun h => hzz j j0 hj (h.trans hj0.symm)))
          (fun h => absurd (Finset.mem_univ j0) h), (hfz j0).2 _ hs hj0, hfy.1 hyne, mul_one]
        rw [if_pos ⟨j0, hj0⟩, if_neg hyne, mul_one, add_zero, zpow_natCast] at hordw
        have hHe := (jets_valuation_at_good_place ph ℓ (z j0) P w hj0.symm (hresF w) (hresK P) hx hph hu hTw c0 hs c a
          ha n (by omega) hordw).2
        rw [lifts_at_place_above ph ℓ (z j0) P w hj0.symm (hresF w) (hresK P) hx hph hu c
          (fun r => mem_place_of_hasValueAt P (ha r)) n (by omega) (hX0 (z j0)) (Hz j0) hHe, hv]
      · push Not at hj
        rw [Finset.prod_eq_one (fun j _ => (hfz j).1 (hj j)), one_pow, one_mul]
        by_cases hyw : VBs y P = w.1
        · rw [hfy.2 _ hs hyw]
          rw [if_neg (fun ⟨j, h⟩ => hj j h), if_pos hyw, mul_zero, zero_add, zpow_one] at hordw
          have hordw1 : w.1.valuation (∑ r, algebraMap k F (a r) * ph r) =
              w.1.valuation (x - algebraMap k F c0) ^ 1 := by rw [pow_one]; exact hordw
          have hHe := (jets_valuation_at_good_place ph ℓ y P w hyw.symm (hresF w) (hresK P) hx hph hu hTw c0 hs c a
            ha 1 (by omega) hordw1).2
          rw [lifts_at_place_above ph ℓ y P w hyw.symm (hresF w) (hresK P) hx hph hu c
            (fun r => mem_place_of_hasValueAt P (ha r)) 1 (by omega) (hX0 y) Hy hHe, hv, pow_one]
        · rw [hfy.1 hyw]
          rw [if_neg (fun ⟨j, h⟩ => hj j h), if_neg hyw, mul_zero, add_zero, zpow_zero] at hordw
          exact valuation_sum_mul_value_eq_one P w (hresF w) (hresK P) ph hph c a ha hordw
  have hg0 : (∑ r, c r * algebraMap k K₁ (vEvVal w (hresF w) ⟨ph r, hph r⟩)) ≠ 0 := by
    intro h0
    obtain ⟨P⟩ : Nonempty (HPlace k K₁) := inferInstance
    obtain ⟨T, hT⟩ := hunifK P
    have := hdg P T hT
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (Voc_unif_ne_zero P hT) this.symm
  exact ⟨_, hg0, hdg⟩

end G
end PadicSections

end
