import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.AutomorphismFixesPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalPointsSubgroup

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem SumMapFiniteFibres.g2 {G : Type} [AddCommGroup G] {a b c d : G} (h : a + b = c + d) :
    b + -d = c + -a := by
  rw [← sub_eq_zero, show b + -d - (c + -a) = (a + b) - (c + d) by abel, h, sub_self]

theorem SumMapFiniteFibres.g3 {G : Type} [AddCommGroup G] {a b c d : G} (h : a + b = c + d) :
    a + -c = d + -b := by
  rw [← sub_eq_zero, show a + -c - (d + -b) = (a + b) - (c + d) by abel, h, sub_self]

theorem SumMapFiniteFibres.g4 {G : Type} [AddCommGroup G] {a b c d : G} (h : a + b = c + d) :
    a + -d = c + -b := by
  rw [← sub_eq_zero, show a + -d - (c + -b) = (a + b) - (c + d) by abel, h, sub_self]

theorem fibreConditionFailsCase_of (hFr2 : AlgebraicBaseChangeAuxiliaryC) (hDe : DerivationStatement) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) : FibreConditionFailsCase := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C C' hC hC' π π' hM hM' hI hI' hO hg hnO
  simp only [SumMapGenericallyInjective, not_forall] at hnO
  obtain ⟨n, hn, P, U, Q, R, hG, he, hne⟩ := hnO
  have hc0 := PadicSections.G.Products₂.c0 p K k Ω hp hU
  have hkQ : k0 K k Ω ≤ C.ptF (k0 K k Ω) Q := le_pointField₄ C _ Q
  have hQk : C.IsGenericPointOver (k0 K k Ω) Q := hG.1
  have hPk : C'.IsGenericPointOver (k0 K k Ω) P := generic_place_anti C' hkQ P hG.2
  have hA : Mor k C' T (fun V => n • π' V) := IntegerMultipleMorphism.morphism_zsmul hT n hM'
  have hB : Mor k C T (fun V => n • π V) := IntegerMultipleMorphism.morphism_zsmul hT n hM
  have e1 : n • π' P + n • π Q = n • π' U + n • π R := by
    rw [← smul_add, ← smul_add]; exact he
  have hcs : ∀ a b : T.M, ZarhinThetaJacobians.cl T (a - b) = ZarhinThetaJacobians.cl T a + -ZarhinThetaJacobians.cl T b := fun a b => by
    rw [← sub_eq_add_neg]; exact QuotientAddGroup.mk_sub _ a b
  have hUP : U ≠ P := by
    rintro rfl
    have : n • π Q = n • π R := add_left_cancel e1
    exact hne ⟨rfl, (hI n hn).1 Q R hQk this⟩
  have hRQ : R ≠ Q := by
    rintro rfl
    have : n • π' P = n • π' U := add_right_cancel e1
    exact hne ⟨(hI' n hn).1 P U hPk this, rfl⟩
  obtain ⟨LP, hLP, hPLP, halgP⟩ := GenericPointsIndependent.exists_closure_point_field hp hU hC' P
  obtain ⟨LQ, hLQ, hQLQ, halgQ⟩ := GenericPointsIndependent.exists_closure_point_field hp hU hC Q
  obtain ⟨LU, hLU, hULU, halgU⟩ := GenericPointsIndependent.exists_closure_point_field hp hU hC' U
  have hkLP : k0 K k Ω ≤ LP := PadicSections.G.ThetaMultiplierRationality.k0_le hU LP hLP
  have hkLQ : k0 K k Ω ≤ LQ := PadicSections.G.ThetaMultiplierRationality.k0_le hU LQ hLQ
  have hkLU : k0 K k Ω ≤ LU := PadicSections.G.ThetaMultiplierRationality.k0_le hU LU hLU
  have hQLP : C.IsGenericPointOver LP Q := GenericPairOnTwoCurves.generic_second_over_closure hp hU hC' hC hG LP hPLP halgP
  have hPLQ : C'.IsGenericPointOver LQ P := GenericPairOnTwoCurves.generic_first_over_closure hp hU hC' hG LQ hQLQ halgQ
  have hUg : C'.IsGenericPointOver LP U := by
    by_contra hng
    obtain ⟨ya, hya, hFa⟩ := RationalPointLift.lift hT hA hLP (RationalPointLift.pointField_le_of_not_generic hp hU hC' hLP hkLP hng)
    obtain ⟨yb, hyb, hFb⟩ := RationalPointLift.lift hT hA hLP hPLP
    have hya' : n • π' U = ZarhinThetaJacobians.cl T ya := hya
    have hyb' : n • π' P = ZarhinThetaJacobians.cl T yb := hyb
    have hs : n • π Q + (-n) • π R = ZarhinThetaJacobians.cl T (ya - yb) := by
      rw [hcs, ← hya', ← hyb', neg_smul]; exact SumMapFiniteFibres.g2 e1
    have h0 := SumFibreFixedPoints.translate_class_eq_zero hXt hJR hp hU hT hC hM hI hn hLP (FixedPointsAddSub.rationalPoint_sub hFa hFb) hQLP hs
    rw [hcs, ← hya', ← hyb', add_neg_eq_zero] at h0
    exact hUP ((hI' n hn).1 P U hPk h0.symm)
  have hRg : C.IsGenericPointOver LQ R := by
    by_contra hng
    obtain ⟨ya, hya, hFa⟩ := RationalPointLift.lift hT hB hLQ (RationalPointLift.pointField_le_of_not_generic hp hU hC hLQ hkLQ hng)
    obtain ⟨yb, hyb, hFb⟩ := RationalPointLift.lift hT hB hLQ hQLQ
    have hya' : n • π R = ZarhinThetaJacobians.cl T ya := hya
    have hyb' : n • π Q = ZarhinThetaJacobians.cl T yb := hyb
    have hs : n • π' P + (-n) • π' U = ZarhinThetaJacobians.cl T (ya - yb) := by
      rw [hcs, ← hya', ← hyb', neg_smul]; exact SumMapFiniteFibres.g3 e1
    have h0 := SumFibreFixedPoints.translate_class_eq_zero hXt hJR hp hU hT hC' hM' hI' hn hLQ (FixedPointsAddSub.rationalPoint_sub hFa hFb) hPLQ hs
    rw [hcs, ← hya', ← hyb', add_neg_eq_zero] at h0
    exact hRQ ((hI n hn).1 Q R hQk h0.symm)
  have hUk : C'.IsGenericPointOver (k0 K k Ω) U := generic_place_anti C' hkLP U hUg
  have hRk : C.IsGenericPointOver (k0 K k Ω) R := generic_place_anti C hkLQ R hRg
  have hG2 : G2 C C (k0 K k Ω) R Q := ⟨hQk, generic_place_anti C hQLQ R hRg⟩
  have hPLU : C'.IsGenericPointOver LU P :=
    GenericPairOnTwoCurves.generic_second_over_closure hp hU hC' hC' ⟨hPk, generic_place_anti C' hPLP U hUg⟩ LU hULU halgU
  obtain ⟨Δ⟩ := hDe p K k Ω hp hU C hC
  obtain ⟨Δ'⟩ := hDe p K k Ω hp hU C' hC'
  obtain ⟨t₂, ht₂0, ht₂c⟩ := Cv.exists_nonconstant_of_Md0 C hC
  have hQLU : C.ptF (k0 K k Ω) Q ≤ LU := by
    refine RationalPointLift.pointField_le_of_not_generic hp hU hC hLU hkLU fun hQg => ?_
    have hrad : ∀ a ∈ C.ptF LU Q, ∃ e : ℕ, a ^ p ^ e ∈ C'.ptF LU P := by
      intro a ha
      refine GenericPairOnTwoCurves.rad hp hU _ (trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C' hC' LU hLU.2 P) a
        fun σ hσ => ?_
      have hσL : ∀ c ∈ LU, σ c = c := fun c hc => hσ c (le_pointField₄ C' LU P hc)
      have hσP : ∀ c ∈ C'.ptF (k0 K k Ω) P, σ c = c := fun c hc =>
        hσ c (pointField_mono₂ C' hkLU P hc)
      have hσU : ∀ c ∈ C'.ptF (k0 K k Ω) U, σ c = c := fun c hc => hσL c (hULU hc)
      exact GenericPairOnTwoCurves.fixes_pointField_of_fixes_point hC σ hσL (SumFibreFixedPoints.galoisAction_fixes_pair_of_fixes_pointFields hT hM hM' hO hn hG2 he σ hσP hσU).2 a ha
    have hfr := hFr2 p K k Ω hp hU C hC Δ C' hC' Δ' P hPk hg LU Q hLU hPLU hQg hrad
    have ht2 : t₂ ∈ Q.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hQk ht₂0
    have hx := (RationalPointLift.gpT hp hU hC LP Q ht₂0 ht₂c ht2).mp hQLP
    exact hx (AlgebraicAscentPullback.alg_up hPLP (hfr _ (RationalPointLift.value_mem_pointField₂ _ Q ht₂0 ht2)))
  have hULQ : C'.ptF (k0 K k Ω) U ≤ LQ := by
    refine RationalPointLift.pointField_le_of_not_generic hp hU hC' hLQ hkLQ fun hUq => ?_
    have hQU : C.IsGenericPointOver LU Q :=
      GenericPairOnTwoCurves.generic_second_over_closure hp hU hC' hC ⟨hQk, generic_place_anti C' hQLQ U hUq⟩ LU hULU halgU
    have ht2 : t₂ ∈ Q.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hQk ht₂0
    have hx := (RationalPointLift.gpT hp hU hC LU Q ht₂0 ht₂c ht2).mp hQU
    exact hx (isAlgebraic_algebraMap (⟨_, hQLU (RationalPointLift.value_mem_pointField₂ _ Q ht₂0 ht2)⟩ : LU))
  have hRLP : C.ptF (k0 K k Ω) R ≤ LP := by
    refine RationalPointLift.pointField_le_of_not_generic hp hU hC hLP hkLP fun hRg' => ?_
    have hrad : ∀ a ∈ C.ptF LP R, ∃ e : ℕ, a ^ p ^ e ∈ C'.ptF LP U := by
      intro a ha
      refine GenericPairOnTwoCurves.rad hp hU _ (trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C' hC' LP hLP.2 U) a
        fun σ hσ => ?_
      have hσL : ∀ c ∈ LP, σ c = c := fun c hc => hσ c (le_pointField₄ C' LP U hc)
      have hσU : ∀ c ∈ C'.ptF (k0 K k Ω) U, σ c = c := fun c hc =>
        hσ c (pointField_mono₂ C' hkLP U hc)
      have hσP : ∀ c ∈ C'.ptF (k0 K k Ω) P, σ c = c := fun c hc => hσL c (hPLP hc)
      exact GenericPairOnTwoCurves.fixes_pointField_of_fixes_point hC σ hσL (SumFibreFixedPoints.galoisAction_fixes_pair_of_fixes_pointFields hT hM hM' hO hn hG2 he σ hσP hσU).1 a ha
    have hfr := hFr2 p K k Ω hp hU C hC Δ C' hC' Δ' U hUk hg LP R hLP hUg hRg' hrad
    have ht2 : t₂ ∈ R.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hRk ht₂0
    have hx := (RationalPointLift.gpT hp hU hC LQ R ht₂0 ht₂c ht2).mp hRg
    exact hx (AlgebraicAscentPullback.alg_up hULQ (hfr _ (RationalPointLift.value_mem_pointField₂ _ R ht₂0 ht2)))
  obtain ⟨y₁, hy₁, hF₁⟩ := RationalPointLift.lift hT hA hLP hPLP
  obtain ⟨y₂, hy₂, hF₂⟩ := RationalPointLift.lift hT hB hLP hRLP
  obtain ⟨y₃, hy₃, hF₃⟩ := RationalPointLift.lift hT hA hLU hULU
  obtain ⟨y₄, hy₄, hF₄⟩ := RationalPointLift.lift hT hB hLU hQLU
  have hy₁' : n • π' P = ZarhinThetaJacobians.cl T y₁ := hy₁
  have hy₂' : n • π R = ZarhinThetaJacobians.cl T y₂ := hy₂
  have hy₃' : n • π' U = ZarhinThetaJacobians.cl T y₃ := hy₃
  have hy₄' : n • π Q = ZarhinThetaJacobians.cl T y₄ := hy₄
  have hzz : ZarhinThetaJacobians.cl T (y₁ - y₂) = ZarhinThetaJacobians.cl T (y₃ - y₄) := by
    rw [hcs, hcs, ← hy₁', ← hy₂', ← hy₃', ← hy₄']; exact SumMapFiniteFibres.g4 e1
  have hFz := FixedPointsAddSub.rationalPoint_sub hF₁ hF₂
  have hFz' := FixedPointsAddSub.rationalPoint_sub hF₃ hF₄
  have hΛ : -(y₁ - y₂) + (y₃ - y₄) ∈ T.Λ := (QuotientAddGroup.eq (s := T.Λ)).mp hzz
  have hfl : T.fl (y₁ - y₂) ≤ k0 K k Ω := by
    intro a ha
    have haP : a ∈ LP := (hc0.2.1 LP hLP).2 a fun σ hσ => hT.o5f _ σ
      (by rw [hFz σ hσ, sub_self]; exact T.Λ.zero_mem) a ha
    have haU : a ∈ LU := (hc0.2.1 LU hLU).2 a fun σ hσ => by
      refine hT.o5f _ σ ?_ a ha
      have h1 : σ • (-(y₁ - y₂) + (y₃ - y₄)) ∈ T.Λ := (hT.o4 σ).1 _ hΛ
      rw [smul_add, smul_neg, hFz' σ hσ] at h1
      have e : σ • (y₁ - y₂) - (y₁ - y₂) = -(-(σ • (y₁ - y₂)) + (y₃ - y₄)) + (-(y₁ - y₂) + (y₃ - y₄)) := by
        abel
      rw [e]; exact T.Λ.add_mem (T.Λ.neg_mem h1) hΛ
    exact GenericPairOnTwoCurves.inter hp hU hC' hLU hPLP halgP hPLU haP haU
  obtain ⟨l, hl, hFc⟩ := hT.o6b (k0 K k Ω) hc0.1 _ hfl
  refine ⟨n, hn, 1, P, R, y₁ - y₂ + l, hPk, hRk, hFc, ?_⟩
  have hcl : ZarhinThetaJacobians.cl T (y₁ - y₂ + l) = ZarhinThetaJacobians.cl T (y₁ - y₂) := by
    refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
    have e : -(y₁ - y₂ + l) + (y₁ - y₂) = -l := by abel
    rw [e]; exact T.Λ.neg_mem hl
  rw [hcl, hcs, ← hy₁', ← hy₂', Units.val_one, one_smul]
  abel

end PadicSections.G.Mv
