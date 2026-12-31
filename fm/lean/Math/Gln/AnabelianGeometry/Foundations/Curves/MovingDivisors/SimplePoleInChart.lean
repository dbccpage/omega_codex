import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.SimpleZero
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.SimplePoleFunction
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.BadPlaces
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem gaussModel_red_pow₃ (M : GaussModel b F) (i : Fin M.n) {a : F} (ha : a ∈ M.V i) (n : ℕ) :
    M.red i (a ^ n) = M.red i a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, gaussModel_red_one₃]
  | succ n ih => rw [pow_succ, pow_succ, gaussModel_red_mul₄ M i ((M.V i).pow_mem ha n) ha, ih]
theorem exists_function_simple_pole_in_chart (hM1 : M1) (hM2 : M2) (hM3 : M3) (hCn : ModelConstantsStatement) (M : GaussModel b F)
    (hG : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) (i0 : Fin M.n) (W : HPlace κ (M.Fb i0))
    (P : HPlace Ω F) (hw : M.Gd ⟨i0, W⟩) (hwa : M.red i0 M.t ∈ W.1) (hP : M.PlaceReducesTo₂ P ⟨i0, W⟩)
    (T0 : Finset (HPlace κ (M.Fb i0))) (hT0 : ∀ W' ∈ T0, M.red i0 M.t ∈ W'.1) (hWT : W ∉ T0) :
    ∃ (ph : F) (E : HDiv Ω F) (e : HDiv κ (M.Fb i0)), IsPrincipalDivisorOf ph E ∧ IsPrincipalDivisorOf (M.red i0 ph) e ∧ (∀ i, ph ∈ M.V i) ∧
      E P = -1 ∧ (∀ R, R ≠ P → E R < 0 → ∃ w' : M.SpecialFibrePlace, M.PlaceReducesTo₂ R w' ∧ M.red w'.1 M.t ∉ w'.2.1) ∧ e W = -1 ∧
      (∀ j, j ≠ i0 → M.red j ph = 0) ∧ ∀ W' ∈ T0, Val W' (M.red i0 ph) 0 := by
  have hΩ := LtL_algClosed b
  have : IsAlgClosed κ := b.ok.1.2.1
  have hunif : ∀ R : HPlace Ω F, ∃ t, IsUnif R t := fun R => PadicSections.G.SUnitFiniteGeneration.unif_ex M.ff.1 R
  have hgs : ∀ i (d : Ω), algebraMap Ω F d ∈ M.V i ↔ d ∈ b.O := fun i d => ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 d
  have hM1t := (hM1 l Ω κ F b M M.t (Or.inl rfl)).1
  obtain ⟨g1, E1, E0, hg1T, hg1E, hg1v, hE1P, hE1w, hE0, hE0W, hregA⟩ := exists_function_simple_zero_in_chart hM1 hM2 hCn M i0 W P hw hwa hP
  have hg10 : g1 ≠ 0 := hg1E.1
  let Zs : Finset (HPlace Ω F) :=
    E1.support.filter (fun R => R ≠ P ∧ 0 < E1 R ∧ ∀ w' : M.SpecialFibrePlace, M.PlaceReducesTo₂ R w' → M.red w'.1 M.t ∈ w'.2.1)
  have hdisc : ∀ R : HPlace Ω F, ∃ w' : M.SpecialFibrePlace, M.PlaceReducesTo₂ R w' := (hM2 l Ω κ F b M).2.1
  choose wR hwR using hdisc
  have isAffineOpen_coverInter : ∀ R, (∀ w' : M.SpecialFibrePlace, M.PlaceReducesTo₂ R w' → M.red w'.1 M.t ∈ w'.2.1) → M.red (wR R).1 M.t ∈ (wR R).2.1 :=
    fun R hR => hR (wR R) (hwR R)
  have hfinZr : {W' : HPlace κ (M.Fb i0) | (⟨i0, W'⟩ : M.SpecialFibrePlace) ∈ Zs.image wR}.Finite :=
    Set.Finite.preimage (f := fun W' => (⟨i0, W'⟩ : M.SpecialFibrePlace)) (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
      (Zs.image wR).finite_toSet
  let Zr := hfinZr.toFinset
  have hmZr : ∀ W' : HPlace κ (M.Fb i0), W' ∈ Zr ↔ ∃ R ∈ Zs, wR R = ⟨i0, W'⟩ := fun W' => by
    simp only [Zr, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
  have hZr : ∀ W' ∈ Zr, M.red i0 M.t ∈ W'.1 := by
    intro W' hW'
    obtain ⟨R, hR, hRw⟩ := (hmZr W').1 hW'
    have := isAffineOpen_coverInter R (Finset.mem_filter.1 hR).2.2.2
    rw [hRw] at this
    exact this
  have hWZ : W ∉ Zr := by
    intro hW'
    obtain ⟨R, hR, hRw⟩ := (hmZr W).1 hW'
    have hRs := Finset.mem_filter.1 hR
    have hOv : M.PlaceReducesTo₂ R ⟨i0, W⟩ := hRw ▸ hwR R
    have := hE1w R hRs.2.1 hOv
    have := hRs.2.2.1
    omega
  have hZT : ∀ W' ∈ Zr ∪ T0, M.red i0 M.t ∈ W'.1 := fun W' hW' =>
    (Finset.mem_union.1 hW').elim (hZr W') (hT0 W')
  have hWZT : W ∉ Zr ∪ T0 := fun h => (Finset.mem_union.1 h).elim hWZ hWT
  obtain ⟨ep, hepT, hep0, hepW, hepZ'⟩ := SeparatingFunction.exists_separating_function hM3 hG i0 W hwa hw (Zr ∪ T0) hZT hWZT
  have hepZ : ∀ W' ∈ Zr, W'.1.valuation (M.red i0 ep) < 1 := fun W' h => hepZ' W' (Finset.mem_union_left _ h)
  have hepT0 : ∀ W' ∈ T0, W'.1.valuation (M.red i0 ep) < 1 := fun W' h => hepZ' W' (Finset.mem_union_right _ h)
  have hepV : ∀ i, ep ∈ M.V i := ((hM1t ep).1 hepT).1
  have hval : ∀ R (w' : M.SpecialFibrePlace), M.red w'.1 M.t ∈ w'.2.1 → M.PlaceReducesTo₂ R w' →
      ∃ c : b.O, Val R ep c ∧ Val w'.2 (M.red w'.1 ep) (b.r c) := by
    intro R w' hw' hR
    have hch' : M.ch w' = M.t := by unfold GaussModel.ch; rw [if_pos hw']
    exact hR ep (hch' ▸ hepT)
  obtain ⟨cP, hcP, hcPW⟩ := hval P ⟨i0, W⟩ hwa hP
  have hrne : ∀ c : b.O, Val W (M.red i0 ep) (b.r c) → b.r c ≠ 0 := by
    intro c hc h0
    rw [h0] at hc
    have : W.1.valuation (M.red i0 ep) < 1 := by
      have e : M.red i0 ep = M.red i0 ep - algebraMap κ _ 0 := by rw [map_zero, sub_zero]
      rw [e]; exact hc
    rw [hepW] at this
    exact lt_irrefl _ this
  have hrP := hrne cP hcPW
  have : IsLocalHom b.r := b.ok.1.2.2
  have hcR : ∀ R ∈ Zs, ∃ c : b.O, Val R ep c ∧ b.r c = 0 := by
    intro R hR
    have hRs := Finset.mem_filter.1 hR
    obtain ⟨c, hc1, hc2⟩ := hval R (wR R) (isAffineOpen_coverInter R hRs.2.2.2) (hwR R)
    refine ⟨c, hc1, ?_⟩
    generalize hq : wR R = q at hc2
    obtain ⟨i, W'⟩ := q
    by_cases hi : i = i0
    · subst hi
      have hW' : W' ∈ Zr := (hmZr W').2 ⟨R, hR, hq⟩
      exact PoleOfReducedParameter.value_eq_zero_of_valuation_lt_one W' _ _ hc2 (hepZ W' hW')
    · have h0 : M.red i ep = 0 := hep0 i hi
      rw [h0] at hc2
      exact PoleOfReducedParameter.value_eq_zero_of_valuation_lt_one W' _ _ hc2 (by simp)
  choose! cR hcR1 hcR2 using hcR
  have hlt : ∀ i, i ≠ i0 → (M.V i).valuation ep < 1 := by
    intro i hi
    by_contra hc
    have h1 := le_antisymm (((M.V i).valuation_le_one_iff _).2 (hepV i)) (not_lt.1 hc)
    exact ConstantReductionOnComponent.reduction_ne_zero_of_valuation_eq_one i ep (hepV i) h1 (hep0 i hi)
  have hKi : ∀ i, ∃ K : ℕ, i ≠ i0 → ∀ K' : ℕ, K ≤ K' → (M.V i).valuation ep ^ K' ≤ (M.V i).valuation g1 := by
    intro i
    by_cases hi : i = i0
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨K, hK⟩ := ArchimedeanComponentValuation.valuation_part_archimedean hM1 i ep g1 (hepV i) (hlt i hi) hg10
      exact ⟨K, fun _ => hK⟩
  choose Ki hKi using hKi
  let K : ℕ := max (Zs.sup fun R => (E1 R).toNat) (max (Finset.univ.sup Ki + 1) (T0.sup fun W' => (E0 W').toNat + 1))
  have hKz : ∀ R ∈ Zs, E1 R ≤ K := by
    intro R hR
    have h1 : (E1 R).toNat ≤ Zs.sup fun R => (E1 R).toNat := Finset.le_sup (f := fun R => (E1 R).toNat) hR
    have h2 : (Zs.sup fun R => (E1 R).toNat) ≤ K := le_max_left _ _
    omega
  have hKs : ∀ i, Ki i + 1 ≤ K := fun i => by
    have h1 : Ki i ≤ Finset.univ.sup Ki := Finset.le_sup (f := Ki) (Finset.mem_univ i)
    have h2 : Finset.univ.sup Ki + 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hKT : ∀ W' ∈ T0, E0 W' < K := fun W' hW' => by
    have h1 : (E0 W').toNat + 1 ≤ T0.sup fun W' => (E0 W').toNat + 1 := Finset.le_sup (f := fun W' => (E0 W').toNat + 1) hW'
    have h2 : (T0.sup fun W' => (E0 W').toNat + 1) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hKp : ∀ i, i ≠ i0 → (M.V i).valuation ep ^ K ≤ (M.V i).valuation g1 := fun i hi =>
    hKi i hi K (by have := hKs i; omega)
  let h : F := ep ^ K * ∏ R ∈ Zs, (ep - algebraMap Ω F (cR R)) ^ K
  have hcV : ∀ i R, algebraMap Ω F (cR R) ∈ M.V i := fun i R => (hgs i _).2 (cR R).2
  have hhV : ∀ i, h ∈ M.V i := fun i =>
    (M.V i).mul_mem _ _ ((M.V i).pow_mem (hepV i) _)
      ((M.V i).prod_mem fun R _ => (M.V i).pow_mem ((M.V i).sub_mem (hepV i) (hcV i R)) _)
  have hprodle : ∀ (V : ValuationSubring F), (∀ R ∈ Zs, ep - algebraMap Ω F (cR R) ∈ V) →
      V.valuation (∏ R ∈ Zs, (ep - algebraMap Ω F (cR R)) ^ K) ≤ 1 := by
    intro V hV
    rw [map_prod]
    exact Finset.prod_le_one' fun R hR => by rw [map_pow]; exact pow_le_one' ((V.valuation_le_one_iff _).2 (hV R hR)) _
  have hhg : ∀ i, (M.V i).valuation h ≤ (M.V i).valuation g1 := by
    intro i
    by_cases hi : i = i0
    · subst hi
      rw [hg1v]
      exact ((M.V _).valuation_le_one_iff _).2 (hhV _)
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right' (hprodle _ fun R _ => (M.V i).sub_mem (hepV i) (hcV i R))).trans (hKp i hi)
  have hvalh : ∀ (R : HPlace Ω F) (c : b.O), Val R ep c →
      Val R h ((c : Ω) ^ K * ∏ R' ∈ Zs, ((c : Ω) - cR R') ^ K) := by
    intro R c hc
    exact ArchimedeanComponentValuation.value_mul₂ R _ _ _ _ (ArchimedeanComponentValuation.value_pow₂ R _ _ hc _)
      (ArchimedeanComponentValuation.value_prod₂ R _ _ _ fun R' _ => ArchimedeanComponentValuation.value_pow₂ R _ _ (ArchimedeanComponentValuation.value_sub_const₂ R _ _ _ hc) _)
  have hunitc : ∀ c : b.O, b.r c ≠ 0 → IsUnit c := fun c hc => isUnit_of_map_unit b.r c (Ne.isUnit hc)
  have hηne : ∀ c : b.O, b.r c ≠ 0 → (c : Ω) ^ K * ∏ R' ∈ Zs, ((c : Ω) - cR R') ^ K ≠ 0 := by
    intro c hc
    have hc0 : (c : Ω) ≠ 0 := fun h0 => hc (by have : c = 0 := Subtype.ext h0; rw [this, map_zero])
    refine mul_ne_zero (pow_ne_zero _ hc0) (Finset.prod_ne_zero_iff.2 fun R' hR' => pow_ne_zero _ ?_)
    intro h0
    have e : c - cR R' = 0 := Subtype.ext (by simpa using h0)
    have := congrArg b.r e
    rw [map_sub, hcR2 R' hR', sub_zero, map_zero] at this
    exact hc this
  have hvP : P.1.valuation h = 1 := ArchimedeanComponentValuation.valuation_eq_one_of_value_ne_zero P _ _ (hvalh P cP hcP) (hηne cP hrP)
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hvP; exact zero_ne_one hvP
  obtain ⟨Eh, hEh⟩ := (PadicSections.V.CBaseT_base Ω F M.ff.1).2.2.1 h hh0
  let ph : F := h * g1⁻¹
  have hph0 : ph ≠ 0 := mul_ne_zero hh0 (inv_ne_zero hg10)
  have hphE : IsDivOf Ω F ph (Eh - E1) := by
    intro V t ht
    simp only [ph]
    rw [map_mul, map_inv₀, hEh V t ht, hg1E.2 V t ht, Finsupp.sub_apply, zpow_sub₀ (valuation_ne_zero_of_isUnif₄ ht), div_eq_mul_inv]
  have hphV : ∀ i, ph ∈ M.V i := by
    intro i
    apply ((M.V i).valuation_le_one_iff _).1
    have hg1i : (M.V i).valuation g1 ≠ 0 := by simpa using hg10
    simp only [ph]
    rw [map_mul, map_inv₀, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.2 hg1i)).2 (hhg i)
  have hEP : (Eh - E1) P = -1 := by
    obtain ⟨t, ht⟩ := hunif P
    rw [Finsupp.sub_apply, (DivisorOrderValuation.valuation_eq_one_iff_ord_eq_zero hEh P t ht).1 hvP, hE1P]
    rfl
  have hpole : ∀ R, R ≠ P → (∀ w' : M.SpecialFibrePlace, M.PlaceReducesTo₂ R w' → M.red w'.1 M.t ∈ w'.2.1) → 0 ≤ (Eh - E1) R := by
    intro R hRP hRj
    obtain ⟨t, ht⟩ := hunif R
    have hRa := isAffineOpen_coverInter R hRj
    have htR : M.t ∈ R.1 := PoleOfReducedParameter.tin (wR R) hRa R (hwR R)
    have hepR : ep ∈ R.1 := ((hM1t ep).1 hepT).2 R htR
    have hhR : h ∈ R.1 := R.1.mul_mem _ _ (R.1.pow_mem hepR _)
      (R.1.prod_mem fun R' _ => R.1.pow_mem (R.1.sub_mem hepR (R.2.1 _)) _)
    have hEh0 := (DivisorOrderValuation.mem_place_iff_ord_nonneg hEh R t ht).1 hhR
    rw [Finsupp.sub_apply]
    by_cases hRZ : R ∈ Zs
    ·
      have hsm : R.1.valuation (ep - algebraMap Ω F (cR R)) ≤ R.1.valuation t := ht.2 _ (hcR1 R hRZ)
      have hle : R.1.valuation h ≤ R.1.valuation t ^ (K : ℤ) := by
        simp only [h]
        rw [map_mul, ← Finset.mul_prod_erase _ _ hRZ, map_mul, map_pow, map_pow, zpow_natCast]
        have h1 : R.1.valuation ep ^ K ≤ 1 := pow_le_one' ((R.1.valuation_le_one_iff _).2 hepR) _
        have h2 : R.1.valuation (∏ R' ∈ Zs.erase R, (ep - algebraMap Ω F (cR R')) ^ K) ≤ 1 := by
          rw [map_prod]
          exact Finset.prod_le_one' fun R' _ => by
            rw [map_pow]; exact pow_le_one' ((R.1.valuation_le_one_iff _).2 (R.1.sub_mem hepR (R.2.1 _))) _
        calc R.1.valuation ep ^ K * (R.1.valuation (ep - algebraMap Ω F (cR R)) ^ K *
              R.1.valuation (∏ R' ∈ Zs.erase R, (ep - algebraMap Ω F (cR R')) ^ K))
            ≤ 1 * (R.1.valuation (ep - algebraMap Ω F (cR R)) ^ K * 1) :=
              mul_le_mul' h1 (mul_le_mul' le_rfl h2)
          _ = R.1.valuation (ep - algebraMap Ω F (cR R)) ^ K := by rw [one_mul, mul_one]
          _ ≤ R.1.valuation t ^ K := pow_le_pow_left₀ zero_le hsm _
      rw [hEh R t ht, valuation_zpow_le_zpow_iff_of_isUnif₂ ht] at hle
      have := hKz R hRZ
      omega
    · have hE1R : E1 R ≤ 0 := by
        by_contra hc
        push Not at hc
        apply hRZ
        rw [Finset.mem_filter, Finsupp.mem_support_iff]
        exact ⟨by omega, hRP, hc, hRj⟩
      omega
  have hprodT : (∏ R ∈ Zs, (ep - algebraMap Ω F (cR R)) ^ K) ∈ IntegralOverChart b M.t :=
    IsIntegral.prod _ (fun R _ => (IsIntegral.sub hepT (SmallValueFunction.algebraMap_mem_integral₂ (M := M) (cR R))).pow K)
  have hhT : h ∈ IntegralOverChart b M.t := IsIntegral.mul (hepT.pow K) hprodT
  have hprodV : (∏ R ∈ Zs, (ep - algebraMap Ω F (cR R)) ^ K) ∈ M.V i0 := ((hM1t _).1 hprodT).1 i0
  have hrtW : ∀ W' : HPlace κ (M.Fb i0), M.red i0 M.t ∈ W'.1 → ∀ a ∈ IntegralOverChart b M.t,
      ∃ R, M.PlaceReducesTo₂ R ⟨i0, W'⟩ ∧ ∃ c : b.O, Val R a c ∧ Val W' (M.red i0 a) (b.r c) := by
    intro W' hW' a ha
    obtain ⟨R, hR⟩ := ((hM2 l Ω κ F b M).2.2 ⟨i0, W'⟩).1
    have hch : M.ch ⟨i0, W'⟩ = M.t := by unfold GaussModel.ch; rw [if_pos hW']
    exact ⟨R, hR, hR a (hch ▸ ha)⟩
  have hrh : M.red i0 h = M.red i0 ep ^ K * M.red i0 (∏ R ∈ Zs, (ep - algebraMap Ω F (cR R)) ^ K) := by
    simp only [h]
    rw [gaussModel_red_mul₄ M i0 ((M.V i0).pow_mem (hepV i0) K) hprodV, gaussModel_red_pow₃ M i0 (hepV i0)]
  have hchW : M.ch ⟨i0, W⟩ = M.t := by unfold GaussModel.ch; rw [if_pos hwa]
  obtain ⟨ch, hch1, hch2⟩ := hP h (hchW ▸ hhT)
  let cη : b.O := cP ^ K * ∏ R' ∈ Zs, (cP - cR R') ^ K
  have hcη : ((cη : b.O) : Ω) = (cP : Ω) ^ K * ∏ R' ∈ Zs, ((cP : Ω) - cR R') ^ K := by
    simp only [cη]; push_cast; rfl
  have hchη : ch = cη := Subtype.ext ((PoleOfReducedParameter.valeq P h _ _ hch1 (hvalh P cP hcP)).trans hcη.symm)
  have hrη : b.r ch ≠ 0 := by
    rw [hchη]
    simp only [cη, map_mul, map_pow, map_prod, map_sub]
    refine mul_ne_zero (pow_ne_zero _ hrP) (Finset.prod_ne_zero_iff.2 fun R' hR' => pow_ne_zero _ ?_)
    rw [hcR2 R' hR', sub_zero]
    exact hrP
  have hvrh : W.1.valuation (M.red i0 h) = 1 := ArchimedeanComponentValuation.valuation_eq_one_of_value_ne_zero W _ _ hch2 hrη
  have hrh0 : M.red i0 h ≠ 0 := fun h0 => by rw [h0, map_zero] at hvrh; exact zero_ne_one hvrh
  have hg1V0 : g1 ∈ M.V i0 := ((M.V i0).valuation_le_one_iff _).1 (le_of_eq hg1v)
  have hg1i : g1⁻¹ ∈ M.V i0 := by
    apply ((M.V i0).valuation_le_one_iff _).1
    rw [map_inv₀, hg1v, inv_one]
  have hrinv : M.red i0 g1⁻¹ = (M.red i0 g1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← gaussModel_red_mul₄ M i0 hg1V0 hg1i, mul_inv_cancel₀ hg10, gaussModel_red_one₃]
  have hrph : M.red i0 ph = M.red i0 h * (M.red i0 g1)⁻¹ := by
    simp only [ph]
    rw [gaussModel_red_mul₄ M i0 (hhV i0) hg1i, hrinv]
  have hrph0 : M.red i0 ph ≠ 0 := by rw [hrph]; exact mul_ne_zero hrh0 (inv_ne_zero hE0.1)
  obtain ⟨e, he⟩ := (PadicSections.V.CBaseT_base κ (M.Fb i0) (M.rd i0).1).2.2.1 (M.red i0 ph) hrph0
  have heW : e W = -1 := by
    obtain ⟨s, hs⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex (M.rd i0).1 W
    have h1 := he W s hs
    rw [hrph, map_mul, map_inv₀, hvrh, hE0.2 W s hs, hE0W, one_mul, zpow_one, ← zpow_neg_one] at h1
    have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hs _ _).1 h1.le
    have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hs _ _).1 h1.ge
    omega
  have hred0 : ∀ j, j ≠ i0 → M.red j ph = 0 := by
    intro j hj
    apply gaussModel_red_eq_zero_of_valuation_lt_one M j (hphV j)
    have hy0 : (M.V j).valuation g1 ≠ 0 := by simpa using hg10
    have hK1 := hKi j hj (K - 1) (by have := hKs j; omega)
    have hhep : (M.V j).valuation h ≤ (M.V j).valuation ep ^ K := by
      simp only [h]
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_right' (hprodle _ fun R _ => (M.V j).sub_mem (hepV j) (hcV j R))
    have hle : (M.V j).valuation h ≤ (M.V j).valuation ep ^ (K - 1) * (M.V j).valuation ep := by
      rw [← pow_succ, Nat.sub_add_cancel (by have := hKs j; omega)]; exact hhep
    calc (M.V j).valuation ph = (M.V j).valuation h * ((M.V j).valuation g1)⁻¹ := by
          simp only [ph]; rw [map_mul, map_inv₀]
      _ ≤ ((M.V j).valuation ep ^ (K - 1) * (M.V j).valuation ep) * ((M.V j).valuation g1)⁻¹ :=
          mul_le_mul' hle le_rfl
      _ ≤ ((M.V j).valuation g1 * (M.V j).valuation ep) * ((M.V j).valuation g1)⁻¹ :=
          mul_le_mul' (mul_le_mul' hK1 le_rfl) le_rfl
      _ = (M.V j).valuation ep := by rw [mul_comm ((M.V j).valuation g1), mul_inv_cancel_right₀ hy0]
      _ < 1 := hlt j hj
  have hT0v : ∀ W' ∈ T0, Val W' (M.red i0 ph) 0 := by
    intro W' hW'
    show W'.1.valuation (M.red i0 ph - algebraMap κ _ 0) < 1
    rw [map_zero, sub_zero]
    obtain ⟨s, hs⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex (M.rd i0).1 W'
    have hmemW : ∀ a ∈ IntegralOverChart b M.t, M.red i0 a ∈ W'.1 := fun a ha => by
      obtain ⟨R, -, c, -, hc⟩ := hrtW W' (hT0 W' hW') a ha
      exact PoleOfReducedParameter.mem_of_value W' _ _ hc
    have hp1 : W'.1.valuation (M.red i0 (∏ R ∈ Zs, (ep - algebraMap Ω F (cR R)) ^ K)) ≤ 1 :=
      (W'.1.valuation_le_one_iff _).2 (hmemW _ hprodT)
    have hle1 : W'.1.valuation (M.red i0 h) ≤ W'.1.valuation s ^ (K : ℤ) := by
      rw [hrh, map_mul, map_pow, zpow_natCast]
      calc W'.1.valuation (M.red i0 ep) ^ K * W'.1.valuation (M.red i0 (∏ R ∈ Zs, (ep - algebraMap Ω F (cR R)) ^ K))
          ≤ W'.1.valuation (M.red i0 ep) ^ K * 1 := mul_le_mul' le_rfl hp1
        _ = W'.1.valuation (M.red i0 ep) ^ K := mul_one _
        _ ≤ W'.1.valuation s ^ K := pow_le_pow_left₀ zero_le (hs.2 _ (hepT0 W' hW')) _
    have hKE := hKT W' hW'
    have hlt2 : W'.1.valuation s ^ (K : ℤ) < W'.1.valuation s ^ (E0 W') :=
      not_le.1 fun h2 => by have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hs _ _).1 h2; omega
    have hpos : 0 < W'.1.valuation (M.red i0 g1) := zero_lt_iff.2 (by simpa using hE0.1)
    rw [hrph, map_mul, map_inv₀, ← div_eq_mul_inv]
    exact (div_lt_one₀ hpos).2 (lt_of_le_of_lt hle1 (by rw [hE0.2 W' s hs]; exact hlt2))
  refine ⟨ph, Eh - E1, e, ⟨hph0, hphE⟩, ⟨hrph0, he⟩, hphV, hEP, ?_, heW, hred0, hT0v⟩
  intro R hRP hneg
  by_contra hc
  push Not at hc
  have := hpole R hRP hc
  omega
end PadicSections.G.LocalCurveModels
