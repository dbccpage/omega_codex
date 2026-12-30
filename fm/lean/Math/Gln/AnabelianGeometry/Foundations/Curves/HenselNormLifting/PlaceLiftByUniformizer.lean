import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.PointsFromHensel
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_redAt_of_placeReductionUnique {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hRU : Api_RedUnit5G.{0}) (hset : IsClosedEquicharRankOneValuedField E O) (G : GoodRed E O F Fb) (hnd : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    ∃ V : HPlace E F, G.RedAt V W := by
  classical
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, -, hdivE, -, -, hallE, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, hdivB, -, -, -, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  obtain ⟨tb, htb⟩ := hunifB W
  obtain ⟨⟨u, huA⟩, hu⟩ := G.res_surj tb
  have htb0 : tb ≠ 0 := fun h0 => Voc_unif_ne_zero W htb (by rw [h0, map_zero])
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply htb0
    rw [← hu]
    exact map_zero G.res
  have hv : G.A.valuation u = 1 := by
    refine le_antisymm ((G.A.valuation_le_one_iff u).2 huA) (not_lt.1 fun hlt => htb0 ?_)
    rw [← hu]
    exact (G.res_eq_zero _).2 hlt
  obtain ⟨Du, hDu⟩ := hdivE u hu0
  have hr := hRU E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd h u Du huA hv hDu
    (fun V _ => hallE V)
  rw [Defs_red_mem G huA, hu] at hr
  obtain ⟨Db, hDb⟩ := hdivB tb htb0
  have e := PadicSections.G.V.isDivOf_unique_of_exists_unif hunifB hr hDb
  have hW1 : Db W ≠ 0 := by
    intro h0
    have h3 := hDb W tb htb
    rw [h0, zpow_zero] at h3
    exact absurd h3 (ne_of_lt htb.1)
  rw [← e, PadicSections.G.V.redDiv_apply_eq_sum_support G h hallE] at hW1
  obtain ⟨V, -, hV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW1
  by_cases hc : G.redPt2 h V (hallE V) = W
  · exact ⟨V, hc ▸ (h V (hallE V)).1.choose_spec.1⟩
  · simp [hc] at hV

theorem divisibleDivisorLifting_of_classLifting (hRU : Api_RedUnit5G.{0})
    (hCl : PrincipalReductionClassLifting) : DivisibleDivisorFunctionLifting := by
  intro E _ O F _ _ Fb _ _ S l hset hl hlk R gb Db hgb hDb hoff
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hBE := CBaseT_base E F R.Gr.fun_F
  have hBk := CBaseT_base (IsLocalRing.ResidueField O) Fb R.Gr.isFunField_reduction
  have hall : AllDegOne E F := hBE.2.2.2.2.2.1
  have hex : ∀ W, ∃ V : HPlace E F, R.Gr.RedAt V W ∧ ((∃ P ∈ S, R.Gr.RedAt P W) → V ∈ S) := by
    intro W
    by_cases hW : ∃ P ∈ S, R.Gr.RedAt P W
    · obtain ⟨P, hP, hPW⟩ := hW
      exact ⟨P, hPW, fun _ => hP⟩
    · obtain ⟨V, hV⟩ := exists_redAt_of_placeReductionUnique hRU hset R.Gr R.nd R.h W
      exact ⟨V, hV, fun h => absurd h hW⟩
  choose σ hσ hσS using hex
  have h1 : ∀ W, (σ W).deg = 1 := fun W => hall _
  have hinj : Function.Injective σ := fun W W' e =>
    (R.h (σ W) (h1 W)).2 W W' (hσ W) (e ▸ hσ W')
  set D : HDiv E F := Finsupp.mapDomain σ Db with hDdef
  have hredD : R.Gr.redDiv2 R.h D = Db := redDiv2_mapDomain_of_redAt R.Gr R.h σ h1 hσ Db
  have hDbP : Db ∈ Prin (IsLocalRing.ResidueField O) Fb := ⟨gb, hgb, hDb⟩
  have hD0 : D ∈ DegreeZeroDivisors E F := by
    change HDiv.deg D = 0
    rw [hDdef, divisor_deg_mapDomain hall hBk.2.2.2.2.2.1]
    exact PadicSections.K.deg_principal_eq_zero _ _ R.Gr.isFunField_reduction Db hDbP
  obtain ⟨E2, hE2, hE2b⟩ := hCl E O F Fb hset hall R.Gr R.nd R.h l
    hl hlk D hD0 (by rw [hredD]; exact hDbP)
  obtain ⟨f0, hf0, hdf0⟩ := hE2
  obtain ⟨hb, hhb, hdhb⟩ := hE2b
  obtain ⟨c, hc⟩ := R.Gr.val_surj f0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hf0 ((Valuation.zero_iff _).1 hc)
  set f := f0 * algebraMap E F c⁻¹ with hfdef
  have hfv : R.Gr.A.valuation f = 1 := by
    rw [hfdef, map_mul, hc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
  have hfA : f ∈ R.Gr.A := (R.Gr.A.valuation_le_one_iff _).1 hfv.le
  have hf0' : f ≠ 0 := by
    intro h
    rw [h, map_zero] at hfv
    exact zero_ne_one hfv
  have hdf : IsDivOf E F f (D - l • E2) := by
    have := isDivOf_mul₃ hdf0 (isDivOf_algebraMap (K := E) (F := F) (inv_ne_zero hc0))
    rwa [add_zero] at this
  have hru := hRU E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance R.Gr R.nd R.h f (D - l • E2) hfA hfv
    hdf (fun V _ => hall V)
  rw [map_sub, map_nsmul, hredD] at hru
  have hrf : R.Gr.red f ≠ 0 := by
    rw [Defs_red_mem R.Gr hfA]
    intro h
    have h2 := (R.Gr.res_eq_zero ⟨f, hfA⟩).1 h
    change R.Gr.A.valuation f < 1 at h2
    rw [hfv] at h2
    exact lt_irrefl _ h2
  have hq : IsDivOf (IsLocalRing.ResidueField O) Fb (R.Gr.red f * hb ^ l * gb⁻¹) 0 := by
    have := isDivOf_mul₃ (isDivOf_mul₃ hru (isDivOf_pow₃ hdhb l)) (isDivOf_inv₃ hDb)
    have e : Db - l • R.Gr.redDiv2 R.h E2 + l • R.Gr.redDiv2 R.h E2 + -Db = 0 := by abel
    rwa [e] at this
  obtain ⟨c', hc'⟩ := exists_eq_algebraMap_of_isDivOf_zero hBk.2.2.2.1 hq
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc'
    exact mul_ne_zero (mul_ne_zero hrf (pow_ne_zero _ hhb)) (inv_ne_zero hgb) hc'
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c' hl.pos
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hd
    exact hc'0 hd.symm
  refine ⟨f, hfA, algebraMap (IsLocalRing.ResidueField O) Fb d * hb⁻¹, ⟨hf0', D - l • E2, hdf, ?_⟩,
    mul_ne_zero ((map_ne_zero _).2 hd0) (inv_ne_zero hhb), ?_⟩
  · intro P hP
    rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]
    refine dvd_sub ?_ (dvd_mul_right _ _)
    by_cases hr : P ∈ Set.range σ
    · obtain ⟨W, rfl⟩ := hr
      rw [hDdef, Finsupp.mapDomain_apply_of_injective hinj]
      exact hoff W (fun hW => hP (hσS W hW))
    · rw [hDdef, Finsupp.mapDomain_of_notMem_range _ _ hr]
      exact dvd_zero _
  · rw [← Defs_red_mem R.Gr hfA, mul_pow, inv_pow, ← map_pow, hd, ← hc']
    field_simp


theorem equalChar_lifting_of_hensel_steps_and_unit_reduction (hRU : Api_RedUnit5G.{0}) (hCh : NormLiftingChoices) (hTh : NormPolynomialReduction)
    (hJac : HasseJacobianNonvanishing) (hCnt : NormLiftZeroCountEqualDegree) : DivisibleDivisorFunctionLifting :=
  divisibleDivisorLifting_of_classLifting hRU (classLifting_of_pointLifting (point_lifting_of_hensel_steps hCh hTh hJac hCnt))

end G
end PadicSections
