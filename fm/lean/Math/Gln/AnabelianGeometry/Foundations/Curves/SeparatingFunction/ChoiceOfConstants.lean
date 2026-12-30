import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.GaussCriterion
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.AvoidingZeros

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

private theorem mem_of_valuation_sub_algebraMap_lt_one₃ {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (V : ValuationSubring L) (y : L) (β : k₁) (hβ : algebraMap k₁ L β ∈ V)
    (h : V.valuation (y - algebraMap k₁ L β) < 1) : y ∈ V := by
  have h1 : y - algebraMap k₁ L β ∈ V := (V.valuation_le_one_iff _).1 h.le
  simpa using V.add_mem _ _ h1 hβ

private theorem coe_eval2_valuationSubring_hom {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (V : ValuationSubring L) (h : ∀ c ∈ O, algebraMap k₁ L c ∈ V)
    (Φ : MvPolynomial (Fin 2) O) (a : Fin 2 → V) :
    ((eval₂ (GrdNineDChooseB_psi O V h) a Φ : V) : L) =
      eval₂ ((algebraMap k₁ L).comp (algebraMap O k₁)) (fun i => (a i : L)) Φ := by
  have := eval₂_comp_left V.subtype (GrdNineDChooseB_psi O V h) a Φ
  rw [GrdNineDChooseB_psi_coe] at this
  exact this

private theorem eval2_valuationSubring_hom_eq_map_eval {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (V : ValuationSubring L) (h : ∀ c ∈ O, algebraMap k₁ L c ∈ V)
    (Φ : MvPolynomial (Fin 2) O) (b : Fin 2 → O) :
    eval₂ (GrdNineDChooseB_psi O V h) (fun i => GrdNineDChooseB_psi O V h (b i)) Φ =
      GrdNineDChooseB_psi O V h (eval b Φ) := by
  have := eval₂_comp_left (GrdNineDChooseB_psi O V h) (RingHom.id O) b Φ
  rw [RingHom.comp_id] at this
  exact this.symm

private theorem residue_map_ne_zero_of_isUnit {L : Type} [Field L] {R : Type} [CommRing R]
    (V : ValuationSubring L) (ψ : R →+* V) (u : R) (hu : IsUnit u) :
    IsLocalRing.residue V (ψ u) ≠ 0 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff]
  exact fun hm => (IsLocalRing.mem_maximalIdeal _).1 hm (hu.map ψ)

end G
end PadicSections

namespace PadicSections
namespace G

open MvPolynomial

private theorem separatingFunction_goodI {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (Y : Finset L) (F : L → L → MvPolynomial (Fin 2) O)
    (hFe : ∀ y y', eval₂ ((algebraMap k₁ L).comp (algebraMap O k₁)) ![y, y'] (F y y') = 0)
    (b : Fin 2 → O) (hu : ∀ y ∈ Y, ∀ y' ∈ Y, IsUnit (eval b (F y y'))) :
    GrdNineDGoodI O Y (b 0) (b 1) := by
  rintro V hV y hy y' hy' ⟨h1, h2⟩
  have hyV := mem_of_valuation_sub_algebraMap_lt_one₃ (k₁ := k₁) V y (b 0) (hV.1 _ (b 0).2) h1
  have hy'V := mem_of_valuation_sub_algebraMap_lt_one₃ (k₁ := k₁) V y' (b 1) (hV.1 _ (b 1).2) h2
  let a : Fin 2 → V := ![⟨y, hyV⟩, ⟨y', hy'V⟩]
  have hc := GrdNineDChooseA_cong V (GrdNineDChooseB_psi O V hV.1) (F y y') a
    (fun i => GrdNineDChooseB_psi O V hV.1 (b i)) (by
      intro i
      rw [ValuationSubring.valuation_lt_one_iff]
      fin_cases i
      · simpa [a, GrdNineDChooseB_psi] using h1
      · simpa [a, GrdNineDChooseB_psi] using h2)
  rw [eval2_valuationSubring_hom_eq_map_eval] at hc
  have h0 : eval₂ (GrdNineDChooseB_psi O V hV.1) a (F y y') = 0 := by
    apply Subtype.ext
    rw [coe_eval2_valuationSubring_hom]
    have ha : (fun i => ((a i : V) : L)) = ![y, y'] := by
      funext i; fin_cases i <;> simp [a]
    rw [ha, hFe, ZeroMemClass.coe_zero]
  rw [h0, map_zero] at hc
  exact residue_map_ne_zero_of_isUnit V _ _ (hu y hy y' hy') hc.symm

end G
end PadicSections

namespace PadicSections
namespace G

open MvPolynomial

private theorem separatingFunction_goodII {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (hAC : IsAlgClosed k₁)
    (O : ValuationSubring k₁) (Y : Finset L) (F : L → L → MvPolynomial (Fin 2) O)
    (hFe : ∀ y y', eval₂ ((algebraMap k₁ L).comp (algebraMap O k₁)) ![y, y'] (F y y') = 0)
    (b : Fin 2 → O) (hu : ∀ y ∈ Y, ∀ y' ∈ Y, IsUnit (eval b (F y y'))) :
    GrdNineDGoodII O Y (b 0) := by
  rintro W hW ⟨y, hyY, hyW, hnc⟩ y' hy' hlt
  have hWO : ∀ c ∈ O, algebraMap k₁ L c ∈ W := fun c hc => by
    rw [← hW] at hc; exact ValuationSubring.mem_comap.1 hc
  have hy'W := mem_of_valuation_sub_algebraMap_lt_one₃ (k₁ := k₁) W y' (b 0) (hWO _ (b 0).2) hlt
  let PO : Polynomial O := eval₂ Polynomial.C ![Polynomial.C (b 0), Polynomial.X] (F y' y)
  have hev : eval b (F y' y) = PO.eval (b 1) := by
    have := eval₂_comp_left (Polynomial.evalRingHom (b 1)) Polynomial.C
      ![Polynomial.C (b 0), Polynomial.X] (F y' y)
    have e1 : (Polynomial.evalRingHom (b 1)).comp Polynomial.C = RingHom.id O :=
      RingHom.ext fun c => by simp
    have e2 : (Polynomial.evalRingHom (b 1)) ∘ ![Polynomial.C (b 0), Polynomial.X] = b := by
      funext i; fin_cases i <;> simp
    rw [e1, e2] at this
    exact this.symm
  have hunit : ∃ i, O.valuation ((PO.map (algebraMap O k₁)).coeff i) = 1 := by
    by_contra hn
    have hall : ∀ i, PO.coeff i ∈ IsLocalRing.maximalIdeal O := fun i => by
      rw [ValuationSubring.valuation_lt_one_iff]
      refine lt_of_le_of_ne (O.valuation_le_one _) ?_
      intro h; exact hn ⟨i, by rw [Polynomial.coeff_map]; exact h⟩
    have hm : PO.eval (b 1) ∈ IsLocalRing.maximalIdeal O := by
      rw [Polynomial.eval_eq_sum_range]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hall i)
    rw [← hev] at hm
    exact (IsLocalRing.mem_maximalIdeal _).1 hm (hu y' hy' y hyY)
  have hGa := (grdNineDGauss_holds k₁ L hAC O W y hW hyW hnc).2 (PO.map (algebraMap O k₁))
    (fun i => by rw [Polynomial.coeff_map]; exact (PO.coeff i).2) hunit
  have hA : Polynomial.aeval y (PO.map (algebraMap O k₁)) =
      eval₂ ((algebraMap k₁ L).comp (algebraMap O k₁)) ![algebraMap k₁ L (b 0), y] (F y' y) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have := eval₂_comp_left (Polynomial.eval₂RingHom ((algebraMap k₁ L).comp (algebraMap O k₁)) y)
      Polynomial.C ![Polynomial.C (b 0), Polynomial.X] (F y' y)
    have e1 : (Polynomial.eval₂RingHom ((algebraMap k₁ L).comp (algebraMap O k₁)) y).comp
        Polynomial.C = (algebraMap k₁ L).comp (algebraMap O k₁) :=
      RingHom.ext fun c => by simp
    have e2 : (Polynomial.eval₂RingHom ((algebraMap k₁ L).comp (algebraMap O k₁)) y) ∘
        ![Polynomial.C (b 0), Polynomial.X] = ![algebraMap k₁ L (b 0), y] := by
      funext i; fin_cases i <;> simp
    rw [e1, e2] at this
    exact this
  let a : Fin 2 → W := ![⟨y', hy'W⟩, ⟨y, hyW⟩]
  let c : Fin 2 → W := ![GrdNineDChooseB_psi O W hWO (b 0), ⟨y, hyW⟩]
  have hc := GrdNineDChooseA_cong W (GrdNineDChooseB_psi O W hWO) (F y' y) a c (by
      intro i
      rw [ValuationSubring.valuation_lt_one_iff]
      fin_cases i
      · simpa [a, c, GrdNineDChooseB_psi] using hlt
      · simp [a, c])
  have h0 : eval₂ (GrdNineDChooseB_psi O W hWO) a (F y' y) = 0 := by
    apply Subtype.ext
    rw [coe_eval2_valuationSubring_hom]
    have ha : (fun i => ((a i : W) : L)) = ![y', y] := by
      funext i; fin_cases i <;> simp [a]
    rw [ha, hFe, ZeroMemClass.coe_zero]
  rw [h0, map_zero] at hc
  have hm := (IsLocalRing.residue_eq_zero_iff _).1 hc.symm
  rw [ValuationSubring.valuation_lt_one_iff, coe_eval2_valuationSubring_hom] at hm
  have hcc : (fun i => ((c i : W) : L)) = ![algebraMap k₁ L (b 0), y] := by
    funext i; fin_cases i <;> simp [c, GrdNineDChooseB_psi]
  rw [hcc, ← hA, hGa] at hm
  exact lt_irrefl _ hm

theorem GrdNineDChoose_holds : MobiusConstantsExist := by
  intro k₁ L _ _ _ p O z₀ hS Y _
  have hAC : IsAlgClosed k₁ := hS.1
  have hF : PadicSections.B.IsFunField k₁ L := hS.2.2.2.2.1
  choose F hF0 hFe using GrdNineDChooseB_pair hF O
  obtain ⟨b, hb⟩ := GrdNineDChooseB_point O (Y ×ˢ Y) (fun q => F q.1 q.2) (fun q _ => hF0 q.1 q.2)
  have hu : ∀ y ∈ Y, ∀ y' ∈ Y, IsUnit (eval b (F y y')) := fun y hy y' hy' =>
    hb (y, y') (Finset.mk_mem_product hy hy')
  exact ⟨b 0, b 1, (b 0).2, (b 1).2, separatingFunction_goodI O Y F hFe b hu,
    separatingFunction_goodII hAC O Y F hFe b hu⟩

end G
end PadicSections
