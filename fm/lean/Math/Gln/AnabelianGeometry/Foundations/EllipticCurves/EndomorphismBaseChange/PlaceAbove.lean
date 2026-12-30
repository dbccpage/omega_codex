import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.EndomorphismBaseChange.PointDescent
noncomputable section
open Classical
namespace PadicSections.G.LtL_T1_E
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T0_C PadicSections.G.LtL_T1_A PadicSections.G.LtL_T1_D
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

theorem pushforward_mk_eq_sum_valueAtPlace (hE2 : E2) {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (hL : IsFunField K L)
    {b : K} (ha : IsLegendreParameter b) (u : PtL b L) (D : HDiv K L) :
    pu b u (QuotientAddGroup.mk D) = D.sum (fun Q n => n • vp b u Q) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D1 D2 h1 h2 =>
    rw [QuotientAddGroup.mk_add, map_add, h1, h2, Finsupp.sum_add_index']
    · intro Q; simp
    · intro Q m n; rw [add_smul]
  | single Q n =>
    rw [Finsupp.sum_single_index (by simp)]
    have e : (QuotientAddGroup.mk (Finsupp.single Q n) : Pic K L) =
        n • (QuotientAddGroup.mk (Finsupp.single Q 1) : Pic K L) := by
      have := map_zsmul (QuotientAddGroup.mk' (Prin K L)) n (Finsupp.single Q (1 : ℤ))
      rw [Finsupp.smul_single_one] at this
      exact this
    rw [e, map_zsmul, (hE2 K L b hL ha u).1 Q]

section C
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L]
  [Algebra F L]

theorem valueAtPlace_baseChange_eq_constantPoint (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    [IsAlgClosed κ] (hF : IsFunField κ F) {a : κ} (ha : IsLegendreParameter a) (ha' : IsLegendreParameter (algebraMap κ K a))
    {W' : HPlace K L} {W : HPlace κ F} (hW : W'.1.comap (algebraMap F L) = W.1) (uF : PtL a F) :
    vp (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') uF) W' =
      (ct a (vp a uF W) : PtL a K) := by
  by_cases h0 : vp a uF W = 0
  · rw [h0, constantPoint_zero₂]
    rcases co_cases uF with hu0 | ⟨X, Y, hXY⟩
    · rw [hu0, pointBaseChange_zero, valueAtPlace_zero₂]
    by_contra hne
    obtain ⟨c, d, hcX, hdY, -⟩ := exists_coords_valueAtPlace_of_ne_zero W' (coords_pointBaseChange _ (hc a) hXY) hne
    have hX : X ∈ W.1 := by
      rw [← hW, ValuationSubring.mem_comap]; exact (W'.1.valuation_le_one_iff _).1 (val_mem W' hcX)
    have hY : Y ∈ W.1 := by
      rw [← hW, ValuationSubring.mem_comap]; exact (W'.1.valuation_le_one_iff _).1 (val_mem W' hdY)
    obtain ⟨c0, hc0⟩ := ZeroSetFiniteness.val_ex hF W hX
    obtain ⟨d0, hd0⟩ := ZeroSetFiniteness.val_ex hF W hY
    have := coords_valueAtPlace_of_values ha W hXY hc0 hd0
    rw [h0] at this
    obtain ⟨h, hh⟩ := this
    exact Point.some_ne_zero h hh.symm
  rcases co_cases uF with hu0 | ⟨X, Y, hXY⟩
  · exact absurd (by rw [hu0, valueAtPlace_zero₂]) h0
  obtain ⟨c, d, hc1, hd1, hcd⟩ := exists_coords_valueAtPlace_of_ne_zero W hXY h0
  have h1 := coords_valueAtPlace_of_values ha' W' (coords_pointBaseChange _ (hc a) hXY) (val_up hc hW hc1) (val_up hc hW hd1)
  exact co_uniq h1 (coords_constantPoint hcd)

end C

section L
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L]
  [Algebra F L]

def lift (hup : ∀ W : HPlace κ F, ∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1) (W : HPlace κ F) :
    HPlace K L := (hup W).exists.choose

theorem hlift (hup : ∀ W : HPlace κ F, ∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1) (W : HPlace κ F) :
    (lift hup W).1.comap (algebraMap F L) = W.1 := (hup W).exists.choose_spec

theorem lift_inj (hup : ∀ W : HPlace κ F, ∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1) :
    Function.Injective (lift hup) := by
  intro W1 W2 h
  apply Subtype.ext
  rw [← hlift hup W1, ← hlift hup W2, h]

theorem pu_mapDomain_lift_eq_ct_pu (hE2 : E2) (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L) {a : κ} (ha : IsLegendreParameter a)
    (ha' : IsLegendreParameter (algebraMap κ K a)) (hup : ∀ W : HPlace κ F, ∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1)
    (uF : PtL a F) (D : HDiv κ F) :
    pu (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') uF)
      (QuotientAddGroup.mk (Finsupp.mapDomain (lift hup) D)) = (ct a (pu a uF (QuotientAddGroup.mk D)) : PtL a K) := by
  rw [pushforward_mk_eq_sum_valueAtPlace hE2 hL ha', Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
    pushforward_mk_eq_sum_valueAtPlace hE2 hF ha]
  show _ = bcH (algebraMap κ K) rfl _
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun W _ => ?_
  rw [map_zsmul, pointBaseChangeHom_apply, valueAtPlace_baseChange_eq_constantPoint hc hF ha ha' (hlift hup W) uF]
  rfl

end L

section P
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L]
  [Algebra F L]

theorem im_ct_eq_ct_ct (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) {a : κ}
    (P : Pt a) : im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (ct a P : PtL a F) =
      ct (algebraMap κ K a) (ct a P : PtL a K) := by
  have e1 := pointBaseChange_comp₃ (algebraMap κ F) (algebraMap F L) (b1 := a) rfl (hc a) P
  have e2 := pointBaseChange_comp₃ (algebraMap κ K) (algebraMap K L) (b1 := a) rfl rfl P
  have hr : (algebraMap F L).comp (algebraMap κ F) = (algebraMap K L).comp (algebraMap κ K) := RingHom.ext hc
  show im _ _ (im _ _ P) = im _ _ (im _ _ P)
  rw [e1, e2, hr]

theorem pb_im_ct_mapDomain_lift (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L) {a : κ} (ha : IsLegendreParameter a)
    (ha' : IsLegendreParameter (algebraMap κ K a)) (hup : ∀ W : HPlace κ F, ∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1)
    (hunif : ∀ (W : HPlace κ F) (W' : HPlace K L), W'.1.comap (algebraMap F L) = W.1 → ∀ t, IsUnif W t →
      IsUnif W' (algebraMap F L t))
    {vF : PtL a F} (hNc : IsNonconstantPoint a vF) {P : Pt a} {E : HDiv κ F} (hE : IsPointPullback a vF P E) :
    IsPointPullback (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') vF)
      (ct a P : PtL a K) (Finsupp.mapDomain (lift hup) E) := by
  intro Q'
  by_cases hC : Q'.1.comap (algebraMap F L) = ⊤
  · have hnot : Q' ∉ Set.range (lift hup) := by
      rintro ⟨W, rfl⟩; exact W.2.2 ((hlift hup W).symm.trans hC)
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
    refine ⟨fun _ => rfl, fun hvp => absurd hvp ?_⟩
    have hmem : ∀ z : F, algebraMap F L z ∈ Q'.1 := fun z => by
      have : z ∈ Q'.1.comap (algebraMap F L) := by rw [hC]; trivial
      exact this
    rcases co_cases vF with h0 | ⟨X, Y, hXY⟩
    · exact (hNc ⟨0, by rw [constantPoint_zero₂, h0]⟩).elim
    obtain ⟨c, hc1⟩ := ZeroSetFiniteness.val_ex hL Q' (hmem X)
    obtain ⟨d, hd1⟩ := ZeroSetFiniteness.val_ex hL Q' (hmem Y)
    have hco := coords_valueAtPlace_of_values ha' Q' (coords_pointBaseChange _ (hc a) hXY) hc1 hd1
    intro heq
    rw [heq] at hco
    rcases co_cases P with hP0 | ⟨c0, d0, hP⟩
    · rw [hP0, constantPoint_zero₂] at hco
      obtain ⟨h, hh⟩ := hco
      exact Point.some_ne_zero h hh.symm
    obtain ⟨e1, -⟩ := co_eq hco (coords_constantPoint (L := K) hP)
    rw [e1] at hc1
    have hz : X - algebraMap κ F c0 ≠ 0 := sub_ne_zero.2 (x_coord_ne_algebraMap ha hF hNc hXY c0)
    have hv1 : Q'.1.valuation (algebraMap F L (X - algebraMap κ F c0)) < 1 := by
      rw [map_sub, hc]; exact hc1
    have hinv : (algebraMap F L (X - algebraMap κ F c0))⁻¹ ∈ Q'.1 := by rw [← map_inv₀]; exact hmem _
    have hv2 := (Q'.1.valuation_le_one_iff _).2 hinv
    have hez : algebraMap F L (X - algebraMap κ F c0) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F L).injective).2 hz
    have h1 : Q'.1.valuation (algebraMap F L (X - algebraMap κ F c0)) *
        Q'.1.valuation ((algebraMap F L (X - algebraMap κ F c0))⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hez, map_one]
    have hlt := lt_of_le_of_lt (mul_le_mul_right hv2 _) (by rw [mul_one]; exact hv1)
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨W, hW⟩ : ∃ W : HPlace κ F, W.1 = Q'.1.comap (algebraMap F L) :=
    ⟨⟨_, fun c => by rw [ValuationSubring.mem_comap, hc]; exact Q'.2.1 _, hC⟩, rfl⟩
  have hQ' : Q' = lift hup W := (hup W).unique hW.symm (hlift hup W)
  subst hQ'
  have hval : (Finsupp.mapDomain (lift hup) E) (lift hup W) = E W := Finsupp.mapDomain_apply_of_injective (lift_inj hup) E W
  have hvp := valueAtPlace_baseChange_eq_constantPoint hc hF ha ha' (hlift hup W) vF
  rw [hval]
  refine ⟨fun hne => (hE W).1 fun h => hne (by rw [hvp, h]), fun heq x y t hxy ht => ?_⟩
  have hP : vp a vF W = P := pointBaseChange_injective₂ (algebraMap κ K) (b1 := a) rfl (hvp.symm.trans heq)
  have hdiff : im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') vF -
      ct (algebraMap κ K a) (ct a P : PtL a K) =
      im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (vF - ct a P) := by
    rw [← im_ct_eq_ct_ct hc P]
    exact (map_sub (bcH (algebraMap F L) (hc a)) vF (ct a P)).symm
  rcases co_cases (vF - ct a P) with h0 | ⟨X0, Y0, hXY0⟩
  · exact (hNc ⟨P, (sub_eq_zero.1 h0).symm⟩).elim
  rw [hdiff] at hxy
  obtain ⟨e1, e2⟩ := co_eq hxy (coords_pointBaseChange _ (hc a) hXY0)
  subst e1 e2
  obtain ⟨tF, htF⟩ := ZeroSetFiniteness.unif_ex hF W
  have h1 := (hE W).2 hP X0 Y0 tF hXY0 htF
  have h2 := val_comap_gen (algebraMap F L) (hlift hup W) (z := X0 / Y0) (z' := tF ^ (E W)) (by rw [h1, map_zpow₀])
  rw [map_div₀] at h2
  rw [h2, map_zpow₀, map_zpow₀, ZeroSetFiniteness.unif_eq (hunif W (lift hup W) (hlift hup W) tF htF) ht]

end P
end PadicSections.G.LtL_T1_E
