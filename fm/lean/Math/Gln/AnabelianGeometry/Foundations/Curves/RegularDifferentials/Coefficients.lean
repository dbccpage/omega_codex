import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.SumMap

noncomputable section

open Classical

namespace PadicSections.G.Mv.DiagonalFunctionFirstOrder

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DiagonalFunctionData PadicSections.G.Mv.ValueDivisorTransport PadicSections.G.Mv.DivisorPairTransport PadicSections.G.Mv.RegularEvaluationKernel PadicSections.G.Mv.RiemannRochSumMap

theorem consA_of : ConsA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind n E v α hD w hw hcc
  have hD' := hD
  obtain ⟨hE, hEp, hn, hℓ, hv, hvL, hvu, hα, hdu⟩ := hD
  obtain ⟨s, V, hs, h1, h2⟩ := hcc
  subst hn
  have hC : C.IsCurveModel := hOK.1
  have hF : IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set L0 := k0 K k Ω with hL0
  set E₀ := S.E₀ L0 with hE₀
  have hk1 : L0 ≤ C.ptF L0 S.P₁ := fun a ha => IntermediateField.subset_adjoin K _ (Or.inl ha)
  have hkE : L0 ≤ E₀ := le_trans hk1 le_sup_left
  have hpv := placeDivisorSecondStatement_holds p K k Ω hp hU C hC
  have hP1 : C.IsRationalPointOver E₀ S.P₁ := (hpv E₀ S.P₁).2 (fun f hf hfV =>
    (le_sup_left : C.ptF L0 S.P₁ ≤ E₀) (IntermediateField.subset_adjoin K _
      (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfV, rfl⟩)))
  have hP2 : C.IsRationalPointOver E₀ S.P₂ := (hpv E₀ S.P₂).2 (fun f hf hfV =>
    (le_sup_right : C.ptF L0 S.P₂ ≤ E₀) (IntermediateField.subset_adjoin K _
      (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfV, rfl⟩)))
  have hEE : ∀ i, C.IsRationalPointOver E₀ (E i) := fun i => RationalSupport.pt_mono L0 E₀ hkE hpv _ (hEp i).1
  have hFLE : C.FunctionSubfieldOver L0 ≤ C.FunctionSubfieldOver E₀ := PadicSections.G.FL_le_FL_of_le C hkE
  obtain ⟨G, hG, hGpt, -⟩ := PadicSections.G.JacobianConstruction.ra p K k Ω hp hU C hC E₀
  set E0 := ∑ i, C.pnt (E i) with hE0d
  have hE0G : E0 ∈ G := G.sum_mem (fun i _ => hGpt _ (hEE i))
  set N : ℤ := 3 * (C.g : ℤ) with hN
  set D1 := C.pnt S.P₁ - C.pnt S.P₂ + E0 with hD1
  set D2 := C.nInf N - C.pnt S.P₁ + C.pnt S.P₂ - E0 with hD2
  have hD12 : D1 + D2 = C.nInf N := by rw [hD1, hD2]; abel
  have hn0 : C.nInf 0 = 0 := by unfold Cv.nInf; rw [zero_smul]
  have hO1 : C.IsSpannedOverSubfield E₀ (LSp D1) := by
    have h := (hG D1).1 (G.add_mem (G.sub_mem (hGpt _ hP1) (hGpt _ hP2)) hE0G) 0
    rwa [hn0, add_zero] at h
  have hO2 : C.IsSpannedOverSubfield E₀ (LSp D2) := by
    have h := (hG (-C.pnt S.P₁ + C.pnt S.P₂ - E0)).1
      (G.sub_mem (G.add_mem (G.neg_mem (hGpt _ hP1)) (hGpt _ hP2)) hE0G) N
    have e : -C.pnt S.P₁ + C.pnt S.P₂ - E0 + C.nInf N = D2 := by rw [hD2]; abel
    rwa [e] at h
  obtain ⟨hRR, hdegK⟩ := PadicSections.G.Mv.riemannRoch_and_deg_canonical hU hC S.Δ₁
  have hdE := deg_sum hU hC E
  have hdD1 : HDiv.deg D1 = C.g := by
    rw [hD1, deg_add, deg_sub, deg_pointDivisor hU hC, deg_pointDivisor hU hC, hdE]; ring
  have hℓ1 : 1 ≤ C.ℓ D1 := by
    have := hRR D1; rw [hdD1] at this; omega
  have hdD2 : HDiv.deg D2 = 2 * C.g := by
    rw [hD2, deg_sub, deg_add, deg_sub, deg_nInf hU hC, deg_pointDivisor hU hC, deg_pointDivisor hU hC, hdE]; ring
  have hℓ2 : C.ℓ D2 = C.g + 1 := by
    have h := hRR D2
    rw [ell_zero_of_neg (D := S.Δ₁.K₀ - D2) hC (by rw [deg_sub, hdegK, hdD2]; omega), hdD2] at h
    omega
  have hℓM : C.ℓ (C.nInf N) = 2 * C.g + 1 := by
    have h := hRR (C.nInf N)
    rw [ell_zero_of_neg (D := S.Δ₁.K₀ - C.nInf N) hC (by rw [deg_sub, hdegK, deg_nInf hU hC]; omega),
      deg_nInf hU hC] at h
    omega
  have hFD1 : FiniteDimensional Ω (LSp D1) := (hC.2.1.1 D1).1
  have hFD2 : FiniteDimensional Ω (LSp D2) := (hC.2.1.1 D2).1
  have hFM : FiniteDimensional Ω (LSp (C.nInf N)) := (hC.2.1.1 (C.nInf N)).1
  have hφex : ∃ φ ∈ LSp D1, φ ∈ C.FunctionSubfieldOver E₀ ∧ φ ≠ 0 := by
    by_contra hno
    push Not at hno
    have hbot : LSp D1 = ⊥ := hO1.trans (Submodule.span_eq_bot.2 (fun x hx => hno x hx.1 hx.2))
    have h0 : C.ℓ D1 = 0 := Submodule.finrank_eq_zero.2 hbot
    omega
  obtain ⟨φ, hφD, hφE, hφ0⟩ := hφex
  have hwL : ∀ j, w j ∈ LSp (C.nInf N) := fun j => (hw j).1
  set A := RiemannRochSumMap₂ (Ω := Ω) hD12 w hwL hφD with hA
  have hAinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' := congrArg Subtype.val hx
    rw [hA, coe_amap_eq_sum_add_mul] at hx'
    simp only [ZeroMemClass.coe_zero] at hx'
    have hq : (0 - ∑ j, algebraMap Ω C.F (x.1 j) * w j) / φ = (x.2 : C.F) := by
      rw [div_eq_iff hφ0]
      have : ∑ j, algebraMap Ω C.F (x.1 j) * w j = ∑ j, x.1 j • w j :=
        Finset.sum_congr rfl (fun j _ => (Algebra.smul_def _ _).symm)
      rw [this]
      linear_combination -hx'
    have hb := PadicSections.G.Mv.EvaluationInjective.inj p K k Ω hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind
      C.g E v α hD' w hw s V hs h1 h2 φ hφ0 hφD x.1 (by rw [hq]; exact x.2.2)
    have hx1 : x.1 = 0 := funext hb
    have hx2 : (x.2 : C.F) = 0 := by
      rw [hx1] at hx'
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hx'
      exact (mul_eq_zero.1 hx').resolve_left hφ0
    exact Prod.ext hx1 (Subtype.ext hx2)
  have hrk : Module.finrank Ω ((Fin C.g → Ω) × LSp D2) = Module.finrank Ω (LSp (C.nInf N)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    have e2 : Module.finrank Ω (LSp D2) = C.g + 1 := hℓ2
    have eM : Module.finrank Ω (LSp (C.nInf N)) = 2 * C.g + 1 := hℓM
    rw [e2, eM]; ring
  have hAsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).1 hAinj
  have hvM : v ∈ LSp (C.nInf N) := by
    have h0 : (0 : C.Dv) ≤ E0 := by
      apply Finset.sum_nonneg; intro i _; unfold Cv.pnt
      exact Finsupp.single_nonneg.2 zero_le_one
    have := PadicSections.G.Mv.RiemannRochProductSolution.mul_mem_riemannRochSpace_add₅ hvL (PadicSections.G.Mv.one_mem_riemannRochSpace_of_nonneg E0 h0)
    rwa [mul_one, sub_add_cancel] at this
  obtain ⟨x, hxv⟩ := hAsurj ⟨v, hvM⟩
  have hxv' := congrArg Subtype.val hxv
  rw [hA, coe_amap_eq_sum_add_mul] at hxv'
  have hm2 : (x.2 : C.F) ∈ Submodule.span Ω ((LSp D2 : Set C.F) ∩ C.FunctionSubfieldOver E₀) := by
    rw [← hO2]; exact x.2.2
  obtain ⟨r, cc, nn, hnn⟩ := (Submodule.mem_span_set' (R := Ω)).1 hm2
  obtain ⟨Q, hQi, hQp, hQℓ⟩ := PadicSections.G.JacobianConstruction.av p K k Ω hp hU C hC {C.nInf N} {C.inf}
  set q := 2 * C.g + 1 with hq
  set Y : Fin q → C.CurvePlace₂ := fun i => Q i.val with hYd
  have hYi : Function.Injective Y := fun a b h => Fin.ext (hQi h)
  have hYp : ∀ i, C.IsRationalPointOver L0 (Y i) ∧ Y i ≠ C.inf := fun i =>
    ⟨(hQp i).1, fun h => (hQp i).2 (by rw [Finset.mem_singleton]; exact h)⟩
  have hYℓ : C.ℓ (C.nInf N - ∑ i, C.pnt (Y i)) = 0 := by
    have hsum : (∑ i, C.pnt (Y i)) = ∑ i ∈ Finset.range q, C.pnt (Q i) :=
      Fin.sum_univ_eq_sum_range (fun i => C.pnt (Q i)) q
    rw [hsum, hQℓ (C.nInf N) (Finset.mem_singleton_self _) q, hℓM, hq, Nat.sub_self]
  have hFY : FiniteDimensional Ω (LSp (C.nInf N - ∑ i, C.pnt (Y i))) := (hC.2.1.1 _).1
  set ev := evM hF hΩ L0 Y hYp N with hev
  have hevinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hm := mem_riemannRochSpace_sub_of_value_eq_zero hF hΩ hYi hYp N z.2 (fun j => by
      have := congrFun hz j
      rwa [hev, evalMap_apply_eq_value] at this)
    have h0 : LSp (C.nInf N - ∑ i, C.pnt (Y i)) = ⊥ := Submodule.finrank_eq_zero.1 hYℓ
    rw [h0, Submodule.mem_bot] at hm
    exact Subtype.ext hm
  have hYE : ∀ i, C.IsRationalPointOver E₀ (Y i) := fun i => RationalSupport.pt_mono L0 E₀ hkE hpv _ (hYp i).1
  have hval : ∀ (f : LSp (C.nInf N)), (f : C.F) ∈ C.FunctionSubfieldOver E₀ → ∀ j, ev f j ∈ E₀ := by
    intro f hf j
    rw [hev, evalMap_apply_eq_value]
    exact PadicSections.G.Mv.PlaceValueBasics.vl_mem_of_pt_of_mem_FL (hYE j) hf (reg (hYp j).1 (hYp j).2 N f.2)
  have hφn : ∀ k, φ * (nn k : C.F) ∈ LSp (C.nInf N) := fun k => by
    have := PadicSections.G.Mv.RiemannRochProductSolution.mul_mem_riemannRochSpace_add₅ hφD (nn k).2.1
    rwa [hD12] at this
  set xs : Fin C.g ⊕ Fin r → LSp (C.nInf N) :=
    Sum.elim (fun j => ⟨w j, hwL j⟩) (fun k => ⟨φ * (nn k : C.F), hφn k⟩) with hxs
  have hrel : (⟨v, hvM⟩ : LSp (C.nInf N)) = ∑ k, (Sum.elim x.1 cc k) • xs k := by
    apply Subtype.ext
    rw [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
    simp only [hxs, Sum.elim_inl, Sum.elim_inr, Submodule.coe_smul]
    have hxv'' : ∑ j, x.1 j • w j + φ * (x.2 : C.F) = v := hxv'
    rw [← hxv'', ← hnn, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => mul_smul_comm _ _ _)
  obtain ⟨c', hc'E, hc'⟩ := PadicSections.G.Mv.RiemannRochProductSolution.sol E₀.toSubfield ev hevinj ⟨v, hvM⟩ xs
    (hval _ (hFLE hv))
    (fun k j => by
      rcases k with k | k
      · exact hval _ (hFLE (hw k).2.1) j
      · exact hval _ ((C.FunctionSubfieldOver E₀).mul_mem hφE (nn k).2.2) j)
    (Sum.elim x.1 cc) hrel
  refine ⟨fun j => c' (Sum.inl j), fun j => hc'E (Sum.inl j), φ, hφ0, hφD, ?_⟩
  have hv' := congrArg Subtype.val hc'
  rw [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum] at hv'
  simp only [hxs, Sum.elim_inl, Sum.elim_inr, Submodule.coe_smul] at hv'
  have e : (v - ∑ j, algebraMap Ω C.F (c' (Sum.inl j)) * w j) / φ =
      ∑ k, c' (Sum.inr k) • (nn k : C.F) := by
    rw [div_eq_iff hφ0]
    have hs1 : ∑ j, algebraMap Ω C.F (c' (Sum.inl j)) * w j = ∑ j, c' (Sum.inl j) • w j :=
      Finset.sum_congr rfl (fun j _ => (Algebra.smul_def _ _).symm)
    have hs2 : ∑ k, c' (Sum.inr k) • (φ * (nn k : C.F)) = (∑ k, c' (Sum.inr k) • (nn k : C.F)) * φ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by rw [smul_mul_assoc, mul_comm (nn k : C.F) φ])
    rw [hs1, ← hs2]
    nth_rewrite 1 [hv']
    ring
  rw [e]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (nn k).2.1)

end PadicSections.G.Mv.DiagonalFunctionFirstOrder
