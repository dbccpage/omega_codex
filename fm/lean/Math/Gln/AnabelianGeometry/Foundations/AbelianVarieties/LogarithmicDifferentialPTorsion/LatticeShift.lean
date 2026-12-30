import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LatticeShiftStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaNonvanishing
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.ConstantRatio
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem existsShiftedFunctionWithDivisor_of_jc_ra (hJc : PlaceDivisorTwelfthStatement) (hRa : PlaceDivisorFifthStatement) : ExistsLatticeShiftFunctionWithDivisor := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hMd := hC.1
  have hF : B.IsFunField Ω C.F := hMd.1
  have hfl : ∀ Y, T.fl Y = C.fl (i Y : C.Dv) := hJd.2.2.2.2.2.2.1
  have hΛ : ∀ Y, Y ∈ T.Λ ↔ (i Y : C.Dv) ∈ B.Prin Ω C.F := hJd.2.2.2.2.1
  have hfla : T.fl a ≤ L := by
    intro c hc
    refine mem_of_pow_prime_mem_of_isAlgClosed p hp L hCl.1 c (hL1 ?_)
    refine (le_sup_right : IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p} ≤ _) ?_
    exact IntermediateField.subset_adjoin K _ ⟨c, hc, rfl⟩
  obtain ⟨y, hyP, hypt⟩ := hJc p K k Ω hp hU C hMd L (i a : C.Dv) hCl (i a).2 (by rw [← hfl a]; exact hfla)
  have hy0 : y ∈ B.DegreeZeroDivisors Ω C.F := by
    obtain ⟨f, hf, hfy⟩ := hyP
    exact deg_principal_divisor_eq_zero hF hf hfy
  let lam : T.M := i.symm ⟨y, hy0⟩
  have hilam : (i lam : C.Dv) = y := by simp [lam]
  let ao : T.M := a + lam
  have hao : ao - a ∈ T.Λ := by
    rw [show ao - a = lam by simp [ao], hΛ, hilam]; exact hyP
  have hiao : (i ao : C.Dv) = (i a : C.Dv) + y := by simp [ao, hilam]
  obtain ⟨G₀, hG₀, -, hG₀X⟩ := hRa p K k Ω hp hU C hMd (k0 K k Ω ⊔ T.fl (p • a))
  have hpao : (i (p • ao) : C.Dv) = p • (i ao : C.Dv) := by simp
  have hX0 : p • (i ao : C.Dv) ∈ B.DegreeZeroDivisors Ω C.F := AddSubgroup.nsmul_mem _ (i ao).2 p
  have hflX : C.fl (p • (i ao : C.Dv)) ≤ k0 K k Ω ⊔ T.fl (p • a) := by
    rw [← hpao, ← hfl]
    have hlam : p • lam ∈ T.Λ := by
      rw [hΛ]; simp only [map_nsmul, AddSubgroup.coe_nsmul, hilam]; exact AddSubgroup.nsmul_mem _ hyP p
    have h1 := hOK.o5d (p • a) (-(p • lam))
    rw [hOK.o5c _ (T.Λ.neg_mem hlam), sup_bot_eq] at h1
    have e : p • a - -(p • lam) = p • ao := by simp [ao, smul_add]
    rw [e] at h1
    exact h1.trans le_sup_right
  obtain ⟨y', hy'P, hY⟩ := ((hG₀X _ hX0).1).1 hflX
  refine ⟨ao, ?_⟩
  obtain ⟨G, hG, hGpt, -⟩ := hRa p K k Ω hp hU C hMd L
  have hYL : p • (i ao : C.Dv) + y' ∈ G := by
    rw [hG]
    have h1 := (hG₀ _).1 hY
    exact rationallySpannedDivisors_mono C hL0 h1
  have haoG : (i ao : C.Dv) ∈ G := by
    rw [← Finsupp.sum_single (i ao : C.Dv), Finsupp.sum]
    refine sum_mem fun V hV => ?_
    have hV' : V ∈ ((i a : C.Dv) + y).support := by rw [← hiao]; exact hV
    rw [show Finsupp.single V ((i ao : C.Dv) V) = ((i ao : C.Dv) V) • C.pnt V by
      simp [Cv.pnt, Finsupp.smul_single]]
    exact G.zsmul_mem (hGpt V (hypt V hV')) _
  have hy'G : y' ∈ G := by
    have := G.sub_mem hYL (G.nsmul_mem haoG p)
    simpa using this
  have hOvr : C.IsSpannedOverSubfield L (B.LSp y') := by
    have := (hG y').1 hy'G 0
    simpa [Cv.nInf] using this
  obtain ⟨f, hf0, hfy⟩ := hy'P
  have hfinv : f⁻¹ ∈ B.LSp y' := by
    rw [mem_riemannRochSpace_iff_neg_le_div hF (DivisorOfProductInverse.divOf_inv hfy)]
    intro V; simp
  have hne : ∃ γ ∈ (B.LSp y' : Set C.F) ∩ C.FunctionSubfieldOver L, γ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : Submodule.span Ω ((B.LSp y' : Set C.F) ∩ C.FunctionSubfieldOver L) = ⊥ :=
      (Submodule.span_eq_bot).2 fun x hx => hcon x hx
    have : f⁻¹ ∈ Submodule.span Ω ((B.LSp y' : Set C.F) ∩ C.FunctionSubfieldOver L) := by
      unfold Cv.IsSpannedOverSubfield at hOvr; rw [← hOvr]; exact hfinv
    rw [hbot, Submodule.mem_bot] at this
    exact inv_ne_zero hf0 this
  obtain ⟨γ, ⟨hγy, hγL⟩, hγ0⟩ := hne
  have hγf : γ * f ∈ B.LSp (0 : C.Dv) := by
    have hγy' : γ ∈ B.LSp y' := hγy
    rw [mem_riemannRochSpace_iff₄] at hγy' ⊢
    intro V t ht
    have h1 := hγy' V t ht
    rw [map_mul, hfy V t ht]
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    have hv : V.1.valuation t ^ (y' V) ≠ 0 := zpow_ne_zero _ (B.Voc_unif_ne_zero V ht)
    calc V.1.valuation γ * V.1.valuation t ^ (y' V)
        ≤ V.1.valuation t ^ (-(y' V)) * V.1.valuation t ^ (y' V) := by gcongr
      _ = 1 := by rw [← zpow_add₀ (B.Voc_unif_ne_zero V ht),
            neg_add_cancel, zpow_zero]
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_mem_riemannRochSpace_zero hF hγf
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact mul_ne_zero hγ0 hf0 hc
  have hγeq : γ = algebraMap Ω C.F c * f⁻¹ := by
    rw [← hc, mul_assoc, mul_inv_cancel₀ hf0, mul_one]
  refine ⟨γ, p • (i ao : C.Dv) + y', hao, hγ0, ?_, (hG₀ _).1 hY, hγL⟩
  have hdiv : B.IsDivOf Ω C.F γ (-y') := by
    intro V t ht
    rw [hγeq, map_mul, PlaceValueExistence.val_const V c hc0, one_mul]
    exact DivisorOfProductInverse.divOf_inv hfy V t ht
  simpa using hdiv

end PadicSections.G.Mv
