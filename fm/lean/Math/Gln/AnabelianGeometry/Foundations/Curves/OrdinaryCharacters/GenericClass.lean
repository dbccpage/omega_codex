import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.JacobianStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.SemilinearRank
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.KummerDivisorMultiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobiStatement
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part06
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.ProductsOfSections

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem fieldOfDefinition_neg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ} {h : ℕ} {T : ThetaVarietyData k Ω}
    (hT : T.IsThetaVariety p k h) (A : T.M) : T.fl (-A) = T.fl A := by
  have h0 : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem
  apply le_antisymm
  · have := hT.o5d 0 A
    rwa [zero_sub, h0, bot_sup_eq] at this
  · have := hT.o5d 0 (-A)
    rwa [zero_sub, neg_neg, h0, bot_sup_eq] at this

theorem genericInjOnSection_of (hRd1 : CurvePairFirstProperty) (hRy : NoExactFormProperty) (hKtd : Ktd) (hKtj : Ktj) (hCa0 : CartierOperatorStatement)
    (hZm : FixedAdjoinField.AbelJacobiIsMorphism) : GenericInjOnSection := by
  intro p k Ω _ _ _ hp hU C hC Δ T Φ d η iJ hJd hT
  obtain ⟨π, hMor, hπ⟩ := hZm p k k Ω hp hU C hC T hT Φ d η iJ hJd
  have hKc : ∀ a, HasThetaPullbackDatum C T π a (-(iJ a : C.Dv)) :=
    hKtj p k k Ω hp hU C hC.1 C.g T hT π hMor Φ d η iJ hJd hπ
  have hcl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (c0_of p k k Ω hp hU).1
  obtain ⟨A, hA⟩ := hT.o6c _ hcl
  have hA' : T.Gen C.g (k0 k k Ω) (-A) := by
    unfold ThetaVarietyData.Gen at hA ⊢; rw [fieldOfDefinition_neg hT]; exact hA
  set Dg : C.Dv := -(iJ (-A) : C.Dv) with hDgdef
  have hDg : Dg = (iJ A : C.Dv) := by rw [hDgdef, map_neg, AddSubgroup.coe_neg, neg_neg]
  have hInjG : Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • Dg) : Set C.F) := by
    rw [hDg]; exact hRy p k k Ω hp hU C hC.1 Δ T Φ d η iJ hJd hT A hA
  obtain ⟨ma, fa, hfa, hma, hfa0, hfaP⟩ :=
    hRd1 p k k Ω hp hU C hC.1 Δ C.g T hT π hMor (-A) Dg hA' (hKc (-A)) 1
  set πp : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T := fun V => (((p - 1 + 1 : ℕ)) : ℤ) • π V with hπp
  have hMorp : Mor k C T πp := IntegerMultipleMorphism.morphism_zsmul hT _ hMor
  have hKcp : ∀ x D₁, HasThetaPullbackDatum C T π x D₁ → HasThetaPullbackDatum C T πp x ((p - 1 + 1) • D₁) := fun x D₁ h =>
    hasThetaPullbackDatum_succ_nsmul hKtd hp hU hC.1 hT hMor h (p - 1)
  obtain ⟨mb, fb, hfb, hmb, hfb0, hfbP⟩ :=
    hRd1 p k k Ω hp hU C hC.1 Δ C.g T hT πp hMorp (-A) _ hA' (hKcp (-A) Dg (hKc (-A))) 0
  have hnza := (PadicSections.G.Products₂.s0b p k k Ω hp hU _ T hT (k0 k k Ω) hcl ma 0 fa hma
    (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) hfa).1 hfa0 (-A) hA'
  have hnzb := (PadicSections.G.Products₂.s0b p k k Ω hp hU _ T hT (k0 k k Ω) hcl mb 0 fb hmb
    (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) hfb).1 hfb0 (-A) hA'
  haveI : CharP k p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : PerfectRing Ω p := PerfectRing.ofSurjective Ω p (fun x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
    exact ⟨z, by rw [frobenius_def, hz]⟩)
  have hC0 := hCa0 p k k Ω hp hU C hC.1 Δ
  have hadd : ∀ x y, Δ.CartierOperator p (x + y) = Δ.CartierOperator p x + Δ.CartierOperator p y := hC0.2.1.1
  have hsm : ∀ (c : Ω) (x : C.F), Δ.CartierOperator p ((c ^ p) • x) = c • Δ.CartierOperator p x := fun c x => by
    rw [Algebra.smul_def, map_pow, hC0.2.1.2.1, ← Algebra.smul_def]
  have hfd : ∀ D : C.Dv, FiniteDimensional Ω (Δ.FormsWithBoundedPoles D) := fun D => (hC.1.2.1.1 (Δ.K₀ + D)).1
  have hpp : p - 1 + 1 = p := Nat.succ_pred_eq_of_pos hp.pos
  refine ⟨ma + mb, fun Y => fa Y * fb Y,
    PadicSections.G.ThetaSectionProducts.sec_mul PadicSections.G.Products₂.s0a hp hU hT hma hmb hfa hfb, by omega, ?_, ?_⟩
  · intro h0
    have := congrFun h0 (-A)
    exact mul_ne_zero hnza hnzb this
  · intro x hx _
    have hxa : fa x ≠ 0 := left_ne_zero_of_mul hx
    have hxb : fb x ≠ 0 := right_ne_zero_of_mul hx
    have r1 := hfaP x _ hxa (hKc x)
    have r0 := hfbP x _ hxb (hKcp x _ (hKc x))
    rw [Function.iterate_one, pow_one] at r1
    rw [Function.iterate_zero, pow_zero, one_smul, one_smul, hpp, Set.image_id, Set.image_id,
      Submodule.span_eq, Submodule.span_eq] at r0
    haveI := hfd (p • Dg)
    haveI := hfd (p • -(iJ x : C.Dv))
    have gG := (injOn_iff_finrank_span_image_eq p (Δ.CartierOperator p) hadd hsm (Δ.FormsWithBoundedPoles (p • Dg))).1 hInjG
    exact (injOn_iff_finrank_span_image_eq p (Δ.CartierOperator p) hadd hsm (Δ.FormsWithBoundedPoles (p • -(iJ x : C.Dv)))).2
      (by rw [r1, gG]; exact r0.symm)

end PadicSections.G.Mv
