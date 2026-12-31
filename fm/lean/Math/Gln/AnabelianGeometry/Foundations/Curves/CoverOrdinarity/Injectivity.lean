import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.SemilinearRank
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.KummerDivisorMultiples
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part06
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.ProductsOfSections

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem cartierInjectiveOffSection_of (hYK : CoverMapGenericPoints) (hRd1 : CurvePairFirstProperty) (hRy : NoExactFormProperty) (hKtd : Ktd) (hCa0 : CartierOperatorStatement) : CartierInjectiveOffSection := by
  intro p k Ω _ _ _ hp hU l _ hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ
  obtain ⟨hMorY, ⟨A, hA⟩, hYA⟩ := hYK p k Ω hp hU C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK n hn πY hπY
  obtain ⟨a₀, -, hKc, hGen⟩ := hYA A
  obtain ⟨-, hGn⟩ := hGen hA
  set Dg : C.Dv := n • (i a₀ : C.Dv) with hDg
  have hInjG : Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • Dg) : Set C.F) := by
    have := hRy p k k Ω hp hU C hC1.1 Δ T₀ Φ d η i hJ hT₀ (n • a₀) hGn
    simpa [hDg, map_nsmul] using this
  obtain ⟨ma, fa, hfa, hma, hfa0, hfaP⟩ :=
    hRd1 p k k Ω hp hU C hC1.1 Δ ((r + 1) * C.g) T hT πY hMorY A Dg hA hKc 1
  set πp : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T := fun V => (((p - 1 + 1 : ℕ)) : ℤ) • πY V with hπp
  have hMorp : Mor k C T πp := IntegerMultipleMorphism.morphism_zsmul hT _ hMorY
  have hKcp : ∀ x D₁, HasThetaPullbackDatum C T πY x D₁ → HasThetaPullbackDatum C T πp x ((p - 1 + 1) • D₁) := fun x D₁ h =>
    hasThetaPullbackDatum_succ_nsmul hKtd hp hU hC1.1 hT hMorY h (p - 1)
  obtain ⟨mb, fb, hfb, hmb, hfb0, hfbP⟩ :=
    hRd1 p k k Ω hp hU C hC1.1 Δ ((r + 1) * C.g) T hT πp hMorp A _ hA (hKcp A Dg hKc) 0
  have hcl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (c0_of p k k Ω hp hU).1
  have hnza := (PadicSections.G.Products₂.s0b p k k Ω hp hU _ T hT (k0 k k Ω) hcl ma 0 fa hma
    (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) hfa).1 hfa0 A hA
  have hnzb := (PadicSections.G.Products₂.s0b p k k Ω hp hU _ T hT (k0 k k Ω) hcl mb 0 fb hmb
    (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) hfb).1 hfb0 A hA
  haveI : CharP k p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : PerfectRing Ω p := PerfectRing.ofSurjective Ω p (fun x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
    exact ⟨z, by rw [frobenius_def, hz]⟩)
  have hC0 := hCa0 p k k Ω hp hU C hC1.1 Δ
  have hadd : ∀ x y, Δ.CartierOperator p (x + y) = Δ.CartierOperator p x + Δ.CartierOperator p y := hC0.2.1.1
  have hsm : ∀ (c : Ω) (x : C.F), Δ.CartierOperator p ((c ^ p) • x) = c • Δ.CartierOperator p x := fun c x => by
    rw [Algebra.smul_def, map_pow, hC0.2.1.2.1, ← Algebra.smul_def]
  have hfd : ∀ D : C.Dv, FiniteDimensional Ω (Δ.FormsWithBoundedPoles D) := fun D => (hC1.1.2.1.1 (Δ.K₀ + D)).1
  have hpp : p - 1 + 1 = p := Nat.succ_pred_eq_of_pos hp.pos
  refine ⟨ma + mb, fun Y => fa Y * fb Y,
    PadicSections.G.ThetaSectionProducts.sec_mul PadicSections.G.Products₂.s0a hp hU hT hma hmb hfa hfb, by omega, ?_, ?_⟩
  · intro h0
    have := congrFun h0 A
    exact mul_ne_zero hnza hnzb this
  · intro x D₁ hx hKx1
    have hxa : fa x ≠ 0 := left_ne_zero_of_mul hx
    have hxb : fb x ≠ 0 := right_ne_zero_of_mul hx
    have r1 := hfaP x D₁ hxa hKx1
    have r0 := hfbP x _ hxb (hKcp x D₁ hKx1)
    rw [Function.iterate_one, pow_one] at r1
    rw [Function.iterate_zero, pow_zero, one_smul, one_smul, hpp, Set.image_id, Set.image_id,
      Submodule.span_eq, Submodule.span_eq] at r0
    haveI := hfd (p • Dg)
    haveI := hfd (p • D₁)
    have gG := (injOn_iff_finrank_span_image_eq p (Δ.CartierOperator p) hadd hsm (Δ.FormsWithBoundedPoles (p • Dg))).1 hInjG
    exact (injOn_iff_finrank_span_image_eq p (Δ.CartierOperator p) hadd hsm (Δ.FormsWithBoundedPoles (p • D₁))).2 (by rw [r1, gG]; exact r0.symm)

end PadicSections.G.Mv
