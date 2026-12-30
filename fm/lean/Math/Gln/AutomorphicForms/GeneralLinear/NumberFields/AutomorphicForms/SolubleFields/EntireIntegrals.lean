import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ZetaIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
open GeneralLinearForms.Main.Top
open GeneralLinearForms.ArchimedeanRankinSelberg (characterSignPow)
open GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing (scalarMatrix_eq_diagonal_const mul_scalarMatrix_comm_field uni_one)
open GeneralLinearForms.Proofs₂.GluingScaling (map_scalarMatrix₃)
open GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter (EL_sum_eq_prod₂ ER_sum_eq_prod₃)
open Zeta

namespace Entire

theorem wf_neg {n : ℕ} (μ : Measure ℂ) (c : ℂ) {L : List CharacterEntry} (hL : L.length = n) {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (g) :
    Wf μ c L f (blockScalarDiagonal n (-1) * g) = (L.map fun x => ch x (-1 : ℂˣ)).prod * Wf μ c L f g := by
  subst hL
  have e : (∏ i : Fin L.length, ch (L.getD i 0) (-1 : ℂˣ) * mp (-1 : ℂˣ).val (((L.length : ℂ) - 1) / 2 - i.val)) = (L.map fun x => ch x (-1 : ℂˣ)).prod := by
    rw [← Fin.prod_univ_fun_getElem]
    exact Finset.prod_congr rfl fun i _ => by simp [mp, md]
  unfold Wf
  have : (fun x : GL (Fin L.length) ℂ => f (x * (blockScalarDiagonal L.length (-1) * g))) = (L.map fun x => ch x (-1 : ℂˣ)).prod • fun x => f (x * g) := by
    funext x
    have h := hf.2 1 (fun _ => -1) (x * g) uni_one
    rw [one_mul, ← scalarMatrix_eq_diagonal_const, e] at h
    rw [← mul_assoc, mul_scalarMatrix_comm_field, mul_assoc, h]; rfl
  rw [this, map_smul]; rfl

variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k}

theorem minus : ∃ z : (Ad k)ˣ, pinf z.val = -1 ∧ (∀ v, pv v z.val = 1) ∧ (blockScalarDiagonal r z : G k r) = jE (blockScalarDiagonal r (-1)) := by
  have B := hb.bas k
  obtain ⟨x, h1, h2⟩ := B.ex (-1) (fun _ => 1) (.of_forall fun _ => by simp)
  have e : x * x = 1 := B.ext _ _ (by simp [h1]) fun v => by simp [h2]
  refine ⟨⟨x, x, e, e⟩, h1, h2, (hb.cmp k r).ext _ _ ?_ fun v => ?_⟩
  · rw [((hb.cmp k r).jE _).1]
    exact (map_scalarMatrix₃ _ _).trans (congrArg _ (Units.ext h1))
  · rw [((hb.cmp k r).jE _).2]
    exact GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.localComponent_scalar_eq_one v r _ (h2 v)

theorem sign (two : 2 ≤ r) {h : 0 < r} {v : G k r → ℂ} {hc τ κ} (ht : E.Test ⟨r, h, v, hc⟩ τ) {L : InfinitePlace k → List CharacterEntry} {F : InfinitePlace k → GL (Fin r) ℂ → ℂ} (hL : ∀ w, (L w).length = r)
    (hF : ∀ w, F w ∈ NormalisedPrincipalSeries (L w)) (hv : WhittakerFactorsAtInfinity E.A (-1) v κ fun w => Wf E.μ (-1) (L w) (F w)) {g} (hg : co ((-1 : ℤ) : k) 0 v g ≠ 0) :
    ∏ w, characterSignPow ℂ (r + 1) (L w) = 1 := by
  have C := hb.cmp k r
  obtain ⟨z, z1, z2, z3⟩ := minus (k := k) (r := r)
  have y1 : glInfiniteComponent (g * (jE (glInfiniteComponent g))⁻¹) = 1 := by rw [map_mul, map_inv, (C.jE _).1, mul_inv_cancel]
  have e1 := hv.2 _ (glInfiniteComponent g) y1
  have e2 := hv.2 _ (blockScalarDiagonal r (-1) * glInfiniteComponent g) y1
  have e3 := (hb.co1 k r ((-1 : ℤ) : k)).cen 0 v z 1 (fun x => by
    rw [one_mul]
    exact s_scalar E ⟨r, h, v, hc⟩ τ z 1 (-1) two ht (by rw [z1, map_neg, map_one]) (fun u => by rw [z2, Rat.cast_one]) x) g
  have e4 : ∀ w, E.A.gI w (blockScalarDiagonal r (-1) * glInfiniteComponent g) = blockScalarDiagonal r (-1) * E.A.gI w (glInfiniteComponent g) := fun w => by
    rw [map_mul]
    congr 1
    exact (map_scalarMatrix₃ _ _).trans (congrArg _ (Units.ext (by simp)))
  rw [inv_mul_cancel_right] at e1
  rw [map_mul, ← z3, ← mul_assoc, ← GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, mul_assoc, inv_mul_cancel_right, e3] at e2
  simp only [e4, fun w => wf_neg E.μ (-1) (hL w) (hF w)] at e2
  rw [Finset.prod_mul_distrib, mul_left_comm, ← e1] at e2
  unfold characterSignPow
  rw [Finset.prod_pow, ← mul_right_cancel₀ hg e2, one_pow]

theorem zetaIntegral_smul_weight (c : k) (W : G k (r + 1) → ℂ) (C : ℂ) (a v : G k r → ℂ) (s : ℂ) : zt c (rs W (C • a)) v s = C * zt c (rs W a) v s := by
  unfold zt rs
  rw [← integral_const_mul]
  congr 1
  funext g
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Entire
open Entire

theorem s_entire {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_entire D := by
  rintro ⟨C, -, hC⟩ a a' h ha
  have fo := converseParameterLists_fo_holds
  obtain ⟨ν, hν⟩ := s_ArchimedeanConverse_St_nuK ℂ r
  obtain ⟨e, -, e', e0, hz⟩ := s_zeta D a a' ν h ha hν
  refine ⟨C * e / e', ?_⟩
  rintro _ ⟨sh, f, hsh, hf, rfl⟩ v τ κ W' hv
  have hz := hz sh f v τ κ W' hsh hf hv
  obtain ⟨hc, ht, hFct, hL⟩ := hv
  by_cases hne : ∃ g, co ((-1 : ℤ) : k) 0 v g ≠ 0
  swap
  · push Not at hne
    simp only [Int.cast_neg, Int.cast_one] at hne
    refine ⟨fun _ => 0, fo.2.2.1 0, 0, fun s _ => ?_⟩
    simp [zt, hne, fun g => (s_GammaMultiplicativity_whittakerOfDualFunction k r 1 v hc.cont (fun γ x _ => hc.inv γ x) g).1]
  obtain ⟨g, hg⟩ := hne
  choose L hL F hF hW' using hL
  obtain rfl : W' = fun w => Wf E.μ (-1) (L w) (F w) := funext hW'
  have sg := sign D.two ht (fun w => len ht (hL w)) hF hFct hg
  obtain ⟨Λ, hΛ, hS⟩ := hC _ τ rfl ht
  choose Z hZ hZ' using fun w => loc D hν (hf w) (len ht (hL w)) (hF w)
  obtain ⟨σ, hσ⟩ := far_and (far_and hz hS) (far_all hZ')
  refine ⟨_, fo.2.1 _ (1 / 2) (fo.1 _ _ (fo.2.2.1 (e * κ 1)) (fo.1 _ _ hΛ
    (GeneralLinearForms.Proofs₂.ConverseEntireFunctions.finiteOrder_prod fo Z fun w => GeneralLinearForms.Proofs₂.ConverseCompletedLFunction.fo_of_bs₂ (hZ w)))), σ, fun s hs => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hσ (s + 1 / 2) (by simp; linarith)
  have e1 : (e' : ℂ) ≠ 0 := ofReal_ne_zero.2 e0.ne'
  have e2 : 1 - (s + 1 / 2) = -s + 1 / 2 := by ring
  rw [add_sub_cancel_right] at h1 h2
  rw [Data.Y, EL_sum_eq_prod₂] at h3
  rw [Data.Y, ER_sum_eq_prod₃] at h4
  simp only [← hL] at h3 h4
  simp only [e2] at h2 h4 h5
  simp only [Pi.mul_apply]
  rw [zetaIntegral_smul_weight, h1, h2, ← Finset.prod_congr rfl fun w _ => (h5 w).2.1, ← Finset.prod_congr rfl fun w _ => (h5 w).2.2,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, sg, ← h3]
  refine ⟨by ring, ?_⟩
  rw [mul_one, mul_left_comm (Λ _), h4]
  field_simp

end GeneralLinearForms.OneLevel
