import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.LinearCombinations
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.LevelSubgroup
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.Multiplicativity
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.EulerPoincareTestFunctions
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.LeftDifferential
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerHomotopy
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Smoothing
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.FrobeniusNorm
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ModulusOfContinuity
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.NelsonBoundSmoothVectors
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Convolution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.TruncatedIntegralLimit
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Main
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.Bounds
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.ConstantTerm
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ConeHomotopy
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.HighestWeightScalars
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.StandardAlgebra
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LefschetzNumber
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralLocalisation
section
noncomputable section
namespace TwistedTraceFormula.J
theorem bound1 (Cb Cb' Rr Bq : ℝ) (hR : 0 ≤ Rr) (hB : 1 ≤ Bq) (c : ℕ) :
    ∃ C₁ α : ℝ, 0 ≤ C₁ ∧ 0 ≤ α ∧ ∀ m : ℕ, Cb' * Real.exp (Cb * (Rr * (m + 1))) * (Bq ^ (m + 1)) ^ c ≤ C₁ * Real.exp (α * m) := by
  have hL : 0 ≤ Real.log Bq := Real.log_nonneg hB
  have hB0 : 0 < Bq := by linarith
  set α := |Cb| * Rr + Real.log Bq * c with hα
  have a0 : 0 ≤ α := by positivity
  refine ⟨|Cb'| * Real.exp α, α, by positivity, a0, fun m => ?_⟩
  have e : (Bq ^ (m + 1)) ^ c = Real.exp (Real.log Bq * c * (m + 1)) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hB0]
    push_cast; ring_nf
  rw [e, mul_assoc, ← Real.exp_add]
  have h1 : Cb * (Rr * (m + 1)) + Real.log Bq * c * (m + 1) ≤ α * (m + 1) := by
    have : Cb ≤ |Cb| := le_abs_self _
    have : 0 ≤ Rr * ((m : ℝ) + 1) := by positivity
    rw [hα]; nlinarith
  calc Cb' * Real.exp (Cb * (Rr * (m + 1)) + Real.log Bq * c * (m + 1))
      ≤ |Cb'| * Real.exp (Cb * (Rr * (m + 1)) + Real.log Bq * c * (m + 1)) := by gcongr; exact le_abs_self _
    _ ≤ |Cb'| * Real.exp (α * (m + 1)) := by gcongr
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
theorem bound2 (CA C : ℝ) : ∃ C₁ α : ℝ, 0 ≤ C₁ ∧ 0 ≤ α ∧ ∀ m : ℕ, CA * C ^ m ≤ C₁ * Real.exp (α * m) := by
  have h1 : (0 : ℝ) < 1 + |C| := by positivity
  refine ⟨|CA|, Real.log (1 + |C|), abs_nonneg _, Real.log_nonneg (by linarith [abs_nonneg C]), fun m => ?_⟩
  have e : Real.exp (Real.log (1 + |C|) * m) = (1 + |C|) ^ m := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log h1]
  rw [e]
  calc CA * C ^ m ≤ |CA * C ^ m| := le_abs_self _
    _ = |CA| * |C| ^ m := by rw [abs_mul, abs_pow]
    _ ≤ _ := by gcongr; linarith
theorem dom {C₁ α C₂ α' : ℝ} (m : ℕ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (a : 0 ≤ α) (a' : 0 ≤ α') :
    C₁ * Real.exp (α * m) ≤ (C₁ + C₂) * Real.exp ((α + α') * m) ∧ C₂ * Real.exp (α' * m) ≤ (C₁ + C₂) * Real.exp ((α + α') * m) := by
  have m0 : (0 : ℝ) ≤ m := by positivity
  constructor
  · calc C₁ * Real.exp (α * m) ≤ (C₁ + C₂) * Real.exp ((α + α') * m) := by
          apply mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (by positivity) (by positivity)
      _ = _ := rfl
  · calc C₂ * Real.exp (α' * m) ≤ (C₁ + C₂) * Real.exp ((α + α') * m) := by
          apply mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (by positivity) (by positivity)
      _ = _ := rfl
end TwistedTraceFormula.J
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem specOf : SpecOf := by
  intro hC1 hAbs hMeas hHecke hUA hUB hFT hLoc hCT hCMP hDiv hEP hKA hL1 hSP hGel hC4 hDeg hProf hAt hlef
  obtain ⟨χ, hχ⟩ := hProf
  intro E _ _ n d l M i I hU hcard hSet hHarm J hJ
  obtain ⟨μ, hμ, hRI, hprod, hint⟩ := hMeas E n d
  obtain ⟨𝒟, h𝒟, hmain⟩ := hC4 E n d l M i I μ hμ hprod hU hSet hHarm hDeg χ hχ J hJ
  refine ⟨𝒟, h𝒟, ?_⟩
  intro V u φ huV hcu hsV hJV hsu hφ P hPv η hη
  obtain ⟨c, hc, hmain⟩ := hmain V u φ huV hsV hJV hsu hφ P hPv (η / 2) (by positivity)
  let w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (Fin (l.d i) × Fin (l.d i)) := fun i => Wt.generalLinearCoefficientSystem (l.hw i)
  have hS : ∀ i, ∃ (S : GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (ηS : ℝ), SpK (w i) μ c S ηS := fun i =>
    hSP (n + 1) _ (w i) μ hμ (fun h r k => hGel _ _ _ _ (l.hw i) h r k) c hc
  choose S ηS hSk using hS
  have hΦ := fun i => (hEP (n + 1) _ (w i) μ hμ).1 Set.univ isOpen_univ (Set.subset_univ _)
  choose Φ₀ hΦe hΦs hΦl hΦr using hΦ
  obtain ⟨a, hmain⟩ := hmain S (fun i => tW (w i) (Φ₀ i)) (fun i => tW (w i) (Φ₀ i)) ηS hSk hΦl hΦl
  obtain ⟨CA, Cc, C₂, T₁, k, hC4'⟩ := hmain 1 one_pos
  obtain ⟨B₀, R₀, hB₀, hR₀, hH⟩ := hHecke E n J V u φ P hJ huV hcu hJV hφ
  have hC2 : (n + 1) / 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := by omega
  have oJ := TwistedTraceFormula.J.J0_open d.hS hJ
  have cJ := TwistedTraceFormula.J.J0_compact d.hS hJ
  obtain ⟨r, Cb, Cb', T1, hBd⟩ := @hUB E _ _ n d hDeg χ hχ (hLoc _) (hCT _) (hCMP _) hC2 (fun i => Fin (l.d i) × Fin (l.d i))
    (fun i => inferInstance) (fun i => inferInstance) w _ oJ cJ
  have chΦ : ∀ i, Chain (w i) (tW (w i) (Φ₀ i)) := fun i => (hΦl i).1
  have hG := fun i => TwistedTraceFormula.J.growth (w := w i) (hKA (n + 1)) (hL1 (n + 1)) hμ (hSk i).2.1 (chΦ i) (chΦ i) a r
  choose Rf Bf hRf hBf hgr using hG
  obtain ⟨R₁, hR₁⟩ := Finite.bddAbove_range Rf
  obtain ⟨B₁, hB₁⟩ := Finite.bddAbove_range Bf
  set Rr := R₀ + |R₁| + 1 with hRr
  set Bq := B₀ * (|B₁| + 1) with hBq
  have r1 : 1 ≤ Rr := by have := abs_nonneg R₁; linarith
  have q0 : B₀ ≤ Bq := by have := abs_nonneg B₁; nlinarith
  have q1 : ∀ i, Bf i ≤ Bq := fun i => by
    have h := hB₁ ⟨i, rfl⟩
    have := le_abs_self B₁
    have := abs_nonneg B₁
    nlinarith
  have q2 : 1 ≤ Bq := hB₀.trans q0
  have rf : ∀ i, Rf i ≤ Rr := fun i => by
    have h := hR₁ ⟨i, rfl⟩
    have := le_abs_self R₁
    linarith
  have r0 : R₀ ≤ Rr := by have := abs_nonneg R₁; linarith
  let Bm : ℕ → ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)) := fun m i =>
    TwistedTraceFormula.J.SandwichedConvPower μ (S i) (tW (w i) (Φ₀ i)) (tW (w i) (Φ₀ i)) (a * m)
  have chB : ∀ m i, Chain (w i) (Bm m i) := fun m i =>
    TwistedTraceFormula.J.auxKernel_chain_property (hKA (n + 1)) hμ (hSk i).2.1 (chΦ i) (chΦ i) _
  have hU1 := fun m => hC1 E n d l (C.FT hDeg χ) (hP V (P ^ m) φ) (hAt E n).1 (hAt E n).2.1 (hAt E n).2.2 hlef hSet
    (fun Q hQ => hFT E n hDeg χ hχ Q hQ) (hH m).1.testFnLocallyConstantCompactSupport (fun b x h => TwistedTraceFormula.J.regularSemisimple_of_testFn_ne_zero (hH m).1 b x h) (fun _ => μ)
    (fun _ => ⟨hμ, hRI⟩) hint
  choose U hUo hUF using hU1
  have hΨ := fun m i => (hEP (n + 1) _ (w i) μ hμ).1 (U m i) (hUo m i).1 (hUo m i).2
  choose Ψ hΨe hΨs hΨl hΨr using hΨ
  obtain ⟨D₁, α₁, d₁, a₁, hb₁⟩ := TwistedTraceFormula.J.bound1 Cb Cb' Rr Bq (by linarith) q2 (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1)
  obtain ⟨D₂, α₂, d₂, a₂, hb₂⟩ := TwistedTraceFormula.J.bound2 CA Cc
  have hTβ : ∀ (m : ℕ) (T : ℝ), (|T₁| + |T1| * Rr) * ((m : ℝ) + 1) ≤ T → T1 * (Rr * ((m : ℝ) + 1)) ≤ T ∧ T₁ * ((m : ℝ) + 1) ≤ T := by
    intro m T hT
    have m0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have p1 : 0 ≤ |T1| * Rr := by positivity
    have e1 : T1 * Rr ≤ |T1| * Rr := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    constructor
    · refine le_trans ?_ hT
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by have := abs_nonneg T₁; linarith) m0
    · refine le_trans ?_ hT
      exact mul_le_mul_of_nonneg_right (by have := le_abs_self T₁; linarith) m0
  refine hAbs (fun m T => JT d (C.FT hDeg χ T) (tf d (complexPlacesProduct fun i => fk (w i) (Bm m i)) (hP V (P ^ m) φ)))
    (fun m T => JT d (C.FT hDeg χ T) (tf d (eulerPoincareArchimedeanProduct l (Ψ m)) (hP V (P ^ m) φ)))
    (fun m => 2 * UnitaryTraceFormula.TwistedEllipticSum (A0 E n) d.g.μf l.χ (hP V (P ^ m) φ ∘ e0 E (n + 1)))
    (fun m => SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR d.g.μf M (hP V (P ^ m) φ ∘ e0 E (n + 1))))
    η (η / 2) (α₁ + α₂) (|T₁| + |T1| * Rr) (D₁ + D₂) C₂ k hη (by positivity) (by linarith) (by positivity) ?_ ?_ ?_ ?_
  · exact fun m => hUF m (Ψ m) fun i => ⟨hΨe m i, hΨs m i⟩
  · intro m
    have hk : ∀ i, ∃ h, Ker (w i) h ∧ LowersDegreeByOne h ∧ ∀ x, Bm m i x - tW (w i) (Ψ m i) x = dK (w i) 1 h x := fun i =>
      TwistedTraceFormula.J.conv_pow_conv_homotopic (hKA _) (hEP _) hμ ⟨(hSk i).2.1, (hSk i).2.2.1⟩ (hΦl i) (chΦ i) (hΦr i) (hΨl m i).1 (hΨr m i) _
    choose hh hhp using hk
    have t := @hUA E _ _ n d hDeg χ hχ (hLoc _) (hCT _) (hCMP _) (hDiv _) hcard (fun i => Fin (l.d i) × Fin (l.d i))
      (fun i => inferInstance) (fun i => inferInstance) w (Bm m) (fun i => tW (w i) (Ψ m i)) hh (hP V (P ^ m) φ) (TwistedTraceFormula.J.J0 J)
      (chB m) (fun i => (hΨl m i).1) hhp oJ cJ (fun j hj => (hH m).1.inv j (TwistedTraceFormula.J.mem_J0.1 hj)) (hH m).1.testFnLocallyConstantCompactSupport.2
    have e : (complexPlacesProduct fun i => fk (w i) (tW (w i) (Ψ m i))) = eulerPoincareArchimedeanProduct l (Ψ m) := by
      unfold eulerPoincareArchimedeanProduct
      congr 1
      funext i x
      exact ((hKA _ _ (w i) μ hμ).1 _ (hΨe m i)).2 x
    show Tendsto (fun T => _ - JT d (C.FT hDeg χ T) (tf d (eulerPoincareArchimedeanProduct l (Ψ m)) (hP V (P ^ m) φ))) atTop (𝓝 0)
    rw [← e]
    exact t
  · intro m T T' hT hTT
    have m0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have m1 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hb := hBd (Rr * (m + 1)) (Bq ^ (m + 1)) T T' (Bm m) (hP V (P ^ m) φ) (by nlinarith) (one_le_pow₀ q2)
      (hTβ m T hT).1 hTT (chB m)
      (fun i y hy => TwistedTraceFormula.J.ball_mono (mul_le_mul_of_nonneg_right (rf i) m0) ((hgr i m).1 y hy))
      (fun i => ((hgr i m).2 r le_rfl).trans (pow_le_pow_left₀ (by linarith [hBf i]) (q1 i) _))
      (fun j hj => (hH m).1.inv j (TwistedTraceFormula.J.mem_J0.1 hj)) (hH m).1.testFnLocallyConstantCompactSupport.2
      (fun y => ((hH m).2.1 y).trans (pow_le_pow_left₀ (by linarith) q0 _))
      (fun y hy => ⟨((hH m).2.2 y hy).1.trans (mul_le_mul_of_nonneg_right r0 m0),
        ((hH m).2.2 y hy).2.trans (mul_le_mul_of_nonneg_right r0 m0)⟩)
    exact hb.trans (mul_le_mul_of_nonneg_right ((hb₁ m).trans (TwistedTraceFormula.J.dom m d₁ d₂ a₁ a₂).1) (Real.exp_pos _).le)
  · intro m T hT
    have h := hC4' m T (hTβ m T hT).2
    refine h.trans ?_
    rw [one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right ((hb₂ m).trans (TwistedTraceFormula.J.dom m d₁ d₂ a₁ a₂).2) (Real.exp_pos _).le) _
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
namespace HeckeMultiplicativity₂
open C
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem maxEntry_mul_le (v : Pl K) (A B : Matrix (Fin N) (Fin N) (Fv K v)) : mxE (A * B) ≤ mxE A * mxE B :=
  MatrixEntryBounds₄.maxEntryNorm_le₃ (mul_nonneg (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.zero_le_maxEntryNorm _)) fun a b => by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.zero_le_maxEntryNorm _)) fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (MinorNorms.norm_apply_le_maxEntryNorm A a k) (MinorNorms.norm_apply_le_maxEntryNorm B k b) (norm_nonneg _) (MatrixEntryBounds₄.zero_le_maxEntryNorm _)

theorem max_log_le_add_of_le_mul {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ a * b) :
    max 0 (Real.log x) ≤ max 0 (Real.log a) + max 0 (Real.log b) := by
  have p1 := le_max_left 0 (Real.log a)
  have p2 := le_max_left 0 (Real.log b)
  have q1 := le_max_right 0 (Real.log a)
  have q2 := le_max_right 0 (Real.log b)
  rcases hx.eq_or_lt with rfl | hx
  · simp only [Real.log_zero, max_self]; linarith
  · have hab : 0 < a * b := hx.trans_le h
    have ha' : a ≠ 0 := fun e => by simp [e] at hab
    have hb' : b ≠ 0 := fun e => by simp [e] at hab
    have := Real.log_le_log hx h
    rw [Real.log_mul ha' hb'] at this
    exact max_le (by linarith) (by linarith)

def fF (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : ℝ :=
  ∑ᶠ v : Pl K, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) y)⁻¹).val))

theorem finiteLogHeight_mul_le (x y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : fF (x * y) ≤ fF x + fF y := by
  unfold fF
  rw [← finsum_add_distrib (MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv x) (MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv y)]
  refine finsum_le_finsum' (MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv _) (((MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv x).union (MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv y)).subset
    (Function.support_add _ _)) fun v => ?_
  refine max_log_le_add_of_le_mul (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.zero_le_maxEntryNorm _) ?_
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, mul_comm (mxE _)]
  exact maxEntry_mul_le v _ _

def c0 (K : Type) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  (∑ w : AutomorphicRepresentationsGL.RP K, max 0 (Real.log (N * mxE ((1 : GL (Fin N) ℝ)⁻¹).val))) +
  (∑ w : AutomorphicRepresentationsGL.CP K, 2 * max 0 (Real.log (N * mxE ((1 : GL (Fin N) ℂ)⁻¹).val)))

theorem c0_nonneg : 0 ≤ c0 K N :=
  add_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (le_max_left _ _))

def ls (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : ℝ := lip ((1, y) : AutomorphicRepresentationsGL.GA K (Fin N))

theorem logSize_eq_const_add (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : ls y = c0 K N + fF y := rfl

theorem logSize_mul_le (x y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : ls (x * y) ≤ ls x + ls y := by
  rw [logSize_eq_const_add, logSize_eq_const_add, logSize_eq_const_add]
  have := finiteLogHeight_mul_le x y
  have := c0_nonneg (K := K) (N := N)
  linarith

theorem ls_mul_inv_le_add (x y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : ls (x * y)⁻¹ ≤ ls x⁻¹ + ls y⁻¹ := by
  rw [_root_.mul_inv_rev, add_comm]; exact logSize_mul_le _ _

theorem logSize_eventually_le_nhds_one : ∃ C : ℝ, ∀ᶠ y in 𝓝 (1 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)), ls y ≤ C ∧ ls y⁻¹ ≤ C := by
  obtain ⟨C, hC⟩ := exists_eventually_lip_le K N
  have t : Tendsto (fun y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => ((1, y) : AutomorphicRepresentationsGL.GA K (Fin N))) (𝓝 1) (𝓝 1) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  refine ⟨C, (t.eventually hC).mono fun y h => ⟨h.1, ?_⟩⟩
  have e : ((1, y) : AutomorphicRepresentationsGL.GA K (Fin N))⁻¹ = (1, y⁻¹) := Prod.ext (inv_one) rfl
  have := h.2
  rwa [e] at this
end HeckeMultiplicativity₂
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open HeckeMultiplicativity₂

theorem heckeBd : HeckeBd := by
  intro E _ _ n J V u φ P _ hu hc hJ hφ
  have hF : FT (TrivialAtConjugatePair (n + 1) u) (UnitaryTraceFormula.hP V P) := heckePolynomial_subgroupProperty (fun p => heckeOperator_trivialAtConjugatePair (show p.1.1 ≠ u from fun e => hu (e ▸ p.1.2))
    (show p.1.1 ≠ UnitaryLift.cP u from fun e => hc (e ▸ p.1.2)) _) P
  have hW := mem_WV_of_testFn (V := V) hJ hφ
  obtain ⟨M, hM⟩ := hφ.testFnLocallyConstantCompactSupport.1.continuous.bounded_above_of_compact_support hφ.testFnLocallyConstantCompactSupport.2
  obtain ⟨B, hB1, hB⟩ := hF.iter_bound hM
  obtain ⟨D1, hD1, s1⟩ := hF.iter_supp (l := ls) logSize_mul_le
  obtain ⟨D2, hD2, s2⟩ := hF.iter_supp (l := fun y => ls y⁻¹) ls_mul_inv_le_add
  obtain ⟨C, hC⟩ := logSize_eventually_le_nhds_one (K := E) (N := n + 1)
  obtain ⟨R1, h1⟩ := bdd_compact logSize_mul_le (hC.mono fun _ h => h.1) hφ.testFnLocallyConstantCompactSupport.2
  obtain ⟨R2, h2⟩ := bdd_compact (l := fun y => ls y⁻¹) ls_mul_inv_le_add (hC.mono fun _ h => h.2) hφ.testFnLocallyConstantCompactSupport.2
  have supp : ∀ y, φ y ≠ 0 → y ∈ tsupport φ := fun y hy => subset_tsupport _ hy
  refine ⟨B, max 1 (max (max R1 R2) (max D1 D2)), hB1, le_max_left _ _, fun m => ?_⟩
  set R := max 1 (max (max R1 R2) (max D1 D2))
  have r0 : 1 ≤ R := le_max_left _ _
  have r1 : R1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have r2 : R2 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have r3 : D1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have r4 : D2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [hP_pow V P hW m]
  refine ⟨testFn_iterate_hP hJ hu hc P hφ m, hB m, fun y hy => ⟨?_, ?_⟩⟩
  · have := s1 φ R1 (fun y hy => h1 y (supp y hy)) m y hy
    have e : (m : ℝ) * D1 ≤ m * R := mul_le_mul_of_nonneg_left r3 hm
    show ls y ≤ _
    nlinarith
  · have := s2 φ R2 (fun y hy => h2 y (supp y hy)) m y hy
    have e : (m : ℝ) * D2 ≤ m * R := mul_le_mul_of_nonneg_left r4 hm
    have e2 : ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ = (1, y⁻¹) := Prod.ext inv_one rfl
    rw [e2]
    show ls y⁻¹ ≤ _
    have : ls y⁻¹ ≤ R2 + m * D2 := this
    nlinarith
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryBaseChange.ChevalleyEilenbergAlgebra UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
namespace GelfandInvariantAction₂
def oKLinearMap : Matrix δ δ ℂ →ₗ[ℂ] CochainMatrix N δ where
  toFun := oK
  map_add' A B := by simp only [oK, kronecker_add]
  map_smul' c A := by simp only [oK, kronecker_smul, RingHom.id_apply]
theorem oKl_ap (M : Matrix δ δ ℂ) : (oKLinearMap M : CochainMatrix N δ) = oK M := rfl
def CoefficientPartMatrix (h : Bool) (a b : Fin N) : Matrix δ δ ℂ :=
  (1 / 2 : ℂ) • (w.dW (gZ (Eab a b)) + (if h then -Complex.I else Complex.I) • w.dW (gZ (Complex.I • Eab a b)))
theorem hpQ (h : Bool) (a b : Fin N) (k : SmoothCompactKernels N δ) : hp (fun Z v => ColumnIndexAction w Z v) h a b k = mR (oK (-CoefficientPartMatrix w h a b)) k := by
  simp only [hp, CoefficientPartMatrix, Qo_eq_mR_neg_oK, ← oKl_ap, map_neg, map_smul, map_add, mR_map_neg, mR_map_smul, mR_map_add, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_neg]
  rw [← neg_add, smul_neg]
theorem hpD (h : Bool) (a b : Fin N) (M : Matrix δ δ ℂ) :
    hp (fun Z (M : Matrix δ δ ℂ) => -(w.dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h a b M = (-CoefficientPartMatrix w h a b)ᵀ * M := by
  simp only [hp, CoefficientPartMatrix, transpose_neg, transpose_smul, transpose_add, neg_mul, Matrix.smul_mul, add_mul, smul_neg]
  rw [← neg_add, smul_neg]
def CoefficientWordProduct (h : Bool) (l : List (Fin N × Fin N)) : Matrix δ δ ℂ := l.foldr (fun p T => T * -CoefficientPartMatrix w h p.1 p.2) 1
theorem foldr_columnIndexAction_eq (h : Bool) (l : List (Fin N × Fin N)) (k : SmoothCompactKernels N δ) :
    l.foldr (fun p u => hp (fun Z v => ColumnIndexAction w Z v) h p.1 p.2 u) k = mR (oK (CoefficientWordProduct w h l)) k := by
  induction l with
  | nil =>
    have : (oK (1 : Matrix δ δ ℂ) : CochainMatrix N δ) = 1 := one_kronecker_one
    simp [CoefficientWordProduct, this, mR_one_eq_one]
  | cons p t ih =>
    simp only [List.foldr_cons, CoefficientWordProduct] at ih ⊢
    rw [ih, hpQ, ← Module.End.mul_apply, mR_mul_mR, oK_mul_oK]
theorem foldr_eq_coefficientWordProduct_transpose_mul (h : Bool) (l : List (Fin N × Fin N)) (M : Matrix δ δ ℂ) :
    l.foldr (fun p u => hp (fun Z (M : Matrix δ δ ℂ) => -(w.dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h p.1 p.2 u) M = (CoefficientWordProduct w h l)ᵀ * M := by
  induction l with
  | nil => simp [CoefficientWordProduct]
  | cons p t ih =>
    simp only [List.foldr_cons, CoefficientWordProduct] at ih ⊢
    rw [ih, hpD, ← Matrix.mul_assoc, ← transpose_mul]
theorem gelfand_coefficient_eq_smul (h r : Bool) (n : ℕ) (k : SmoothCompactKernels N δ) {c : ℂ}
    (hyp : gelfandInvariant₂ (fun Z (M : Matrix δ δ ℂ) => -(w.dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h r n 1 = c • (1 : Matrix δ δ ℂ)) :
    gelfandInvariant₂ (fun Z v => ColumnIndexAction w Z v) h r n k = c • k := by
  rw [gel_eq_sum_foldr] at hyp ⊢
  simp only [foldr_eq_coefficientWordProduct_transpose_mul, mul_one, foldr_columnIndexAction_eq] at hyp ⊢
  have e : ∑ i : Fin n → Fin N, CoefficientWordProduct w h (wl r n i) = c • (1 : Matrix δ δ ℂ) := by
    have := congrArg transpose hyp
    simpa [transpose_sum, transpose_smul] using this
  have e2 : ∑ i : Fin n → Fin N, mR (oK (CoefficientWordProduct w h (wl r n i))) k = mR (oK (∑ i : Fin n → Fin N, CoefficientWordProduct w h (wl r n i))) k := by
    rw [← oKl_ap, map_sum, mR_finset_sum, LinearMap.sum_apply]; rfl
  have one : (oK (1 : Matrix δ δ ℂ) : CochainMatrix N δ) = 1 := one_kronecker_one
  rw [e2, e, ← oKl_ap, map_smul, oKl_ap, one, mR_map_smul, mR_one_eq_one]
  rfl
theorem ker_smul {k : SmoothCompactKernels N δ} (c : ℂ) (hk : Ker w k.1) : Ker w (c • k).1 :=
  ⟨(c • k).2.1, (c • k).2.2, fun g hg x => by
    show c • k.1 (g * x) = kA w g * c • k.1 x
    rw [hk.eqL g hg, Matrix.mul_smul], fun g hg x => by
    show c • k.1 (x * g) = c • k.1 x * kA w g
    rw [hk.eqR g hg, Matrix.smul_mul]⟩
theorem deg1_smul {k : SmoothCompactKernels N δ} (c : ℂ) (hk : LowersDegreeByOne k.1) : LowersDegreeByOne (c • k).1 := fun x P Q e =>
  hk x P Q fun e' => e (by show c • k.1 x P Q = 0; simp [e'])
theorem kernelDifferential_smul (c : ℂ) (k : SmoothCompactKernels N δ) : dd w (c • k) = c • dd w k := by
  simp only [dd, ceDifferential, map_smul, Finset.smul_sum]
theorem gelfand_zero_apply {V : Type} [AddCommGroup V] [Module ℂ V] (D : Matrix (Fin N) (Fin N) ℂ → V → V) (h r : Bool) (v : V) :
    gelfandInvariant₂ D h r 0 v = v := by
  simp [gelfandInvariant₂]
variable (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : UnitaryContinuousRep (GC N))
theorem opF_gel_eq_opF_zC (h r : Bool) (m : ℕ) (a k' : SmoothCompactKernels N δ) (e : k' = (-1 : ℂ) ^ m • gelfandInvariant₂ Dk' h (!r) m a) (c : CH π δ) (hc : SmC π c) :
    opF μ π k'.1 c = opF μ π a.1 (zC π h r m c) := by
  show (WithLp.equiv 2 _).symm (fun p => KernelActionEntry μ π k' (fun q => c q) p) = (WithLp.equiv 2 _).symm (fun p => KernelActionEntry μ π a (fun q => gelfandInvariant₂ (DLp π) h r m (c q)) p)
  congr 1; funext p
  rw [e, JJ_smul_kernel, JJ_gel_eq_neg_one_pow_smul μ π h r m a (fun q => hc q), smul_smul, ← mul_pow]
  simp
end GelfandInvariantAction₂
open GelfandInvariantAction₂
theorem zHom : GelfandInvariantWignerHomotopy (N := N) := by
  intro δ _ _ w μ hμ h r k hyp A hA
  have := BumpSmoothing.gc_right μ
  rcases k with _ | n
  · have hc : ∀ P : CochainIndex N δ, cW w h r 0 = 1 := fun P => by
      rw [gelfand_zero_apply] at hyp
      have := congrFun (congrFun hyp P.2) P.2
      simpa using this.symm
    have d0 : ∀ x, dK w 1 (0 : GC N → CochainMatrix N δ) x = 0 := fun x => by
      have := dK1 w (0 : SmoothCompactKernels N δ) x
      simpa [GelfandInvariantAction₂.dd, ceDifferential] using this
    refine ⟨A, 0, hA, ⟨(0 : SmoothCompactKernels N δ).2.1, (0 : SmoothCompactKernels N δ).2.2, fun g _ x => by simp, fun g _ x => by simp⟩,
      fun x P Q e => absurd rfl e, fun x => ?_, fun π c _ _ => ?_⟩
    · rw [d0]
      ext P Q
      simp [hc P]
    · congr 1
      ext p
      simp [zC, gelfand_zero_apply]
  · let a : SmoothCompactKernels N δ := ⟨A, hA.1.sm, hA.1.cs⟩
    have ha : Chain w a.1 := hA
    have hq := gelfand_coefficient_eq_smul w h r (n + 1) a hyp
    cases r
    · have P := isRightActionSplitting_columnIndexAction_Lo w h
      obtain ⟨k1, k2, k3⟩ := wigner_homotopy_of_chain w P (n + 1) ha
      have e1 : (LL (hK h (ColumnIndexAction w)) ^ (n + 1)).trace a = cW w h false (n + 1) • a := (gel_false_eq_trace_LL_pow (ColumnIndexAction w) h n a).symm.trans hq
      have e2 := gel_true_eq_trace_QQ_pow (Lo (N := N) (δ := δ)) h n a
      refine ⟨((NegTransposeHolomorphicMatrix (hK h Lo) ^ (n + 1)).trace a).1, _, chain_c (ce_trace_QQ_pow P _) ha, k1, k2, fun x => ?_,
        fun π c _ hs => opF_gel_eq_opF_zC μ π h false (n + 1) a _ ?_ c hs⟩
      · rw [dK1]
        rw [e1] at k3
        have k4 : (NegTransposeHolomorphicMatrix (hK h Lo) ^ (n + 1)).trace a - cW w h false (n + 1) • a =
            Lop w (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) (hK h (ColumnIndexAction w)) (hK h Lo) GelfandInvariantAction₂.eI (n + 1) a) - GelfandInvariantAction₂.dd w (WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) (hK h (ColumnIndexAction w)) (hK h Lo) GelfandInvariantAction₂.eI (n + 1) a) := by
          rw [← neg_sub, k3, neg_neg]
        exact congrFun (congrArg Subtype.val k4) x
      · show _ = (-1 : ℂ) ^ (n + 1) • gelfandInvariant₂ (fun Z v => Lo Z v) h true (n + 1) a
        rw [e2, smul_smul, ← mul_pow]; simp
    · have P := isRightActionSplitting_Lo_columnIndexAction w h
      obtain ⟨k1, k2, k3⟩ := wigner_homotopy_of_chain w P (n + 1) ha
      have e1 := gel_true_eq_trace_QQ_pow (ColumnIndexAction w) h n a
      have e2 := gel_false_eq_trace_LL_pow (Lo (N := N) (δ := δ)) h n a
      rw [hq] at e1
      refine ⟨((-1 : ℂ) ^ (n + 1) • (LL (hK h Lo) ^ (n + 1)).trace a).1, _, ?_, ker_smul w (-(-1 : ℂ) ^ (n + 1)) k1,
        deg1_smul _ k2, fun x => ?_, fun π c _ hs => opF_gel_eq_opF_zC μ π h true (n + 1) a _ ?_ c hs⟩
      · exact chain_c (isCentralKernelOperator_smul _ (ce_trace_LL_pow P _)) ha
      · rw [dK1]
        have k4 : (-1 : ℂ) ^ (n + 1) • (LL (hK h Lo) ^ (n + 1)).trace a - cW w h true (n + 1) • a =
            Lop w ((-(-1 : ℂ) ^ (n + 1)) • WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) (hK h Lo) (hK h (ColumnIndexAction w)) GelfandInvariantAction₂.eI (n + 1) a) -
              GelfandInvariantAction₂.dd w ((-(-1 : ℂ) ^ (n + 1)) • WignerHomotopyOperator (hB h (GeneralLinearCartanBasis N)) (hK h Lo) (hK h (ColumnIndexAction w)) GelfandInvariantAction₂.eI (n + 1) a) := by
          have gs : ∀ (s : ℂ) (X Y : SmoothCompactKernels N δ), s • X - s • Y = s • (X - Y) := fun s X Y => (smul_sub s X Y).symm
          have gn : ∀ (s : ℂ) (U : SmoothCompactKernels N δ), s • (-U) = (-s) • U := fun s U => (smul_neg s U).trans (neg_smul s U).symm
          rw [e1, map_smul, kernelDifferential_smul, gs, gs, k3, gn]
        exact congrFun (congrArg Subtype.val k4) x
      · show _ = (-1 : ℂ) ^ (n + 1) • gelfandInvariant₂ (fun Z v => Lo Z v) h false (n + 1) a
        rw [e2]
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ}
  {μ : Measure (GC N)} [hμ : μ.IsHaarMeasure] [μ.IsMulRightInvariant] {A B C : GC N → CochainMatrix N δ}
theorem conv_lc (a : Ker w A) (b : Ker w B) (c : Ker w C) (s : ℂ) (x) :
    kernelConvolution₂ μ (SelfAdjointFunctionalCalculus.lc A s B) C x = kernelConvolution₂ μ A C x + s • kernelConvolution₂ μ B C x := by
  have iA : IsIntegrableFunction (fun y => A y * C (y⁻¹ * x)) μ :=
    c_int (a.s.cont.mul (c.s.cont.comp (continuous_inv.mul continuous_const))) a.cs.mul_right
  have iB : IsIntegrableFunction (fun y => B y * C (y⁻¹ * x)) μ :=
    c_int (b.s.cont.mul (c.s.cont.comp (continuous_inv.mul continuous_const))) b.cs.mul_right
  ext P Q
  show ∫ y, (SelfAdjointFunctionalCalculus.lc A s B y * C (y⁻¹ * x)) P Q ∂μ = (∫ y, (A y * C (y⁻¹ * x)) P Q ∂μ) + s • ∫ y, (B y * C (y⁻¹ * x)) P Q ∂μ
  have e : ∀ y, (SelfAdjointFunctionalCalculus.lc A s B y * C (y⁻¹ * x)) P Q = (A y * C (y⁻¹ * x)) P Q + s * (B y * C (y⁻¹ * x)) P Q := fun y => by
    simp only [SelfAdjointFunctionalCalculus.lc, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [e]
  have i1 : Integrable (fun y => (A y * C (y⁻¹ * x)) P Q) μ := (enC P Q).integrable_comp iA
  have i2 : Integrable (fun y => s * (B y * C (y⁻¹ * x)) P Q) μ :=
    (show Integrable (fun y => (B y * C (y⁻¹ * x)) P Q) μ from (enC P Q).integrable_comp iB).const_mul s
  rw [integral_add i1 i2, integral_const_mul]
  rfl
def ConvPowerApply (μ : Measure (GC N)) (S E : GC N → CochainMatrix N δ) (a : ℕ) : GC N → CochainMatrix N δ := (kernelConvolution₂ μ S)^[a] E
theorem Sa_chain {S E : GC N → CochainMatrix N δ} (hS : Chain w S) (hE : Chain w E) (a : ℕ) : Chain w (ConvPowerApply μ S E a) := by
  induction a with
  | zero => exact hE
  | succ n ih => rw [ConvPowerApply, Function.iterate_succ_apply']; exact chain_conv μ hS ih
theorem Sa_hom {S E : GC N → CochainMatrix N δ} (hS : Chain w S) (hE : Chain w E)
    (hom : ∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ S A x - A x = dK w 1 h x)
    (homE : ∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ E A x - A x = dK w 1 h x) (a : ℕ) :
    ∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ (ConvPowerApply μ S E a) A x - A x = dK w 1 h x := by
  induction a with
  | zero => exact homE
  | succ n ih =>
    intro A hA
    have hB := Sa_chain (μ := μ) hS hE n
    have hA₁ := chain_conv μ hB hA
    obtain ⟨h₁, k₁, d₁, e₁⟩ := hom _ hA₁
    obtain ⟨h₂, k₂, d₂, e₂⟩ := ih A hA
    have e : kernelConvolution₂ μ (ConvPowerApply μ S E (n + 1)) A = kernelConvolution₂ μ S (kernelConvolution₂ μ (ConvPowerApply μ S E n) A) := by
      rw [ConvPowerApply, Function.iterate_succ_apply']
      exact conv_assoc μ hS.1 hB.1 hA.1
    refine ⟨SelfAdjointFunctionalCalculus.lc h₁ 1 h₂, ker_lc k₁ k₂ 1, deg1_lc d₁ d₂ 1, fun x => ?_⟩
    rw [dK_one_lc k₁ k₂, ← e₁, ← e₂, e, one_smul]
    abel
theorem Sa_op {S E : GC N → CochainMatrix N δ} (hS : Chain w S) (hE : Chain w E) (π : UnitaryContinuousRep (GC N)) (a : ℕ) (c : CH π δ) :
    opF μ π (ConvPowerApply μ S E a) c = (opA π μ hS.1 ^ a) (opF μ π E c) := by
  induction a with
  | zero => rfl
  | succ n ih =>
    have e : ConvPowerApply μ S E (n + 1) = kernelConvolution₂ μ S (ConvPowerApply μ S E n) := by rw [ConvPowerApply, Function.iterate_succ_apply']; rfl
    rw [e, opF_convK μ π hS.1 (Sa_chain hS hE n).1, pow_succ', ContinuousLinearMap.mul_apply, ← ih, opA_eq_opF]
theorem kernelL1Norm_nonneg (k : GC N → CochainMatrix N δ) : 0 ≤ L1K μ k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.SelfAdjointFunctionalCalculus
variable {N : ℕ}
theorem sPk_of (hS : SOp (N := N)) (hz : GelfandInvariantWignerHomotopy (N := N)) : SPk (N := N) := by
  intro δ _ _ w μ hμ hg c hc
  have := hμ
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  obtain ⟨S, η₀', h0', chS, hom, bd⟩ := hS δ w μ hμ 1 one_pos
  obtain ⟨m, Cn, hCn, hform⟩ := form_const w
  have hη₀ : 0 < min η₀' 1 := lt_min h0' one_pos
  obtain ⟨ε, hε, hall⟩ := peak_C m hη₀ (min_le_right _ _) hCn hc
  obtain ⟨SY, hY, cY, kY, dY, eY, oY⟩ := ker_Y μ hz hg chS
  set E : GC N → CochainMatrix N δ := SelfAdjointFunctionalCalculus.lc S (-(ε : ℂ)) SY with hE
  have cE : Chain w E := chain_lc chS cY _
  obtain ⟨a, η, ha, ha2, main⟩ := hall (L1K μ E) (kernelL1Norm_nonneg E)
  have homE : ∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ E A x - A x = dK w 1 h x := fun A hA => by
    obtain ⟨h₁, k₁, d₁, e₁⟩ := hom A hA
    have eY' : SY = dK w 1 hY := funext eY
    refine ⟨SelfAdjointFunctionalCalculus.lc h₁ (-(ε : ℂ)) (kernelConvolution₂ μ hY A), ker_lc k₁ (ker_conv μ kY hA.1) _,
      deg1_lc d₁ (deg1_convK_of_deg1_of_deg0 μ dY hA.2.1) _, fun x => ?_⟩
    rw [dK_one_lc k₁ (ker_conv μ kY hA.1), ← e₁, hE, conv_lc chS.1 cY.1 hA.1, eY', convK_dK_one_left μ hA kY]
    abel
  refine ⟨ConvPowerApply μ S E a, η, ha, Sa_chain chS cE a, Sa_hom chS cE hom homE a, fun π R hR x hx => ?_⟩
  obtain ⟨R₀, hR₀⟩ := res N δ w μ hμ π
  set P : CH π δ →L[ℂ] CH π δ := opA π μ chS.1 with hP
  set Q : CH π δ →L[ℂ] CH π δ := opA π μ cY.1 with hQ
  have eE : ∀ y, opF μ π E y = (P - ε • Q) y := fun y => by
    rw [hE, opF_linearCombination μ π chS.1 cY.1]
    show _ = P y - ε • Q y
    rw [hP, hQ, opA_eq_opF, opA_eq_opF, RCLike.real_smul_eq_coe_smul (K := ℂ), neg_smul, sub_eq_add_neg]
    rfl
  have eB : ∀ y, opF μ π (ConvPowerApply μ S E a) y = (P ^ a) ((P - ε • Q) y) := fun y => by
    rw [Sa_op chS cE, eE]
  have res₁ := main (CH π δ) (CoK w π) (DD w π) (DomainGelfandOperator w π) (DomainLaplacian w π) R R₀ P Q (dom hR hR₀) (hform π μ R R₀ hR hR₀)
    (fun c _ => by rw [hP, opA_eq_opF]; exact opF_mem_CoK π μ chS.1 c)
    (fun c _ => by rw [hQ, opA_eq_opF]; exact opF_mem_CoK π μ cY.1 c)
    (fun c hc => by rw [hP, opA_eq_opF, opA_eq_opF]; exact (hR.comm S chS.1 c hc).symm)
    (fun c hc => by rw [hQ, opA_eq_opF, opA_eq_opF]; exact (hR.comm SY cY.1 c hc).symm)
    (fun c hc => by rw [hP, opA_eq_opF, opA_eq_opF]; exact (hR₀.comm S chS.1 c hc).symm)
    (fun c hc => by rw [hP, opA_eq_opF]; exact (bd π R₀ hR₀ c hc).1)
    (fun y hy g hg' hs => by
      rw [hP, opA_eq_opF]
      refine ((bd π R₀ hR₀ y hy).2.1 g hg' hs).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith [min_le_left η₀' 1])
    (fun y hy e => by rw [hP, opA_eq_opF]; exact (bd π R₀ hR₀ y hy).2.2 e)
    (fun c => by
      rw [hQ, hP, opA_eq_opF, opA_eq_opF, Yl_apply₂]; exact oY π c)
    (fun y _ => by rw [← eE]; exact norm_opF_le μ π cE.1 y) x hx
  refine ⟨?_, fun g hg' hs => ?_, fun e => ?_⟩
  · rw [eB]; exact res₁.1
  · rw [eB]; exact res₁.2.1 g hg' hs
  · rw [eB]; exact res₁.2.2 e
end TwistedTraceFormula
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
variable {N : ℕ}
theorem sPk_of₁ (hS : SOp (N := N)) : SPk (N := N) := sPk_of hS zHom
end TwistedTraceFormula
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
structure Fam (μ : Measure (GC N)) (φ : GC N → ℝ) (cY : GC N → ιP N → ℝ) (s : ℝ) : Prop where
  bk : BK fun x => (φ x : ℂ)
  nn : ∀ x, 0 ≤ φ x
  one : ∫ x, φ x ∂μ = 1
  inv : ∀ x, φ x⁻¹ = φ x
  sup : ∀ x, φ x ≠ 0 → ‖cY x‖ ≤ s
  s0 : 0 < s
  s1 : s ≤ 1
def pp (cY : GC N → ιP N → ℝ) (y : GC N) : GC N := (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY y))) 1
def bv (μ : Measure (GC N)) (φ : GC N → ℝ) (cY : GC N → ιP N → ℝ) (c : CH π δ) : CH π δ := ∫ x, (φ x : ℂ) • ac 1 (pp cY x) c ∂μ
variable {μ : Measure (GC N)} [μ.IsHaarMeasure] {φ : GC N → ℝ} {cY : GC N → ιP N → ℝ} {s : ℝ}
theorem continuous_polarPart (p : Pol cY) : Continuous (pp cY) := (continuous_gz p.cont).comp (continuous_id.prodMk continuous_const)
theorem f_int (h : Fam μ φ cY s) : Integrable φ μ := by
  have c : Continuous φ := Complex.continuous_re.comp h.bk.sm.cont
  exact c.integrable_of_hasCompactSupport (h.bk.cs.comp_left (g := Complex.re) (by simp))
theorem integrable_smul_cochainAction_polarPart (h : Fam μ φ cY s) (p : Pol cY) (c : CH π δ) : Integrable (fun x => (φ x : ℂ) • ac 1 (pp cY x) c) μ :=
  ((h.bk.sm.cont).smul (continuous_ac_comp continuous_const (continuous_polarPart p) c)).integrable_of_hasCompactSupport h.bk.cs.smul_right
theorem norm_bv_le (h : Fam μ φ cY s) (p : Pol cY) (c : CH π δ) : ‖bv μ φ cY c‖ ≤ ‖c‖ := by
  have a := norm_integral_le_of_norm_le (μ := μ) (g := fun x => φ x * ‖c‖) ((f_int h).mul_const _) (f := fun x => (φ x : ℂ) • ac 1 (pp cY x) c)
    (.of_forall fun x => by rw [norm_smul, ac_one, Complex.norm_real, Real.norm_of_nonneg (h.nn x)])
  rw [integral_mul_const, h.one, one_mul] at a
  exact a
theorem near_gen (h : Fam μ φ cY s) (p : Pol cY) {k : GC N → CochainMatrix N δ} (hk : Ker w k) {G : GC N → CochainMatrix N δ} (hG : ∀ x, k x = (φ x : ℂ) • G x)
    {a : ℝ} {c : CH π δ} (hb : ∀ x, φ x ≠ 0 → ‖ac (G x) x c - ac 1 (pp cY x) c‖ ≤ a * ‖c‖) : ‖opF μ π k c - bv μ φ cY c‖ ≤ a * ‖c‖ := by
  have i1 : Integrable (fun x => ac (k x) x c) μ :=
    (ac_cont hk.s.cont c).integrable_of_hasCompactSupport (HasCompactSupport.intro hk.cs.isCompact fun x hx => by
      have : k x = 0 := image_eq_zero_of_notMem_tsupport hx
      ext p; simp [ac_ap, this])
  rw [opF_eq_integral_of_ker μ hk, bv, ← integral_sub i1 (integrable_smul_cochainAction_polarPart h p c)]
  have a' := norm_integral_le_of_norm_le (μ := μ) (g := fun x => φ x * (a * ‖c‖)) ((f_int h).mul_const _)
    (f := fun x => ac (k x) x c - (φ x : ℂ) • ac 1 (pp cY x) c) (.of_forall fun x => by
      rw [hG, ac_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (h.nn x)]
      by_cases e : φ x = 0
      · simp [e]
      · exact mul_le_mul_of_nonneg_left (hb x e) (h.nn x))
  rw [integral_mul_const, h.one, one_mul] at a'
  exact a'
theorem ac_pol {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) {c : CH π δ} (hc : c ∈ CoK w π) (q : GC N) :
    ac (CochainIndexRep w (q * κ)) (q * κ) c = ac (CochainIndexRep w q) q c := by
  rw [cochainIndexRep_mul, ← ac_mul, cochainIndexRep_eq_kA w hκ, ac_K hκ hc]
theorem ac_pol' {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) {c : CH π δ} (hc : c ∈ CoK w π) (q : GC N) :
    ac (CochainIndexRep w (q * κ)⁻¹)ᴴ (q * κ) c = ac (CochainIndexRep w q⁻¹)ᴴ q c := by
  have e : (CochainIndexRep w (q * κ)⁻¹)ᴴ = (CochainIndexRep w q⁻¹)ᴴ * kA w κ := by
    rw [_root_.mul_inv_rev, cochainIndexRep_mul, conjTranspose_mul, cochainIndexRep_eq_kA w (inv_mem hκ), RingValuedConvolution.conjTranspose_kA_inv hκ]
  rw [e, ← ac_mul, ac_K hκ hc]
theorem frobenius_conjTranspose_sub_one (M : CochainMatrix N δ) : fr (Mᴴ - 1) = fr (M - 1) := by
  have : Mᴴ - 1 = (M - 1)ᴴ := by simp
  rw [this, fr, fr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [conjTranspose_apply, norm_star]
theorem hermitianOfCoords_neg (c : ιP N → ℝ) : HermitianOfCoords (-c) = -HermitianOfCoords c := by simp [HermitianOfCoords]
theorem exp_hermitianOfCoords_inv (c : ιP N → ℝ) : ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1)⁻¹ = (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (-c))) 1 := by
  have := (LL N).ex_neg (mkZ (HermitianOfCoords c)) 1
  rw [hermitianOfCoords_neg]
  exact this.symm
theorem near_F {C₀ : ℝ} (h0 : 0 ≤ C₀) (hC : ∀ c : ιP N → ℝ, ‖c‖ ≤ 1 → fr (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1) - 1) ≤ C₀ * ‖c‖)
    (h : Fam μ φ cY s) (p : Pol cY) {c : CH π δ} (hc : c ∈ CoK w π) :
    ‖opF μ π (pE w fun x => (φ x : ℂ)) c - bv μ φ cY c‖ ≤ C₀ * s * ‖c‖ := by
  refine near_gen h p (ker_pE h.bk) (G := CochainIndexRep w) (fun _ => rfl) fun x hx => ?_
  obtain ⟨κ, hκ, ey⟩ := p.pol x
  have key : ∀ q, x = q * κ → ac (CochainIndexRep w x) x c = ac (CochainIndexRep w q) q c := by
    rintro q rfl; exact ac_pol hκ hc q
  rw [key _ ey, show (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY x))) 1 = pp cY x from rfl, ← ac_sub]
  have b := hC (cY x) ((h.sup x hx).trans h.s1)
  refine (ac_le _ _ _).trans (mul_le_mul_of_nonneg_right (b.trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (h.sup x hx) h0
theorem near_S {C₀ : ℝ} (h0 : 0 ≤ C₀) (hC : ∀ c : ιP N → ℝ, ‖c‖ ≤ 1 → fr (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1) - 1) ≤ C₀ * ‖c‖)
    (h : Fam μ φ cY s) (p : Pol cY) {c : CH π δ} (hc : c ∈ CoK w π) :
    ‖opF μ π (kS (pE w fun x => (φ x : ℂ))) c - bv μ φ cY c‖ ≤ C₀ * s * ‖c‖ := by
  refine near_gen h p (Ker_kS (ker_pE h.bk)) (G := fun x => (CochainIndexRep w x⁻¹)ᴴ) (fun x => ?_) fun x hx => ?_
  · simp [kS, pE, conjTranspose_smul, h.inv]
  obtain ⟨κ, hκ, ey⟩ := p.pol x
  have key : ∀ q, x = q * κ → ac (CochainIndexRep w x⁻¹)ᴴ x c = ac (CochainIndexRep w q⁻¹)ᴴ q c := by
    rintro q rfl; exact ac_pol' hκ hc q
  rw [key _ ey, show (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY x))) 1 = pp cY x from rfl, ← ac_sub]
  have n : ‖-cY x‖ ≤ s := by rw [norm_neg]; exact h.sup x hx
  have b := hC (-cY x) (n.trans h.s1)
  rw [← exp_hermitianOfCoords_inv] at b
  refine (ac_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [frobenius_conjTranspose_sub_one]
  exact b.trans (mul_le_mul_of_nonneg_left n h0)
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {π : UnitaryContinuousRep (GC N)}
def acL (g : GC N) (u : CH π δ) : CochainMatrix N δ →L[ℝ] CH π δ := LinearMap.toContinuousLinearMap
  { toFun := fun M => ac M g u, map_add' := fun a b => ac_add a b g u,
    map_smul' := fun r a => by
      have : r • a = (r : ℂ) • a := by ext; simp
      rw [this, ac_smul]; simp }
theorem cochainActionLinear_apply (g : GC N) (u : CH π δ) (M : CochainMatrix N δ) : acL g u M = ac M g u := rfl
def acC (M : CochainMatrix N δ) (g : GC N) : CH π δ →L[ℝ] CH π δ := LinearMap.mkContinuous
  { toFun := fun c => ac M g c,
    map_add' := fun a b => by ext p; simp [ac_ap, Finset.sum_add_distrib],
    map_smul' := fun r a => by
      have e : ∀ v : π.E, π.ρ g (r • v) = r • π.ρ g v := fun v => by
        rw [← Complex.coe_smul r v, map_smul, Complex.coe_smul]
      ext p; simp [ac_ap, Finset.smul_sum, smul_comm r, e] } (fr M) fun c => ac_le M g c
theorem cochainActionCLM_apply (M : CochainMatrix N δ) (g : GC N) (c : CH π δ) : acC M g c = ac M g c := rfl
variable {A : GC N → CochainMatrix N δ} {φ : GC N → ℂ} {cY : GC N → ιP N → ℝ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
theorem kernelOperator_eq_integral_cochainAction (hA : IsLocallySmoothRestriction (LL N) A) (cA : HasCompactSupport A) (hφ : BK φ) (p : Pol cY) (u : CH π δ) :
    opF μ π (hK w μ φ cY A) u = ∫ z, ac (mm w φ cY z) (gz cY z) (opF μ π A u) ∂(nu μ) := by
  have hm := continuous_mm₂ (δ := δ) w hφ p
  have cm := hasCompactSupport_mm (δ := δ) (cY := cY) w hφ
  have hg : Continuous fun z => (gz cY z)⁻¹ := (continuous_gz p.cont).inv
  set G : GC N → GC N × ℝ → CH π δ := fun x z => ac (mm w φ cY z * A ((gz cY z)⁻¹ * x * 1)) x u with hG
  have cG : Continuous (Function.uncurry G) :=
    continuous_ac_comp ((hm.comp continuous_snd).mul (hA.cont.comp (((hg.comp continuous_snd).mul continuous_fst).mul continuous_const))) continuous_fst u
  have sG : HasCompactSupport (Function.uncurry G) := by
    have c := (cm.isCompact.prod cA.isCompact).image (f := fun q : (GC N × ℝ) × GC N => (gz cY q.1 * q.2, q.1))
      ((((continuous_gz p.cont).comp continuous_fst).mul continuous_snd).prodMk continuous_fst)
    refine HasCompactSupport.intro c fun q hq => ?_
    show G q.1 q.2 = 0
    by_cases a : q.2 ∈ tsupport (mm w φ cY (δ := δ))
    · have b : (gz cY q.2)⁻¹ * q.1 * 1 ∉ tsupport A := fun b => hq ⟨(q.2, _), ⟨a, b⟩, by simp⟩
      have e := image_eq_zero_of_notMem_tsupport b
      ext r; simp only [hG, ac_ap, e]; simp
    · have e := image_eq_zero_of_notMem_tsupport a
      ext r; simp [hG, ac_ap, e]
  have iG : Integrable (Function.uncurry G) (μ.prod (nu μ)) := cG.integrable_of_hasCompactSupport sG
  have e1 : ∀ x, ac (hK w μ φ cY A x) x u = ∫ z, G x z ∂(nu μ) := fun x => by
    have i := i_K (ν := nu μ) hA hm cm hg x
    exact ((acL x u).integral_comp_comm i).symm
  have e2 : ∀ z, ∫ x, G x z ∂μ = ac (mm w φ cY z) (gz cY z) (opF μ π A u) := fun z => by
    have i1 := i_ac (π := π) μ hA.cont cA u
    rw [← integral_mul_left_eq_self (fun x => G x z) (gz cY z), opF_eq_integral_of_continuous μ hA.cont cA, ← cochainActionCLM_apply, ← (acC _ _).integral_comp_comm i1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hG, cochainActionCLM_apply, ac_mul, inv_mul_cancel_left, mul_one]
  rw [opF_eq_integral_of_continuous μ (smooth_hK w μ hA hφ p).cont (hasCompactSupport_hK w μ cA hφ p)]
  simp only [e1]
  rw [integral_integral_swap iG]
  simp only [e2]
theorem fr_smul (a : ℂ) (M : CochainMatrix N δ) : fr (a • M) = ‖a‖ * fr M := by
  simp only [fr, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, norm_mul]
theorem chi_le (t : ℝ) : ‖chi t‖ ≤ 1 := by
  have a : 0 ≤ max 0 (min 1 (3 - 2 * |t|)) := le_max_left _ _
  have b : max 0 (min 1 (3 - 2 * |t|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [chi, Complex.norm_real, Real.norm_of_nonneg a]; exact b
variable {ψ : GC N → ℝ} {s : ℝ}
theorem exists_kernel_bound_of_nonneg : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : GC N → ℝ) (s : ℝ) (cY : GC N → ιP N → ℝ), (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≠ 0 → ‖cY x‖ ≤ s) → s ≤ 1 →
    ∀ z, fr (mm w (fun x => (ψ x : ℂ)) cY (δ := δ) z) ≤ ψ z.1 * (C * s) := by
  obtain ⟨C₁, a1, h1⟩ := exists_norm_cochainIndexRep_ex_le w
  obtain ⟨C₂, a2, h2⟩ := exists_norm_ic_le (N := N) (δ := δ)
  obtain ⟨C₃, a3, h3⟩ := fr_le (N := N) (δ := δ)
  refine ⟨C₃ * (C₁ * C₂), by positivity, fun ψ s cY nn sup s1 z => ?_⟩
  by_cases e : ψ z.1 = 0
  · simp [mm, e, fr]
  by_cases t : z.2 ∈ Set.Icc (-2 : ℝ) 2
  · have hc := sup _ e
    have b : fr (CochainIndexRep w (gz cY z) * ic (cY z.1)) ≤ C₃ * (C₁ * C₂) * s := by
      refine (h3 _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) a3
      rw [mul_assoc]
      exact mul_le_mul (h1 _ (hc.trans s1) _ t) ((h2 _).trans (mul_le_mul_of_nonneg_left hc a2)) (norm_nonneg _) a1
    simp only [mm]
    rw [fr_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (nn _)]
    calc ψ z.1 * ‖chi z.2‖ * fr (CochainIndexRep w (gz cY z) * ic (cY z.1)) ≤ ψ z.1 * 1 * (C₃ * (C₁ * C₂) * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (chi_le _) (nn _)) b (fr_nn _) (by simpa using nn _)
      _ = _ := by ring
  · have hs : 0 ≤ s := (norm_nonneg _).trans (sup _ e)
    simp only [mm, chi_z t, mul_zero, zero_smul]
    simpa [fr] using mul_nonneg (nn _) (by positivity)
theorem homotopy_norm_bound {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, fr (mm w (fun x => (ψ x : ℂ)) cY (δ := δ) z) ≤ ψ z.1 * (C * s)) (hs : 0 ≤ s) (hψ : Integrable ψ μ) (m1 : ∫ x, ψ x ∂μ = 1)
    (hφ : BK fun x => (ψ x : ℂ)) (p : Pol cY) (sA : IsLocallySmoothRestriction (LL N) A) (cA : HasCompactSupport A) (u : CH π δ) :
    ‖opF μ π (hK w μ (fun x => (ψ x : ℂ)) cY A) u‖ ≤ C * s * ‖opF μ π A u‖ := by
  rw [kernelOperator_eq_integral_cochainAction w μ sA cA hφ p]
  set v := opF μ π A u
  have i : Integrable (fun z : GC N × ℝ => ψ z.1 * (C * s * ‖v‖)) (nu μ) :=
    (hψ.comp_fst (volume.restrict (Set.Ioc (0 : ℝ) 1))).mul_const _
  have a := norm_integral_le_of_norm_le i (f := fun z => ac (mm w (fun x => (ψ x : ℂ)) cY z) (gz cY z) v)
    (.of_forall fun z => (ac_le _ _ _).trans (by
      have := mul_le_mul_of_nonneg_right (hb z) (norm_nonneg v)
      simpa [mul_assoc] using this))
  refine a.trans_eq ?_
  rw [integral_mul_const]
  have := integral_fun_fst (μ := μ) (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) ψ
  rw [this]
  simp [m1]
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
  (μ : Measure (GC N)) [μ.IsHaarMeasure]
def smoothVectorTuple (c : BumpSmoothing.DD w π) : CochainIndex N δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := fun q => ⟨c.1 q, c.2.2 q⟩
def dC (c : BumpSmoothing.DD w π) : CH π δ := (WithLp.equiv 2 _).symm fun p => (SmoothVectorEstimates.dd π w (smoothVectorTuple c) p).1
theorem en (c : BumpSmoothing.DD w π) : ‖dC c‖ ^ 2 ≤ RCLike.re ⟪c.1, Lap w π c.1⟫_ℂ := by
  have h := NelsonBound.energy w (BumpSmoothing.DD_coe_mem_Cs w c)
  have e : SmoothVectorEstimates.ip (smoothVectorTuple c) ((w.cas : ℂ) • smoothVectorTuple c - SmoothVectorEstimates.PP _ _ (SmoothVectorEstimates.CasimirOnSmoothVectors (SymmetricComplexGL N) π) (smoothVectorTuple c)) = ⟪c.1, Lap w π c.1⟫_ℂ := by
    simp only [SmoothVectorEstimates.ip_eq_sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e2 : (((w.cas : ℂ) • smoothVectorTuple c - SmoothVectorEstimates.PP _ _ (SmoothVectorEstimates.CasimirOnSmoothVectors (SymmetricComplexGL N) π) (smoothVectorTuple c)) p).1 = Lap w π c.1 p := by
      show (w.cas : ℂ) • c.1 p - ((SmoothVectorEstimates.PP _ _ (SmoothVectorEstimates.CasimirOnSmoothVectors (SymmetricComplexGL N) π) (smoothVectorTuple c)) p).1 = (w.cas : ℂ) • c.1 p - _
      rw [SmoothVectorEstimates.PP_apply₂, SmoothVectorEstimates.Cas_coe]; rfl
    rw [Submodule.coe_inner, e2]; rfl
  have h' := h.trans e
  have n : ‖dC c‖ ^ 2 = ∑ p, ‖SmoothVectorEstimates.dd π w (smoothVectorTuple c) p‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  have r := congrArg Complex.re h'
  rw [Complex.ofReal_re] at r
  have a : 0 ≤ ∑ p, ‖SmoothVectorEstimates.ds π w (smoothVectorTuple c) p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have r' : ∑ p, ‖SmoothVectorEstimates.ds π w (smoothVectorTuple c) p‖ ^ 2 + ∑ p, ‖SmoothVectorEstimates.dd π w (smoothVectorTuple c) p‖ ^ 2 = (⟪c.1, Lap w π c.1⟫_ℂ).re := r
  rw [n]
  show _ ≤ Complex.re _
  linarith
theorem kernelOperator_const_mul {k : GC N → CochainMatrix N δ} (hk : Continuous k) (cs : HasCompactSupport k) (M : CochainMatrix N δ) (c : CH π δ) :
    opF μ π (fun x => M * k x) c = ac M 1 (opF μ π k c) := by
  have cM : HasCompactSupport fun x => M * k x := HasCompactSupport.intro cs.isCompact fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [opF_eq_integral_of_continuous μ (k := fun x => M * k x) (continuous_const.mul hk) cM, opF_eq_integral_of_continuous μ hk cs, ← cochainActionCLM_apply, ← (acC M 1).integral_comp_comm (i_ac μ hk cs c)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [cochainActionCLM_apply, ac_mul]
theorem kernelOperator_add {k k' : GC N → CochainMatrix N δ} (hk : Continuous k) (cs : HasCompactSupport k) (hk' : Continuous k') (cs' : HasCompactSupport k') (c : CH π δ) :
    opF μ π (fun x => k x + k' x) c = opF μ π k c + opF μ π k' c := by
  have cA : HasCompactSupport fun x => k x + k' x := cs.add cs'
  rw [opF_eq_integral_of_continuous μ (k := fun x => k x + k' x) (hk.add hk') cA, opF_eq_integral_of_continuous μ hk cs, opF_eq_integral_of_continuous μ hk' cs', ← integral_add (i_ac μ hk cs c) (i_ac μ hk' cs' c)]
  exact integral_congr_ae (.of_forall fun x => ac_add _ _ _ _)
theorem kernelOperator_finset_sum {J : Type} (s : Finset J) {k : J → GC N → CochainMatrix N δ} (hk : ∀ j, Continuous (k j)) (cs : ∀ j, HasCompactSupport (k j)) (c : CH π δ) :
    HasCompactSupport (fun x => ∑ j ∈ s, k j x) ∧ opF μ π (fun x => ∑ j ∈ s, k j x) c = ∑ j ∈ s, opF μ π (k j) c := by
  classical
  have z : opF μ π (fun _ => (0 : CochainMatrix N δ)) c = 0 := by ext p; simp [opF]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨HasCompactSupport.zero, z⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨(cs a).add ih.1, ?_⟩
    rw [kernelOperator_add μ (hk a) (cs a) (continuous_finsetSum _ fun j _ => hk j) ih.1, ih.2]
def vK {k : GC N → CochainMatrix N δ} (hk : Ker w k) (c : CH π δ) : BumpSmoothing.DD w π :=
  haveI := BumpSmoothing.gc_right μ
  ⟨opF μ π k c, BumpSmoothing.opF_mem_CoK π μ hk c, fun p => FirstDerivativeQuadraticForm.JJ_mem_smooth μ π ⟨k, hk.sm, hk.cs⟩ (fun q => c q) p⟩
theorem coe_vK_eq_opF {k : GC N → CochainMatrix N δ} (hk : Ker w k) (c : CH π δ) : (vK μ hk c).1 = opF μ π k c := rfl
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
  (μ : Measure (GC N)) [μ.IsHaarMeasure]
theorem cochainAction_one_apply (M : CochainMatrix N δ) (y : CH π δ) (p) : ac M 1 y p = ∑ q, M p q • y q := by simp [ac_ap]
theorem cochainDifferential_apply (c : BumpSmoothing.DD w π) (p : CochainIndex N δ) : dC c p = ∑ i, ∑ q, (e1 (δ := δ) i p q • (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (c.1 q) + eW w i p q • c.1 q) := by
  show ((SmoothVectorEstimates.dd π w (smoothVectorTuple c)) p).1 = _
  simp only [SmoothVectorEstimates.dd, Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_apply]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy : ∀ q, ((SmoothVectorEstimates.aa π w ((SymmetricComplexGL N).Y i)) (smoothVectorTuple c) q).1 = (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (c.1 q) +
      ∑ r, ((1 : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) ⊗ₖ w.dW ((SymmetricComplexGL N).Y i)) q r • c.1 r := fun q => by
    simp only [SmoothVectorEstimates.aa, LinearMap.add_apply, Pi.add_apply, SmoothVectorEstimates.PP_apply₂, SmoothVectorEstimates.rightKroneckerOperator_eq, Submodule.coe_add, SmoothVectorEstimates.D_coe]
    congr 1
    simp [matrixTensorOperator, smoothVectorTuple]
  have l : ((SmoothVectorEstimates.LeftKroneckerOperator δ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (eps ℂ i)) ((SmoothVectorEstimates.aa π w ((SymmetricComplexGL N).Y i)) (smoothVectorTuple c)) p).1 =
      ∑ q, e1 (δ := δ) i p q • ((SmoothVectorEstimates.aa π w ((SymmetricComplexGL N).Y i)) (smoothVectorTuple c) q).1 := by
    simp [SmoothVectorEstimates.leftKroneckerOperator_eq, matrixTensorOperator, e1]
  have ew : eW w i = e1 i * ((1 : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) ⊗ₖ w.dW ((SymmetricComplexGL N).Y i)) := by
    simp [eW, e1, ← mul_kronecker_mul]
  rw [l]
  simp only [hy, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [ew]
  simp only [mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
theorem sum_p {J : Type} (s : Finset J) (f : J → CH π δ) (p : CochainIndex N δ) : (∑ j ∈ s, f j) p = ∑ j ∈ s, f j p :=
  map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : CochainIndex N δ => π.E) p) f s
theorem dC_vK_eq_opF_DLk {k : GC N → CochainMatrix N δ} (hk : Ker w k) (c : CH π δ) : dC (vK μ hk c) = opF μ π (DLk w k) c := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  set kc : GelfandInvariantAction₂.SmoothCompactKernels N δ := ⟨k, hk.sm, hk.cs⟩
  have hs := hk.s
  have cL : ∀ i, Continuous (dL (LL N) ((SymmetricComplexGL N).Y i) k) := fun i => (hs.dL _).cont
  have sL : ∀ i, HasCompactSupport (dL (LL N) ((SymmetricComplexGL N).Y i) k) := fun i => cs_L hk.cs _
  have dD : ∀ i q, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (opF μ π k c q) = -opF μ π (dL (LL N) ((SymmetricComplexGL N).Y i) k) c q := fun i q => by
    have := FirstDerivativeQuadraticForm.DL_opF_eq_neg_opF_leftDeriv μ π kc c q ((SymmetricComplexGL N).Y i)
    rw [this]
    show -opF μ π (entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k) c q = _
    rw [show entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k = dL (LL N) ((SymmetricComplexGL N).Y i) k from funext (dLm_eq hs _)]
  have c1 : ∀ i, Continuous fun y => (-e1 i : CochainMatrix N δ) * dL (LL N) ((SymmetricComplexGL N).Y i) k y := fun i => continuous_const.mul (cL i)
  have c2 : ∀ i, Continuous fun y => eW w i * k y := fun i => continuous_const.mul hs.cont
  have s1 : ∀ i, HasCompactSupport fun y => (-e1 i : CochainMatrix N δ) * dL (LL N) ((SymmetricComplexGL N).Y i) k y := fun i =>
    HasCompactSupport.intro (sL i).isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have s2 : ∀ i, HasCompactSupport fun y => eW w i * k y := fun i =>
    HasCompactSupport.intro hk.cs.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  rw [DLk_eq_sum, (kernelOperator_finset_sum μ Finset.univ (k := fun i y => (-e1 i : CochainMatrix N δ) * dL (LL N) ((SymmetricComplexGL N).Y i) k y + eW w i * k y)
    (fun i => (c1 i).add (c2 i)) (fun i => (s1 i).add (s2 i)) c).2]
  ext p
  rw [cochainDifferential_apply]
  rw [sum_p]
  simp only [coe_vK_eq_opF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kernelOperator_add μ (c1 i) (s1 i) (c2 i) (s2 i), kernelOperator_const_mul μ (cL i) (sL i), kernelOperator_const_mul μ hs.cont hk.cs, PiLp.add_apply, cochainAction_one_apply, cochainAction_one_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [dD]; simp
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
  {μ : Measure (GC N)} [μ.IsHaarMeasure] {R : CH π δ →L[ℂ] CH π δ}
theorem R_adj (h : ResOf w μ π R) (a b : CH π δ) : ⟪R a, b⟫_ℂ = ⟪a, R b⟫_ℂ := by
  have := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h.sa) a b
  exact this
theorem R_inj (h : ResOf w μ π R) {c : CH π δ} (hc : c ∈ CoK w π) (e : R c = 0) : c = 0 := by
  refine h.dn 0 c hc fun c' hc' hs => ?_
  have h0 : SmC π c' := hs 0 le_rfl
  have := h.res c' hc' h0
  simp only [Function.iterate_zero, id]
  rw [← this, ← R_adj h, e, inner_zero_left]
theorem K_op (h : ResOf w μ π R) {k : GC N → CochainMatrix N δ} (hk : Ker w k) (χ : ℝ → ℝ) (hχ : Continuous χ) {c : CH π δ} (hc : c ∈ CoK w π) :
    cfc χ R c ∈ CoK w π ∧ opF μ π k (cfc χ R c) = cfc χ R (opF μ π k c) := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  have a := (locGlob (CH π δ) R (CoK w π) (BumpSmoothing.opA π μ hk) h.sa h.nonneg h.le_one (BumpSmoothing.isClosed_CoK w) h.inv
    (fun c _ => by rw [BumpSmoothing.opA_eq_opF]; exact BumpSmoothing.opF_mem_CoK π μ hk c) (fun c hc => by rw [BumpSmoothing.opA_eq_opF, BumpSmoothing.opA_eq_opF]; exact h.comm k hk c hc)).1 χ hχ c hc
  simpa only [BumpSmoothing.opA_eq_opF] using a
theorem norm_sq_differential_le_of_cfc (h : ResOf w μ π R) (y : BumpSmoothing.DD w π) {χ : ℝ → ℝ} (hχ : Continuous χ) {t₀ : ℝ} (h0 : 0 < t₀) (hs : ∀ t, χ t ≠ 0 → t₀ ≤ t)
    {c : CH π δ} (hy : y.1 = cfc χ R c) : ‖dC y‖ ^ 2 ≤ (1 - t₀) / t₀ * ‖y.1‖ ^ 2 := by
  have hR : IsSelfAdjoint R := h.sa
  set g : ℝ → ℝ := fun t => 1 / max t t₀ with hg
  have gc : Continuous g := continuous_const.div (continuous_id.max continuous_const) fun t => (lt_max_of_lt_right h0).ne'
  have e1 : R (cfc g R y.1) = y.1 := by
    have a : cfc (fun t => t * (g t * χ t)) R = cfc χ R := by
      refine cfc_congr fun t _ => ?_
      by_cases e : χ t = 0
      · simp [e]
      · have := hs t e
        simp only [hg, max_eq_left this]
        field_simp [(h0.trans_le this).ne']
    have b : cfc (fun t => t * (g t * χ t)) R = R * (cfc g R * cfc χ R) := by
      rw [cfc_mul (fun t => t) (fun t => g t * χ t) R continuous_id.continuousOn (gc.mul hχ).continuousOn,
        cfc_mul g χ R gc.continuousOn hχ.continuousOn, cfc_id' ℝ R]
    rw [hy]
    have := congrArg (fun T : CH π δ →L[ℂ] CH π δ => T c) (b.symm.trans a)
    exact this
  have e2 : R (y.1 + Lap w π y.1) = y.1 := h.res y.1 y.2.1 y.2.2
  have e3 : ⟪y.1, y.1 + Lap w π y.1⟫_ℂ = ⟪cfc g R y.1, y.1⟫_ℂ := by
    calc ⟪y.1, y.1 + Lap w π y.1⟫_ℂ = ⟪R (cfc g R y.1), y.1 + Lap w π y.1⟫_ℂ := by rw [e1]
      _ = ⟪cfc g R y.1, R (y.1 + Lap w π y.1)⟫_ℂ := R_adj h _ _
      _ = _ := by rw [e2]
  have n1 : ‖cfc g R y.1‖ ≤ 1 / t₀ * ‖y.1‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine norm_cfc_le (by positivity) fun t _ => ?_
    simp only [hg, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le h0 (le_max_right _ _)
  have n2 : RCLike.re ⟪y.1, y.1 + Lap w π y.1⟫_ℂ ≤ 1 / t₀ * ‖y.1‖ ^ 2 := by
    rw [e3]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc _ ≤ 1 / t₀ * ‖y.1‖ * ‖y.1‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ = _ := by ring
  have n3 : RCLike.re ⟪y.1, y.1 + Lap w π y.1⟫_ℂ = ‖y.1‖ ^ 2 + RCLike.re ⟪y.1, Lap w π y.1⟫_ℂ := by
    rw [inner_add_right, map_add, inner_self_eq_norm_sq]
  have := en y
  have e4 : (1 - t₀) / t₀ = 1 / t₀ - 1 := by field_simp
  rw [e4]
  nlinarith
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
  {μ : Measure (GC N)} [μ.IsHaarMeasure] {R : CH π δ →L[ℂ] CH π δ} {A : GC N → CochainMatrix N δ} {φ : GC N → ℂ} {cY : GC N → ιP N → ℝ}
theorem DRk_hK_comm (hA : IsLocallySmoothRestriction (LL N) A) (hφ : BK φ) (p : Pol cY) (x : GC N) :
    DRk w (hK w μ φ cY A) x = hK w μ φ cY (DRk w A) x := by
  have hm := continuous_mm₂ (δ := δ) w hφ p
  have cm := hasCompactSupport_mm (δ := δ) (cY := cY) w hφ
  have hg : Continuous fun z => (gz cY z)⁻¹ := (continuous_gz p.cont).inv
  refine (DRk_hI_eq_integral w hA hm cm hg x).trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  have d : ∀ W : (SymmetricComplexGL N).g, rightLieDerivative₂ (LL N) W (IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A z) x =
      mm w φ cY z * rightLieDerivative₂ (LL N) W A ((gz cY z)⁻¹ * x * 1) := fun W => by
    rw [show IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A z = fun y => mm w φ cY z * A ((gz cY z)⁻¹ * y * 1) from rfl, dR_const_mul (hA.shift _ 1), dR_comp_mul_left hA]
  simp only [DRk, d, Finset.mul_sum, mul_add, Matrix.mul_assoc, IntegrandKernel]
theorem key_id (h : Chain w A) (hφ : BK φ) (p : Pol cY) (m1 : ∫ x, φ x ∂μ = 1) (hk : Ker w (hK w μ φ cY A)) (z : CH π δ) :
    opF μ π (pE w φ) (opF μ π A z) = opF μ π A z + (dC (vK μ hk z) + opF μ π (hK w μ φ cY (DLk w A)) z) := by
  have H := hom_phi w μ h hφ p m1
  have hA := h.1.s
  set hh := hK w μ φ cY A with hhh
  have sh := H.1.s
  have ch := H.1.cs
  have e1 : kernelConvolution₂ μ (pE w φ) A = fun x => A x + (DLk w hh x + DRk w hh x) := funext fun x => by
    have := H.2.2 x
    rw [dK1 sh] at this
    rw [← this]; abel
  have c1 : Continuous (DLk w hh) := (smooth_DLk sh).cont
  have c2 : Continuous (DRk w hh) := (smooth_DRk sh).cont
  have s1 : HasCompactSupport (DLk w hh) := hasCompactSupport_DLk ch
  have s2 : HasCompactSupport (DRk w hh) := hasCompactSupport_DRk ch
  have e2 : opF μ π (DRk w hh) z = opF μ π (hK w μ φ cY (DLk w A)) z := by
    have : DRk w hh = hK w μ φ cY (DLk w A) := funext fun x => by
      rw [hhh, DRk_hK_comm hA hφ p, chain_eq h]
    rw [this]
  have e3 : dC (vK μ hk z) = opF μ π (DLk w hh) z := dC_vK_eq_opF_DLk μ hk z
  rw [← RingValuedConvolution.opF_convK μ π (ker_pE hφ) h.1 z, e1, kernelOperator_add μ (k' := fun x => DLk w hh x + DRk w hh x) hA.cont h.1.cs (c1.add c2) (s1.add s2),
    kernelOperator_add μ c1 s1 c2 s2, e2, e3]
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
  {μ : Measure (GC N)} [μ.IsHaarMeasure] {R : CH π δ →L[ℂ] CH π δ} {A : GC N → CochainMatrix N δ} {ψ : GC N → ℝ} {cY : GC N → ιP N → ℝ} {s : ℝ}
theorem sq_root {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (h : a ^ 2 ≤ D * b ^ 2) : a ≤ Real.sqrt D * b := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_mul hD, Real.sqrt_sq hb] at this
theorem aux_le_of_kernel_bound {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, fr (mm w (fun x => (ψ x : ℂ)) cY (δ := δ) z) ≤ ψ z.1 * (C * s)) (hF : Fam μ ψ cY s) (p : Pol cY)
    (hR : ResOf w μ π R) (hA : Chain w A) {χ : ℝ → ℝ} (hχ : Continuous χ) {t₀ : ℝ} (h0 : 0 < t₀) (h1 : t₀ ≤ 1) (hs : ∀ t, χ t ≠ 0 → t₀ ≤ t)
    {c : CH π δ} (hc : c ∈ CoK w π) :
    ‖opF μ π (pE w fun x => (ψ x : ℂ)) (opF μ π A (cfc χ R c)) - opF μ π A (cfc χ R c)‖ ≤
      2 * C * s * Real.sqrt ((1 - t₀) / t₀) * ‖opF μ π A (cfc χ R c)‖ := by
  have hs0 := hF.s0.le
  have hD : 0 ≤ (1 - t₀) / t₀ := div_nonneg (by linarith) h0.le
  have m1 : ∫ x, (ψ x : ℂ) ∂μ = 1 := by rw [integral_complex_ofReal, hF.one]; simp
  set z := cfc χ R c with hz
  have hk := (hom_phi w μ hA hF.bk p m1).1
  have e := key_id (z := z) hA hF.bk p m1 hk
  set v := opF μ π A z with hv
  set V := vK μ hk z with hV
  have i1 : ‖V.1‖ ≤ C * s * ‖v‖ := homotopy_norm_bound w μ hC hb hs0 (f_int hF) hF.one hF.bk p hA.1.s hA.1.cs z
  have e1 : V.1 = cfc χ R (opF μ π (hK w μ (fun x => (ψ x : ℂ)) cY A) c) := (K_op hR hk χ hχ hc).2
  have e2 : (vK μ hA.1 z).1 = cfc χ R (opF μ π A c) := (K_op hR hA.1 χ hχ hc).2
  have d1 := sq_root (norm_nonneg _) (norm_nonneg _) hD (norm_sq_differential_le_of_cfc hR V hχ h0 hs e1)
  have d2 := sq_root (norm_nonneg _) (norm_nonneg _) hD (norm_sq_differential_le_of_cfc hR (vK μ hA.1 z) hχ h0 hs e2)
  have e3 : ‖opF μ π (hK w μ (fun x => (ψ x : ℂ)) cY (DLk w A)) z‖ ≤ C * s * ‖dC (vK μ hA.1 z)‖ := by
    rw [dC_vK_eq_opF_DLk]
    exact homotopy_norm_bound w μ hC hb hs0 (f_int hF) hF.one hF.bk p (smooth_DLk hA.1.s) (hasCompactSupport_DLk hA.1.cs) z
  rw [e, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  have r := Real.sqrt_nonneg ((1 - t₀) / t₀)
  have b1 : ‖dC V‖ ≤ Real.sqrt ((1 - t₀) / t₀) * (C * s * ‖v‖) := d1.trans (mul_le_mul_of_nonneg_left i1 r)
  have b2 : ‖opF μ π (hK w μ (fun x => (ψ x : ℂ)) cY (DLk w A)) z‖ ≤ C * s * (Real.sqrt ((1 - t₀) / t₀) * ‖v‖) :=
    e3.trans (mul_le_mul_of_nonneg_left d2 (by positivity))
  calc _ ≤ Real.sqrt ((1 - t₀) / t₀) * (C * s * ‖v‖) + C * s * (Real.sqrt ((1 - t₀) / t₀) * ‖v‖) := add_le_add b1 b2
    _ = _ := by ring
theorem c_f (z : CH π δ) : Continuous fun c : ιP N → ℝ => ac 1 ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1) z :=
  continuous_ac_comp continuous_const (c_ray.comp (continuous_id.prodMk continuous_const)) z
theorem f_zero (z : CH π δ) : ac 1 ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (0 : ιP N → ℝ))) 1) z = z := by
  have e : (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (0 : ιP N → ℝ))) 1 = 1 := by
    have : mkZ (HermitianOfCoords (0 : ιP N → ℝ)) = 0 := Subtype.ext (by simp [HermitianOfCoords])
    rw [this]; exact (LL N).ex_z 1
  rw [e]
  ext p; rw [ac_one_ap]; simp
theorem approx {C₀ : ℝ} (h0 : 0 ≤ C₀) (hC : ∀ c : ιP N → ℝ, ‖c‖ ≤ 1 → fr (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1) - 1) ≤ C₀ * ‖c‖) (p : Pol cY)
    {z : CH π δ} (hz : z ∈ CoK w π) {ε : ℝ} (he : 0 < ε) : ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ (s : ℝ) (ψ : GC N → ℝ), Fam μ ψ cY s → s ≤ s₁ →
    ‖opF μ π (pE w fun x => (ψ x : ℂ)) z - z‖ ≤ ε := by
  have hc := (c_f (π := π) (N := N) (δ := δ) z).continuousAt (x := 0)
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  refine ⟨min (r / 2) (ε / (2 * (C₀ * ‖z‖ + 1))), by positivity, fun s ψ hF hs => ?_⟩
  have m1 : ∫ x, (ψ x : ℂ) ∂μ = 1 := by rw [integral_complex_ofReal, hF.one]; simp
  have a := near_F (w := w) h0 hC hF p hz
  have b : ‖bv μ ψ cY z - z‖ ≤ ε / 2 := by
    have e : z = ∫ x, (ψ x : ℂ) • z ∂μ := by rw [integral_smul_const, m1, one_smul]
    have i2 : Integrable (fun x => (ψ x : ℂ) • z) μ := ((f_int hF).ofReal).smul_const z
    have e3 : bv μ ψ cY z - z = ∫ x, ((ψ x : ℂ) • ac 1 (pp cY x) z - (ψ x : ℂ) • z) ∂μ := by
      rw [integral_sub (integrable_smul_cochainAction_polarPart hF p z) i2, ← e]; rfl
    rw [e3]
    have a' := norm_integral_le_of_norm_le (μ := μ) (g := fun x => ψ x * (ε / 2)) ((f_int hF).mul_const _)
      (f := fun x => (ψ x : ℂ) • ac 1 (pp cY x) z - (ψ x : ℂ) • z) (.of_forall fun x => by
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hF.nn x)]
        by_cases e : ψ x = 0
        · simp [e]
        · refine mul_le_mul_of_nonneg_left ?_ (hF.nn x)
          have l : dist (cY x) 0 < r := by
            rw [dist_zero_right]
            exact (hF.sup x e).trans_lt (hs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self r0)))
          have := hr l
          rw [f_zero, dist_eq_norm] at this
          exact this.le)
    rw [integral_mul_const, hF.one, one_mul] at a'
    exact a'
  have c1 : C₀ * s * ‖z‖ ≤ ε / 2 := by
    have n : 0 ≤ C₀ * ‖z‖ := by positivity
    have q : s ≤ ε / (2 * (C₀ * ‖z‖ + 1)) := hs.trans (min_le_right _ _)
    have : s * (2 * (C₀ * ‖z‖ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 q
    nlinarith [hF.s0]
  calc ‖opF μ π (pE w fun x => (ψ x : ℂ)) z - z‖ ≤ ‖opF μ π (pE w fun x => (ψ x : ℂ)) z - bv μ ψ cY z‖ + ‖bv μ ψ cY z - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] {f g : GC N → ℂ}
theorem BK_cw (hf : BK f) (hg : BK g) : BK (cw μ f g) := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  refine ⟨smooth_cw (μ := μ) hf.sm hg.sm hg.cs, hasCompactSupport_cw (μ := μ) hf.cs hg.cs, fun k hk x => ?_, fun k hk x => ?_⟩
  · simp only [cw, mul_assoc, hf.kl k hk]
  · simp only [cw]
    rw [integral_convolution_shift (μ := μ) x k]
    simp only [hg.kr k hk]
theorem cw_eq_integral_mul (hf : BK f) (hg : BK g) (x : GC N) : cw μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := by
  rw [← integral_mul_left_eq_self (fun y => f y * g (y⁻¹ * x)) x]; simp [cw]
theorem integral_cw_eq_mul (hf : BK f) (hg : BK g) : ∫ x, cw μ f g x ∂μ = (∫ y, f y ∂μ) * ∫ y, g y ∂μ := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  have c : Continuous (Function.uncurry fun x y : GC N => f y * g (y⁻¹ * x)) :=
    (hf.sm.cont.comp continuous_snd).mul (hg.sm.cont.comp (continuous_snd.inv.mul continuous_fst))
  have s : HasCompactSupport (Function.uncurry fun x y : GC N => f y * g (y⁻¹ * x)) := by
    refine HasCompactSupport.intro ((hf.cs.isCompact.mul hg.cs.isCompact).prod hf.cs.isCompact) fun p hp => ?_
    by_contra c
    have n1 : f p.2 ≠ 0 := fun e => c (by simp [Function.uncurry, e])
    have n2 : g (p.2⁻¹ * p.1) ≠ 0 := fun e => c (by simp [Function.uncurry, e])
    exact hp ⟨⟨p.2, subset_tsupport _ n1, p.2⁻¹ * p.1, subset_tsupport _ n2, by simp⟩, subset_tsupport _ n1⟩
  simp only [cw_eq_integral_mul μ hf hg]
  rw [integral_integral_swap_of_hasCompactSupport c s]
  simp only [integral_const_mul, integral_mul_left_eq_self (fun x => g x), integral_mul_const]
theorem pE_cw_eq_convK (hf : BK f) (hg : BK g) : pE w (cw μ f g) = kernelConvolution₂ μ (pE w f) (pE w g) := by
  have sf := (ker_pE (w := w) hf).s
  have sg := (ker_pE (w := w) hg).s
  refine funext fun x => ?_
  rw [convK_apply_eq_cw μ sf sg (ker_pE hf).cs]
  have e : ∀ y, pE w f (x * y) * pE w g y⁻¹ = (f (x * y) * g y⁻¹) • CochainIndexRep w x := fun y => by
    simp only [pE, smul_mul_assoc, mul_smul_comm, smul_smul, ← cochainIndexRep_mul]
    rw [show x * y * y⁻¹ = x by group, mul_comm]
  show (cw μ f g x) • CochainIndexRep w x = ∫ y, pE w f (x * y) * pE w g y⁻¹ ∂μ
  simp only [e]
  have i : Integrable (fun y => f (x * y) * g y⁻¹) μ := integrable_mul_translate_inv (μ := μ) hf.sm hg.sm hf.cs x
  ext P Q
  have a := (enC P Q).integral_comp_comm (μ := μ) (φ := fun y => (f (x * y) * g y⁻¹) • CochainIndexRep w x) (by
    exact Integrable.smul_const i _)
  refine Eq.trans ?_ a
  have b : ∫ y, enC P Q ((f (x * y) * g y⁻¹) • CochainIndexRep w x) ∂μ = ∫ y, (f (x * y) * g y⁻¹) * CochainIndexRep w x P Q ∂μ := rfl
  refine Eq.trans ?_ b.symm
  rw [integral_mul_const]
  rfl
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] {φ : GC N → ℂ} {π : UnitaryContinuousRep (GC N)}
def f2 (μ : Measure (GC N)) (φ : GC N → ℂ) : GC N → ℂ := cw μ φ φ
def f4 (μ : Measure (GC N)) (φ : GC N → ℂ) : GC N → ℂ := cw μ (f2 μ φ) (f2 μ φ)
def f6 (μ : Measure (GC N)) (φ : GC N → ℂ) : GC N → ℂ := cw μ (f4 μ φ) (f2 μ φ)
def f8 (μ : Measure (GC N)) (φ : GC N → ℂ) : GC N → ℂ := cw μ (f4 μ φ) (f4 μ φ)
def fP (μ : Measure (GC N)) (φ : GC N → ℂ) (x : GC N) : ℂ := 4 * f2 μ φ x + (-6) * f4 μ φ x + 4 * f6 μ φ x + (-1) * f8 μ φ x
theorem isBiinvariantTestScalar_add {f g : GC N → ℂ} (hf : BK f) (hg : BK g) : BK fun x => f x + g x :=
  ⟨hf.sm.add hg.sm, hf.cs.add hg.cs, fun k hk x => by rw [hf.kl k hk, hg.kl k hk], fun k hk x => by rw [hf.kr k hk, hg.kr k hk]⟩
theorem isBiinvariantTestScalar_const_mul {f : GC N → ℂ} (hf : BK f) (a : ℂ) : BK fun x => a * f x :=
  ⟨hf.sm.cm a, hf.cs.mul_left, fun k hk x => by rw [hf.kl k hk], fun k hk x => by rw [hf.kr k hk]⟩
variable (h : BK φ)
include h
theorem b2 : BK (f2 μ φ) := BK_cw μ h h
theorem b4 : BK (f4 μ φ) := BK_cw μ (b2 μ h) (b2 μ h)
theorem b6 : BK (f6 μ φ) := BK_cw μ (b4 μ h) (b2 μ h)
theorem b8 : BK (f8 μ φ) := BK_cw μ (b4 μ h) (b4 μ h)
theorem bP : BK (fP μ φ) :=
  isBiinvariantTestScalar_add (isBiinvariantTestScalar_add (isBiinvariantTestScalar_add (isBiinvariantTestScalar_const_mul (b2 μ h) _) (isBiinvariantTestScalar_const_mul (b4 μ h) _)) (isBiinvariantTestScalar_const_mul (b6 μ h) _)) (isBiinvariantTestScalar_const_mul (b8 μ h) _)
theorem mP (m : ∫ x, φ x ∂μ = 1) : ∫ x, fP μ φ x ∂μ = 1 := by
  have i : ∀ {f : GC N → ℂ}, BK f → Integrable f μ := fun hf => hf.sm.cont.integrable_of_hasCompactSupport hf.cs
  have a2 : ∫ x, f2 μ φ x ∂μ = 1 := by rw [f2, integral_cw_eq_mul μ h h, m, one_mul]
  have a4 : ∫ x, f4 μ φ x ∂μ = 1 := by rw [f4, integral_cw_eq_mul μ (b2 μ h) (b2 μ h), a2, one_mul]
  have a6 : ∫ x, f6 μ φ x ∂μ = 1 := by rw [f6, integral_cw_eq_mul μ (b4 μ h) (b2 μ h), a2, a4, one_mul]
  have a8 : ∫ x, f8 μ φ x ∂μ = 1 := by rw [f8, integral_cw_eq_mul μ (b4 μ h) (b4 μ h), a4, one_mul]
  have j2 := (i (b2 μ h)).const_mul (4 : ℂ)
  have j4 := (i (b4 μ h)).const_mul (-6 : ℂ)
  have j6 := (i (b6 μ h)).const_mul (4 : ℂ)
  have j8 := (i (b8 μ h)).const_mul (-1 : ℂ)
  have q1 : Integrable (fun x => 4 * f2 μ φ x + (-6) * f4 μ φ x) μ := j2.add j4
  have q2 : Integrable (fun x => 4 * f2 μ φ x + (-6) * f4 μ φ x + 4 * f6 μ φ x) μ := q1.add j6
  simp only [fP]
  rw [integral_add q2 j8, integral_add q1 j6, integral_add j2 j4]
  simp only [integral_const_mul, a2, a4, a6, a8]
  norm_num
theorem opP (hΦ : Ker w (pE w φ)) (c : CH π δ) : opF μ π (pE w (fP μ φ)) c = pL (BumpSmoothing.opA π μ hΦ) c := by
  set F := BumpSmoothing.opA π μ hΦ with hF
  have k1 : ∀ y, opF μ π (pE w φ) y = F y := fun y => (BumpSmoothing.opA_eq_opF π μ hΦ y).symm
  have K2 : Ker w (pE w (f2 μ φ)) := ker_pE (b2 μ h)
  have K4 : Ker w (pE w (f4 μ φ)) := ker_pE (b4 μ h)
  have K6 : Ker w (pE w (f6 μ φ)) := ker_pE (b6 μ h)
  have K8 : Ker w (pE w (f8 μ φ)) := ker_pE (b8 μ h)
  have k2 : ∀ y, opF μ π (pE w (f2 μ φ)) y = (F ^ 2) y := fun y => by
    rw [f2, pE_cw_eq_convK w μ h h, RingValuedConvolution.opF_convK μ π hΦ hΦ, k1, k1]; rfl
  have k4 : ∀ y, opF μ π (pE w (f4 μ φ)) y = (F ^ 4) y := fun y => by
    rw [f4, pE_cw_eq_convK w μ (b2 μ h) (b2 μ h), RingValuedConvolution.opF_convK μ π K2 K2, k2, k2, show F ^ 4 = F ^ 2 * F ^ 2 by rw [← pow_add]]; rfl
  have k6 : ∀ y, opF μ π (pE w (f6 μ φ)) y = (F ^ 6) y := fun y => by
    rw [f6, pE_cw_eq_convK w μ (b4 μ h) (b2 μ h), RingValuedConvolution.opF_convK μ π K4 K2, k2, k4, show F ^ 6 = F ^ 4 * F ^ 2 by rw [← pow_add]]; rfl
  have k8 : ∀ y, opF μ π (pE w (f8 μ φ)) y = (F ^ 8) y := fun y => by
    rw [f8, pE_cw_eq_convK w μ (b4 μ h) (b4 μ h), RingValuedConvolution.opF_convK μ π K4 K4, k4, k4, show F ^ 8 = F ^ 4 * F ^ 4 by rw [← pow_add]]; rfl
  have e : pE w (fP μ φ) = SelfAdjointFunctionalCalculus.lc (SelfAdjointFunctionalCalculus.lc (SelfAdjointFunctionalCalculus.lc (SelfAdjointFunctionalCalculus.lc (fun _ => (0 : CochainMatrix N δ)) 4 (pE w (f2 μ φ))) (-6) (pE w (f4 μ φ))) 4 (pE w (f6 μ φ))) (-1)
      (pE w (f8 μ φ)) := by
    funext x
    simp only [SelfAdjointFunctionalCalculus.lc, pE, fP, zero_add, add_smul, mul_smul]
  have z := SelfAdjointFunctionalCalculus.ker_zero (w := w) (N := N)
  have a1 := SelfAdjointFunctionalCalculus.ker_lc z K2 4
  have a2 := SelfAdjointFunctionalCalculus.ker_lc a1 K4 (-6)
  have a3 := SelfAdjointFunctionalCalculus.ker_lc a2 K6 4
  rw [e]
  simp only [SelfAdjointFunctionalCalculus.opF_linearCombination μ π a3 K8, SelfAdjointFunctionalCalculus.opF_linearCombination μ π a2 K6, SelfAdjointFunctionalCalculus.opF_linearCombination μ π a1 K4, SelfAdjointFunctionalCalculus.opF_linearCombination μ π z K2, SelfAdjointFunctionalCalculus.opF_zero_kernel, k2, k4, k6, k8, pL]
  simp only [zero_add, _root_.add_apply, _root_.sub_apply, _root_.smul_apply]
  module
theorem cochainOperator_eq_mul (F : CH π δ →L[ℂ] CH π δ) : pL F = F * pL' F := by
  simp only [pL, pL', mul_add, mul_sub, mul_smul_comm, ← pow_succ', ← sq]
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] {φ : GC N → ℂ} {π : UnitaryContinuousRep (GC N)}
  {cY : GC N → ιP N → ℝ}
theorem conv_lc {A B C : GC N → CochainMatrix N δ} (a : Ker w A) (b : Ker w B) (c : Ker w C) (s : ℂ) (x : GC N) :
    kernelConvolution₂ μ (SelfAdjointFunctionalCalculus.lc A s B) C x = kernelConvolution₂ μ A C x + s • kernelConvolution₂ μ B C x := by
  have k := SelfAdjointFunctionalCalculus.ker_lc a b s
  rw [conv_int μ k.s c.s k.cs, conv_int μ a.s c.s a.cs, conv_int μ b.s c.s b.cs]
  have i1 : IsIntegrableFunction (fun y => A y * C (y⁻¹ * x)) μ := c_int (a.s.cont.mul (c.s.cont.comp (continuous_inv.mul continuous_const))) a.cs.mul_right
  have i2 : IsIntegrableFunction (fun y => B y * C (y⁻¹ * x)) μ := c_int (b.s.cont.mul (c.s.cont.comp (continuous_inv.mul continuous_const))) b.cs.mul_right
  have e : ∀ y, SelfAdjointFunctionalCalculus.lc A s B y * C (y⁻¹ * x) = A y * C (y⁻¹ * x) + s • (B y * C (y⁻¹ * x)) := fun y => by
    simp only [SelfAdjointFunctionalCalculus.lc, add_mul, smul_mul_assoc]
  simp only [e]
  rw [integral_add_of_IG i1 (IG_const_smul s i2), integral_const_smul_cochainMatrix]
theorem S_kernel (hKu : KugaLemmaForKernels N) (hφ : BK φ) (m : ∫ x, φ x ∂μ = 1) (p : Pol cY) (γ : ℝ) :
    ∃ S, Chain w S ∧ (∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ S A x - A x = dK w 1 h x) ∧
      ∀ (π : UnitaryContinuousRep (GC N)) (hΦ : Ker w (pE w φ)) (hQ : Ker w (kernelLaplacian w (pE w φ))) (x : CH π δ),
        opF μ π S x = (pL (BumpSmoothing.opA π μ hΦ) - γ • (BumpSmoothing.opA π μ hQ * pL' (BumpSmoothing.opA π μ hΦ))) x := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  have bP' := bP μ hφ
  have cP : Chain w (pE w (fP μ φ)) := chain_pE bP'
  have K := hKu δ w
  obtain ⟨h₀, k₀, d₀, e₀⟩ := K.2.1 _ cP
  have cD := K.1 h₀ k₀ d₀
  refine ⟨SelfAdjointFunctionalCalculus.lc (pE w (fP μ φ)) (-(γ : ℂ)) (dK w 1 h₀), SelfAdjointFunctionalCalculus.chain_lc cP cD _, fun A hA => ?_, fun π hΦ hQ x => ?_⟩
  · obtain ⟨k₁, d₁, e₁⟩ := hom_phi w μ hA bP' p (mP μ hφ m)
    refine ⟨SelfAdjointFunctionalCalculus.lc (hK w μ (fP μ φ) cY A) (-(γ : ℂ)) (kernelConvolution₂ μ h₀ A), SelfAdjointFunctionalCalculus.ker_lc k₁ (ker_conv μ k₀ hA.1) _,
      SelfAdjointFunctionalCalculus.deg1_lc d₁ (deg1_convK_of_deg1_of_deg0 μ d₀ hA.2.1) _, fun x => ?_⟩
    rw [conv_lc w μ cP.1 cD.1 hA.1, SelfAdjointFunctionalCalculus.dK_one_lc k₁ (ker_conv μ k₀ hA.1), ← e₁, convK_dK_one_left μ hA k₀]
    abel
  · have a1 : opF μ π (dK w 1 h₀) x = (BumpSmoothing.opA π μ hQ * pL' (BumpSmoothing.opA π μ hΦ)) x := by
      have e1 : dK w 1 h₀ = kernelLaplacian w (pE w (fP μ φ)) := funext e₀
      rw [e1, ← (K.2.2 μ inferInstance π _ cP.1 x).2, opP w μ hφ hΦ, cochainOperator_eq_mul hφ]
      show Lap w π (BumpSmoothing.opA π μ hΦ (pL' (BumpSmoothing.opA π μ hΦ) x)) = _
      rw [BumpSmoothing.opA_eq_opF, (K.2.2 μ inferInstance π _ hΦ _).2, ← BumpSmoothing.opA_eq_opF π μ hQ]
      rfl
    rw [SelfAdjointFunctionalCalculus.opF_linearCombination μ π cP.1 cD.1, opP w μ hφ hΦ, a1]
    simp only [_root_.sub_apply, _root_.smul_apply]
    rw [neg_smul, Complex.coe_smul, sub_eq_add_neg]
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {μ : Measure (GC N)} [μ.IsHaarMeasure] {π : UnitaryContinuousRep (GC N)}
  {cY : GC N → ιP N → ℝ} {ψ : GC N → ℝ} {s : ℝ} {R : CH π δ →L[ℂ] CH π δ}
theorem kernelAdjoint_kernelAdjoint (k : GC N → CochainMatrix N δ) : kS (kS k) = k := by
  funext x; simp [kS]
section vec
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
theorem vec_A {f g b : H} {a n : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hf : ‖f - b‖ ≤ a * n) (hg : ‖g - b‖ ≤ a * n) (hb : ‖b‖ ≤ n) :
    ‖((1 / (2 * (1 + a)) : ℝ) : ℂ) • (f + g)‖ ≤ n := by
  have p : 0 < 2 * (1 + a) := by positivity
  have e : f + g = (f - b) + (g - b) + (2 : ℂ) • b := by rw [two_smul]; abel
  have n1 : ‖f + g‖ ≤ 2 * (1 + a) * n := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (f - b) (g - b)
    rw [norm_smul]
    simp only [Complex.norm_ofNat]
    nlinarith
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ p]
  exact n1
theorem vec_F {f g b : H} {a n : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hf : ‖f - b‖ ≤ a * n) (hg : ‖g - b‖ ≤ a * n) (hb : ‖b‖ ≤ n) :
    ‖f - ((1 / (2 * (1 + a)) : ℝ) : ℂ) • (f + g)‖ ≤ 3 * a * n := by
  set α : ℝ := 1 / (2 * (1 + a)) with hα
  have p : 0 < 1 + a := by positivity
  have a0 : 0 ≤ α := by positivity
  have a1 : α ≤ 1 / 2 := by
    rw [hα, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have a2 : 1 - 2 * α ≤ a := by
    have : α * (2 * (1 + a)) = 1 := by rw [hα]; field_simp
    nlinarith
  have a3 : 0 ≤ 1 - 2 * α := by linarith
  have e : f - (α : ℂ) • (f + g) = ((1 - 2 * α : ℝ) : ℂ) • b + ((1 - α : ℝ) : ℂ) • (f - b) - (α : ℂ) • (g - b) := by
    push_cast; module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg a0, Real.norm_of_nonneg a3, Real.norm_of_nonneg (show 0 ≤ 1 - α by linarith)]
  have b1 : (1 - 2 * α) * ‖b‖ ≤ a * n := mul_le_mul a2 hb (norm_nonneg _) ha
  have b2 : (1 - α) * ‖f - b‖ ≤ a * n := by nlinarith [norm_nonneg (f - b)]
  have b3 : α * ‖g - b‖ ≤ a * n := by nlinarith [norm_nonneg (g - b)]
  nlinarith
end vec
theorem Aop {C₀ : ℝ} (h0 : 0 ≤ C₀) (hC : ∀ c : ιP N → ℝ, ‖c‖ ≤ 1 → fr (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1) - 1) ≤ C₀ * ‖c‖)
    (hF : Fam μ ψ cY s) (p : Pol cY) (hΦ : Ker w (pE w fun x => (ψ x : ℂ))) :
    ∃ A : CH π δ →L[ℂ] CH π δ, (∀ c ∈ CoK w π, A c ∈ CoK w π) ∧ (∀ u v : CH π δ, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ) ∧
      (∀ z ∈ CoK w π, ‖A z‖ ≤ ‖z‖) ∧ ∀ z ∈ CoK w π, ‖BumpSmoothing.opA π μ hΦ z - A z‖ ≤ 3 * (C₀ * s) * ‖z‖ := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  have hS := Ker_kS hΦ
  set a := C₀ * s with ha
  have a0 : 0 ≤ a := mul_nonneg h0 hF.s0.le
  set α : ℝ := 1 / (2 * (1 + a)) with hα
  refine ⟨(α : ℂ) • (BumpSmoothing.opA π μ hΦ + BumpSmoothing.opA π μ hS), fun c hc => ?_, fun u v => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [_root_.smul_apply, _root_.add_apply, BumpSmoothing.opA_eq_opF]
    exact (CoK w π).smul_mem _ ((CoK w π).add_mem (BumpSmoothing.opF_mem_CoK π μ hΦ c) (BumpSmoothing.opF_mem_CoK π μ hS c))
  · simp only [_root_.smul_apply, _root_.add_apply, BumpSmoothing.opA_eq_opF, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, Complex.conj_ofReal]
    have e1 := inner_opF_left_eq_inner_opF_kS μ hΦ u v
    have e2 := inner_opF_left_eq_inner_opF_kS μ hS u v
    rw [kernelAdjoint_kernelAdjoint] at e2
    rw [e1, e2, add_comm]
  · simp only [_root_.smul_apply, _root_.add_apply, BumpSmoothing.opA_eq_opF]
    exact vec_A a0 (norm_nonneg _) (near_F h0 hC hF p hz) (near_S h0 hC hF p hz) (norm_bv_le hF p z)
  · simp only [_root_.smul_apply, _root_.add_apply, BumpSmoothing.opA_eq_opF]
    have := vec_F a0 (norm_nonneg _) (near_F h0 hC hF p hz) (near_S h0 hC hF p hz) (norm_bv_le hF p z)
    exact this
theorem hD {C₀ C : ℝ} (h0 : 0 ≤ C₀) (hC₀ : ∀ c : ιP N → ℝ, ‖c‖ ≤ 1 → fr (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1) - 1) ≤ C₀ * ‖c‖) (hC : 0 ≤ C)
    (hb : ∀ z, fr (mm w (fun x => (ψ x : ℂ)) cY (δ := δ) z) ≤ ψ z.1 * (C * s)) (hF : Fam μ ψ cY s) (p : Pol cY)
    (ex : ∀ r₀ : ℝ, 0 < r₀ → ∃ (r : ℝ) (ψ' : GC N → ℝ), r ≤ r₀ ∧ Fam μ ψ' cY r) (hΦ : Ker w (pE w fun x => (ψ x : ℂ)))
    (hR : ResOf w μ π R) {χ : ℝ → ℝ} (hχ : Continuous χ) {t₀ : ℝ} (ht : 0 < t₀) (h1 : t₀ ≤ 1) (hs : ∀ t, χ t ≠ 0 → t₀ ≤ t)
    {c : CH π δ} (hc : c ∈ CoK w π) :
    ‖cfc χ R c - BumpSmoothing.opA π μ hΦ (cfc χ R c)‖ ≤ 2 * C * s * Real.sqrt ((1 - t₀) / t₀) * ‖cfc χ R c‖ := by
  set F := BumpSmoothing.opA π μ hΦ
  set B := 2 * C * s * Real.sqrt ((1 - t₀) / t₀) with hB
  have B0 : 0 ≤ B := by have := hF.s0.le; positivity
  set z := cfc χ R c with hz
  have zK : z ∈ CoK w π := (K_op hR hΦ χ hχ hc).1
  refine le_of_forall_pos_le_add fun ε he => ?_
  set K := ‖F‖ + B + 1 with hK
  have K0 : 0 < K := by positivity
  obtain ⟨s₁, s1, hs₁⟩ := approx (μ := μ) h0 hC₀ p zK (ε := ε / K) (by positivity)
  obtain ⟨r, ψ', hr, hF'⟩ := ex s₁ s1
  have hA : Chain w (pE w fun x => (ψ' x : ℂ)) := chain_pE hF'.bk
  set v := opF μ π (pE w fun x => (ψ' x : ℂ)) z with hv
  have n1 : ‖v - z‖ ≤ ε / K := hs₁ r ψ' hF' hr
  have n2 : ‖opF μ π (pE w fun x => (ψ x : ℂ)) v - v‖ ≤ B * ‖v‖ := aux_le_of_kernel_bound hC hb hF p hR hA hχ ht h1 hs hc
  rw [show opF μ π (pE w fun x => (ψ x : ℂ)) v = F v from (BumpSmoothing.opA_eq_opF π μ hΦ v).symm] at n2
  have n3 : ‖F v - F z‖ ≤ ‖F‖ * (ε / K) := by
    rw [← map_sub]; exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left n1 (norm_nonneg _))
  have n4 : ‖v‖ ≤ ‖z‖ + ε / K := by
    have := norm_sub_norm_le v z
    linarith
  have e : z - F z = (z - v) - (F v - v) + (F v - F z) := by abel
  have n5 : ‖z - v‖ ≤ ε / K := by rw [norm_sub_rev]; exact n1
  calc ‖z - F z‖ ≤ ‖z - v‖ + ‖F v - v‖ + ‖F v - F z‖ := by
        rw [e]; exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ ε / K + B * (‖z‖ + ε / K) + ‖F‖ * (ε / K) := by
        have := mul_le_mul_of_nonneg_left n4 B0
        linarith
    _ = B * ‖z‖ + K * (ε / K) := by rw [hK]; ring
    _ = B * ‖z‖ + ε := by field_simp
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ}
theorem nums {C₀ C y₂ s₁ : ℝ} (h0 : 0 ≤ C₀) (hC : 0 < C) (hy : 0 < y₂) (hs : 0 < s₁) : ∃ s : ℝ, 0 < s ∧ s ≤ s₁ ∧ s ≤ 1 ∧ 3 * (C₀ * s) ≤ 1 / 4 ∧
    65 * (3 * (C₀ * s)) ≤ (s ^ 2 / y₂) ^ 2 / (4 * (81 * (2 * C * s) ^ 4)) := by
  set T : ℝ := 4 * (81 * (2 * C) ^ 4) with hT
  have T0 : 0 < T := by positivity
  have c1 : 0 < C₀ + 1 := by positivity
  refine ⟨min s₁ (min 1 (min (1 / (12 * (C₀ + 1))) (1 / (195 * (C₀ + 1) * (y₂ ^ 2 * T))))), by positivity, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  all_goals
    set s := min s₁ (min 1 (min (1 / (12 * (C₀ + 1))) (1 / (195 * (C₀ + 1) * (y₂ ^ 2 * T))))) with hs'
    have s0 : 0 < s := by positivity
    have e1 : s ≤ 1 / (12 * (C₀ + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have e2 : s ≤ 1 / (195 * (C₀ + 1) * (y₂ ^ 2 * T)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  · have : s * (12 * (C₀ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 e1
    nlinarith
  · have eR : (s ^ 2 / y₂) ^ 2 / (4 * (81 * (2 * C * s) ^ 4)) = 1 / (y₂ ^ 2 * T) := by
      rw [hT]; field_simp
    rw [eR]
    have : s * (195 * (C₀ + 1) * (y₂ ^ 2 * T)) ≤ 1 := (le_div_iff₀ (by positivity)).1 e2
    rw [le_div_iff₀ (by positivity)]
    have p : 0 < y₂ ^ 2 * T := by positivity
    have q : 0 ≤ s * (y₂ ^ 2 * T) := by positivity
    nlinarith
theorem fam_of {μ : Measure (GC N)} {φ : GC N → ℝ} {cY : GC N → ιP N → ℝ} {s : ℝ} (hq : ∀ y, 4 * ∑ i, (cY y i) ^ 2 ≤ qf y)
    (a : BK fun x => (φ x : ℂ)) (b : ∀ x, 0 ≤ φ x) (c : ∫ x, φ x ∂μ = 1) (d : ∀ x, φ x⁻¹ = φ x) (e : ∀ x, φ x ≠ 0 → qf x ≤ s ^ 2)
    (s0 : 0 < s) (s1 : s ≤ 1) : Fam μ φ cY s := by
  refine ⟨a, b, c, d, fun x hx => ?_, s0, s1⟩
  refine (pi_norm_le_iff_of_nonneg s0.le).2 fun i => ?_
  have h1 : 4 * (cY x i) ^ 2 ≤ s ^ 2 := by
    have := Finset.single_le_sum (f := fun j => (cY x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 := (hq x).trans (e x hx)
    have t : (cY x i) ^ 2 ≤ ∑ j, (cY x j) ^ 2 := this
    linarith
  rw [Real.norm_eq_abs]
  have : |cY x i| ^ 2 ≤ s ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (cY x i)]
  exact (sq_le_sq₀ (abs_nonneg _) s0.le).1 this
theorem sOp_of (hP : ContinuousPolarCoordinates N) (hB : ExistsBumpAtSmallScale N) (hK : KugaLemmaForKernels N) (hL : LaplacianBumpL1Bound N) (hA : AbstractContraction) : SOp (N := N) := by
  intro δ _ _ w μ hμ c hc
  have := hμ
  obtain ⟨cY, pc, pp', pe, pb⟩ := hP
  have p : Pol cY := ⟨pc, pp', pe⟩
  obtain ⟨Cb, s₀, Cb0, s00, bump⟩ := hB μ hμ
  obtain ⟨C₄, C₄0, lapb⟩ := hL δ w μ hμ Cb Cb0.le
  obtain ⟨C₀, h0, hC₀⟩ := lipschitz_exists_fr_EE_ex_sub_one_le w
  obtain ⟨C₅, a5, h5⟩ := exists_kernel_bound_of_nonneg (N := N) (δ := δ) w
  have ex : ∀ r₀ : ℝ, 0 < r₀ → ∃ (r : ℝ) (ψ' : GC N → ℝ), r ≤ r₀ ∧ Fam μ ψ' cY r := fun r₀ h => by
    have r0 : 0 < min r₀ (min s₀ 1) := by positivity
    obtain ⟨ψ, a, b, c', d, e, -, -⟩ := bump _ r0 ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨_, ψ, min_le_left _ _, fam_of pb a b c' d e r0 ((min_le_right _ _).trans (min_le_right _ _))⟩
  set C := C₅ + 1 with hCdef
  have C0 : 0 < C := by positivity
  set y₂ := 64 * C₄ with hy₂
  have y0 : 0 < y₂ := by positivity
  obtain ⟨s, s0, ss, s1, n1, n2⟩ := nums h0 C0 y0 s00
  obtain ⟨φ, a, b, c', d, e, g1, g2⟩ := bump s s0 ss
  have fam : Fam μ φ cY s := fam_of pb a b c' d e s0 s1
  have hb : ∀ z, fr (mm w (fun x => (φ x : ℂ)) cY (δ := δ) z) ≤ φ z.1 * (C * s) := fun z =>
    (h5 φ s cY fam.nn fam.sup s1 z).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) s0.le) (fam.nn _))
  have hΦ : Ker w (pE w fun x => (φ x : ℂ)) := ker_pE fam.bk
  have chΦ : Chain w (pE w fun x => (φ x : ℂ)) := chain_pE fam.bk
  have m : ∫ x, (φ x : ℂ) ∂μ = 1 := by rw [integral_complex_ofReal, fam.one]; simp
  obtain ⟨h₀, k₀, d₀, e₀⟩ := (hK δ w).2.1 _ chΦ
  have hQ : Ker w (kernelLaplacian w (pE w fun x => (φ x : ℂ))) := by
    have := ((hK δ w).1 h₀ k₀ d₀).1
    rwa [show dK w 1 h₀ = kernelLaplacian w (pE w fun x => (φ x : ℂ)) from funext e₀] at this
  set γ := s ^ 2 / y₂ with hγ
  have γ0 : 0 < γ := by positivity
  obtain ⟨S, cS, hS₁, hS₂⟩ := S_kernel w μ hK fam.bk m p γ
  set bb := 2 * C * s with hbb
  have bb0 : 0 < bb := by positivity
  refine ⟨S, min (γ * c / 4) (min (γ ^ 2 / (16 * (81 * bb ^ 4))) (1 / 32)), by positivity, cS, hS₁, fun π R hR x hx => ?_⟩
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  set F := BumpSmoothing.opA π μ hΦ with hF
  set Qf := BumpSmoothing.opA π μ hQ with hQf
  have kF : ∀ y, F y = opF μ π (pE w fun x => (φ x : ℂ)) y := BumpSmoothing.opA_eq_opF π μ hΦ
  have kQ : ∀ y, Qf y = opF μ π (kernelLaplacian w (pE w fun x => (φ x : ℂ))) y := BumpSmoothing.opA_eq_opF π μ hQ
  obtain ⟨A, A1, A2, A3, A4⟩ := Aop (π := π) h0 hC₀ fam p hΦ
  have hRF : ∀ z ∈ CoK w π, R (F z) = F (R z) := fun z hz => by rw [kF, kF]; exact hR.comm _ hΦ z hz
  have hRQ : ∀ z ∈ CoK w π, R (Qf z) = Qf (R z) := fun z hz => by rw [kQ, kQ]; exact hR.comm _ hQ z hz
  have L := fun z => (hK δ w).2.2 μ hμ π _ hΦ z
  have hRQ2 : ∀ z ∈ CoK w π, R (Qf z) = F (z - R z) := fun z hz => by
    have yK : F z ∈ CoK w π := by rw [kF]; exact BumpSmoothing.opF_mem_CoK π μ hΦ z
    have ys : SmC π (F z) := by rw [kF]; exact (L z).1
    have r := hR.res (F z) yK ys
    have e1 : Lap w π (F z) = Qf z := by rw [kF, kQ]; exact (L z).2
    rw [e1, map_add, hRF z hz] at r
    rw [map_sub, ← r]; abel
  have hQb : ∀ z ∈ CoK w π, ‖Qf z‖ ≤ C₄ / s ^ 2 * ‖z‖ := fun z hz => by
    rw [kQ]
    refine (RingValuedConvolution.norm_opF_le μ π hQ z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact lapb s φ s0 s1 fam.bk fam.nn fam.one e g1 g2
  have key := hA (CH π δ) R (CoK w π) F A Qf (3 * (C₀ * s)) bb (C₄ / s ^ 2) γ (64 * (C₄ / s ^ 2)) hR.sa hR.nonneg hR.le_one (BumpSmoothing.isClosed_CoK w) hR.inv
    (fun z hz e => R_inj hR hz e) (fun z _ => by rw [kF]; exact BumpSmoothing.opF_mem_CoK π μ hΦ z) A1 (fun z _ => by rw [kQ]; exact BumpSmoothing.opF_mem_CoK π μ hQ z)
    hRF hRQ (fun u _ v _ => A2 u v) A3 A4
    (fun χ t₀ hχ ht h1 hs c' hc' => hD h0 hC₀ C0.le hb fam p ex hΦ hR hχ ht h1 hs hc') hQb hRQ2
    (by positivity) n1 bb0 (by positivity) γ0 (by positivity) le_rfl ?_ ?_ n2 x hx
  · obtain ⟨k1, k2, k3⟩ := key
    have hS := hS₂ π hΦ hQ
    refine ⟨by rw [hS]; exact k1, fun g hg hg' => ?_, fun e => by rw [hS]; exact k3 e⟩
    rw [hS]
    have := k2 c hc g hg hg'
    exact this
  · rw [hγ, hy₂]; field_simp; norm_num
  · rw [hγ, hy₂]; field_simp; norm_num
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
noncomputable section
namespace TwistedTraceFormula
theorem sOp : ∀ N, SOp (N := N) := fun N => ChainKernelAnalysis.sOp_of (ChainKernelAnalysis.continuousPolarCoordinates_holds N) (ChainKernelAnalysis.existsBumpAtSmallScale_holds N) (ChainKernelAnalysis.kugaK_holds N) (ChainKernelAnalysis.laplacianBumpL1Bound_holds N) ChainKernelAnalysis.abstractContraction_holds
end TwistedTraceFormula
end
end
section
namespace TwistedTraceFormula
theorem sPk : ∀ N, TwistedTraceFormula.SPk (N := N) := fun N => TwistedTraceFormula.sPk_of₁ (TwistedTraceFormula.sOp N)
end TwistedTraceFormula
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
theorem spec_of_twoB (hSP : ∀ N, SPk (N := N)) (hC4 : C4b) : TwistedTraceIdentityCMField :=
  specOf TwistedTraceFormula.EulerPoincareTestFunction.c1 absAsm measFac heckeBd C.truncatedIntegralHomotopyEstimate' C.truncatedIntegralAsymptConstant' C.truncationEqOneOnCompact_holds C.locLem' C.ct0 C.cmp C.divJ' eulerPoincare_homotopy kAlg l1Conv hSP gelfandInvariantHighestWeight_holds hC4
    C.deg2 C.exists_prof₂ (fun E _ _ n => ⟨UnitaryTraceFormula.geoAt0 E n, UnitaryTraceFormula.standardAlgebra_proper_and_finite E n⟩) UnitaryBaseChange.eulerPoincare_lefschetz_one
end TwistedTraceFormula
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
theorem twistedTraceIdentity_of_cochainTrace (hC4 : C4b) : TwistedTraceIdentityCMField := spec_of_twoB sPk hC4
end TwistedTraceFormula
end
end
section
namespace TwistedTraceFormula
theorem spec : TwistedTraceIdentityCMField := twistedTraceIdentity_of_cochainTrace c4b
end TwistedTraceFormula
end
