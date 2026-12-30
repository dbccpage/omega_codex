import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.RestrictedProduct
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.SumInterchange
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.SplitPairRamification
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.DefiniteKappaSums
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.HarmonicIndexSign
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
section wg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
theorem hw0 : DefiniteUnitaryGroup.IsHighestWeightRep (0 : Fin N → ℤ) (1 : GL (Fin N) ℂ →* WeilDeligneTheory.Mat 1 ℂ) := by
  refine ⟨⟨0, fun _ _ => 1, fun g i j => ?_⟩, ⟨one_pos, fun V _ => ?_⟩, 1, one_ne_zero, fun b _ => ?_⟩
  · have e : i = j := Subsingleton.elim _ _
    subst e
    simp
  · by_cases h : V = ⊥
    · exact Or.inl h
    · right
      obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      refine eq_top_iff.2 fun x _ => ?_
      have hv0 : v 0 ≠ 0 := fun e => v0 (funext fun i => by rw [Subsingleton.elim i 0, e]; rfl)
      have : x = (x 0 / v 0) • v := funext fun i => by
        rw [Subsingleton.elim i 0]
        simp [hv0]
      rw [this]
      exact V.smul_mem _ hv
  · simp
def wg0 (A : Arc (E := E) 𝔅 N) : UnitaryTraceFormula.AlgebraicWeight₂ A where
  a := fun _ => 0
  anti := fun _ => antitone_const
  cj := fun _ _ => by simp
  d := fun _ => 1
  ξ := fun _ => 1
  hw := fun _ => hw0
theorem trivialWeight_character (A : Arc (E := E) 𝔅 N) : (wg0 A).χ = A.chi fun _ _ => 1 := by
  unfold UnitaryTraceFormula.AlgebraicWeight₂.χ
  congr 1
  funext i g
  show Matrix.trace (1 : WeilDeligneTheory.Mat 1 ℂ) = 1
  simp
theorem trivialWeight_weight (A : Arc (E := E) 𝔅 N) : UnitaryTraceFormula.wt (wg0 A) = 0 := rfl
end wg
section box
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
theorem box_eq_zero_of_cuspidal (h0 : UnitaryTraceFormula.LocalInputs₃) (hEu : UnitaryTraceFormula.OrbitalEulerProduct₂) (hT : UnitaryTraceFormula.TestFunctionTransfer) (hU : UnitaryLift.Unr E) (W : UnitaryTraceComparison.Half E) (μ : AutomorphicRepresentationsGL.Hecke E)
    (ha : 0 < a) (hb : 0 < b) (l : UnitaryTraceFormula.Wt E a) (l' : UnitaryTraceFormula.Wt E b) (τ : UnitaryTraceFormula.ProductTestFunction₅ E (a + b)) {w : Pl E} (hw : w ∈ W.W)
    (hc : CuspLoc (τ.f w)) : UnitaryTraceFormula.StableBoxProduct W μ l l' τ = 0 := by
  have e := (hT h0.2.2.1 E w a b μ).2.2.2.1 ha hb (τ.f w) (τ.cj w).1 hc
  unfold UnitaryTraceFormula.StableBoxProduct
  refine finsum_mem_eq_zero_of_forall_eq_zero fun p hp => ?_
  have z := UnitaryTraceFormula.TransferEulerRelation.finprod_mem_eq_zero (S := W.W) hw
    (f := fun w => UnitaryTraceFormula.SplitOrbitalIntegral (UnitaryTraceFormula.Pw w p.1) fun x => UnitaryTraceFormula.SplitOrbitalIntegral (UnitaryTraceFormula.Pw w p.2) fun y => UnitaryTraceFormula.leviTransfer μ (τ.f w) x y)
    (UnitaryTraceFormula.TransferEulerRelation.splitOrbitalIntegral_eq_zero fun x _ => UnitaryTraceFormula.TransferEulerRelation.splitOrbitalIntegral_eq_zero fun y _ => by rw [e]; rfl)
    (UnitaryTraceFormula.TransferEulerRelation.fin_of_ae (UnitaryTraceFormula.TransferEulerRelation.ae_F h0 hEu hT hU W μ w τ hp.1 hp.2))
  rw [z, mul_zero]
theorem endoscopicTerm_eq_zero_of_regular_of_cuspidal (h0 : UnitaryTraceFormula.LocalInputs₃) (hEu : UnitaryTraceFormula.OrbitalEulerProduct₂) (hT : UnitaryTraceFormula.TestFunctionTransfer) (hTr : UnitaryTraceFormula.Trans) (W : UnitaryTraceComparison.Half E) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : UnitaryTraceFormula.IsSplittingCharacter μ)
    (hB : UnitaryTraceFormula.Big E (a + b)) (ha : 0 < a) (hb : 0 < b) (l : UnitaryTraceFormula.Wt E (a + b)) (τ : UnitaryTraceFormula.ProductTestFunction₅ E (a + b))
    (hr : ∃ u ∈ W.W, UnitaryTraceFormula.SupportedOnRegularSemisimple (τ.f u)) (hc : ∃ w ∈ W.W, CuspLoc (τ.f w)) : UnitaryTraceFormula.EndoscopicKappaSum W a l τ = 0 := by
  obtain ⟨w, hw, hcw⟩ := hc
  rw [((hTr E W).2 a b μ hB hμ ha hb l τ hr)]
  simp [box_eq_zero_of_cuspidal h0 hEu hT hB.1 W μ ha hb _ _ τ hw hcw]
theorem cS0 : UnitaryTraceFormula.cS 4 0 2 = 6 := by decide
theorem cS4 : UnitaryTraceFormula.cS 4 4 2 = 6 := by decide
end box
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem unitaryGroup_locallyCompact {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
    {A : Arc (E := E) 𝔅 N} (q : UnitaryTraceFormula.HermitianMatrixFrame A) (hS : SimpleTraceFormula.Soft E N) (hA : SoftAt A) (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E N) :
    IsLocallyConstantCompactSupport₂ (fun g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 => UnitaryTraceFormula.fG W τ (q.e g.1)) := by
  have : LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := hA.2.2.2.1
  have : ∀ i : W.W, LG (GLv (Fin N) i.1) := fun i => SimpleTraceFormula.Soft.locallyCompactGroup_localGL i.1
  obtain ⟨S, hS'⟩ := UnitaryTraceFormula.FiniteRankTraceDecomposition.fin_W W τ.ae
  have l := (UnitaryTraceFormula.FiniteRankTraceDecomposition.ad q W hS hA).prodFun_locConstCompact S (fun k => (τ.cj k.1).1)
  exact UnitaryTraceFormula.FiniteRankTraceDecomposition.productTestFunction_comp_frame_eq q W hS hA τ S hS' ▸ l
theorem s_eq (u : UnitaryTwoTwo E) (h : Nonempty u.ι) : u.S.s = 1 := by
  rcases u.S.hs with e | e
  · exact e
  exfalso
  obtain ⟨i⟩ := h
  have d := (hasDerivAt_pi.1 (u.S.act_Y i)) i
  have ev : ∀ t, u.S.ex (u.S.Y i) t = u.S.ex (u.S.Y i) (-t) := fun t => by
    have := u.S.θY i t
    rw [u.set.θ, e] at this
    simpa using this
  simp only [Pi.single_eq_same] at d
  have d' : HasDerivAt (fun t => u.S.act (u.S.r (u.S.ex (u.S.Y i) t)) 0 i) 1 (-0) := by simpa using d
  have d2 := HasDerivAt.comp (0 : ℝ) d' (hasDerivAt_neg 0)
  have e3 : ((fun t => u.S.act (u.S.r (u.S.ex (u.S.Y i) t)) 0 i) ∘ Neg.neg) = fun t => u.S.act (u.S.r (u.S.ex (u.S.Y i) t)) 0 i :=
    funext fun t => by simp only [Function.comp, ← ev]
  rw [e3] at d2
  have := d.unique d2
  norm_num at this
theorem zero_of {u : UnitaryTwoTwo E} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i : M.Y →ₗ[ℂ] (Finset u.ι × Unit → u.g.π.E)}
    {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι} (r : HarmonicRepresentative (S := u.S) u.g i h) {y k} (hk : HasDegree₂ k (h y)) (p : Finset u.ι × Unit)
    (hp : p.1.card ≠ k) : i y p = 0 := by
  obtain ⟨φ, e, hφ⟩ := r.rep y p.1
  have : φ = 0 := Subtype.ext (funext fun x => (hφ x).trans (hk _ _ hp))
  rw [this, map_zero] at e
  exact e.symm
theorem sign_gen {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
    [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
    (g : Glob G Gf) {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (hθ : ∀ x, g.θ x = x) (hs : S.s = 1) (hI : w.I = 1) {M i I}
    (h : IsHarm g w (1 : G) M i I) (D : ℕ) (y : M.Y) (hD : ∀ p, p.1.card ≠ D → i y p = 0) : I y = ((-1 : ℂ) ^ D) • y := by
  obtain ⟨I₀, hI₀, hact⟩ := h.act
  apply h.inj
  funext p
  rw [hact y, HarmonicCochainDegreeSign.sθ_apply w hs hI]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_one, LinearMap.smul_apply,
    Module.End.one_apply, map_smul, Pi.smul_apply]
  by_cases e : p.1.card = D
  · rw [e]; congr 1
    exact HarmonicCochainDegreeSign.I0_eq g hθ hI₀ _
  · rw [hD p e]; simp
theorem sign_eq {u : UnitaryTwoTwo E} {M i I h} (H : u.HarmonicModuleData M i I h) (hne : Nonempty u.ι) (y k) (hk : HasDegree₂ k (h y)) :
    I y = (-1 : ℂ) ^ k • y :=
  sign_gen u.g (trivialCoefficients u.S) u.θ (s_eq u hne) rfl H.harm k y fun p hp => zero_of H.rep hk p hp
theorem sum_range_five_eq_two_mul_six_pow {I : Type} [Fintype I] (p : I → ℕ) (hp : ∀ i, p i = 2) (f : ℕ → ℂ) (hf1 : f 1 = 0) (hf2 : f 2 = 0) (hf3 : f 3 = 0)
    (c : ℂ) (h0 : f 0 = c) (h4 : f 4 = c) :
    ∑ a ∈ Finset.range 5, (∏ i, (UnitaryTraceFormula.cS 4 a (p i) : ℂ)) * f a = 2 * 6 ^ Fintype.card I * c := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp, hf1, hf2, hf3, h0, h4, cS0, cS4]
  simp
  ring
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
