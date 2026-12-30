import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
open NumberField Matrix Module Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU)
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
theorem degreeFunction_ext_apply {K V : Type} [Field K] [AddCommGroup V] [Module K V] {D D' : DegF K V} (h : ∀ W, D.deg W = D'.deg W) : D = D' := by
  have : D.deg = D'.deg := funext h
  cases D; cases D'; simp_all
def DegreeFlowBound (c : ℝ) (a : AdelicGeneralLinear E N → AdelicGeneralLinear E N) (c' : ℝ) : Prop := ∀ x (W : Submodule E (Fin N → E)), |deg (a x) W - deg x W| ≤ c' * finrank E W
section flow
variable {h2 : DegreeSupermodularNorthcott} {x y : AdelicGeneralLinear E N} {c : ℝ}
def Cl (x y : AdelicGeneralLinear E N) (c : ℝ) : Prop := ∀ W : Submodule E (Fin N → E), |deg y W - deg x W| ≤ c * finrank E W
theorem Cl.symm (h : Cl x y c) : Cl y x c := fun W => by rw [abs_sub_comm]; exact h W
theorem Cl.near (h : Cl x y c) : Near (adelicDegreeFunction h2 x) (adelicDegreeFunction h2 y) c (LinearEquiv.refl E _) := fun W => by
  have := abs_le.1 (h W)
  constructor
  · simp only [LinearEquiv.refl_toLinearMap, Submodule.map_id]
    show deg x W - _ ≤ deg y W
    linarith [this.2, this.1]
  · simp only [LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, Submodule.map_id]
    show deg y W - _ ≤ deg x W
    linarith [this.2]
theorem Cl.p (h : Cl x y c) (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ N) : |(adelicDegreeFunction h2 y).p k - (adelicDegreeFunction h2 x).p k| ≤ c * k :=
  ((hn3 E _ (adelicDegreeFunction h2 x) (adelicDegreeFunction h2 y)).2 c _ hc h.near).1 k (by simpa using hk)
theorem Cl.gap (h : Cl x y c) (hc : 0 ≤ c) {k : ℕ} (k1 : 1 ≤ k) (hk : k < N) : (adelicDegreeFunction h2 x).gap k - 4 * c * k ≤ (adelicDegreeFunction h2 y).gap k :=
  ((hn3 E _ (adelicDegreeFunction h2 x) (adelicDegreeFunction h2 y)).2 c _ hc h.near).2.1 k k1 (by simpa using hk)
theorem Cl.std (h : Cl x y c) (hc : 0 ≤ c) {k : ℕ} (k1 : 1 ≤ k) (hk : k < N) (hg : 6 * c * k < (adelicDegreeFunction h2 x).gap k)
    {W : Submodule E (Fin N → E)} (hW : finrank E W = k) (hd : deg x W = (adelicDegreeFunction h2 x).p k) : deg y W = (adelicDegreeFunction h2 y).p k :=
  near_stable hc h.near k1 (by simpa using hk) hg hW hd
theorem Cl.pol (h : Cl x y c) (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ N) : |pol h2 y k - pol h2 x k| ≤ 2 * c * N := by
  have a := abs_le.1 (h.p (h2 := h2) hc hk)
  have b := abs_le.1 (h ⊤)
  rw [finrank_top, finrank_fin_fun] at b
  by_cases hN : N = 0
  · subst hN
    have : k = 0 := by omega
    subst this
    simp [pol]
    simpa using (h.p (h2 := h2) hc (le_refl 0))
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have r0 : (k : ℝ) / N ≤ 1 := (div_le_one hN').2 hk'
  have r1 : 0 ≤ (k : ℝ) / N := by positivity
  unfold C.pol
  have e : (adelicDegreeFunction h2 y).p k - (k : ℝ) / N * deg y ⊤ - ((adelicDegreeFunction h2 x).p k - (k : ℝ) / N * deg x ⊤) =
      ((adelicDegreeFunction h2 y).p k - (adelicDegreeFunction h2 x).p k) - (k : ℝ) / N * (deg y ⊤ - deg x ⊤) := by ring
  rw [e, abs_le]
  have cn : c * k ≤ c * N := mul_le_mul_of_nonneg_left hk' hc
  have u1 : (k : ℝ) / N * (deg y ⊤ - deg x ⊤) ≤ c * N := by
    calc _ ≤ 1 * (c * N) := by
          have : deg y ⊤ - deg x ⊤ ≤ c * N := b.2
          by_cases hd : 0 ≤ deg y ⊤ - deg x ⊤
          · exact mul_le_mul r0 this hd zero_le_one
          · have : (k : ℝ) / N * (deg y ⊤ - deg x ⊤) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos r1 (le_of_not_ge hd)
            nlinarith [mul_nonneg hc hN'.le]
      _ = _ := one_mul _
  have u2 : -(c * N) ≤ (k : ℝ) / N * (deg y ⊤ - deg x ⊤) := by
    have : -(c * N) ≤ deg y ⊤ - deg x ⊤ := b.1
    by_cases hd : 0 ≤ deg y ⊤ - deg x ⊤
    · have := mul_nonneg r1 hd
      nlinarith [mul_nonneg hc hN'.le]
    · nlinarith [mul_nonneg hc hN'.le, le_of_not_ge hd]
  constructor <;> linarith [a.1, a.2]
theorem Cl.abs_halfPolygonVector_sub_le (h : Cl x y c) (hc : 0 ≤ c) (i : Fin (N / 2)) : |halfPolygonVector h2 y i - halfPolygonVector h2 x i| ≤ 4 * c * N := by
  have := i.2
  have a := abs_le.1 (h.pol (h2 := h2) hc (k := i + 1) (by omega))
  have b := abs_le.1 (h.pol (h2 := h2) hc (k := N - (i + 1)) (by omega))
  unfold C.halfPolygonVector
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]
end flow
theorem cl_flow {Y : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (h : ∀ (x : AdelicGeneralLinear E N) (w : AutomorphicRepresentationsGL.CP E) (W : Submodule E (Fin N → E)) (s : ℝ),
    |deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) W - deg x W| ≤ c * |s| * finrank E W) (x : AdelicGeneralLinear E N) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) :
    Cl x (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) (c * |s|) := fun W => h x w W s
end FundamentalDomainFolding
end C
end TwistedTraceFormula
