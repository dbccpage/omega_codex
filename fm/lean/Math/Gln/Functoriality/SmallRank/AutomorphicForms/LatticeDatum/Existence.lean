import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Defs
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SmoothedCuspFormsBounded
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA Cusp scA aI rationalToAdelicGL₄)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace MatrixAlgebraLatticeDatum
theorem locallyCompactGroup_archimedean : LG (A0 E n).ArchimedeanGLProduct := { toBorelSpace := ⟨rfl⟩ }
theorem adelicEquiv_scalar_two_zpow (k : ℤ) : eH E n ((scA (aI (Real.log 2)) : GA E (Fin (n + 1))) ^ k) =
    (fun _ => GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k, 1) := by
  refine Prod.ext (funext fun i => archCoordinates_scalar_two_zpow (A0 E n) 1 k i) ?_
  rw [adelicEquiv_snd, ContinuousMulEquiv.symm_apply_eq, map_one]
  have h : ((scA (aI (Real.log 2)) : GA E (Fin (n + 1)))).2 = 1 :=
    map_one (GeneralLinearGroup.scalar (Fin (n + 1)))
  show ((scA (aI (Real.log 2)) : GA E (Fin (n + 1)))).2 ^ k = 1
  rw [h, _root_.one_zpow]
theorem mem_G (x : GA E (Fin (n + 1))) : x ∈ Gam E (n + 1) (Real.log 2) ↔ ∃ (b : (StandardMatrixAlgebra E (n + 1))ˣ) (k : ℤ), eH E n x =
    (fun i => (A0 E n).gl i b * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k, rat b) := by
  have key : ∀ (b : (StandardMatrixAlgebra E (n + 1))ˣ) (k : ℤ), eH E n (rationalToAdelicGL₄ E _ b * scA (aI (Real.log 2)) ^ k) =
      (fun i => (A0 E n).gl i b * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k, rat b) := fun b k => by
    rw [map_mul, adelicEquiv_rational, adelicEquiv_scalar_two_zpow]
    exact Prod.ext rfl (mul_one _)
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 h
    exact ⟨p.1, p.2, key _ _⟩
  · rintro ⟨b, k, h⟩
    rw [← key] at h
    rw [(eH E n).injective h]
    exact Soft.mem_Gam.2 ⟨(_, k), rfl⟩
end MatrixAlgebraLatticeDatum
open MatrixAlgebraLatticeDatum
variable (E n) in
theorem nonempty_latticeDatum (hSoft : UnitaryBaseChange.Soft) (hT : SimpleTraceFormula.AdelicGroupProperties) (hM : SimpleTraceFormula.SmoothedCuspFormsBounded₂) : Nonempty (LatticeDatumChoices E n) := by
  have hS := hT E (n + 1)
  obtain ⟨-, -, lgF, -, -, -, -, -, -, -⟩ := hSoft E (StandardMatrixAlgebra E (n + 1)) (n + 1) (A0 E n) (Nat.succ_pos _)
  have lgH := locallyCompactGroup_archimedean (E := E) (n := n)
  have lgI := hS.lgI
  have hI := hS.uhI Measure.haar inferInstance
  have lgGF := hS.lgF
  let ν : Measure (SimpleTraceFormula.GF E (n + 1)) := Measure.haar
  have hν : IsTwoSidedHaarMeasure ν := hS.uhF ν inferInstance
  let μ0 : Measure (GA E (Fin (n + 1))) := Measure.haar
  obtain ⟨D, hD, -⟩ := Soft.fd_fin (Nat.succ_pos n) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos μ0
  exact ⟨{ hS := hS, secondHypothesis := hM, lgH := lgH, lgF := lgF,
           μG := (Measure.haar : Measure (ArchimedeanGL₄ E (n + 1))).map (eI (A0 E n) 1), μf := ν.map (e0 E (n + 1)).symm,
           hG := unimodularHaar_map _ _, hf := unimodularHaar_map (e0 E (n + 1)).symm ν, D := D, hD := hD }⟩
variable (d : LatticeDatumChoices E n) {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem setH (l : AlgebraicWeight₂ (A0 E n)) (S : Sym (A0 E n).ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (hA : GeneralLinearSymmetricSpaceData l.ξ S w) :
    TwistedSetting (A0 E n) d.g S w 1 fun i x => (l.ξ i x).trace where
  mem x := mem_G x
  s i := (A0_S i).symm
  th := by
    refine ⟨fun x => Prod.ext (funext fun i => ?_) (symm_adelicInvolution_snd x), (hA.K _).2 fun i => ?_, mul_one 1⟩
    · have h : S.θ (eI (A0 E n) 1 x.1) i = (star (eI (A0 E n) 1 x.1 i))⁻¹ := Units.ext (hA.θ _ i)
      show eI (A0 E n) 1 (thH E n x).1 i = (1 * S.θ (eI (A0 E n) 1 x.1) * 1⁻¹) i
      rw [one_mul, inv_one, mul_one, adelicInvolution_infinite, h]
    · simp
  K := hA.K
  θ := hA.θ
  ell := hA.ell
  cls i x y := by simp only [map_mul]; exact Matrix.trace_mul_comm _ _
  tr := hA.tr
theorem smooth_of_contDiff_chart (S : Sym (A0 E n).ArchimedeanGLProduct A' ι κ)
    (hL : ∃ L : ((A0 E n).I → Fin (n + 1) → Fin (n + 1) → ℂ) → A', ContDiff ℝ (⊤ : ℕ∞) L ∧
      ∀ x, S.r x = L fun i a b => (x i).val a b) : d.g.SmoothedCuspFormsBounded₃ S := by
  obtain ⟨L, hL, hr⟩ := hL
  intro a f hc ha hf φ hφ
  have sa : SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) => a (eI (A0 E n) 1 x) := by
    refine UnitaryBaseChange.SmoothedCuspFormBound.smooth_comp_archCoordinates (A0 E n) 1 hc fun x => ?_
    obtain ⟨F, hF, ev⟩ := ha x
    exact ⟨F ∘ L, hF.comp hL, ev.mono fun y hy => by rw [hy, hr]; rfl⟩
  have sf : IsLocallyConstantCompactSupport₂ fun x => f ((e0 E (n + 1)).symm x) :=
    ⟨hf.1.comp_continuous (e0 E (n + 1)).symm.continuous, hf.2.comp_homeomorph (e0 E (n + 1)).symm.toHomeomorph⟩
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  obtain ⟨C, hC⟩ := d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos _ _ sa sf φ hφ
  exact ⟨C, fun y => hC y⟩
abbrev LatticeDatumChoices.Zs (Pi : Cusp E (Fin (n + 1))) : Submodule ℂ d.g.π.E := LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (d.hD d.μ)) Pi.1
def LatticeDatumChoices.cor (Zs : Submodule ℂ d.g.π.E) (Pi : Cusp E (Fin (n + 1))) : Prop := Triv (Real.log 2) Pi ∧ Zs = d.Zs Pi
end UnitaryTraceFormula
