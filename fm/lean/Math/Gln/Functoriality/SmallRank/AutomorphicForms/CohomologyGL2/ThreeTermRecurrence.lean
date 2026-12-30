import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.SpectralComparison
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Defs
section
open Filter Topology
noncomputable section
namespace LocallySymmetricDeRham
namespace ThreeTermRecurrence
theorem key (c a b e f : ℝ) (hc : |c| ≤ 2) :
    (Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (e ^ 2 + f ^ 2)) ^ 2 ≤ a ^ 2 + b ^ 2 + (e ^ 2 + f ^ 2) - c * (a * e + b * f) ∧
    a ^ 2 + b ^ 2 + (e ^ 2 + f ^ 2) - c * (a * e + b * f) ≤ 2 * (a ^ 2 + b ^ 2 + (e ^ 2 + f ^ 2)) := by
  set p := Real.sqrt (a ^ 2 + b ^ 2)
  set r := Real.sqrt (e ^ 2 + f ^ 2)
  have hp : p ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr : r ^ 2 = e ^ 2 + f ^ 2 := Real.sq_sqrt (by positivity)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have cs : |a * e + b * f| ≤ p * r := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * f - b * e)])
  have h1 : |c * (a * e + b * f)| ≤ 2 * (p * r) := by
    rw [abs_mul]; exact mul_le_mul hc cs (abs_nonneg _) (by norm_num)
  have h2 := abs_le.1 h1
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (p - r)]
theorem eq_zero_of_recurrence_of_summable (c : ℝ) (w : ℤ → ℂ) (hc : |c| ≤ 2) (hw : ∀ n, (c : ℂ) * w n = w (n + 1) + w (n - 1))
    (hs : Summable (fun n : ℕ => ‖w n‖ ^ 2)) : ∀ n, w n = 0 := by
  set x : ℤ → ℝ := fun n => (w n).re
  set y : ℤ → ℝ := fun n => (w n).im
  have hN : ∀ n, ‖w n‖ ^ 2 = x n ^ 2 + y n ^ 2 := fun n => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hx : ∀ n, c * x n = x (n + 1) + x (n - 1) := fun n => by
    have := congrArg Complex.re (hw n); simpa [x] using this
  have hy : ∀ n, c * y n = y (n + 1) + y (n - 1) := fun n => by
    have := congrArg Complex.im (hw n); simpa [y] using this
  set Q : ℤ → ℝ := fun n => x (n + 1) ^ 2 + y (n + 1) ^ 2 + (x n ^ 2 + y n ^ 2) - c * (x (n + 1) * x n + y (n + 1) * y n)
  have hQ : ∀ n, Q (n + 1) = Q n := fun n => by
    have e1 := hx (n + 1); have e2 := hy (n + 1)
    simp only [add_sub_cancel_right] at e1 e2
    simp only [Q]
    linear_combination (x n - x (n + 1 + 1)) * e1 + (y n - y (n + 1 + 1)) * e2
  have hQc : ∀ n : ℕ, Q n = Q 0 := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, hQ, ih]
  have tN : Tendsto (fun n : ℕ => ‖w n‖ ^ 2) atTop (nhds 0) := hs.tendsto_atTop_zero
  have tQ : Tendsto (fun n : ℕ => Q n) atTop (nhds 0) := by
    have t2 : Tendsto (fun n : ℕ => 2 * (‖w ((n : ℤ) + 1)‖ ^ 2 + ‖w n‖ ^ 2)) atTop (nhds 0) := by
      have t1 : Tendsto (fun n : ℕ => ‖w ((n : ℤ) + 1)‖ ^ 2) atTop (nhds 0) := by
        refine (tN.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      simpa using (t1.add tN).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2 (fun n => ?_) (fun n => ?_)
    · have := (key c (x (n + 1)) (y (n + 1)) (x n) (y n) hc).1
      exact (sq_nonneg _).trans this
    · have := (key c (x (n + 1)) (y (n + 1)) (x n) (y n) hc).2
      simp only [hN]; exact this
  have hQ0 : Q 0 = 0 := by
    have : Tendsto (fun n : ℕ => Q n) atTop (nhds (Q 0)) := by
      simp only [hQc]; exact tendsto_const_nhds
    exact tendsto_nhds_unique this tQ
  have hQz : ∀ n : ℤ, Q n = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => exact hQ0
    | succ i ih => rw [hQ, ih]
    | pred i ih =>
      have e := hQ (-(i : ℤ) - 1)
      rw [sub_add_cancel] at e
      rw [← e]; exact ih
  have hNs : ∀ n : ℤ, ‖w (n + 1)‖ ^ 2 = ‖w n‖ ^ 2 := fun n => by
    have h := (key c (x (n + 1)) (y (n + 1)) (x n) (y n) hc).1
    have h3 : (Real.sqrt (x (n + 1) ^ 2 + y (n + 1) ^ 2) - Real.sqrt (x n ^ 2 + y n ^ 2)) ^ 2 ≤ 0 :=
      h.trans (le_of_eq (hQz n))
    have h4 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
    rw [hN, hN]
    exact (Real.sqrt_inj (by positivity) (by positivity)).1 (sub_eq_zero.1 h4)
  have hN0 : ∀ n : ℤ, ‖w n‖ ^ 2 = ‖w 0‖ ^ 2 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hNs, ih]
    | pred i ih =>
      have e := hNs (-(i : ℤ) - 1)
      rw [sub_add_cancel] at e
      rw [← e]; exact ih
  have hz : ‖w 0‖ ^ 2 = 0 := by
    have : Tendsto (fun n : ℕ => ‖w n‖ ^ 2) atTop (nhds (‖w 0‖ ^ 2)) := by
      simp only [hN0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique this tN
  intro n
  have := hN0 n
  rw [hz] at this
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
end ThreeTermRecurrence
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E]
abbrev GLTwoFiniteAdelic : Type := FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))
abbrev GiTwo : Type := (A0 E 1).ArchimedeanGLProduct
def projPGLTwo : GLTwoFiniteAdelic E →* PGa E := Matrix.ProjGenLinGroup.mk.comp (e0 E (1 + 1)).toMulEquiv.toMonoidHom
structure GLTwoHarmonicDatum [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] : Type 1 where
  d : UnitaryTraceFormula.LatticeDatumChoices E 1
  ι : Type
  κ : Type
  δ : Type
  [fι : Fintype ι]
  [oι : LinearOrder ι]
  [fκ : Fintype κ]
  [dκ : DecidableEq κ]
  [fδ : Fintype δ]
  [dδ : DecidableEq δ]
  [uδ : Unique δ]
  S : Sym (GiTwo E) (AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) ι κ
  w : S.CoefficientSystem δ
  w1 : ∀ x, w.W x = 1
  wt : ArchimedeanWeightProperties (fun _ _ => 0) S w
  K : ∀ k, k ∈ S.K ↔ ∀ i, (k i).valᴴ * (k i).val = 1
  r : ∀ x i, S.r x i = (x i).val
  top : S.g = ⊤
  lie : MatrixLieAlgebraData (I := AutomorphicRepresentationsGL.CP E) S
  pl : ι → AutomorphicRepresentationsGL.CP E
  plY : ∀ j i, i ≠ pl j → (S.Y j).1 i = 0
  plucker₂ : κ → AutomorphicRepresentationsGL.CP E
  plX : ∀ j i, i ≠ plucker₂ j → (S.X j).1 i = 0
  dim : Fintype.card ι = 4 * Fintype.card (AutomorphicRepresentationsGL.CP E)
  glTwoFiniteAdelicGroupProperty : HasCompactOpenSubgroupBasis (GLTwoFiniteAdelic E)
  glTwoSmoothness : d.g.SmoothedCuspFormsBounded₃ S
  M : Rp (GLTwoFiniteAdelic E)
  i : M.Y →ₗ[ℂ] (Finset ι × δ → d.g.π.E)
  I : Module.End ℂ M.Y
  harm : IsHarm d.g w 1 M i I
  glTwoCompatibility : UnitaryTraceFormula.IsSpectralComparison d.g M i d.cor
  z : CentralDirections S (Fintype.card (AutomorphicRepresentationsGL.CP E))
  zc : ∀ x, x ∈ z.CentralFlowSubgroup ↔ ∀ i, ∃ s : ℝ, 0 < s ∧ (x i).val = (s : ℂ) • 1
attribute [instance] GLTwoHarmonicDatum.fι GLTwoHarmonicDatum.oι GLTwoHarmonicDatum.fκ GLTwoHarmonicDatum.dκ GLTwoHarmonicDatum.fδ GLTwoHarmonicDatum.dδ GLTwoHarmonicDatum.uδ
def ExTwo : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∃ (_ : LG (GiTwo E)) (_ : LG (GLTwoFiniteAdelic E)), Nonempty (GLTwoHarmonicDatum E)
def GTwoEx : Prop := HarmonicModuleStatement → EulerPoincareProperties → SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → RankinSelbergTheory.ArchimedeanComponentProperty → RankinSelbergTheory.H2 → ExTwo
variable {E} [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
abbrev GLTwoHarmonicDatum.Γ (u : GLTwoHarmonicDatum E) : Subgroup (GiTwo E × GLTwoFiniteAdelic E) := latticeImage u.d.g
abbrev levelWithCentre (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E) := pullLev (projPGLTwo E) (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J))
abbrev compactLevel (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E) :=
  ArithmeticGroupCohomology.Level.triv ℂ ((prodGL J).comap (e0 E (1 + 1)).toMulEquiv.toMonoidHom)
abbrev KfTwo (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : Subgroup (GLTwoFiniteAdelic E) := (levelWithCentre fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)).K
structure GLTwoHarmonicDatum.IsCuspGL2 (u : GLTwoHarmonicDatum E) (C : Cusps u.S u.Γ (KfTwo E) 1) : Prop where
  dec : SmoothedCuspFormDecay u.d.g C
  par : ∀ x, x ∈ (C.par 0).P ↔ ∀ i, (x i).val 1 0 = 0
  dir : ∀ i, (C.par 0).A0.1 i = Matrix.diagonal ![1, -1]
  lp : ∀ Z, Z ∈ (C.par 0).lp ↔ ∀ i, Z i 1 0 = 0
  ht : ∃ c : ℝ, ∀ x : AutomorphicRepresentationsGL.GA E (Fin 2), C.b 0 (u.d.g.e x) =
    2 * TwistedTraceFormula.C.deg x (Submodule.span E {Pi.single 0 1}) - TwistedTraceFormula.C.deg x ⊤ - c
def AllTwo (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)], GLTwoHarmonicDatum E → Prop) : Prop :=
  UnitaryTraceFormula.AllK fun E _ _ => ∀ [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E), P E u
def CuspsExistGLTwo : Prop := TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllTwo fun E _ _ _ _ u => ∃ C, u.IsCuspGL2 C
def LevelAveragingGLTwo : Prop := Calc → AllTwo fun E _ _ _ _ u => ∀ J, IsLev J → OpenLev (compactLevel J) ∧ IsCompact ((compactLevel J).K : Set (GLTwoFiniteAdelic E)) ∧
  (compactLevel (E := E) J).K ≤ (levelWithCentre J).K ∧ (levelWithCentre (E := E) J).K ≤ KfTwo E ∧
  (∃ π : u.Γ →* PGq E, Quot u.Γ u.z (rationalToAdelicPGL E) (projPGLTwo E) π (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J))) ∧
  ∃ pr : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι →ₗ[ℂ] Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι, ∀ c, Form u.S u.Γ (compactLevel J) c →
    Form u.S u.Γ (levelWithCentre J) (pr c) ∧ u.z.Bas (pr c) ∧ dExt u.S (pr c) = pr (dExt u.S c) ∧ dCod u.S (pr c) = pr (dCod u.S c) ∧
    (∀ k, HasDegree₂ k c → HasDegree₂ k (pr c)) ∧ (HasCompactSupportMod u.Γ c → HasCompactSupportMod u.Γ (pr c)) ∧ (Form u.S u.Γ (levelWithCentre J) c → u.z.Bas c → pr c = c) ∧
    ∀ c', Form u.S u.Γ (compactLevel J) c' → HasCompactSupportMod u.Γ c ∨ HasCompactSupportMod u.Γ c' → formInnerProduct₂ u.d.g (pr c) c' = formInnerProduct₂ u.d.g c (pr c')
def heckeT (v : Pl E) : MonoidAlgebra ℂ (GLTwoFiniteAdelic E) :=
  ArithmeticGroupCohomology.dbl ℂ ((e0 E (1 + 1)).symm.toMulEquiv.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL v)) (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (UnitaryTraceFormula.tk v 2 1)
def TemperedL2EigenfunctionIsCuspidal : Prop := CuspsExistGLTwo → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllTwo fun E _ _ _ _ u => ∀ J, IsLev J → ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → ∀ s : ℝ,
  s ^ 2 ≤ 4 * SymplecticTransfer.qv v → ∀ f : GiTwo E × GLTwoFiniteAdelic E → ℂ, (fun x => f (u.d.g.e x)) ∈ SymplecticTransfer.C2 u.d.g.Γ ∅ u.d.g.μ u.d.g.D →
  (∀ y ∈ (levelWithCentre (E := E) J).K, ∀ x : GiTwo E × GLTwoFiniteAdelic E, f (x.1, x.2 * y) = f x) →
  (∀ x : GiTwo E × GLTwoFiniteAdelic E, ArithmeticGroupCohomology.transl ℂ (heckeT v) (fun y => f (x.1, y)) x.2 = s * f x) →
  SymplecticTransfer.Cuspidal u.d.g.Γ u.d.g.𝒩 fun x => f (u.d.g.e x)
def IsAlgebraicHeckeChar (χ : AutomorphicRepresentationsGL.Hecke E) : Prop := ∃ m m' : AutomorphicRepresentationsGL.CP E → ℤ,
  ∀ (i : AutomorphicRepresentationsGL.CP E) (z : ℂˣ), (χ.χ ((1, Pi.mulSingle i z), 1) : ℂ) = z.val ^ m i * star z.val ^ m' i
def UnrAt (χ : AutomorphicRepresentationsGL.Hecke E) (v : Pl E) : Prop := ∀ x : (Fv E v)ˣ, ‖x.val‖ = 1 → χ.loc v x = 1
def eisEv (χ : AutomorphicRepresentationsGL.Hecke E) (v : Pl E) : ℂ := χ.loc v (SymplecticTransfer.unif v) + SymplecticTransfer.qv v / χ.loc v (SymplecticTransfer.unif v)
def EisensteinAnnihilatorExactNearCusps : Prop := Calc → GeodesicActionProperties → RetractAcyclic → Res → AllTwo fun E _ _ _ _ u => ∀ C, u.IsCuspGL2 C → ∀ J, IsLev J → ∃ (n : ℕ) (χ : Fin n → AutomorphicRepresentationsGL.Hecke E),
  (∀ j, IsAlgebraicHeckeChar (χ j) ∧ ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → UnrAt (χ j) v) ∧ ∀ v : Fin n → Pl E, (∀ j, J (v j) = SymplecticTransfer.IntegralGLSubgroup (v j) (Fin 2)) →
  ∀ β, Form u.S u.Γ (levelWithCentre J) β → u.z.Bas β → HasCompactSupportMod u.Γ (dExt u.S β) → ∃ γ, Form u.S u.Γ (levelWithCentre J) γ ∧
    HasCompactSupportMod u.Γ (heckeAction₂ (List.ofFn fun j => heckeT (v j) - algebraMap ℂ _ (eisEv (χ j) (v j))).prod β - dExt u.S γ)
def DegreeRangeGLTwo : Prop := EulerPoincareProperties → Star → Calc → HarmonicCochainsSmoothDecaying₂ → AllTwo fun E _ _ _ _ u => ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h → ∀ y k, y ≠ 0 → HasDegree₂ k (h y) →
  u.z.Bas (h y) → Fintype.card (AutomorphicRepresentationsGL.CP E) ≤ k ∧ k ≤ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)
def WeightStatementGL2 : Prop := AllTwo fun E _ _ _ _ u => ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h → ∀ J, IsLev J → ∀ Zs Pi y, u.d.cor Zs Pi → y ≠ 0 →
  (∀ p, u.i y p ∈ Zs) → IsIsotypicVector (levelWithCentre J) u.M y → ModularityOverCMFields.W0 Pi
def Arch2 : Prop := EulerPoincareProperties → Calc → HarmonicCochainsSmoothDecaying₂ → AllTwo fun E _ _ _ _ u => ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h → ∀ Pi : Cusp E (Fin (1 + 1)),
  ModularityOverCMFields.W0 Pi → ∃ Zs y k, u.d.cor Zs Pi ∧ y ≠ 0 ∧ (∀ p, u.i y p ∈ Zs) ∧ HasDegree₂ k (h y) ∧ u.z.Bas (h y)
def NonEisensteinHarmonicEigenvector : Prop := DeRhamInputs₂ → PoincareLemmaSymmetricSpace → Cmp → RetractAcyclic → LevelAveragingGLTwo → TemperedL2EigenfunctionIsCuspidal → CuspsExistGLTwo → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllTwo fun E _ _ _ _ u => ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h →
  ∀ J, IsLev J → ∀ (X : Type) (t : X → MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (θ : X → ℂ) (τ : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (s : ℂ) (v : Pl E)
    (x₀ : X) (s₀ : ℝ) η k, (∀ x, t x ∈ (levelWithCentre J).hecke ∧ t x * τ - τ * t x ∈ (levelWithCentre J).ideal) → τ ∈ (levelWithCentre J).hecke → s ≠ 0 →
    J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → t x₀ - heckeT v ∈ (levelWithCentre J).ideal → θ x₀ = s₀ → s₀ ^ 2 ≤ 4 * SymplecticTransfer.qv v →
    (∀ β, Form u.S u.Γ (levelWithCentre J) β → u.z.Bas β → HasCompactSupportMod u.Γ (dExt u.S β) → ∃ γ, Form u.S u.Γ (levelWithCentre J) γ ∧
      HasCompactSupportMod u.Γ (heckeAction₂ τ β - dExt u.S γ)) →
    Form u.S u.Γ (levelWithCentre J) η → u.z.Bas η → HasDegree₂ k η → dExt u.S η = 0 → ¬ IsExactForm₂ u.S u.Γ (levelWithCentre J) η →
    (∀ x, IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ (t x) η - θ x • η)) → IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ τ η - s • η) →
    ∃ y, y ≠ 0 ∧ IsIsotypicVector (levelWithCentre J) u.M y ∧ HasDegree₂ k (h y) ∧ u.z.Bas (h y) ∧ ∀ x, u.M.π.asAlgebraHom (t x) y = θ x • y
section out
variable {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {T : Type} [CommRing T] [Algebra ℂ T] (a : (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).Act T)
def SphTwo (v : Pl E) (t : T) : Prop := J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧
  a.op t - ArithmeticGroupCohomology.dbl ℂ (localToAdelicPGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (UnitaryTraceFormula.tk v 2 1) ∈ (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).ideal
end out
def CuspFormOfCohomologyClass : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ J, IsLev J → ∀ (T : Type) [CommRing T] [Algebra ℂ T]
  (a : (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).Act T) (θ : T →ₐ[ℂ] ℂ) (k : ℕ) (x : ArithmeticGroupCohomology.coh a ℂ (rationalToAdelicPGL E) k), x ≠ 0 →
  (∀ t, t • x = algebraMap ℂ T (θ t) • x) → (∃ v t, ∃ s : ℝ, SphTwo a v t ∧ θ t = s ∧ s ^ 2 ≤ 4 * SymplecticTransfer.qv v) →
  (∀ χ, IsAlgebraicHeckeChar χ → (∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → UnrAt χ v) → ∃ v t, SphTwo a v t ∧ θ t ≠ eisEv χ v) →
  (Fintype.card (AutomorphicRepresentationsGL.CP E) ≤ k ∧ k ≤ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) ∧ ∃ Pi : Cusp E (Fin 2), ModularityOverCMFields.W0 Pi ∧ ∀ w, ∃ y : (Pi.loc w).Y,
    y ≠ 0 ∧ (∀ z ∈ J w, (Pi.loc w).π z y = y) ∧ ∀ t z, a.op t - MonoidAlgebra.mapDomain (localToAdelicPGL w) z ∈
      (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
def CuspFormToClass : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ J, IsLev J → ∀ (T : Type) [CommRing T] [Algebra ℂ T]
  (a : (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).Act T) (Pi : Cusp E (Fin 2)) (y : ∀ w, (Pi.loc w).Y), ModularityOverCMFields.W0 Pi →
  (∀ w, y w ≠ 0 ∧ ∀ z ∈ J w, (Pi.loc w).π z (y w) = y w) → ∃ (k : ℕ) (x : ArithmeticGroupCohomology.coh a ℂ (rationalToAdelicPGL E) k), x ≠ 0 ∧
    ∀ t w z (s : ℂ), a.op t - MonoidAlgebra.mapDomain (localToAdelicPGL w) z ∈ (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).ideal →
      (Pi.loc w).π.asAlgebraHom z (y w) = s • y w → t • x = algebraMap ℂ T s • x
def InTwo : Prop := DeRhamInputs₂ ∧ DeRhamIsomorphism₂ ∧ PoincareLemmaSymmetricSpace ∧ Res ∧ RetractAcyclic ∧ HarmonicCuspFormsInject₂ ∧ ExTwo ∧ Cmp ∧ CuspsExistGLTwo ∧ LevelAveragingGLTwo ∧ TemperedL2EigenfunctionIsCuspidal ∧ EisensteinAnnihilatorExactNearCusps ∧
  DegreeRangeGLTwo ∧ WeightStatementGL2 ∧ Arch2 ∧ NonEisensteinHarmonicEigenvector ∧ TwistedTraceFormula.C.DegreeInvariance ∧ TwistedTraceFormula.C.DegreeSupermodularNorthcott ∧ UnitaryTraceFormula.LocalInputs₃ ∧ UnitaryTraceFormula.HeckePreservesSpherical ∧ UnitaryTraceFormula.LocalTraceProperties ∧ FiniteLevelHarmonicStatement
def A2outOf : Prop := InTwo → CuspFormOfCohomologyClass
def CuspFormToClassOfInputs : Prop := InTwo → CuspFormToClass
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConstantTermHeckeRecurrence
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def cT {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] (φ : H → ℂ) {U : Subgroup H}
    (ν : Measure U) (F : Set U) (g : H) : ℂ := ∫ w in F, φ (w.1 * g) ∂ν
def localElementGL2 (v : Pl E) (y : GLv (Fin 2) v) : GLTwoFiniteAdelic E :=
  (e0 E (1 + 1)).symm.toMulEquiv.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL v) y
def aH (u : GLTwoHarmonicDatum E) (v : Pl E) : u.d.g.H := u.d.g.e.symm (1, localElementGL2 v (UnitaryTraceFormula.tk v 2 1)⁻¹)
def CentralAtPlacePoints (u : GLTwoHarmonicDatum E) (v : Pl E) : Set u.d.g.H :=
  {x | ∀ y, localElementGL2 v y * (u.d.g.e x).2 = (u.d.g.e x).2 * localElementGL2 v y}
def Ctx (u : GLTwoHarmonicDatum E) (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (v : Pl E) (s : ℝ)
    (f : GiTwo E × GLTwoFiniteAdelic E → ℂ) : Prop :=
  IsLev J ∧ J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧ s ^ 2 ≤ 4 * SymplecticTransfer.qv v ∧
  (fun x => f (u.d.g.e x)) ∈ SymplecticTransfer.C2 u.d.g.Γ ∅ u.d.g.μ u.d.g.D ∧
  (∀ y ∈ (levelWithCentre (E := E) J).K, ∀ x : GiTwo E × GLTwoFiniteAdelic E, f (x.1, x.2 * y) = f x) ∧
  (∀ x : GiTwo E × GLTwoFiniteAdelic E, ArithmeticGroupCohomology.transl ℂ (heckeT v) (fun y => f (x.1, y)) x.2 = s * f x)
end ConstantTermHeckeRecurrence
open ConstantTermHeckeRecurrence
def ThreeTermRecurrenceVanishing : Prop := ∀ (c : ℝ) (w : ℤ → ℂ), |c| ≤ 2 → (∀ n, (c : ℂ) * w n = w (n + 1) + w (n - 1)) →
  Summable (fun n : ℕ => ‖w n‖ ^ 2) → ∀ n, w n = 0
def ConstantTermContinuous : Prop := AllTwo fun E _ _ _ _ u => ∀ φ : u.d.g.H → ℂ, Continuous φ → ∀ U ∈ u.d.g.𝒩, ∀ ν F,
  SymplecticTransfer.IsQ u.d.g.Γ U ν F → Continuous (cT φ ν F)
def HeckeP : Prop := AllTwo fun E _ _ _ _ u => ∀ J v s f, Ctx u J v s f → ∀ U ∈ u.d.g.𝒩, ∀ ν F,
  SymplecticTransfer.IsQ u.d.g.Γ U ν F → ∀ x ∈ CentralAtPlacePoints u v, ∀ m : ℤ,
    (s : ℂ) * cT (fun x => f (u.d.g.e x)) ν F (aH u v ^ m * x) =
      (SymplecticTransfer.qv v : ℂ) * cT (fun x => f (u.d.g.e x)) ν F (aH u v ^ (m - 1) * x) +
        cT (fun x => f (u.d.g.e x)) ν F (aH u v ^ (m + 1) * x)
def CoverP : Prop := AllTwo fun E _ _ _ _ u => ∀ J v s f, Ctx u J v s f → ∀ U ∈ u.d.g.𝒩, ∀ ν F,
  SymplecticTransfer.IsQ u.d.g.Γ U ν F → ∀ g, ∃ x ∈ CentralAtPlacePoints u v, ∃ m : ℤ,
    cT (fun x => f (u.d.g.e x)) ν F g = cT (fun x => f (u.d.g.e x)) ν F (aH u v ^ m * x)
def ConstantTermSquareSummable : Prop := CuspsExistGLTwo → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllTwo fun E _ _ _ _ u => ∀ J v s f, Ctx u J v s f →
  ∀ U ∈ u.d.g.𝒩, ∀ ν F, SymplecticTransfer.IsQ u.d.g.Γ U ν F → ∀ x ∈ CentralAtPlacePoints u v, x ∈ closure {y | y ∈ CentralAtPlacePoints u v ∧
    Summable fun n : ℕ => (SymplecticTransfer.qv v ^ n)⁻¹ * ‖cT (fun x => f (u.d.g.e x)) ν F (aH u v ^ (n : ℤ) * y)‖ ^ 2}
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TemperedConstantTermVanishing
theorem rescale (r s A B C q : ℂ) (n : ℤ) (hr : r ≠ 0) (hq : r ^ 2 = q) (h : s * A = q * C + B) :
    s / r * ((r ^ n)⁻¹ * A) = (r ^ (n + 1))⁻¹ * B + (r ^ (n - 1))⁻¹ * C := by
  have hn : r ^ n ≠ 0 := zpow_ne_zero n hr
  rw [zpow_add₀ hr, zpow_sub₀ hr, zpow_one, ← hq] at *
  rw [← hq] at h
  field_simp
  linear_combination h
theorem vanish (hR : ThreeTermRecurrenceVanishing) (q s : ℝ) (hq : 0 < q) (hs : s ^ 2 ≤ 4 * q) (A : ℤ → ℂ)
    (hrec : ∀ m : ℤ, (s : ℂ) * A m = (q : ℂ) * A (m - 1) + A (m + 1))
    (hsum : Summable fun n : ℕ => (q ^ n)⁻¹ * ‖A n‖ ^ 2) : ∀ m, A m = 0 := by
  set r : ℂ := (Real.sqrt q : ℂ) with hrdef
  have hr : r ≠ 0 := by
    rw [hrdef]; exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hr2 : r ^ 2 = (q : ℂ) := by
    rw [hrdef]; exact_mod_cast Real.sq_sqrt hq.le
  have hc : |s / Real.sqrt q| ≤ 2 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hq), div_le_iff₀ (Real.sqrt_pos.2 hq)]
    have h1 := Real.abs_le_sqrt hs
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have key := hR (s / Real.sqrt q) (fun n => (r ^ n)⁻¹ * A n) hc (fun n => by
    push_cast
    exact TemperedConstantTermVanishing.rescale r s (A n) (A (n + 1)) (A (n - 1)) q n hr hr2 (hrec n)) (by
    refine hsum.congr fun n => ?_
    rw [norm_mul, norm_inv, mul_pow, zpow_natCast, norm_pow, hrdef, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg q), inv_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hq.le])
  intro m
  have := key m
  exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (zpow_ne_zero m hr))
theorem temperedL2EigenfunctionIsCuspidal_of (hR : ThreeTermRecurrenceVanishing) (hC : ConstantTermContinuous) (hH : HeckeP) (hCo : CoverP) (hS : ConstantTermSquareSummable) : TemperedL2EigenfunctionIsCuspidal := by
  intro hc2 d1 d2 E _ _ _ _ u J hJ v hv s hs f hf hinv hT
  have ctx : ConstantTermHeckeRecurrence.Ctx u J v s f := ⟨hJ, hv, hs, hf, hinv, hT⟩
  intro U hU ν F hq g
  show ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F g = 0
  obtain ⟨x, hx, m, he⟩ := hCo E u J v s f ctx U hU ν F hq g
  rw [he]
  have hq0 := SymplecticTransfer.residueCard_pos₃ v
  have good : ∀ y ∈ {y | y ∈ ConstantTermHeckeRecurrence.CentralAtPlacePoints u v ∧ Summable fun n : ℕ => (SymplecticTransfer.qv v ^ n)⁻¹ *
      ‖ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F (ConstantTermHeckeRecurrence.aH u v ^ (n : ℤ) * y)‖ ^ 2},
      ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F (ConstantTermHeckeRecurrence.aH u v ^ m * y) = 0 := by
    rintro y ⟨hy, hsy⟩
    refine vanish hR (SymplecticTransfer.qv v) s hq0 hs (fun k => ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F (ConstantTermHeckeRecurrence.aH u v ^ k * y))
      (fun k => hH E u J v s f ctx U hU ν F hq y hy k) hsy m
  have hcont : Continuous fun y => ConstantTermHeckeRecurrence.cT (fun x => f (u.d.g.e x)) ν F (ConstantTermHeckeRecurrence.aH u v ^ m * y) :=
    (hC E u _ hf.1 U hU ν F hq).comp (continuous_const.mul continuous_id)
  have hcl := (hS hc2 d1 d2 E u J v s f ctx U hU ν F hq x hx)
  exact (closure_minimal (fun y hy => (good y hy : _)) (isClosed_eq hcont continuous_const) hcl :)
end TemperedConstantTermVanishing
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConstantTermContinuity
theorem continuous_constantTerm₂ {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (Γ : Subgroup H)
    (φ : H → ℂ) (hφ : Continuous φ) (U : Subgroup H) (ν : Measure U) (F : Set U) (hq : SymplecticTransfer.IsQ Γ U ν F) :
    Continuous (ConstantTermHeckeRecurrence.cT φ ν F) := by
  obtain ⟨_, hF, h1, K, hK, hFK⟩ := hq
  have hfin : IsFiniteMeasure (ν.restrict F) := isFiniteMeasure_restrict.2 (by rw [h1]; simp)
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨L, hLc, hL⟩ := exists_compact_mem_nhds g0
  have hKL : IsCompact ((Subtype.val '' K) * L) := (hK.image continuous_subtype_val).mul hLc
  obtain ⟨M, hM⟩ := hKL.exists_bound_of_continuousOn hφ.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · exact Eventually.of_forall fun g =>
      (hφ.comp (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable
  · refine Filter.eventually_of_mem hL fun g hg => ?_
    filter_upwards [ae_restrict_mem₀ hF.nullMeasurableSet] with w hw
    exact hM _ (Set.mul_mem_mul ⟨w, hFK hw, rfl⟩ hg)
  · exact Eventually.of_forall fun w => (hφ.comp (continuous_const.mul continuous_id)).continuousAt
theorem constantTermContinuous_holds : ConstantTermContinuous := by
  intro E _ _ _ _ u φ hφ U hU ν F hq
  exact continuous_constantTerm₂ u.d.g.Γ φ hφ U ν F hq
end ConstantTermContinuity
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
namespace TemperedEigenfunctionCuspidal
theorem threeTermRecurrenceVanishing_holds : ThreeTermRecurrenceVanishing := fun c w hc hw hs => ThreeTermRecurrence.eq_zero_of_recurrence_of_summable c w hc hw hs
theorem temperedL2EigenfunctionIsCuspidal_of_rest (hH : HeckeP) (hCo : CoverP) (hS : ConstantTermSquareSummable) : TemperedL2EigenfunctionIsCuspidal :=
  TemperedConstantTermVanishing.temperedL2EigenfunctionIsCuspidal_of threeTermRecurrenceVanishing_holds ConstantTermContinuity.constantTermContinuous_holds hH hCo hS
end TemperedEigenfunctionCuspidal
end LocallySymmetricDeRham
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspidalClassReduction
def Core2S : Prop := DeRhamInputs₂ → PoincareLemmaSymmetricSpace → Cmp → RetractAcyclic → LevelAveragingGLTwo → TemperedL2EigenfunctionIsCuspidal → CuspsExistGLTwo → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllTwo fun E _ _ _ _ u =>
  IsStarShapedChart u.S → ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h →
  ∀ J, IsLev J → ∀ (X : Type) (t : X → MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (θ : X → ℂ) (τ : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (s : ℂ) (v : Pl E)
    (x₀ : X) (s₀ : ℝ) η k, (∀ x, t x ∈ (levelWithCentre J).hecke ∧ t x * τ - τ * t x ∈ (levelWithCentre J).ideal) → τ ∈ (levelWithCentre J).hecke → s ≠ 0 →
    J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → t x₀ - heckeT v ∈ (levelWithCentre J).ideal → θ x₀ = s₀ → s₀ ^ 2 ≤ 4 * SymplecticTransfer.qv v →
    (∀ β, Form u.S u.Γ (levelWithCentre J) β → u.z.Bas β → HasCompactSupportMod u.Γ (dExt u.S β) → ∃ γ, Form u.S u.Γ (levelWithCentre J) γ ∧
      HasCompactSupportMod u.Γ (heckeAction₂ τ β - dExt u.S γ)) →
    Form u.S u.Γ (levelWithCentre J) η → u.z.Bas η → HasDegree₂ k η → dExt u.S η = 0 → ¬ IsExactForm₂ u.S u.Γ (levelWithCentre J) η →
    (∀ x, IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ (t x) η - θ x • η)) → IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ τ η - s • η) →
    ∃ y, y ≠ 0 ∧ IsIsotypicVector (levelWithCentre J) u.M y ∧ HasDegree₂ k (h y) ∧ u.z.Bas (h y) ∧ ∀ x, u.M.π.asAlgebraHom (t x) y = θ x • y
def Red : Prop := DeRhamInputs₂ → PoincareLemmaSymmetricSpace → Cmp → RetractAcyclic → LevelAveragingGLTwo → AllTwo fun E _ _ _ _ u =>
  IsStarShapedChart u.S → ∀ J, IsLev J → ∀ (X : Type) (t : X → MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (θ : X → ℂ) (τ : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (s : ℂ)
    η k, (∀ x, t x ∈ (levelWithCentre J).hecke ∧ t x * τ - τ * t x ∈ (levelWithCentre J).ideal) → τ ∈ (levelWithCentre J).hecke → s ≠ 0 →
    (∀ β, Form u.S u.Γ (levelWithCentre J) β → u.z.Bas β → HasCompactSupportMod u.Γ (dExt u.S β) → ∃ γ, Form u.S u.Γ (levelWithCentre J) γ ∧
      HasCompactSupportMod u.Γ (heckeAction₂ τ β - dExt u.S γ)) →
    Form u.S u.Γ (levelWithCentre J) η → u.z.Bas η → HasDegree₂ k η → dExt u.S η = 0 → ¬ IsExactForm₂ u.S u.Γ (levelWithCentre J) η →
    (∀ x, IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ (t x) η - θ x • η)) → IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ τ η - s • η) →
    ∃ c c', Form u.S u.Γ (levelWithCentre J) c ∧ u.z.Bas c ∧ HasDegree₂ k c ∧ dExt u.S c = 0 ∧ HasCompactSupportMod u.Γ c ∧
      Form u.S u.Γ (compactLevel J) c' ∧ HasDegree₂ k c' ∧ HasCompactSupportMod u.Γ c' ∧ dCod u.S c' = 0 ∧ formInnerProduct₂ u.d.g c c' ≠ 0 ∧
      ∀ x, ∃ b, Form u.S u.Γ (levelWithCentre J) b ∧ HasCompactSupportMod u.Γ b ∧ heckeAction₂ (t x) c - θ x • c = dExt u.S b
structure IsPsi {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E)
    (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (k : ℕ) (ψ : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : Prop where
  l2 : ∀ P, MemLp (fun x => ψ (u.d.g.e x) P) 2 (u.d.g.μ.restrict u.d.g.D)
  eqv : IsEquivariantForm₃ u.S u.Γ (levelWithCentre J) ψ
  bas : u.z.Bas ψ
  deg : HasDegree₂ k ψ
  orth : ∀ b, Form u.S u.Γ (compactLevel J) b → HasCompactSupportMod u.Γ b → formInnerProduct₂ u.d.g ψ (dExt u.S b) = 0 ∧ formInnerProduct₂ u.d.g ψ (dCod u.S b) = 0
def Perp : Prop := DeRhamInputs₂ → LevelAveragingGLTwo → AllTwo fun E _ _ _ _ u =>
  ∀ J, IsLev J → ∀ (X : Type) (t : X → MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (θ : X → ℂ) k c c', (∀ x, t x ∈ (levelWithCentre J).hecke) →
    Form u.S u.Γ (levelWithCentre J) c → u.z.Bas c → HasDegree₂ k c → dExt u.S c = 0 → HasCompactSupportMod u.Γ c →
    Form u.S u.Γ (compactLevel J) c' → HasDegree₂ k c' → HasCompactSupportMod u.Γ c' → dCod u.S c' = 0 → formInnerProduct₂ u.d.g c c' ≠ 0 →
    (∀ x, ∃ b, Form u.S u.Γ (levelWithCentre J) b ∧ HasCompactSupportMod u.Γ b ∧ heckeAction₂ (t x) c - θ x • c = dExt u.S b) →
    ∃ ψ, IsPsi u J k ψ ∧ formInnerProduct₂ u.d.g ψ ψ ≠ 0 ∧
      ∀ x, formInnerProduct₂ u.d.g (heckeAction₂ (t x) ψ - θ x • ψ) (heckeAction₂ (t x) ψ - θ x • ψ) = 0
def Harm : Prop := DeRhamInputs₂ → LevelAveragingGLTwo → TemperedL2EigenfunctionIsCuspidal → CuspsExistGLTwo → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllTwo fun E _ _ _ _ u =>
  ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h → ∀ J, IsLev J → ∀ (X : Type) (t : X → MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (θ : X → ℂ) (v : Pl E)
    (x₀ : X) (s₀ : ℝ) k ψ, (∀ x, t x ∈ (levelWithCentre J).hecke) → J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → t x₀ - heckeT v ∈ (levelWithCentre J).ideal →
    θ x₀ = s₀ → s₀ ^ 2 ≤ 4 * SymplecticTransfer.qv v → IsPsi u J k ψ →
    (∀ x, formInnerProduct₂ u.d.g (heckeAction₂ (t x) ψ - θ x • ψ) (heckeAction₂ (t x) ψ - θ x • ψ) = 0) →
    ∃ y, IsIsotypicVector (levelWithCentre J) u.M y ∧ HasDegree₂ k (h y) ∧ u.z.Bas (h y) ∧ (∀ x, u.M.π.asAlgebraHom (t x) y = θ x • y) ∧
      formInnerProduct₂ u.d.g (h y - ψ) (h y - ψ) = 0
end CuspidalClassReduction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CodifferentialOrthogonal
def CompactEigenclassPairingStatement : Prop := DeRhamInputs₂ → LevelAveragingGLTwo → TemperedL2EigenfunctionIsCuspidal → CuspsExistGLTwo → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllTwo fun E _ _ _ _ u =>
  ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h → ∀ J, IsLev J → ∀ (X : Type) (t : X → MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (θ : X → ℂ) (v : Pl E)
    (x₀ : X) (s₀ : ℝ) k c c', (∀ x, t x ∈ (levelWithCentre J).hecke) → J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → t x₀ - heckeT v ∈ (levelWithCentre J).ideal →
    θ x₀ = s₀ → s₀ ^ 2 ≤ 4 * SymplecticTransfer.qv v →
    Form u.S u.Γ (levelWithCentre J) c → u.z.Bas c → HasDegree₂ k c → dExt u.S c = 0 → HasCompactSupportMod u.Γ c →
    Form u.S u.Γ (compactLevel J) c' → HasDegree₂ k c' → HasCompactSupportMod u.Γ c' → dCod u.S c' = 0 → formInnerProduct₂ u.d.g c c' ≠ 0 →
    (∀ x, ∃ b, Form u.S u.Γ (levelWithCentre J) b ∧ HasCompactSupportMod u.Γ b ∧ heckeAction₂ (t x) c - θ x • c = dExt u.S b) →
    ∃ y, y ≠ 0 ∧ IsIsotypicVector (levelWithCentre J) u.M y ∧ HasDegree₂ k (h y) ∧ u.z.Bas (h y) ∧ ∀ x, u.M.π.asAlgebraHom (t x) y = θ x • y
end CodifferentialOrthogonal
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ArchimedeanCentralAction
def ArchTriv : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ Pi : Cusp E (Fin (1 + 1)), ModularityOverCMFields.W0 Pi → Triv (Real.log 2) Pi
def CentralDirectionsActTrivially : Prop := AllTwo fun E _ _ _ _ u => ∀ Pi : Cusp E (Fin (1 + 1)), ModularityOverCMFields.W0 Pi →
  ∀ v ∈ u.d.Zs Pi, ∀ j t, u.d.g.π.ρ (u.d.g.j1 (u.S.ex (u.z.Z j) t)) v = v
def ArchCoch : Prop := EulerPoincareProperties → Calc → HarmonicCochainsSmoothDecaying₂ → AllTwo fun E _ _ _ _ u => ∀ Pi : Cusp E (Fin (1 + 1)), ModularityOverCMFields.W0 Pi →
  ∃ y k, y ≠ 0 ∧ (∀ p, u.i y p ∈ u.d.Zs Pi) ∧ (∀ P : Finset u.ι, P.card ≠ k → u.i y (P, default) = 0) ∧
    ∀ j P, ∑ Q, contr (u.z.z j) P Q • u.i y (Q, default) = 0
def ArchRep : Prop := AllTwo fun E _ _ _ _ u => ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h → ∀ y k,
  (∀ P : Finset u.ι, P.card ≠ k → u.i y (P, default) = 0) → (∀ j P, ∑ Q, contr (u.z.z j) P Q • u.i y (Q, default) = 0) →
  (∀ p j t, u.d.g.π.ρ (u.d.g.j1 (u.S.ex (u.z.Z j) t)) (u.i y p) = u.i y p) → HasDegree₂ k (h y) ∧ u.z.Bas (h y)
end ArchimedeanCentralAction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ArchimedeanCentralAction
theorem arch2_of_trivial_action_and_cochain (hT : ArchTriv) (hC : CentralDirectionsActTrivially) (hH : ArchCoch) (hR : ArchRep) : Arch2 := by
  intro e c r E _ _ _ _ u h hh Pi hw
  obtain ⟨y, k, hy, hZ, hd, hz⟩ := hH e c r E u Pi hw
  exact ⟨u.d.Zs Pi, y, k, ⟨hT E Pi hw, rfl⟩, hy, hZ,
    hR E u h hh y k hd hz fun p j t => hC E u Pi hw _ (hZ p) j t⟩
end ArchimedeanCentralAction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ArchimedeanCentralAction
section gen
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {g : Glob G Gf}
theorem reprUniq {v : g.π.E} {f f' : G × Gf → ℂ} (a : Repr g v f) (b : Repr g v f') : f = f' := by
  obtain ⟨φ, e, p⟩ := a
  obtain ⟨φ', e', p'⟩ := b
  have : φ = φ' := EisensteinContinuation.N.hilbertEmbedding_injective _ g.hD (e.trans e'.symm)
  funext x
  obtain ⟨z, rfl⟩ := g.e.surjective x
  rw [← p, ← p', this]
theorem reprZero : Repr g 0 (fun _ => 0) := ⟨0, map_zero _, fun _ => rfl⟩
theorem reprRho {v : g.π.E} {f : G × Gf → ℂ} (a : Repr g v f) (h : g.H) :
    Repr g (g.π.ρ h v) fun y => f (g.e (g.e.symm y * h)) := by
  obtain ⟨φ, rfl, p⟩ := a
  refine ⟨EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) h φ, (EisensteinContinuation.N.π0_j _ g.hD h φ).symm, fun x => ?_⟩
  show _ = f (g.e (g.e.symm (g.e x) * h))
  rw [g.e.symm_apply_apply, ← p]; rfl
theorem reprSum {J : Type} (s : Finset J) (b : J → ℂ) {v : J → g.π.E} {f : J → G × Gf → ℂ}
    (a : ∀ j, Repr g (v j) (f j)) : Repr g (∑ j ∈ s, b j • v j) fun y => ∑ j ∈ s, b j * f j y := by
  choose φ e p using a
  refine ⟨∑ j ∈ s, b j • φ j, ?_, fun x => ?_⟩
  · simp only [map_sum, map_smul, e]
  · simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, p, smul_eq_mul]
theorem e_mul_j1 (x : g.H) (z : G) : g.e (x * g.j1 z) = ((g.e x).1 * z, (g.e x).2) := by
  have : g.e (g.j1 z) = (z, 1) := g.e.apply_symm_apply (z, 1)
  rw [map_mul, this]; ext <;> simp
theorem reprVanish {v : g.π.E} {f : G × Gf → ℂ} (a : Repr g v f) (hv : v = 0) (x : G × Gf) : f x = 0 := by
  subst hv; exact congrFun (reprUniq a reprZero) x
end gen
theorem archTriv : ArchTriv := fun E _ _ Pi hw =>
  ⟨0, fun φ hφ t g => by
    rw [hw.2.2 φ hφ]
    simp [AutomorphicRepresentationsGL.Hecke.one], by simp⟩
theorem archRep : ArchRep := by
  intro E _ _ _ _ u h hh y k hd hz hc
  have rep := fun P => hh.rep y P
  refine ⟨fun x P hP => reprVanish (rep P) (hd P hP) x, fun j x => ⟨?_, fun t => ?_⟩⟩
  · funext P
    have a := reprSum Finset.univ (fun Q => contr (u.z.z j) P Q) (fun Q => rep Q)
    rw [hz j P] at a
    exact reprVanish a rfl x
  · funext P
    have a := reprRho (rep P) (u.d.g.j1 (u.S.ex (u.z.Z j) t))
    rw [hc (P, default) j t] at a
    have e := congrFun (reprUniq (rep P) a) (u.d.g.e (u.d.g.e.symm x))
    have q := e_mul_j1 (g := u.d.g) (u.d.g.e.symm x) (u.S.ex (u.z.Z j) t)
    rw [u.d.g.e.apply_symm_apply] at q
    rw [u.d.g.e.apply_symm_apply] at e
    rw [e, q]
end ArchimedeanCentralAction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AutomorphicRepresentationsGL (Cusp GA scA)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ArchimedeanCentralAction
theorem rhoJFix {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
    [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) (h : g.H)
    (φ : C2S g.Γ g.μ g.D g.𝒩) (e : ∀ x, φ.1 (x * h) = φ.1 x) :
    g.π.ρ h (EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ) = EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ := by
  exact (EisensteinContinuation.N.π0_j _ g.hD h φ).trans (congrArg _ (Subtype.ext (funext e)))
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem sw_scalar (i : (UnitaryTraceFormula.A0 E 1).I) (s : ℝ) (hs : s ≠ 0) :
    sw (UnitaryTraceFormula.A0 E 1) i (GeneralLinearGroup.scalar (Fin (1 + 1)) (Units.mk0 (s : ℂ) (by exact_mod_cast hs))) =
      GeneralLinearGroup.scalar (Fin (1 + 1)) (Units.mk0 (s : ℂ) (by exact_mod_cast hs)) := by
  unfold sw
  split_ifs
  · rfl
  · refine Units.ext (Matrix.ext fun a b => ?_)
    simp [cj, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
theorem jOneCen [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E) (x : GiTwo E)
    (hx : ∀ i, ∃ s : ℝ, 0 < s ∧ (x i).val = (s : ℂ) • 1) : ∃ z : AutomorphicRepresentationsGL.IdeleGroup₃ E, u.d.g.j1 x = scA z := by
  choose s hs hv using hx
  refine ⟨((fun _ => 1, fun w => Units.mk0 (s (ix (UnitaryTraceFormula.A0 E 1) w) : ℂ) (by exact_mod_cast (hs _).ne')), 1), ?_⟩
  show (UnitaryTraceFormula.eH E 1).symm (x, 1) = _
  rw [ContinuousMulEquiv.symm_apply_eq]
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [UnitaryTraceFormula.adelicEquiv_fst, archCoordinates_apply]
    show x i = 1 * sw (UnitaryTraceFormula.A0 E 1) i (GeneralLinearGroup.scalar (Fin (1 + 1))
      (Units.mk0 (s (ix (UnitaryTraceFormula.A0 E 1) (wI (UnitaryTraceFormula.A0 E 1) i)) : ℂ) (by exact_mod_cast (hs _).ne'))) * 1⁻¹
    simp only [archIndex_archPlace]
    rw [sw_scalar i (s i) (hs i).ne', one_mul, inv_one, mul_one]
    refine Units.ext ?_
    rw [hv i]
    ext a b
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  · show 1 = (UnitaryTraceFormula.e0 E (1 + 1)).symm (GeneralLinearGroup.scalar _ 1)
    simp
theorem scAComm (z : AutomorphicRepresentationsGL.IdeleGroup₃ E) (g : GA E (Fin (1 + 1))) : g * scA z = scA z * g := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    exact Units.ext (by
      simp [scA, Matrix.GeneralLinearGroup.scalar]
      exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq.symm)
theorem central_fixes_zs [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E) (Pi : Cusp E (Fin (1 + 1))) (hw : ModularityOverCMFields.W0 Pi) (h : u.d.g.H)
    (hh : ∃ z : AutomorphicRepresentationsGL.IdeleGroup₃ E, h = scA z) : ∀ v ∈ u.d.Zs Pi, u.d.g.π.ρ h v = v := by
  obtain ⟨z, rfl⟩ := hh
  intro v hv
  let T : Submodule ℂ u.d.g.π.E := LinearMap.ker ((u.d.g.π.ρ (scA z)).toLinearMap - LinearMap.id)
  have hT : ∀ w, w ∈ T ↔ u.d.g.π.ρ (scA z) w = w := fun w => by
    simp [T, sub_eq_zero]
  have cl : IsClosed (T : Set u.d.g.π.E) := by
    have : (T : Set u.d.g.π.E) = {w | u.d.g.π.ρ (scA z) w = w} := Set.ext hT
    rw [this]
    exact isClosed_eq (u.d.g.π.ρ (scA z)).continuous continuous_id
  refine (hT v).1 (Submodule.topologicalClosure_minimal (t := T) _ ?_ cl hv)
  rintro _ ⟨φ, hφ, rfl⟩
  refine (hT _).2 ?_
  refine rhoJFix u.d.g (scA z) φ fun g => ?_
  rw [scAComm, hw.2.2 φ.1 hφ]
  simp [AutomorphicRepresentationsGL.Hecke.one]
theorem archCent : CentralDirectionsActTrivially := by
  intro E _ _ _ _ u Pi hw v hv j t
  have hm : u.S.ex (u.z.Z j) t ∈ u.z.CentralFlowSubgroup := Subgroup.subset_closure ⟨j, t, rfl⟩
  exact central_fixes_zs u Pi hw _ (jOneCen u (u.S.ex (u.z.Z j) t) ((u.zc _).1 hm)) v hv
end ArchimedeanCentralAction
end LocallySymmetricDeRham
end
end
section
noncomputable section
namespace LocallySymmetricDeRham
theorem arch2_of_harmonic_cochain (hH : ArchimedeanCentralAction.ArchCoch) : Arch2 :=
  ArchimedeanCentralAction.arch2_of_trivial_action_and_cochain ArchimedeanCentralAction.archTriv ArchimedeanCentralAction.archCent hH ArchimedeanCentralAction.archRep
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspidalClassReduction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E)
def part (k : ℕ) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι :=
  fun x P => if P.card = k then c x P else 0
variable {u}
variable (hC : Calc) (L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E))
include hC
theorem form_lin {c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (s : ℂ) (hc : Form u.S u.Γ L c) (hc' : Form u.S u.Γ L c') :
    Form u.S u.Γ L (s • c + c') ∧ dExt u.S (s • c + c') = s • dExt u.S c + dExt u.S c' :=
  let h := (hC _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.Γ L).1 c c' s hc hc'
  ⟨h.1, h.2.1⟩
theorem form_one {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S u.Γ L c) :
    Form u.S u.Γ L (dExt u.S c) ∧ dExt u.S (dExt u.S c) = 0 ∧ (HasCompactSupportMod u.Γ c → HasCompactSupportMod u.Γ (dExt u.S c)) ∧
    (∀ k, HasDegree₂ k c → HasDegree₂ (k + 1) (dExt u.S c)) ∧ (∀ k, Form u.S u.Γ L (part u k c)) ∧
    (∀ t ∈ L.hecke, Form u.S u.Γ L (heckeAction₂ t c) ∧ dExt u.S (heckeAction₂ t c) = heckeAction₂ t (dExt u.S c) ∧
      (HasCompactSupportMod u.Γ c → HasCompactSupportMod u.Γ (heckeAction₂ t c))) ∧ (∀ t ∈ L.ideal, heckeAction₂ t c = 0) := by
  obtain ⟨h1, -, h3, -, h5, h6, h7, h8, h9, -⟩ := (hC _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.Γ L).2.1 c hc
  exact ⟨h1, h3, fun h => (h5 h).1, fun k hk => (h6 k hk).1, h7, fun t ht => ⟨(h8 t ht).1, (h8 t ht).2.1, (h8 t ht).2.2.2⟩, h9⟩
theorem form_sub {c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S u.Γ L c) (hc' : Form u.S u.Γ L c') :
    Form u.S u.Γ L (c - c') ∧ dExt u.S (c - c') = dExt u.S c - dExt u.S c' := by
  have h := form_lin hC L (-1) hc' hc
  have e : (-1 : ℂ) • c' + c = c - c' := by rw [neg_one_smul]; abel
  rw [e] at h
  refine ⟨h.1, ?_⟩; rw [h.2, neg_one_smul]; abel
theorem form_add {c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S u.Γ L c) (hc' : Form u.S u.Γ L c') :
    Form u.S u.Γ L (c + c') ∧ dExt u.S (c + c') = dExt u.S c + dExt u.S c' := by
  have h := form_lin hC L 1 hc hc'
  rw [one_smul, one_smul] at h; exact h
theorem form_smul {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (s : ℂ) (hc : Form u.S u.Γ L c) :
    Form u.S u.Γ L (s • c) ∧ dExt u.S (s • c) = s • dExt u.S c := by
  have h := form_lin hC L (s - 1) hc hc
  have e : (s - 1) • c + c = s • c := by rw [sub_smul, one_smul]; abel
  rw [e] at h; refine ⟨h.1, ?_⟩; rw [h.2, sub_smul, one_smul]; abel
theorem form_zero {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S u.Γ L c) :
    Form u.S u.Γ L 0 ∧ dExt u.S (0 : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) = 0 := by
  have h := form_sub hC L hc hc
  rw [sub_self, sub_self] at h; exact h
omit hC
theorem heckeAction_sub (a b : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :
    heckeAction₂ (a - b) c = heckeAction₂ a c - heckeAction₂ b c := by
  funext x; simp [heckeAction₂, map_sub]
theorem heckeAction_mul (a b : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :
    heckeAction₂ (a * b) c = heckeAction₂ a (heckeAction₂ b c) := by
  funext x; simp only [heckeAction₂, map_mul, Module.End.mul_apply]
theorem hecke_sub₂ (a : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :
    heckeAction₂ a (c - c') = heckeAction₂ a c - heckeAction₂ a c' := by
  funext x
  simp only [heckeAction₂, Pi.sub_apply]
  rw [show (fun y => c (x.1, y) - c' (x.1, y)) = (fun y => c (x.1, y)) - (fun y => c' (x.1, y)) from rfl, map_sub]
  rfl
theorem hecke_smul₂ (a : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (s : ℂ) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :
    heckeAction₂ a (s • c) = s • heckeAction₂ a c := by
  funext x
  simp only [heckeAction₂, Pi.smul_apply]
  rw [show (fun y => s • c (x.1, y)) = s • (fun y => c (x.1, y)) from rfl, map_smul]
  rfl
end CuspidalClassReduction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspidalClassReduction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}
theorem transl_comp (t : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (f : GLTwoFiniteAdelic E → Finset u.ι → ℂ) (A : Matrix (Finset u.ι) (Finset u.ι) ℂ)
    (P : Finset u.ι) (hf : ∀ y, (A *ᵥ f y) P = 0) (g : GLTwoFiniteAdelic E) : (A *ᵥ ArithmeticGroupCohomology.transl _ t f g) P = 0 := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, Pi.add_apply, Matrix.mulVec_add]; rw [ha, hb, add_zero]
  | single h s => rw [ArithmeticGroupCohomology.transl_single, Matrix.mulVec_smul, Pi.smul_apply, hf, smul_zero]
theorem heck_phiModuleDegree (t : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) {k : ℕ} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : HasDegree₂ k c) :
    HasDegree₂ k (heckeAction₂ t c) := by
  intro x P hP
  have := transl_comp (u := u) t (fun y => c (x.1, y)) 1 P (fun y => by rw [Matrix.one_mulVec]; exact hc _ P hP) x.2
  rwa [Matrix.one_mulVec] at this
theorem basic_hecke (t : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : u.z.Bas c) :
    u.z.Bas (heckeAction₂ t c) := by
  intro j x
  refine ⟨funext fun P => transl_comp (u := u) t (fun y => c (x.1, y)) _ P (fun y => by rw [(hc j (x.1, y)).1]; rfl) x.2, ?_⟩
  intro s
  exact congrArg (fun f => ArithmeticGroupCohomology.transl _ t f x.2) (funext fun y => (hc j (x.1, y)).2 s)
theorem part_phiModuleDegree (k : ℕ) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : HasDegree₂ k (part u k c) := by
  intro x P hP; simp [part, hP]
theorem part_self {k : ℕ} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : HasDegree₂ k c) : part u k c = c := by
  funext x P; unfold part; split_ifs with h
  · rfl
  · exact (hc x P h).symm
theorem part_other {k m : ℕ} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : HasDegree₂ k c) (h : k ≠ m) : part u m c = 0 := by
  funext x P; unfold part; split_ifs with h'
  · exact hc x P (by omega)
  · rfl
theorem part_cpt (k : ℕ) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : HasCompactSupportMod u.Γ c) : HasCompactSupportMod u.Γ (part u k c) := by
  obtain ⟨Q, hQ, h⟩ := hc
  refine ⟨Q, hQ, fun x hx => h x fun h0 => hx ?_⟩
  funext P; simp [part, h0]
theorem part_sub (k : ℕ) (c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : part u k (c - c') = part u k c - part u k c' := by
  funext x P; simp only [part, Pi.sub_apply]; split_ifs <;> simp
theorem part_sum (k : ℕ) (s : Finset ℕ) (f : ℕ → Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :
    part u k (∑ j ∈ s, f j) = ∑ j ∈ s, part u k (f j) := by
  funext x P; simp only [part, Finset.sum_apply]; split_ifs <;> simp
theorem decomp (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :
    c = ∑ j ∈ Finset.range (Fintype.card u.ι + 1), part u j c := by
  funext x P
  simp only [part, Finset.sum_apply]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ P)))]
end CuspidalClassReduction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspidalClassReduction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}
variable (hC : Calc) (L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E))
include hC
theorem dExt_finset_sum₂ {c₀ : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (h₀ : Form u.S u.Γ L c₀) (s : Finset ℕ)
    (f : ℕ → Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (hf : ∀ j ∈ s, Form u.S u.Γ L (f j)) :
    Form u.S u.Γ L (∑ j ∈ s, f j) ∧ dExt u.S (∑ j ∈ s, f j) = ∑ j ∈ s, dExt u.S (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using form_zero hC L h₀
  | insert a s ha ih =>
    have ih' := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h := form_add hC L (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨h.1, by rw [h.2, ih'.2]⟩
theorem part_d {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S u.Γ L c) (m : ℕ) :
    part u m (dExt u.S c) = ∑ j ∈ Finset.range (Fintype.card u.ι + 1), part u m (dExt u.S (part u j c)) := by
  have h := dExt_finset_sum₂ hC L hc (Finset.range (Fintype.card u.ι + 1)) (fun j => part u j c) (fun j _ => (form_one hC L hc).2.2.2.2.1 j)
  conv_lhs => rw [decomp c]
  rw [h.2, part_sum]
theorem part_d_succ {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S u.Γ L c) (k : ℕ) :
    part u (k + 1) (dExt u.S c) = dExt u.S (part u k c) := by
  rw [part_d hC L hc]
  have hj : ∀ j, part u (k + 1) (dExt u.S (part u j c)) = if j = k then dExt u.S (part u k c) else 0 := by
    intro j
    have hd := (form_one hC L ((form_one hC L hc).2.2.2.2.1 j)).2.2.2.1 j (part_phiModuleDegree j c)
    split_ifs with h
    · subst h; exact part_self hd
    · exact part_other hd (by omega)
  simp only [hj, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · have h0 : part u k c = 0 := by
      funext x P; simp only [part]; split_ifs with h'
      · exact absurd (h' ▸ Finset.card_le_univ P) (by omega)
      · rfl
    rw [h0, (form_zero hC L hc).2]
theorem part_d_zero {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S u.Γ L c) : part u 0 (dExt u.S c) = 0 := by
  rw [part_d hC L hc]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact part_other ((form_one hC L ((form_one hC L hc).2.2.2.2.1 j)).2.2.2.1 j (part_phiModuleDegree j c)) (by omega)
end CuspidalClassReduction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspidalClassReduction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}
theorem form_centre_invariance {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι}
    (hle : (compactLevel (E := E) J).K ≤ (levelWithCentre J).K) (hc : Form u.S u.Γ (levelWithCentre J) c) : Form u.S u.Γ (compactLevel J) c := by
  refine ⟨⟨hc.1.eqK, hc.1.inv, fun w x => ?_⟩, hc.2⟩
  have := hc.1.lev ⟨w.1, hle w.2⟩ x
  rw [this]; rfl
theorem bas_sub {f g : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (s : ℂ) (hf : u.z.Bas f) (hg : u.z.Bas g) :
    u.z.Bas (f - s • g) := by
  intro j x
  refine ⟨?_, fun t => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, (hf j x).1, (hg j x).1, smul_zero,
      sub_zero]
  · simp only [Pi.sub_apply, Pi.smul_apply, (hf j x).2 t, (hg j x).2 t]
theorem cpt_sub {f g : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (s : ℂ) (hf : HasCompactSupportMod u.Γ f) (hg : HasCompactSupportMod u.Γ g) :
    HasCompactSupportMod u.Γ (f - s • g) := by
  obtain ⟨Q, hQ, h⟩ := hf
  obtain ⟨Q', hQ', h'⟩ := hg
  refine ⟨Q ∪ Q', hQ.union hQ', fun x hx => ?_⟩
  by_cases h1 : f x = 0
  · have h2 : g x ≠ 0 := fun h2 => hx (by simp [h1, h2])
    obtain ⟨γ, hγ, q, hq, e⟩ := h' x h2
    exact ⟨γ, hγ, q, Or.inr hq, e⟩
  · obtain ⟨γ, hγ, q, hq, e⟩ := h x h1
    exact ⟨γ, hγ, q, Or.inl hq, e⟩
theorem heckeAction_zero (a : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) : heckeAction₂ a (0 : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) = 0 := by
  have := hecke_sub₂ a (0 : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) 0
  rwa [sub_self, sub_self] at this
theorem heckeAction_comm (hC : Calc) {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {a b : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)} (h : a * b - b * a ∈ L.ideal)
    {f : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hf : Form u.S u.Γ L f) : heckeAction₂ a (heckeAction₂ b f) = heckeAction₂ b (heckeAction₂ a f) := by
  have := (form_one hC L hf).2.2.2.2.2.2 _ h
  rw [heckeAction_sub, heckeAction_mul, heckeAction_mul] at this
  exact sub_eq_zero.1 this
end CuspidalClassReduction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspidalClassReduction
theorem red_holds : Red := by
  intro hIn0 hPoincareLemmaSymmetricSpace hCmp hAcy hAvg E _ _ _ _ u hst J hJ X t θ τ s η k htτ hτ hs hEis hη hb hdeg hcl hne hev hτs
  have hC : Calc := hIn0.2.2.1
  have hDual : Dual := hIn0.2.2.2.2.2.2.1
  obtain ⟨hopen, hcpt, hle, -, -, pr, hpr⟩ := hAvg hC E u J hJ
  have hfix : ∀ f, Form u.S u.Γ (levelWithCentre J) f → u.z.Bas f → pr f = f :=
    fun f hf hfb => (hpr f (form_centre_invariance hle hf)).2.2.2.2.2.2.1 hf hfb
  have h0c : HasCompactSupportMod u.Γ (dExt u.S η) := by rw [hcl]; exact ⟨∅, isCompact_empty, fun x hx => (hx rfl).elim⟩
  obtain ⟨γ, hγ, hγc⟩ := hEis η hη hb h0c
  obtain ⟨hτηF, hτηd, -⟩ := (form_one hC _ hη).2.2.2.2.2.1 τ hτ
  have haB : u.z.Bas (heckeAction₂ τ η) := basic_hecke τ hb
  have haD : HasDegree₂ k (heckeAction₂ τ η) := heck_phiModuleDegree τ hdeg
  have haC : dExt u.S (heckeAction₂ τ η) = 0 := by rw [hτηd, hcl, heckeAction_zero]
  obtain ⟨γ1, hγ1, hγ1e⟩ : ∃ γ1, Form u.S u.Γ (levelWithCentre J) γ1 ∧ part u k (dExt u.S γ) = dExt u.S γ1 := by
    cases k with
    | zero => exact ⟨0, (form_zero hC _ hγ).1, by rw [part_d_zero hC _ hγ, (form_zero hC _ hγ).2]⟩
    | succ k' => exact ⟨part u k' γ, (form_one hC _ hγ).2.2.2.2.1 k', part_d_succ hC _ hγ k'⟩
  have heS := form_sub hC _ hτηF (form_one hC _ hγ1).1
  have hed : dExt u.S (heckeAction₂ τ η - dExt u.S γ1) = 0 := by rw [heS.2, haC, (form_one hC _ hγ1).2.1, sub_zero]
  have hepart : heckeAction₂ τ η - dExt u.S γ1 = part u k (heckeAction₂ τ η - dExt u.S γ) := by rw [part_sub, part_self haD, hγ1e]
  have heC : HasCompactSupportMod u.Γ (heckeAction₂ τ η - dExt u.S γ1) := by rw [hepart]; exact part_cpt k hγc
  have heDeg : HasDegree₂ k (heckeAction₂ τ η - dExt u.S γ1) := by rw [hepart]; exact part_phiModuleDegree k _
  obtain ⟨hηF, hηB, hηd0, -, hηDeg, hηCp, -, -⟩ := hpr _ (form_centre_invariance hle heS.1)
  have hηd : dExt u.S (pr (heckeAction₂ τ η - dExt u.S γ1)) = 0 := by rw [hηd0, hed, map_zero]
  have hηC := hηCp heC
  have hηD := hηDeg k heDeg
  have hγ2F := (hpr γ1 (form_centre_invariance hle hγ1)).1
  have hηeq : pr (heckeAction₂ τ η - dExt u.S γ1) = heckeAction₂ τ η - dExt u.S (pr γ1) := by
    rw [map_sub, hfix _ hτηF haB, (hpr γ1 (form_centre_invariance hle hγ1)).2.2.1]
  obtain ⟨hcF, hcd0, hcCp⟩ := (form_one hC _ hηF).2.2.2.2.2.1 τ hτ
  have hcB := basic_hecke τ hηB
  have hcDeg := heck_phiModuleDegree τ hηD
  have hcd : dExt u.S (heckeAction₂ τ (pr (heckeAction₂ τ η - dExt u.S γ1))) = 0 := by rw [hcd0, hηd, heckeAction_zero]
  have hcC := hcCp hηC
  generalize hηdef : pr (heckeAction₂ τ η - dExt u.S γ1) = ηc at hηF hηB hηd hηC hηD hηeq hcF hcd0 hcB hcDeg hcd hcC
  have hcomm : ∀ x f, Form u.S u.Γ (levelWithCentre J) f → heckeAction₂ (t x) (heckeAction₂ τ f) = heckeAction₂ τ (heckeAction₂ (t x) f) :=
    fun x f hf => heckeAction_comm hC (htτ x).2 hf
  have hex : ∃ c', Form u.S u.Γ (compactLevel J) c' ∧ HasDegree₂ k c' ∧ HasCompactSupportMod u.Γ c' ∧ dCod u.S c' = 0 ∧
      formInnerProduct₂ u.d.g (heckeAction₂ τ ηc) c' ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨β, hβ, hβe⟩ := hDual hC hPoincareLemmaSymmetricSpace hCmp hAcy _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty hst u.d.g (compactLevel J) hopen hcpt _ k
      (form_centre_invariance hle hcF) hcDeg hcd hno
    obtain ⟨βs, hβs, hβse⟩ := hτs
    apply hne
    have hpβF := (hpr β hβ).1
    have hpβd : dExt u.S (pr β) = heckeAction₂ τ ηc := by rw [(hpr β hβ).2.2.1, hβe, hfix _ hcF hcB]
    obtain ⟨hτγ2F, hτγ2d, -⟩ := (form_one hC _ hγ2F).2.2.2.2.2.1 τ hτ
    obtain ⟨hτβsF, hτβsd, -⟩ := (form_one hC _ hβs).2.2.2.2.2.1 τ hτ
    have hA := form_add hC _ hpβF hτγ2F
    have hB := form_sub hC _ hA.1 hτβsF
    have hS := form_smul hC _ s hβs
    have hW := form_sub hC _ hB.1 hS.1
    have hdW : dExt u.S (pr β + heckeAction₂ τ (pr γ1) - heckeAction₂ τ βs - s • βs) = (s * s) • η := by
      rw [hW.2, hB.2, hA.2, hS.2, hpβd, hτγ2d, hτβsd, hβse, hηeq, hecke_sub₂, hecke_sub₂, hecke_smul₂]
      module
    have hF := form_smul hC _ (s⁻¹ * s⁻¹) hW.1
    refine ⟨(s⁻¹ * s⁻¹) • (pr β + heckeAction₂ τ (pr γ1) - heckeAction₂ τ βs - s • βs), hF.1, ?_⟩
    rw [hF.2, hdW, smul_smul, show s⁻¹ * s⁻¹ * (s * s) = 1 by field_simp, one_smul]
  have heig : ∀ x, ∃ b, Form u.S u.Γ (levelWithCentre J) b ∧ HasCompactSupportMod u.Γ b ∧
      heckeAction₂ (t x) (heckeAction₂ τ ηc) - θ x • heckeAction₂ τ ηc = dExt u.S b := by
    intro x
    obtain ⟨htx, htc⟩ := htτ x
    obtain ⟨β, hβ, hβe⟩ := hev x
    obtain ⟨hτβF, hτβd, -⟩ := (form_one hC _ hβ).2.2.2.2.2.1 τ hτ
    obtain ⟨htγF, htγd, -⟩ := (form_one hC _ hγ2F).2.2.2.2.2.1 (t x) htx
    obtain ⟨htηF, -, htηC⟩ := (form_one hC _ hηF).2.2.2.2.2.1 (t x) htx
    have hS1 := form_smul hC _ (θ x) hγ2F
    have hS2 := form_sub hC _ htγF hS1.1
    have hb1 := form_sub hC _ hτβF hS2.1
    have hdb1 : dExt u.S (heckeAction₂ τ β - (heckeAction₂ (t x) (pr γ1) - θ x • pr γ1)) = heckeAction₂ (t x) ηc - θ x • ηc := by
      rw [hb1.2, hS2.2, hS1.2, hτβd, htγd, hβe, hηeq, hecke_sub₂, hecke_sub₂, hecke_smul₂, hcomm x η hη]
      module
    obtain ⟨hb2F, hb2B, hb2d, -, -, -, -, -⟩ := hpr _ (form_centre_invariance hle hb1.1)
    have hDF := form_sub hC _ htηF (form_smul hC _ (θ x) hηF).1
    have hdb2 : dExt u.S (pr (heckeAction₂ τ β - (heckeAction₂ (t x) (pr γ1) - θ x • pr γ1))) = heckeAction₂ (t x) ηc - θ x • ηc := by
      rw [hb2d, hdb1, hfix _ hDF.1 (bas_sub _ (basic_hecke _ hηB) hηB)]
    obtain ⟨γ3, hγ3, hγ3c⟩ := hEis _ hb2F hb2B (by rw [hdb2]; exact cpt_sub _ (htηC hηC) hηC)
    obtain ⟨hτb2F, hτb2d, -⟩ := (form_one hC _ hb2F).2.2.2.2.2.1 τ hτ
    have hfin := form_sub hC _ hτb2F (form_one hC _ hγ3).1
    refine ⟨_, hfin.1, hγ3c, ?_⟩
    rw [hfin.2, (form_one hC _ hγ3).2.1, sub_zero, hτb2d, hdb2, hecke_sub₂, hecke_smul₂, hcomm x ηc hηF]
  obtain ⟨c', hc'⟩ := hex
  exact ⟨heckeAction₂ τ ηc, c', hcF, hcB, hcDeg, hcd, hcC, hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.1, hc'.2.2.2.2, heig⟩
end CuspidalClassReduction
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspidalClassReduction
theorem inner_neg_neg_self {G Gf ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Fintype ι]
    [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) (c : Frm G Gf ι) :
    formInnerProduct₂ g (-c) (-c) = formInnerProduct₂ g c c := by
  unfold formInnerProduct₂; simp

theorem nonEisensteinHarmonicEigenvector_of_red_of_ph : Red → CodifferentialOrthogonal.CompactEigenclassPairingStatement → NonEisensteinHarmonicEigenvector := by
  intro hRed hPH hIn0 hPoincareLemmaSymmetricSpace hCmp hAcy hAvg hCus hCusp hD1 hD2 E _ _ _ _ u h hh J hJ X t θ τ s v x₀ s₀ η k
    htτ hτ hs hJv htv hθ hs₀ hEis hη hb hdeg hcl hne hev hτs
  obtain ⟨c, c', hc, hcb, hcd, hcc, hcC, hc', hc'd, hc'C, hc'c, hcc', hcev⟩ :=
    hRed hIn0 hPoincareLemmaSymmetricSpace hCmp hAcy hAvg E u u.lie.star J hJ X t θ τ s η k htτ hτ hs hEis hη hb hdeg hcl hne hev hτs
  exact hPH hIn0 hAvg hCus hCusp hD1 hD2 E u h hh J hJ X t θ v x₀ s₀ k c c' (fun x => (htτ x).1) hJv htv hθ hs₀
    hc hcb hcd hcc hcC hc' hc'd hc'C hc'c hcc' hcev

end CuspidalClassReduction
theorem nonEisensteinHarmonicEigenvector_of_ph (hP : CodifferentialOrthogonal.CompactEigenclassPairingStatement) : NonEisensteinHarmonicEigenvector := CuspidalClassReduction.nonEisensteinHarmonicEigenvector_of_red_of_ph CuspidalClassReduction.red_holds hP
end LocallySymmetricDeRham
end
end
