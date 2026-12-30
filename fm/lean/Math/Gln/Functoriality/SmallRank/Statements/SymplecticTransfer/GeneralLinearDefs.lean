import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalGlobalData
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeActionStatement
import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.Statement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F))
abbrev RR := (InfinitePlace F → ℝ) × ((v : S0) → Fv F v.1)
def toSemilocalRing : F →+* RR F S0 := (RingHom.pi fun w => re w).prod (RingHom.pi fun v => toV v.1)
def semilocalAbs (x : RR F S0) : ℝ := (∏ w, |x.1 w|) * ∏ v, ‖x.2 v‖
section gl
variable (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι]
abbrev AdelicGL := GL ι (RR F S0) × GL ι (Af F S0)
variable {F S0 ι}
def rationalToAdelicGL₃ (γ : GL ι F) : AdelicGL F S0 ι :=
  (GeneralLinearGroup.map (toSemilocalRing F S0) γ, GeneralLinearGroup.map (toFiniteAdelesAway F S0) γ)
def abDet (a : AdelicGL F S0 ι) : ℝ := semilocalAbs F S0 a.1.val.det * finiteAdelicAbs F S0 a.2.val.det
variable (F S0 ι)
def ΓL : Subgroup (AdelicGL F S0 ι) := Subgroup.closure (Set.range rationalToAdelicGL₃)
def adelicUnipotentRadicalGL (wt : ι → ℤ) : Subgroup (AdelicGL F S0 ι) :=
  Subgroup.closure {g | Rad wt g.1.val ∧ Rad wt g.2.val}
def G1 : Subgroup (AdelicGL F S0 ι) := Subgroup.closure {a | abDet a = 1}
instance : TopologicalSpace (G1 F S0 ι) := instTopologicalSpaceSubtype
def 𝒩L : Set (Subgroup (G1 F S0 ι)) := {U | ∃ c : ι, (∃ b, c < b) ∧
  U = (adelicUnipotentRadicalGL F S0 ι fun a => if a ≤ c then 1 else 0).subgroupOf _}
variable {F S0 ι}
def IsNormOneLift (l : GL ι (Af F S0)) (g : G1 F S0 ι) : Prop := g.1.2 = l ∧
  ∃ t : ℝ, 0 < t ∧ g.1.1.val = diagonal fun _ => ((fun _ => t), 1)
def EmbAt (v : Pf F S0) (g : GL ι (Fv F v.1)) (h : GL ι (Af F S0)) : Prop :=
  GeneralLinearGroup.map (finiteAdeleEval v) h = g ∧ ∀ v' ≠ v, GeneralLinearGroup.map (finiteAdeleEval v') h = 1
def localToFiniteAdelicGL₂ (v : Pf F S0) (g : GL ι (Fv F v.1)) : GL ι (Af F S0) := Classical.epsilon (EmbAt v g)
variable (F S0 ι)
structure GeneralLinearMeasureData where
  μ : Measure (G1 F S0 ι)
  haar : μ.IsHaarMeasure
  D : Set (G1 F S0 ι)
  fd : IsSubgroupFundamentalDomain ((ΓL F S0 ι).subgroupOf (G1 F S0 ι)) D μ
structure CuspFin where
  m : GeneralLinearMeasureData F S0 ι
  ρ : Submodule ℂ (G1 F S0 ι → ℂ)
  cusp : CuspRep ((ΓL F S0 ι).subgroupOf (G1 F S0 ι)) (𝒩L F S0 ι) m.μ m.D ρ
  Y : Type
  [addCommGroup₂ : AddCommGroup Y]
  [mod : Module ℂ Y]
  π : Representation ℂ (GL ι (Af F S0)) Y
  smooth : Smooth π
  irr : Irred π
  j : Y →ₗ[ℂ] (G1 F S0 ι → ℂ)
  j_mem : ∀ y, j y ∈ ρ
  j_ne : j ≠ 0
  j_eq : ∀ l g y, IsNormOneLift l g → j (π l y) = rt g (j y)
attribute [instance] CuspFin.addCommGroup₂ CuspFin.mod
variable {F S0 ι}
structure LocComp (ρ : CuspFin F S0 ι) (v : Pf F S0) where
  Y : Type
  [addCommGroup₂ : AddCommGroup Y]
  [mod : Module ℂ Y]
  π : Representation ℂ (GL ι (Fv F v.1)) Y
  smooth : Smooth π
  irr : Irred π
  j : Y →ₗ[ℂ] ρ.Y
  j_ne : j ≠ 0
  j_eq : ∀ g h y, EmbAt v g h → j (π g y) = ρ.π h (j y)
attribute [instance] LocComp.addCommGroup₂ LocComp.mod
def adelicHeightGL (a : AdelicGL F S0 ι) : ℝ :=
  (∏ w, max (matrixEntrySupNorm (a.1.val.map fun x => x.1 w)) (matrixEntrySupNorm ((a.1⁻¹).val.map fun x => x.1 w))) *
  (∏ v, max (matrixEntrySupNorm (a.1.val.map fun x => x.2 v)) (matrixEntrySupNorm ((a.1⁻¹).val.map fun x => x.2 v))) *
  ∏ᶠ v, max (matrixEntrySupNorm (a.2.val.map (finiteAdeleEval v))) (matrixEntrySupNorm ((a.2⁻¹).val.map (finiteAdeleEval v)))
def ModGrowth (f : AdelicGL F S0 ι → ℂ) : Prop := ∃ C A : ℝ, ∀ a, ‖f a‖ ≤ C * adelicHeightGL a ^ A
def Test (η : GL ι (RR F S0) → ℂ) : Prop := Continuous η ∧ HasCompactSupport η ∧
  (∃ (η₁ : (InfinitePlace F → ι → ι → ℝ) → ℂ) (η₂ : ((v : S0) → ι → ι → Fv F v.1) → ℂ),
    ContDiff ℝ (⊤ : ℕ∞) η₁ ∧
    ∀ g, η g = η₁ (fun w i j => (g.val i j).1 w) * η₂ (fun v i j => (g.val i j).2 v)) ∧
  ∃ J : Subgroup (GL ι (RR F S0)), (∀ j ∈ J, ∀ g, η (j * g) = η g) ∧
    (J : Set (GL ι (RR F S0))) ∈ nhdsWithin 1 {h | h.val.map Prod.fst = 1}
def IsArchimedeanDiagonal (t : ι → ℝ) (a : AdelicGL F S0 ι) : Prop := a.2 = 1 ∧
  a.1.val = diagonal fun i => ((fun _ => Real.exp (t i)), 1)
def conv (μ : Measure (GL ι (RR F S0))) (Ψ : AdelicGL F S0 ι → ℂ) (η : GL ι (RR F S0) → ℂ)
    (a : AdelicGL F S0 ι) : ℂ := ∫ h, Ψ (a * (h, 1)) * η h ∂μ
end gl
variable {F S0} {n : ℕ} {b0 : ℝ}
def NzMap {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (P : Submodule ℂ (H → ℂ))
    (I : Set (H → X)) (T : (H → ℂ) →ₗ[ℂ] (H → X)) : Prop :=
  (∀ ξ ∈ P, T ξ ∈ I) ∧ (∀ h, ∀ ξ ∈ P, T (rt h ξ) = rt h (T ξ)) ∧ ∃ ξ ∈ P, T ξ ≠ 0
def IndF (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i)) (z : Fin β.r → ℂ) :
    Set (FiniteAdelicGL₅ F S0 n → ⨂[ℂ] i, (ρ i).Y) :=
  Ind β (finiteAdelicAbs F S0) (fun l => PiTensorProduct.map fun i => (ρ i).π (l i)) z
def IndV (β : Blocks n) {ρ : ∀ i, CuspFin F S0 (β.B i)} {v : Pf F S0} (c : ∀ i, LocComp (ρ i) v)
    (z : Fin β.r → ℂ) : Set (GL (Fin n) (Fv F v.1) → ⨂[ℂ] i, (c i).Y) :=
  Ind β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (c i).π (l i)) z
def HasGlobalMapToInduced (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i))
    (z : Fin β.r → ℂ) : Prop := ∃ T, NzMap (φ.Pif ψ) (IndF β ρ z) T
def HasLocalMapToInduced (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i))
    (z : Fin β.r → ℂ) : Prop := ∀ v, ∃ (c : ∀ i, LocComp (ρ i) v)
    (T : (GL (Fin n) (Fv F v.1) → ℂ) →ₗ[ℂ] _), NzMap (φ.P ψ v) (IndV β c z) T ∧
  ((φ.fam v).Unr → (∃ W ∈ φ.P ψ v, (∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt k W = W) ∧ T W ≠ 0) ∧
    ∀ i, ∃ y : (c i).Y, y ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v.1 (β.B i), (c i).π k y = y) ∧
  ((∀ I ≤ Submodule.span ℂ (IndV β c z), IsRightInvariantSpace I → I = ⊥ ∨ I = Submodule.span ℂ (IndV β c z)) →
    ∀ x ∈ IndV β c z, ∃ W ∈ φ.P ψ v, T W = x)
def ExistsMapsToInduced (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) : Prop :=
  ∃ β ρ z, HasGlobalMapToInduced ψ φ β ρ z ∧ HasLocalMapToInduced ψ φ β ρ z
end SymplecticTransfer
