import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
section ring
variable {R : Type} [Ring R] [StarRing R]
def Phi (J : Subgroup Rˣ) (f : Rˣ → ℂ) (h g : Rˣ) : ℂ :=
  if e : ∃ j ∈ J, h = star j * j then f (e.choose * g * e.choose⁻¹) else 0
def Lev (J : Subgroup Rˣ) (f : Rˣ → ℂ) : Prop :=
  (∀ j ∈ J, star j ∈ J) ∧ ∀ u ∈ J, star u * u = 1 → ∀ g, star g * g = 1 → f (u * g * u⁻¹) = f g
def MatchingRealisedBy (J : Subgroup Rˣ) (f φ : Rˣ → ℂ) (γ d : Rˣ) : Prop := Commute d γ ∧
  ∀ h : Rˣ, star h = h → star γ * h * γ = h → star (h * d) * γ = h * d ∧
    ∀ x, φ (star x * (h * d) * x) = Phi J f (star x * h * x) (x⁻¹ * γ * x)
def UnitarySubgroupOfUnits (R : Type) [Ring R] [StarRing R] : Subgroup Rˣ where
  carrier := {g | star g * g = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, star_mul] at *
    rw [mul_assoc, ← mul_assoc (star a), ha, one_mul, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [star_inv, ← mul_inv_rev, eq_inv_of_mul_eq_one_left ha, mul_inv_cancel, inv_one]
end ring
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
instance : StarModule E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨fun a x => by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (map_mul (UnitaryLift.cA E).c _ x).trans (congrArg (· * _) ((UnitaryLift.cA E).ext a))⟩
variable (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
abbrev FiniteAdelicAlgebra : Type := AutomorphicRepresentationsGL.FiniteAdeles₄ E ⊗[E] 𝔅
scoped instance topologicalSpace_finAdelicAlgebra : TopologicalSpace (FiniteAdelicAlgebra E 𝔅) := moduleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) _
abbrev FiniteAdelicUnits₃ : Type := (FiniteAdelicAlgebra E 𝔅)ˣ
abbrev FiniteAdelicUnitaryGroup₃ : Type := UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅)
scoped instance (priority := high) : MeasurableSpace (FiniteAdelicUnits₃ E 𝔅) := borel _
scoped instance (priority := high) : MeasurableSpace (FiniteAdelicUnitaryGroup₃ E 𝔅) := borel _
variable {E 𝔅} in
def rat : 𝔅ˣ →* FiniteAdelicUnits₃ E 𝔅 :=
  Units.map (Algebra.TensorProduct.includeRight (R := E) (A := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (B := 𝔅)).toRingHom.toMonoidHom
variable {E}
structure Arc (N : ℕ) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  φ : I → (E →+* ℂ)
  bij : Function.Bijective fun i => InfinitePlace.mk (φ i)
  ψ : I → (𝔅 →+* Matrix (Fin N) (Fin N) ℂ)
  scal : ∀ i a, ψ i (algebraMap E 𝔅 a) = Matrix.scalar _ (φ i a)
  sg : I → Fin N → ℤˣ
  adj : ∀ i b, ψ i (star b) = Matrix.diagonal (fun a => ((sg i a : ℤ) : ℂ)) * (ψ i b)ᴴ *
    Matrix.diagonal fun a => ((sg i a : ℤ) : ℂ)
  central : Algebra.IsCentral E 𝔅
  simple : IsSimpleRing 𝔅
  dim : Module.finrank E 𝔅 = N ^ 2
attribute [instance] Arc.fin Arc.dec
variable {𝔅} {N : ℕ} (A : Arc (E := E) 𝔅 N)
def Arc.S (i : A.I) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun a => ((A.sg i a : ℤ) : ℂ)
def Arc.p (i : A.I) : ℕ := (Finset.univ.filter fun a => A.sg i a = 1).card
def Arc.Good (γ : 𝔅ˣ) : Prop := Irreducible (minpoly E γ.val) ∧ (minpoly E γ.val).natDegree = N ∧
  ∀ i, ∀ z : ℂ, (A.ψ i γ.val).charpoly.IsRoot z → ‖z‖ = 1
def Arc.Land : Prop := ∀ h : 𝔅ˣ, star h = h → (∃ x : FiniteAdelicUnits₃ E 𝔅, rat h = star x * x) →
  (∀ i, ∃ y : GL (Fin N) ℂ, A.S i * A.ψ i h.val = y.valᴴ * A.S i * y.val) → ∃ b : 𝔅ˣ, h = star b * b
def discreteQuotientIntegral {X : Type} [Group X] [MeasurableSpace X] (T : Subgroup X) (μ : Measure X) (F : X → ℂ) : ℂ :=
  ∫ x, F x ∂SimpleTraceFormula.qm T.subtype Measure.count μ
def rationalUnitaryInclusion : UnitarySubgroupOfUnits 𝔅 →* FiniteAdelicUnitaryGroup₃ E 𝔅 := ((rat (E := E)).comp (UnitarySubgroupOfUnits 𝔅).subtype).codRestrict _ fun g => by
  have h : star g.1 * g.1 = 1 := g.2
  have e : star (rat (E := E) g.1) = rat (star g.1) := Units.ext (by simp [rat])
  show star (rat g.1) * rat g.1 = 1
  rw [e, ← map_mul, h, map_one]
def Arc.UnitaryGeometricSum (μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)) (χ : E[X] → ℂ) (f : FiniteAdelicUnits₃ E 𝔅 → ℂ) : ℂ := ∑ᶠ q : ConjClasses (UnitarySubgroupOfUnits 𝔅),
  if A.Good q.out.1 then χ (minpoly E q.out.1.val) *
    discreteQuotientIntegral ((Subgroup.centralizer {q.out}).map rationalUnitaryInclusion) μ fun g => f (g⁻¹ * rationalUnitaryInclusion q.out * g).1 else 0
def twS (𝔅 : Type) [Ring 𝔅] [StarRing 𝔅] : Setoid 𝔅ˣ where
  r δ δ' := ∃ b : 𝔅ˣ, δ' = star b * δ * b
  iseqv := ⟨fun δ => ⟨1, by simp⟩, fun ⟨b, h⟩ => ⟨b⁻¹, by rw [h, star_inv]; group⟩,
    fun ⟨b, h⟩ ⟨c, h'⟩ => ⟨b * c, by rw [h', h, star_mul]; group⟩⟩
def twistedNorm₂ {R : Type} [Ring R] [StarRing R] (δ : Rˣ) : Rˣ := (star δ)⁻¹ * δ
def twC {R : Type} [Ring R] [StarRing R] (δ : Rˣ) : Subgroup Rˣ where
  carrier := {b | star b * δ * b = δ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, star_mul] at *
    calc _ = star b * (star a * δ * a) * b := by group
      _ = δ := by rw [ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha, star_inv]
    group
def Arc.TwistedGeometricSum (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (χ : E[X] → ℂ) (φ : FiniteAdelicUnits₃ E 𝔅 → ℂ) : ℂ := ∑ᶠ q : Quotient (twS 𝔅),
  if A.Good (twistedNorm₂ q.out) then χ (minpoly E (twistedNorm₂ q.out).val) *
    discreteQuotientIntegral ((twC q.out).map rat) μ fun x => φ (star x * rat q.out * x) else 0
def CountAt : Prop := Odd N → UnitaryLift.Unr E → A.Land → ∀ (μH : Measure (FiniteAdelicUnits₃ E 𝔅)) (μG : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)),
  μH.IsHaarMeasure → μH.IsMulRightInvariant → μG.IsHaarMeasure → μG.IsMulRightInvariant →
  ∀ (J : Subgroup (FiniteAdelicUnits₃ E 𝔅)) (f φ : FiniteAdelicUnits₃ E 𝔅 → ℂ) (χ : E[X] → ℂ), IsOpen (J : Set (FiniteAdelicUnits₃ E 𝔅)) →
  IsCompact (J : Set (FiniteAdelicUnits₃ E 𝔅)) → Lev J f → IsLocallyConstant (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => f g.1) →
  HasCompactSupport (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => f g.1) → IsLocallyConstant φ → HasCompactSupport φ →
  (∀ γ, A.Good γ → (∃ h : 𝔅ˣ, star h = h ∧ star γ * h * γ = h) → ∃ d, MatchingRealisedBy J f φ (rat γ) d) →
  (2 : ℂ) ^ (N * Fintype.card A.I - 1) * μH.real J * A.UnitaryGeometricSum μG χ f =
    (∏ i, (N.choose (A.p i) : ℂ)) * μG.real {g | g.1 ∈ J} * A.TwistedGeometricSum μH χ φ
def ForAllArchimedeanData (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (N : ℕ), Arc (E := E) 𝔅 N → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (N : ℕ) (A : Arc (E := E) 𝔅 N), 0 < N → P E 𝔅 N A
def Count : Prop := ForAllArchimedeanData fun _ _ _ _ _ _ _ _ _ _ _ A => CountAt A
def SoftAt : Prop := IsTopologicalRing (FiniteAdelicAlgebra E 𝔅) ∧ Continuous (star : FiniteAdelicAlgebra E 𝔅 → _) ∧ SimpleTraceFormula.LG (FiniteAdelicUnits₃ E 𝔅) ∧ SimpleTraceFormula.LG (FiniteAdelicUnitaryGroup₃ E 𝔅) ∧
  LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E 𝔅) ∧ LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₃ E 𝔅) ∧ Function.Injective (rat (E := E) (𝔅 := 𝔅)) ∧
  (∀ μ : Measure (FiniteAdelicUnits₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant → SimpleTraceFormula.IsTwoSidedHaarMeasure μ ∧ μ.map star = μ) ∧
  (∀ μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant → SimpleTraceFormula.IsTwoSidedHaarMeasure μ) ∧
  ∀ (Q : Set (FiniteAdelicAlgebra E 𝔅)) (c : ℝ), IsCompact Q →
    {b : 𝔅 | (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ Q ∧ ∀ i a a', ‖A.ψ i b a a'‖ ≤ c}.Finite
def Soft : Prop := ForAllArchimedeanData fun _ _ _ _ _ _ _ _ _ _ _ A => SoftAt A
def LandherrDivisionAlgebra : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] [FiniteDimensional E B] (N : ℕ) (A : Arc (E := E) B N), Odd N → UnitaryLift.Unr E →
  (∀ i a, A.sg i a = 1) → (∀ w : Pl E, AutomorphyLiftingStatement.conjPlace E w = w → Nonempty (DefiniteUnitaryGroup.Spl B N w)) → A.Land
def LandherrMatrixAlgebra : Prop := ForAllArchimedeanData fun E _ _ _ 𝔅 _ _ _ _ _ N A => UnitaryLift.Unr E →
  Nonempty (𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) → A.Land
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]

instance modTop : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E 𝔅) := ⟨rfl⟩
instance topRing : IsTopologicalRing (FiniteAdelicAlgebra E 𝔅) := IsModuleTopology.isTopologicalRing (AutomorphicRepresentationsGL.FiniteAdeles₄ E) _
instance continuousStar_finAdeles : ContinuousStar (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨DefiniteUnitaryGroup.cont_c (UnitaryLift.cA E)⟩

def homeomorphOfLinearEquiv {M : Type} [AddCommGroup M] [Module (AutomorphicRepresentationsGL.FiniteAdeles₄ E) M] [TopologicalSpace M]
    [IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) M] (φ : FiniteAdelicAlgebra E 𝔅 ≃ₗ[AutomorphicRepresentationsGL.FiniteAdeles₄ E] M) : FiniteAdelicAlgebra E 𝔅 ≃ₜ M :=
  haveI := IsModuleTopology.toContinuousAdd (AutomorphicRepresentationsGL.FiniteAdeles₄ E) M
  { toEquiv := φ.toEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap }

variable (E 𝔅) in
def co : FiniteAdelicAlgebra E 𝔅 ≃ₜ (Fin (Module.finrank E 𝔅) → AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
  homeomorphOfLinearEquiv ((Module.finBasis E 𝔅).baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).equivFun

instance locallyCompactSpace_finAdelicAlgebra : LocallyCompactSpace (FiniteAdelicAlgebra E 𝔅) := (co E 𝔅).isClosedEmbedding.locallyCompactSpace
instance secondCountable_finAdelicAlgebra : SecondCountableTopology (FiniteAdelicAlgebra E 𝔅) := (co E 𝔅).secondCountableTopology
instance t2Space_finAdelicAlgebra : T2Space (FiniteAdelicAlgebra E 𝔅) := (co E 𝔅).symm.t2Space

theorem cont_repr {ι : Type} (e : Module.Basis ι E 𝔅) (i : ι) :
    Continuous fun x : FiniteAdelicAlgebra E 𝔅 => (e.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).repr x i :=
  IsModuleTopology.continuous_of_linearMap ((e.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).coord i)

theorem cont_tmul (b : 𝔅) : Continuous fun a : AutomorphicRepresentationsGL.FiniteAdeles₄ E => a ⊗ₜ[E] b := by
  have : (fun a : AutomorphicRepresentationsGL.FiniteAdeles₄ E => a ⊗ₜ[E] b) = fun a => a • ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b) := by
    ext a; simp [TensorProduct.smul_tmul']
  rw [this]; fun_prop

theorem cont_tensor {M F : Type} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    [FunLike F (FiniteAdelicAlgebra E 𝔅) M] [AddMonoidHomClass F (FiniteAdelicAlgebra E 𝔅) M] (Φ : F)
    (h : ∀ b : 𝔅, Continuous fun a : AutomorphicRepresentationsGL.FiniteAdeles₄ E => Φ (a ⊗ₜ b)) : Continuous Φ := by
  let e := Module.finBasis E 𝔅
  have : (Φ : _ → M) = fun x => ∑ i, Φ ((e.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).repr x i ⊗ₜ e i) := by
    ext x
    conv_lhs => rw [← (e.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).sum_repr x]
    simp [map_sum, TensorProduct.smul_tmul']
  rw [this]
  exact continuous_finsetSum _ fun i _ => (h _).comp (cont_repr e i)

theorem cont_star : Continuous (star : FiniteAdelicAlgebra E 𝔅 → FiniteAdelicAlgebra E 𝔅) :=
  cont_tensor (starAddEquiv (R := FiniteAdelicAlgebra E 𝔅)) fun b => (cont_tmul (star b)).comp continuous_star

instance continuousStar_finAdelicAlgebra : ContinuousStar (FiniteAdelicAlgebra E 𝔅) := ⟨cont_star⟩

instance scOp : SecondCountableTopology (FiniteAdelicAlgebra E 𝔅)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
instance isTopologicalGroup_finAdelicUnits : IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅) := inferInstance
instance t2Space_finAdelicUnits : T2Space (FiniteAdelicUnits₃ E 𝔅) := Units.isEmbedding_embedProduct.t2Space
instance locallyCompactSpace_finAdelicUnits : LocallyCompactSpace (FiniteAdelicUnits₃ E 𝔅) :=
  Units.isClosedEmbedding_embedProduct.locallyCompactSpace
instance secondCountable_finAdelicUnits : SecondCountableTopology (FiniteAdelicUnits₃ E 𝔅) :=
  Units.isEmbedding_embedProduct.secondCountableTopology
instance bHF : BorelSpace (FiniteAdelicUnits₃ E 𝔅) := ⟨rfl⟩

theorem isClosed_unitarySubgroupOfUnits : IsClosed ((UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Subgroup (FiniteAdelicUnits₃ E 𝔅)) : Set (FiniteAdelicUnits₃ E 𝔅)) := by
  have e : ((UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Subgroup (FiniteAdelicUnits₃ E 𝔅)) : Set (FiniteAdelicUnits₃ E 𝔅)) = {g | star g.val * g.val = 1} := by
    ext g; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  rw [e]
  exact isClosed_eq ((cont_star.comp Units.continuous_val).mul Units.continuous_val) continuous_const

instance locallyCompactSpace_finAdelicUnitary : LocallyCompactSpace (FiniteAdelicUnitaryGroup₃ E 𝔅) := SymplecticTransfer.locallyCompactSpace_closed_subgroup isClosed_unitarySubgroupOfUnits
instance secondCountable_finAdelicUnitary : SecondCountableTopology (FiniteAdelicUnitaryGroup₃ E 𝔅) := inferInstance
instance t2Space_finAdelicUnitary : T2Space (FiniteAdelicUnitaryGroup₃ E 𝔅) := inferInstance
instance bGF : BorelSpace (FiniteAdelicUnitaryGroup₃ E 𝔅) := ⟨rfl⟩

theorem locallyCompactGroup_finiteAdelicUnits : SimpleTraceFormula.LG (FiniteAdelicUnits₃ E 𝔅) := {}
theorem locallyCompactGroup_finiteAdelicUnitaryGroup : SimpleTraceFormula.LG (FiniteAdelicUnitaryGroup₃ E 𝔅) := {}

instance nontrivialFiniteAdeles : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  obtain ⟨v⟩ : Nonempty (AutomorphyLiftingStatement.Pl E) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 E)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩⟩
  exact (DefiniteUnitaryGroup.ev v).toRingHom.domain_nontrivial

theorem rat_inj : Function.Injective (rat (E := E) (𝔅 := 𝔅)) := by
  intro a b h
  have := congrArg Units.val h
  exact Units.ext (Algebra.TensorProduct.includeRight_injective (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective this)

end Sf
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]

theorem smallN {U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E, (N : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * y ∈ U := by
  obtain ⟨I, hIo, hIU, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_open_addSubgroup_mul_closed U hU
  let O := (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).toAddSubgroup
  haveI : CompactSpace O := isCompact_iff_compactSpace.mp AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄
  let H := I.addSubgroupOf O
  have hH : IsOpen (H : Set O) := hIo.preimage continuous_subtype_val
  have := AddSubgroup.quotient_finite_of_isOpen H hH
  have := AddSubgroup.finiteIndex_of_finite_quotient (H := H)
  refine ⟨H.index, Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero, fun y hy => ?_⟩
  have := H.nsmul_index_mem ⟨y, hy⟩
  rw [AddSubgroup.mem_addSubgroupOf] at this
  simpa [nsmul_eq_mul] using hIU this

theorem star_cont_HF : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅) := by
  refine Units.continuous_iff.2 ⟨cont_star.comp Units.continuous_val, ?_⟩
  have e : (fun x : FiniteAdelicUnits₃ E 𝔅 => ((star x)⁻¹ : FiniteAdelicUnits₃ E 𝔅).val) = fun x => star ((x⁻¹ : FiniteAdelicUnits₃ E 𝔅).val) := by
    ext x; simp [Units.coe_star_inv]
  rw [e]; exact cont_star.comp Units.continuous_coe_inv

def phi : FiniteAdelicUnits₃ E 𝔅 ≃ₜ* FiniteAdelicUnits₃ E 𝔅 where
  toFun x := star x⁻¹
  invFun x := star x⁻¹
  left_inv x := by simp [star_inv]
  right_inv x := by simp [star_inv]
  map_mul' x y := by simp [mul_inv_rev, star_mul]
  continuous_toFun := star_cont_HF.comp continuous_inv
  continuous_invFun := star_cont_HF.comp continuous_inv

theorem unimodular_haar_finAdelicUnits (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (h1 : μ.IsHaarMeasure) (h2 : μ.IsMulRightInvariant) :
    SimpleTraceFormula.IsTwoSidedHaarMeasure μ ∧ μ.map star = μ := by
  have h3 : μ.IsInvInvariant := SymplecticTransfer.haar_inv_of_right μ
  refine ⟨{}, ?_⟩
  have e : μ.map star = μ.map phi := by
    have : (star : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅) = phi ∘ Inv.inv := by ext x; simp [phi]
    rw [this, ← Measure.map_map (map_continuous phi).measurable measurable_inv]
    rw [show μ.map Inv.inv = μ from Measure.IsInvInvariant.inv_eq_self]
  have := phi.isHaarMeasure_map μ
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : FiniteAdelicUnits₃ E 𝔅)
  have hs1 : star ⁻¹' K ∈ 𝓝 (1 : FiniteAdelicUnits₃ E 𝔅) :=
    star_cont_HF.continuousAt.preimage_mem_nhds (by simpa using hK1)
  rw [e]
  refine SymplecticTransfer.haar_unique _ μ (B := K ∩ star ⁻¹' K) ?_ (Measure.measure_pos_of_mem_nhds μ (Filter.inter_mem hK1 hs1)).ne'
    (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono Set.inter_subset_left))
  rw [← e, Measure.map_apply star_cont_HF.measurable (hK.isClosed.measurableSet.inter
    (hK.isClosed.measurableSet.preimage star_cont_HF.measurable))]
  congr 1; ext x; simp [and_comm]

theorem unimodular_haar_finAdelicUnitary (μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)) (h1 : μ.IsHaarMeasure) (h2 : μ.IsMulRightInvariant) : SimpleTraceFormula.IsTwoSidedHaarMeasure μ :=
  { toIsInvInvariant := SymplecticTransfer.haar_inv_of_right μ }

end Sf
end UnitaryBaseChange
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
open SimpleTraceFormula
theorem fs {Q D : Type} [Nonempty D] (r : Setoid D) (F : D → ℂ) (a : Q → ℂ) (R : Q → D → Prop) (m : ℕ) (hm : 0 < m)
    (h0 : ∀ q, a q ≠ 0 → ∃ p, R q p) (h1 : ∀ q p, R q p → a q = F p) (h2 : ∀ q p p', R q p → (R q p' ↔ r p p'))
    (h3 : ∀ p, F p ≠ 0 → {q | R q p}.ncard = m) : ∑ᶠ q, a q = m * ∑ᶠ c : Quotient r, F c.out := by
  have fin : ∀ p, F p ≠ 0 → {q | R q p}.Finite := fun p h => Set.finite_of_ncard_pos (h3 p h ▸ hm)
  have ho : ∀ q p, R q p → R q (Quotient.mk r p).out := fun q p h => (h2 q p _ h).2 (r.symm (Quotient.mk_out p))
  by_cases hf : (Function.support fun c : Quotient r => F c.out).Finite
  · have e : Function.support a = ⋃ c ∈ Function.support fun c : Quotient r => F c.out, {q | R q c.out} := by
      ext q
      simp only [Set.mem_iUnion, Function.mem_support, Set.mem_ofPred_eq]
      refine ⟨fun h => ?_, fun ⟨c, h, h'⟩ => h1 _ _ h' ▸ h⟩
      obtain ⟨p, hp⟩ := h0 q h
      exact ⟨_, h1 _ _ (ho q p hp) ▸ h, ho q p hp⟩
    rw [← finsum_mem_support, e, finsum_mem_biUnion ?_ hf fun c hc => fin _ hc, mul_finsum' _ _ hf,
      ← finsum_mem_support fun c : Quotient r => (m : ℂ) * F c.out]
    · refine finsum_mem_congr (by ext c; simp [hm.ne']) fun c hc => ?_
      have hc : F c.out ≠ 0 := right_ne_zero_of_mul hc
      rw [finsum_mem_congr (s := {q | R q c.out}) rfl fun q hq => h1 q _ hq, ← h3 _ hc, finsum_mem_eq_finite_toFinset_sum _ (fin _ hc),
        Set.ncard_eq_toFinset_card _ (fin _ hc)]
      simp
    · intro c _ c' _ hc
      refine Set.disjoint_left.2 fun q h h' => hc ?_
      rw [← c.out_eq, ← c'.out_eq]
      exact Quotient.sound ((h2 _ _ _ h).1 h')
  · rw [finsum_of_infinite_support hf, mul_zero]
    refine finsum_of_infinite_support fun h => hf ?_
    choose! π hπ using h0
    refine (h.image fun q => Quotient.mk r (π q)).subset fun c hc => ?_
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero (s := {q | R q c.out}) (by rw [h3 _ hc]; exact hm.ne')
    have : a q ≠ 0 := h1 _ _ hq ▸ hc
    exact ⟨q, this, (Quotient.sound ((h2 _ _ _ (hπ q this)).1 hq)).trans c.out_eq⟩
theorem ncard_eq {W α β : Type} (s : Set W) (f : W → α) (g : W → β) (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (f '' s).ncard = (g '' s).ncard := by
  refine Set.ncard_congr (fun x hx => g hx.choose) (fun x hx => ⟨_, hx.choose_spec.1, rfl⟩) (fun x y hx hy e => ?_)
    fun y ⟨a, ha, e⟩ => ⟨f a, ⟨a, ha, rfl⟩, ?_⟩
  · rw [← hx.choose_spec.2, ← hy.choose_spec.2]; exact (h _ hx.choose_spec.1 _ hy.choose_spec.1).2 e
  · have hx : f a ∈ f '' s := ⟨a, ha, rfl⟩
    exact ((h _ hx.choose_spec.1 _ ha).1 hx.choose_spec.2).trans e
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
def MeetsCompactsFinitely (T : Subgroup H) : Prop := ∀ Q : Set H, IsCompact Q → (Q ∩ T).Finite
variable {T T' : Subgroup H} {μ : Measure H} [IsTwoSidedHaarMeasure μ]
theorem MeetsCompactsFinitely.disc (h : MeetsCompactsFinitely T) : DiscreteTopology T := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have f : ((↑) ⁻¹' K : Set T).Finite := ((h K hK).preimage Subtype.val_injective.injOn).subset fun t ht => ⟨ht, t.2⟩
  refine discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _ ?_ f)
  exact continuous_subtype_val.continuousAt.preimage_mem_nhds hK1
theorem uh_count_of_discreteTopology (X : Type) [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] [DiscreteTopology X] :
    IsTwoSidedHaarMeasure (Measure.count : Measure X) := by
  have : (Measure.count : Measure X).IsHaarMeasure :=
    { lt_top_of_isCompact := fun K hK => Measure.count_apply_lt_top.2 hK.finite_of_discrete
      open_pos := fun U _ hU => Measure.count_ne_zero hU }
  exact IsTwoSidedHaarMeasure.of_right _
theorem bru_count_iff_tsum_eq_one {a : H → ℝ≥0∞} : IsBruhatFunction T.subtype Measure.count a ↔ Measurable a ∧ ∀ x, ∑' t : T, a (t * x) = 1 := by
  simp only [IsBruhatFunction, lintegral_count]; rfl
theorem MeetsCompactsFinitely.ex (h : MeetsCompactsFinitely T) : ∃ a : H → ℝ≥0∞, Measurable a ∧ ∀ x, ∑' t : T, a (t * x) = 1 := by
  have := h.disc
  have c : IsClosed (T : Set H) := Subgroup.isClosed_of_discrete
  have := LG.sub T c
  have := uh_count_of_discreteTopology T
  simpa only [bru_count_iff_tsum_eq_one] using BruhatQuotientIntegral.exists_bru₂ (ν := Measure.count) (i := T.subtype) c.isClosedEmbedding_subtypeVal
theorem MeetsCompactsFinitely.eq (h : MeetsCompactsFinitely T) {a : H → ℝ≥0∞} (ma : Measurable a) (ha : ∀ x, ∑' t : T, a (t * x) = 1) {F : H → ℂ}
    (mF : Measurable F) (iF : ∀ t ∈ T, ∀ x, F (t * x) = F x) : discreteQuotientIntegral T μ F = ∫ x, (a x).toReal • F x ∂μ := by
  have := h.disc
  have := LG.sub T Subgroup.isClosed_of_discrete
  have := uh_count_of_discreteTopology T
  rw [discreteQuotientIntegral, (BruhatQuotientIntegral.integral_quotientMeasure_eq_withDensity continuous_subtype_val (bru_count_iff_tsum_eq_one.2 ⟨ma, ha⟩) mF fun t x => iF _ t.2 x).2,
    integral_withDensity_eq_integral_toReal_smul ma (.of_forall fun x => ?_)]
  have := ENNReal.le_tsum (f := fun t : T => a (t * x)) 1
  rw [ha] at this
  exact (by simpa using this : a x ≤ 1).trans_lt ENNReal.one_lt_top
theorem MeetsCompactsFinitely.conj (h : MeetsCompactsFinitely T) {x : H} (e : ∀ t ∈ T', x * t * x⁻¹ ∈ T) : MeetsCompactsFinitely T' := fun Q hQ =>
  ((h _ (hQ.image (f := fun t => x * t * x⁻¹) (by fun_prop))).preimage
    (f := fun t => x * t * x⁻¹) fun a _ b _ h => by simpa using h).subset fun t ht => ⟨⟨t, ht.1, rfl⟩, e t ht.2⟩
theorem MeetsCompactsFinitely.tr (h : MeetsCompactsFinitely T) {x : H} (e : ∀ t, t ∈ T' ↔ x * t * x⁻¹ ∈ T) {F : H → ℂ}
    (mF : Measurable F) (iF : ∀ t ∈ T, ∀ x, F (t * x) = F x) : discreteQuotientIntegral T' μ (fun y => F (x * y)) = discreteQuotientIntegral T μ F := by
  obtain ⟨a, ma, ha⟩ := h.ex
  let s : T' ≃ T := ⟨fun t => ⟨_, (e t).1 t.2⟩, fun t => ⟨x⁻¹ * t * x, (e _).2 (by simp [mul_assoc])⟩,
    fun t => by simp [mul_assoc], fun t => by simp [mul_assoc]⟩
  rw [h.eq ma ha mF iF, (h.conj fun t => (e t).1).eq (a := fun y => a (x * y)) (F := fun y => F (x * y)) (ma.comp (measurable_const_mul x))
    (fun y => ?_) (mF.comp (measurable_const_mul x)) fun t ht y => ?_,
    integral_mul_left_eq_self (fun y => (a y).toReal • F y)]
  · rw [← ha (x * y), ← s.tsum_eq]; simp [s, mul_assoc]
  · rw [← iF _ ((e t).1 ht) (x * y)]; simp [mul_assoc]
theorem lc_of {X : Type} {J : Subgroup H} (hJ : IsOpen (J : Set H)) {F : H → X} (h : ∀ j ∈ J, ∀ x, F (x * j) = F x) :
    IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [(hJ.preimage (continuous_const_mul x⁻¹)).mem_nhds (show x⁻¹ * x ∈ J by simp)] with y hy
  rw [← h _ hy x]; simp
theorem lc_meas {X : Type} [MeasurableSpace X] {F : H → X} (h : IsLocallyConstant F) : Measurable F :=
  fun s _ => (h s).measurableSet
theorem MeetsCompactsFinitely.exJ (h : MeetsCompactsFinitely T) {J : Subgroup H} (hJ : IsOpen (J : Set H)) (cJ : IsCompact (J : Set H)) :
    ∃ a : H → ℝ≥0∞, (∀ j ∈ J, ∀ x, a (x * j) = a x) ∧ ∀ x, ∑' t : T, a (t * x) = 1 := by
  obtain ⟨a, ma, ha⟩ := h.ex
  have := h.disc
  have : Countable T := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts H) := inferInstance
  let ν := Measure.haarMeasure K
  have h0 : ν J ≠ 0 := (hJ.measure_pos ν ⟨1, one_mem J⟩).ne'
  refine ⟨fun x => (ν J)⁻¹ * ∫⁻ y in J, a (x * y) ∂ν, fun j hj x => ?_, fun x => ?_⟩
  · refine congrArg ((ν J)⁻¹ * ·) ?_
    rw [← lintegral_indicator hJ.measurableSet, ← lintegral_indicator hJ.measurableSet,
      ← lintegral_mul_left_eq_self ((J : Set H).indicator fun y => a (x * y)) j]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ J <;> simp [Set.indicator, hy, J.mul_mem_cancel_left hj, mul_assoc]
  · rw [ENNReal.tsum_mul_left, ← lintegral_tsum (f := fun (t : T) y => a (t * x * y)) fun t : T => (ma.comp (measurable_const_mul (t * x : H))).aemeasurable]
    simp only [mul_assoc, ha]
    simp [ENNReal.inv_mul_cancel h0 cJ.measure_lt_top.ne]
theorem int_sub {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (ν : Measure G) [IsTwoSidedHaarMeasure ν]
    {i : G →* H} (hi : Continuous i) {J : Subgroup H} (hJ : IsOpen (J : Set H)) (f1 : μ J ≠ ⊤)
    (f2 : ν {g | i g ∈ J} ≠ ⊤) {u : H → ℂ} (hu : ∀ j ∈ J, ∀ x, u (x * j) = u x)
    (h0 : ∀ x, u x ≠ 0 → ∃ g, ∃ j ∈ J, x = i g * j) :
    ν.real {g | i g ∈ J} * ∫ x, u x ∂μ = μ.real J * ∫ g, u (i g) ∂ν := by
  have : DiscreteTopology (H ⧸ J) := QuotientGroup.discreteTopology hJ
  have : Countable (H ⧸ J) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  let _ : MeasurableSpace (H ⧸ J) := ⊤
  have : DiscreteMeasurableSpace (H ⧸ J) := ⟨fun _ => trivial⟩
  let p : H → H ⧸ J := QuotientGroup.mk
  have lp : IsLocallyConstant p := lc_of hJ fun j hj x => QuotientGroup.mk_mul_of_mem x hj
  have mp := lc_meas lp
  have mq := lc_meas (lp.comp_continuous hi)
  let v : H ⧸ J → ℂ := fun c => u c.out
  have e : ∀ x, u x = v (p x) := fun x => by
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J x
    simp only [v, p, hj, hu _ j.2]
  let S := Set.range (p ∘ i)
  have k : ν {g | i g ∈ J} • (μ.map p).restrict S = μ J • ν.map (p ∘ i) := by
    refine Measure.ext_of_singleton fun c => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply (by trivial), Measure.map_apply mp (by trivial), Measure.map_apply mq (by trivial)]
    by_cases hc : c ∈ S
    · obtain ⟨g, rfl⟩ := hc
      rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (show _ ∈ S from ⟨g, rfl⟩)), mul_comm, ← measure_preimage_mul μ (i g)⁻¹ J,
        ← measure_preimage_mul ν g⁻¹ {g | i g ∈ J}]
      congr 2 <;> ext y
      · exact (eq_comm.trans (QuotientGroup.eq (s := J)) :)
      · have : i (g⁻¹ * y) ∈ J ↔ (i g)⁻¹ * i y ∈ J := by simp
        exact (this.trans QuotientGroup.eq.symm).trans eq_comm
    · rw [Set.singleton_inter_of_notMem hc, show (p ∘ i) ⁻¹' {c} = ∅ from
        Set.eq_empty_of_forall_notMem fun g hg => hc ⟨g, hg⟩]
      simp
  have k' := congrArg (fun m => ∫ c, v c ∂m) k
  simp only [integral_smul_measure] at k'
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (.of_forall fun c hc => ?_),
    integral_map mp.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_map mq.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable] at k'
  · simpa only [e, Complex.real_smul, Measure.real, Function.comp] using k'
  · by_contra h
    obtain ⟨g, j, hj, e⟩ := h0 _ h
    exact hc ⟨g, by rw [← c.out_eq, e]; exact (QuotientGroup.mk_mul_of_mem _ hj).symm⟩
theorem MeetsCompactsFinitely.sub {G : Subgroup H} [MeasurableSpace G] [LG G] (ν : Measure G) [IsTwoSidedHaarMeasure ν] {T : Subgroup G} (h : MeetsCompactsFinitely T')
    (e : T' = T.map G.subtype) {J : Subgroup H} (hJ : IsOpen (J : Set H)) (cJ : IsCompact (J : Set H))
    (cG : IsClosed (G : Set H)) {F : H → ℂ} (iF : ∀ t ∈ T', ∀ x, F (t * x) = F x) (hu : ∀ j ∈ J, ∀ x, F (x * j) = F x)
    (h0 : ∀ x, F x ≠ 0 → ∃ g : G, ∃ j ∈ J, x = g * j) :
    ν.real {g | g.1 ∈ J} * discreteQuotientIntegral T' μ F = μ.real J * discreteQuotientIntegral T ν fun g => F g := by
  subst e
  obtain ⟨a, ia, ha⟩ := h.exJ hJ cJ
  have ma := lc_of hJ ia
  have mF := lc_of hJ hu
  have d : MeetsCompactsFinitely T := fun Q hQ => ((h _ (hQ.image continuous_subtype_val)).preimage Subtype.val_injective.injOn).subset
    fun t ht => ⟨⟨t, ht.1, rfl⟩, t, ht.2, rfl⟩
  rw [h.eq (lc_meas ma) ha (lc_meas mF) iF, d.eq (a := fun g => a g) (F := fun g => F g) (lc_meas (ma.comp_continuous continuous_subtype_val))
    (fun g => ?_) (lc_meas (mF.comp_continuous continuous_subtype_val)) fun t ht x => iF _ ⟨t, ht, rfl⟩ _]
  · exact int_sub ν (i := G.subtype) continuous_subtype_val hJ cJ.measure_lt_top.ne
      (cG.isClosedEmbedding_subtypeVal.isCompact_preimage cJ).measure_lt_top.ne
      (fun j hj x => by rw [ia j hj, hu j hj]) fun x hx => h0 x (right_ne_zero_of_smul hx)
  · rw [← ha g, ← (T.equivMapOfInjective G.subtype Subtype.val_injective).toEquiv.tsum_eq]; rfl
end UnitaryBaseChange.Ct
end
end
section
open scoped ENNReal
open MeasureTheory SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {H G Gf : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
theorem split (e : H ≃ₜ* G × Gf) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μG : Measure G) [IsTwoSidedHaarMeasure μG] (μf : Measure Gf) [IsTwoSidedHaarMeasure μf]
    (prod : μ.map e = μG.prod μf) {T : Subgroup H} {Tf : Subgroup Gf} (hT : UnitaryBaseChange.Ct.MeetsCompactsFinitely T) (hTf : UnitaryBaseChange.Ct.MeetsCompactsFinitely Tf)
    (pr : ∀ t ∈ T, (e t).2 ∈ Tf) (inj : ∀ t ∈ T, ∀ t' ∈ T, (e t).2 = (e t').2 → t = t')
    (sur : ∀ s ∈ Tf, ∃ t ∈ T, (e t).2 = s) {A : G → ℂ} {B : Gf → ℂ} (mA : Measurable A) (mB : Measurable B)
    (iA : ∀ t ∈ T, ∀ y, A ((e t).1 * y) = A y) (iB : ∀ t ∈ Tf, ∀ z, B (t * z) = B z) :
    UnitaryBaseChange.discreteQuotientIntegral T μ (fun x => A (e x).1 * B (e x).2) = (∫ y, A y ∂μG) * UnitaryBaseChange.discreteQuotientIntegral Tf μf B := by
  obtain ⟨af, maf, haf⟩ := hTf.ex
  let φ : T → Tf := fun t => ⟨(e t).2, pr t t.2⟩
  have hφ : Function.Bijective φ := ⟨fun t t' h => Subtype.ext (inj t t.2 t' t'.2 (congrArg Subtype.val h)),
    fun s => let ⟨t, ht, h⟩ := sur s s.2; ⟨⟨t, ht⟩, Subtype.ext h⟩⟩
  let a : H → ℝ≥0∞ := fun x => af (e x).2
  have ma : Measurable a := maf.comp (measurable_snd.comp e.continuous.measurable)
  have ha : ∀ x, ∑' t : T, a (t * x) = 1 := fun x => by
    have := (Equiv.ofBijective φ hφ).tsum_eq (fun s : Tf => af (s * (e x).2))
    simp only [a, map_mul, Prod.snd_mul]
    rw [← haf (e x).2, ← this]; rfl
  have mF : Measurable fun x => A (e x).1 * B (e x).2 :=
    (mA.comp (measurable_fst.comp e.continuous.measurable)).mul (mB.comp (measurable_snd.comp e.continuous.measurable))
  rw [hT.eq ma ha mF (fun t ht x => by simp only [map_mul, Prod.fst_mul, Prod.snd_mul, iA t ht, iB _ (pr t ht)]),
    hTf.eq maf haf mB (fun t ht z => iB t ht z)]
  let em : H ≃ᵐ G × Gf := e.toHomeomorph.toMeasurableEquiv
  have : ∫ x, (a x).toReal • (A (e x).1 * B (e x).2) ∂μ =
      ∫ p, A p.1 * ((af p.2).toReal • B p.2) ∂(μ.map em) := by
    rw [integral_map_equiv]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show (a x).toReal • (A (e x).1 * B (e x).2) = A (e x).1 * ((af (e x).2).toReal • B (e x).2)
    simp only [a, Complex.real_smul]; ring
  rw [this, show μ.map em = μ.map e from rfl, prod]
  exact integral_prod_mul (f := A) (g := fun z => (af z).toReal • B z) (μ := μG) (ν := μf)
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open scoped ENNReal
open MeasureTheory SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {H G Gf : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
theorem split_int (e : H ≃ₜ* G × Gf) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μG : Measure G) [IsTwoSidedHaarMeasure μG] (μf : Measure Gf) [IsTwoSidedHaarMeasure μf]
    (prod : μ.map e = μG.prod μf) {T : Subgroup H} {Tf : Subgroup Gf} (hT : UnitaryBaseChange.Ct.MeetsCompactsFinitely T) (hTf : UnitaryBaseChange.Ct.MeetsCompactsFinitely Tf)
    (pr : ∀ t ∈ T, (e t).2 ∈ Tf) (inj : ∀ t ∈ T, ∀ t' ∈ T, (e t).2 = (e t').2 → t = t')
    (sur : ∀ s ∈ Tf, ∃ t ∈ T, (e t).2 = s) {A : G → ℂ} {B : Gf → ℂ} (mA : Measurable A) (mB : Measurable B)
    (iA : ∀ t ∈ T, ∀ y, A ((e t).1 * y) = A y) (iB : ∀ t ∈ Tf, ∀ z, B (t * z) = B z)
    (hA : Integrable A μG) (hB : Integrable B (SimpleTraceFormula.qm Tf.subtype Measure.count μf)) :
    Integrable (fun x => A (e x).1 * B (e x).2) (SimpleTraceFormula.qm T.subtype Measure.count μ) := by
  obtain ⟨af, maf, haf⟩ := hTf.ex
  let φ : T → Tf := fun t => ⟨(e t).2, pr t t.2⟩
  have hφ : Function.Bijective φ := ⟨fun t t' h => Subtype.ext (inj t t.2 t' t'.2 (congrArg Subtype.val h)),
    fun s => let ⟨t, ht, h⟩ := sur s s.2; ⟨⟨t, ht⟩, Subtype.ext h⟩⟩
  let a : H → ℝ≥0∞ := fun x => af (e x).2
  have ma : Measurable a := maf.comp (measurable_snd.comp e.continuous.measurable)
  have ha : ∀ x, ∑' t : T, a (t * x) = 1 := fun x => by
    have := (Equiv.ofBijective φ hφ).tsum_eq (fun s : Tf => af (s * (e x).2))
    simp only [a, map_mul, Prod.snd_mul]
    rw [← haf (e x).2, ← this]; rfl
  have mF : Measurable fun x => A (e x).1 * B (e x).2 :=
    (mA.comp (measurable_fst.comp e.continuous.measurable)).mul (mB.comp (measurable_snd.comp e.continuous.measurable))
  have := hT.disc
  have := LG.sub T Subgroup.isClosed_of_discrete
  have := UnitaryBaseChange.Ct.uh_count_of_discreteTopology T
  have := hTf.disc
  have := LG.sub Tf Subgroup.isClosed_of_discrete
  have := UnitaryBaseChange.Ct.uh_count_of_discreteTopology Tf
  rw [(SimpleTraceFormula.BruhatQuotientIntegral.integral_quotientMeasure_eq_withDensity continuous_subtype_val (UnitaryBaseChange.Ct.bru_count_iff_tsum_eq_one.2 ⟨ma, ha⟩) mF fun t x => by
    simp only [Subgroup.coe_subtype, map_mul, Prod.fst_mul, Prod.snd_mul, iA t t.2, iB _ (pr t t.2)]).1]
  have hB' := (SimpleTraceFormula.BruhatQuotientIntegral.integral_quotientMeasure_eq_withDensity continuous_subtype_val (UnitaryBaseChange.Ct.bru_count_iff_tsum_eq_one.2 ⟨maf, haf⟩) mB fun t z => iB t t.2 z).1.mp hB
  refine ⟨mF.aestronglyMeasurable, ?_⟩
  have h2 := hB'.2
  unfold HasFiniteIntegral at h2 ⊢
  rw [lintegral_withDensity_eq_lintegral_mul _ maf mB.enorm] at h2
  rw [lintegral_withDensity_eq_lintegral_mul _ ma mF.enorm]
  let em : H ≃ᵐ G × Gf := e.toHomeomorph.toMeasurableEquiv
  have e1 : ∫⁻ x, (a * fun x => ‖A (e x).1 * B (e x).2‖ₑ) x ∂μ =
      ∫⁻ p, ‖A p.1‖ₑ * (af * fun z => ‖B z‖ₑ) p.2 ∂(μ.map em) := by
    rw [lintegral_map_equiv]
    refine lintegral_congr fun x => ?_
    show a x * ‖A (e x).1 * B (e x).2‖ₑ = ‖A (e x).1‖ₑ * (af (e x).2 * ‖B (e x).2‖ₑ)
    rw [enorm_mul]; simp only [a]; ring
  rw [e1, show μ.map em = μ.map e from rfl, prod,
    lintegral_prod_mul mA.enorm.aemeasurable (maf.mul mB.enorm).aemeasurable]
  exact ENNReal.mul_lt_top hA.2 h2
end UnitaryBaseChange.UnitaryGeometricSide
end
end
