import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.LevelSubgroup

namespace AbsoluteGrothendieck.DepthThreeToAllJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon MemKerAbelianisationModPow Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient One O3)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsSemisimplePart₂ {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T S : Module.End K N) : Prop :=
  ∀ (k : K) (f : N), f ∈ T.maxGenEigenspace k → S f = k • f
def SemisimplePart {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T : Module.End K N) : Module.End K N :=
  Classical.epsilon (IsSemisimplePart₂ T)

section
variable {F K : Type} [Group F] [Field K]
def tr (w : F) : Module.End K (F → K) where
  toFun f := fun y => f (w * y) - f w
  map_add' f g := by funext y; simp only [Pi.add_apply]; ring
  map_smul' a f := by funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def DifferenceContractionEnd (l : (F → K) →ₗ[K] K) : Module.End K (F → K) where
  toFun f := fun y => l fun w => f (w * y) - f w
  map_add' f g := by
    funext y
    rw [Pi.add_apply, ← map_add]
    congr 1
    funext w
    simp only [Pi.add_apply]; ring
  map_smul' a f := by
    funext y
    rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]
    congr 1
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]; ring
def RightDefectOperator (y : (F → K) →ₗ[K] K) : Module.End K (F → K) where
  toFun f := fun z => y fun w => f (z * w) - f z - f w
  map_add' f g := by
    funext z
    show _ = y _ + y _
    rw [← map_add]
    congr 1
    funext w
    simp only [Pi.add_apply]; ring
  map_smul' a f := by
    funext z
    show _ = a • y _
    rw [← map_smul]
    congr 1
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]; ring
def Sup (V : Subgroup F) (l : (F → K) →ₗ[K] K) : Prop := ∀ m : F → K, (∀ v ∈ V, m v = 0) → l m = 0
def CorrectedNilpotentPart (T : Module.End K (F → K)) (l : (F → K) →ₗ[K] K) : Module.End K (F → K) := T - SemisimplePart T - DifferenceContractionEnd l
def gn {V : Subgroup F} {g : ℕ} (α β : Fin g → V) (r : Fin g × Bool) : F := if r.2 then β r.1 else α r.1
def cm (a b : F) : F := a * b * a⁻¹ * b⁻¹
def pf {V : Subgroup F} {g : ℕ} (α β : Fin g → V) (i : ℕ) : F :=
  ((List.ofFn fun i' : Fin g => cm (α i' : F) (β i')).take i).prod
def foxRelatorSum₂ {V : Subgroup F} {g : ℕ} (α β : Fin g → V) (m : Fin g × Bool → F → K) (w : F) : K :=
  ∑ i : Fin g, (m (i, false) (w * pf α β i) + m (i, true) (w * pf α β i * α i) -
    m (i, false) (w * pf α β i * α i * β i * (α i : F)⁻¹) - m (i, true) (w * pf α β i * cm (α i : F) (β i)))
def rho {V : Subgroup F} {g : ℕ} (α β : Fin g → V) (r : Fin g × Bool) (m : F → K) (w : F) : K :=
  if r.2 then m (w * α r.1) - m w else m w - m (w * β r.1)
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
omit ρ in
def IsOpenNormalOverN (V : Subgroup F) : Prop := V.Normal ∧ IsOpen (V : Set F) ∧ (ClosedNormalSubgroupData.N : Subgroup F) ≤ V
omit ρ in
def Big (V : Subgroup F) : Prop := IsOpenNormalOverN V ∧ 8 ≤ V.index
omit ρ in
def AbelianisationKernel (V : Subgroup F) : Set F := {z | ∃ h : z ∈ V, ∀ φ ∈ HomsKillingCusps p V, φ ⟨z, h⟩ = 0}
def QuotientBidegreeFunctionals (V : Subgroup F) (D : Set (ℕ × ℕ)) : Set (F → ℂ_[p]) := {f | f ∈ CuspQuotientBidegreeFunctionals p ρ V D ∧ FactorsThroughCuspQuotient f}
def SupportedInBidegrees (V : Subgroup F) (S : Set (ℕ × ℕ)) (l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop :=
  Sup V l ∧ ∀ d : ℕ × ℕ, d ∉ S → ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ Mon p ρ V d → l m = 0
def IsLam (l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop := ∀ V : Subgroup F, IsOpenNormalOverN V → SupportedInBidegrees p ρ V {(1, 0)} l
variable (T : Module.End ℂ_[p] (F → ℂ_[p])) (l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
def PYy (V : Subgroup F) (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (D : Set (ℕ × ℕ)) : Prop :=
  Sup V y ∧ ∀ f ∈ QuotientBidegreeFunctionals p ρ V D, ∀ z ∈ V, CorrectedNilpotentPart T l f z = RightDefectOperator y f z
def ExistsNilpotentPartFormula (V : Subgroup F) (D : Set (ℕ × ℕ)) : Prop := ∃ y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], PYy p ρ T l V y D
def NilpotentPartScalarOnKernel (V : Subgroup F) (D : Set (ℕ × ℕ)) : Prop := ∀ f ∈ QuotientBidegreeFunctionals p ρ V D, ∀ z ∈ AbelianisationKernel p V, CorrectedNilpotentPart T l f z = 0
omit l in
def NilpotentPartOnAllJets : Prop := ∃ l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], IsLam p ρ l ∧ ∀ V : Subgroup F, IsOpenNormalOverN V →
  ∃ y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ j : ℕ, PYy p ρ T l V y (TotalDegreeBelow j)

omit T l in
structure Gen (V : Subgroup F) (g : ℕ) (α β : Fin g → V) : Prop where
  surface₃ : IsSurfaceGroupQuotient p ρ V g α β
  rl : pf α β g ∈ (ClosedNormalSubgroupData.N : Subgroup F)
  den : ∀ C : Set F, IsClosed C → 1 ∈ C → (∀ w ∈ C, ∀ r : Fin g × Bool, w * gn α β r ∈ C) →
    (∀ w ∈ C, ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup F), w * n ∈ C) → ∀ v ∈ V, v ∈ C
  kg : ∀ e : F → ℂ_[p], ContinuousOn e (AbelianisationKernel p V) → (∀ z ∈ AbelianisationKernel p V, ∀ z' ∈ AbelianisationKernel p V, e (z * z') = e z + e z') →
    (∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup F), e n = 0) →
    (∀ w ∈ V, ∀ r s : Fin g × Bool, e (w * cm (gn α β r) (gn α β s) * w⁻¹) = 0) → ∀ z ∈ AbelianisationKernel p V, e z = 0
  cr : ∀ m : Fin g × Bool → F → ℂ_[p], (∀ r : Fin g × Bool, ContinuousOn (m r) V) →
    (∀ r : Fin g × Bool, ∀ w ∈ V, ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup F), m r (w * n) = m r w) → (∀ w ∈ V, foxRelatorSum₂ α β m w = 0) →
    ∃ f : F → ℂ_[p], Continuous f ∧ f 1 = 0 ∧ FactorsThroughCuspQuotient f ∧ (∀ r : Fin g × Bool, ∀ w ∈ V, f (w * gn α β r) - f w = m r w) ∧
      (∀ y : F, ∃ v0 ∈ V, ∀ v ∈ V, f (v * y) = f (v * v0)) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ r : Fin g × Bool, ∀ w ∈ V, ‖m r w‖ ≤ C) → ∀ y : F, ‖f y‖ ≤ C

omit T l in
def Lev (V : Subgroup F) (k : ℕ) (D : Set (ℕ × ℕ)) : Set (F → ℂ_[p]) :=
  {f | Continuous f ∧ f 1 = 0 ∧ FactorsThroughCuspQuotient f ∧
    ∀ y : F, ∃ h ∈ BidegreeSpan p ρ V D, ∀ v : V, (v : F) ∈ st_M p V k → f (v * y) - f v = h v}
omit T l in
structure IsFiniteOrderOperator (V : Subgroup F) (a b : ℕ) (O : Module.End ℂ_[p] (F → ℂ_[p])) : Prop where
  bd : ∀ j : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b), ∀ C' : ℝ, (∀ y : F, ‖f y‖ ≤ C') →
    ∀ z ∈ AbelianisationKernel p V, ‖O f z‖ ≤ C * (p : ℝ) ^ (a * k) * C'
  lin : ∀ j k : ℕ, ∀ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b), ∀ w ∈ V, ∀ z ∈ AbelianisationKernel p V, O (tr w f) z = O f (w * z * w⁻¹)
  add : ∀ j k : ℕ, ∀ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b), ContinuousOn (O f) (AbelianisationKernel p V) ∧
    (∀ z ∈ AbelianisationKernel p V, ∀ z' ∈ AbelianisationKernel p V, O f (z * z') = O f z + O f z') ∧ ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup F), O f n = 0
  loc : ∀ j k : ℕ, ∀ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b), (∀ z ∈ AbelianisationKernel p V, f z = 0) → ∀ z ∈ AbelianisationKernel p V, O f z = 0
omit T l in
def Van (V : Subgroup F) (n b : ℕ) (O : Module.End ℂ_[p] (F → ℂ_[p])) : Prop :=
  ∀ k : ℕ, ∀ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b), ∀ z ∈ AbelianisationKernel p V, O f z = 0
omit T l in
def Kap (V : Subgroup F) (a b : ℕ) (O : Module.End ℂ_[p] (F → ℂ_[p])) : Prop :=
  ∃ κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], SupportedInBidegrees p ρ V {d | d.1 + d.2 = a} κ ∧
    ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (a + 2) b), ∀ z ∈ AbelianisationKernel p V, O f z = DifferenceContractionEnd κ f z
omit T l in
def KillsKernelOnBidegrees (V : Subgroup F) (D : Set (ℕ × ℕ)) (O : Module.End ℂ_[p] (F → ℂ_[p])) : Prop :=
  ∀ f ∈ QuotientBidegreeFunctionals p ρ V D, ∀ z ∈ AbelianisationKernel p V, O f z = 0

omit l in
structure TlA (V : Subgroup F) : Prop where
  sub : ∀ j b : ℕ, ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧
    (S : Set (F → ℂ_[p])) = QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)
  st : ∀ j b : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), T f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ∧ f ∈ Pol p V (j + 1) ∧
    (∀ w ∈ V, tr w f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ∧ tr w f - f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - 1) b)) ∧
    ∀ (a : ℕ) (κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), SupportedInBidegrees p ρ V {d | a ≤ d.1 + d.2} κ →
      DifferenceContractionEnd κ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - a) b) ∧ ∀ a' : ℕ, SupportedInBidegrees p ρ V {d | a' ≤ d.2} κ → DifferenceContractionEnd κ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - a) (b - a'))
  functionalCondition : ∀ j : ℕ, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], Sup V κ →
    (∀ w ∈ V, DifferenceContractionEnd κ (tr w f) = tr w (DifferenceContractionEnd κ f)) ∧
      ∀ b : ℕ, SupportedInBidegrees p ρ V {d | d.2 = b} κ → DifferenceContractionEnd κ (T f) = T (DifferenceContractionEnd κ f) + (b : ℂ_[p]) • DifferenceContractionEnd κ f
  loc : ∀ j : ℕ, ∀ f ∈ Pol p V j, ∀ V0 : Subgroup F, IsOpen (V0 : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V0 →
    ((∀ z ∈ V0, f z = 0) → ∀ z ∈ V0, T f z = 0) ∧ ((∀ z ∈ AbelianisationKernel p V0, f z = 0) → ∀ z ∈ AbelianisationKernel p V0, T f z = 0)
  mon : ∀ d : ℕ × ℕ, ∀ m ∈ Mon p ρ V d, ∃ f ∈ QuotientBidegreeFunctionals p ρ V {d' | d' < d}, (∀ v : V, f v = m v - m 1) ∧
    ∀ v : V, T f v = (d.2 : ℂ_[p]) * f v
  coef : ∃ (H : Subgroup (padicInertiaSubgroup p)) (R : ℕ) (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ), Frame p ρ V H x w ∧
    ∃ κ : (Fin R →₀ ℕ) → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ s : Fin R →₀ ℕ, SupportedInBidegrees p ρ V {exponentBidegree w s} (κ s)) ∧
      ∀ (s : Fin R →₀ ℕ) (Φ : MvPolynomial (Fin R) ℂ_[p]) (m : F → ℂ_[p]),
        (∀ v : V, m v = MvPolynomial.eval (fun i => x i v) Φ) → κ s m = MvPolynomial.coeff s Φ
omit l in
structure DerivativeWeightProps (V : Subgroup F) : Prop extends TlA p ρ T V where
  semisimplePartMem : ∀ j b : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), SemisimplePart T f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)
  memSpanWeights : ∀ j b : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), f ∈ Submodule.span ℂ_[p]
    {e : F → ℂ_[p] | e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ∧ ∃ k : ℕ, k ≤ b ∧ k ≤ j ∧ e ∈ T.maxGenEigenspace (k : ℂ_[p])}
  low : ∀ j k : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), f ∈ T.maxGenEigenspace (k : ℂ_[p]) → f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j (k + 1))
  lin : ∀ j : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), (∀ w ∈ V, (T - SemisimplePart T) (tr w f) = tr w ((T - SemisimplePart T) f)) ∧
    ∀ κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], Sup V κ → (T - SemisimplePart T) (DifferenceContractionEnd κ f) = DifferenceContractionEnd κ ((T - SemisimplePart T) f)
  locs : ∀ j : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ V0 : Subgroup F, IsOpen (V0 : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V0 →
    ((∀ z ∈ V0, f z = 0) → ∀ z ∈ V0, SemisimplePart T f z = 0) ∧ ((∀ z ∈ AbelianisationKernel p V0, f z = 0) → ∀ z ∈ AbelianisationKernel p V0, SemisimplePart T f z = 0)
  hom : ∀ k : ℕ, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow 1), f ∈ T.maxGenEigenspace (k : ℂ_[p]) → (fun v : V => f v) ∈ WeightHomSpan p ρ V k
end

end
end AbsoluteGrothendieck.DepthThreeToAllJets
