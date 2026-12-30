import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.NonconstantUnit

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def InnerActingElements (p : ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) : Subgroup (Ω ≃ₐ[L] Ω) :=
  Ge L ⊔ Subgroup.closure {s | ∀ u ∈ Ge L, s * u * s⁻¹ * u⁻¹ ∈ (MaxProPUnramifiedKernel L C p).map (Ge L).subtype}
def ForAllOuterActionKernels (T : ∀ (G : Type) [Group G], Subgroup G → Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C,
  p ≠ 2 → IsSubPadic p K → Cv L C → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L C p) → T (Ω ≃ₐ[L] Ω) (InnerActingElements p L C) (HasNonconstantProPUnit p L C) (MaxProPUnramifiedKernel L C p ≠ MaxProPUnramifiedKernel L ∅ p)
def Pm' (G : Type) [Group G] (I : Subgroup G) : Prop := I.index = 0 ∧ ∀ (A B : Subgroup G) [A.Normal] [B.Normal], (I.relIndex A = 0 → I.relIndex B = 0 → I.relIndex ⁅A, B⁆ = 0) ∧ (Group.IsSolvable (G ⧸ A) → I.relIndex A = 0)
def OuterActionKernelProperty : Prop := ForAllOuterActionKernels fun G _ I _ _ => Pm' G I
def AX' (T : (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k K Ω : Type) [Field k] [Field K] [CharZero K] [Algebra k K] [IsGalois k K] [Group.IsSolvable (K ≃ₐ[k] K)] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C, p ≠ 2 → p ∈ P → IsSubPadic p k → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) →
    T (∃ u, IsNonconstantCoveringUnit {p} L C u) (NuS L C {p} ≠ NuS L ∅ {p}) (HasInfiniteOuterImage₂ P L C)
def InnerElementsStatement : Prop := AX' fun _ _ i => i
def FiniteImageNongeometricAutomorphism : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L' : IntermediateField K Ω) [Algebra.IsAlgebraic L' Ω] C'
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : (Ω ≃ₐ[L'] Ω) →* E), p ≠ 2 → p ∈ P → IsGaloisOverSubPadic p K → L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j →
    j.ker = (NuS L' C' P).map (Ge L').subtype → (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) → ¬ HasInfiniteOuterImage₂ P L' C' →
    ∃ z : MulAut E, Continuous z ∧ (∀ e, z e * e⁻¹ ∈ (Ge L').map j) ∧ ¬ ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ ∀ s, ∃ t, (∀ x, θ (t x) = s (θ x)) ∧ j t = z (j s)
end ProPGrothendieck.HyperbolicCurves
