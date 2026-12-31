import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} (x : Fin (r + 2) → Q)
def IsFreeProPOn₂ : Prop := (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ x = α
def FirstTwoGenerateQuotient (S : OpenNormalSubgroup Q) : Prop := S.toSubgroup ⊔ Subgroup.closure {x 0, x 1} = ⊤
variable {p} {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group E] [TopologicalSpace E] {M : IntermediateField (PadicAlgCl p) Ω}
def HasRigidCharacterBalls (ι : κ →+* PadicAlgCl p) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop := ∀ S, FirstTwoGenerateQuotient x S → ∃ O ≤ S.toOpenSubgroup, ContainsCharacterBall p (ActAlikeOnCohomology ι h j π O.toSubgroup)
end
def ForAllOpenCurves (T : ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (M : IntermediateField (PadicAlgCl p) Ω) (r : ℕ), (Fin (r + 2) → Q) → (Ge M →* Q) → Set (Set Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] M C r x h 𝓘,
    p ≠ 2 → IsFreeProPOn₂ p x → SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h → T p Ω Q M r x h 𝓘
def ForAllCurveExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (K κ Ω Q E : Type) [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E]
    (M : IntermediateField (PadicAlgCl p) Ω) (r : ℕ), (Fin (r + 2) → Q) → Set (Set Q) → (κ →+* PadicAlgCl p) → (Ge M →* Q) → (Q →* E) → (E →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ForAllOpenCurves fun p _ Ω Q _ _ _ _ _ M r x h 𝓘 => ∀ (K κ E : Type) [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] ι (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ)),
    Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → (∀ e, ∀ y ∈ ⋃₀ 𝓘, ∃ z ∈ ⋃₀ 𝓘, j z = e * j y * e⁻¹) → Lo ι h j π → T p K κ Ω Q E M r x 𝓘 ι h j π
def ForAllCurvesGenusTwoOrMore (T : ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (M : IntermediateField (PadicAlgCl p) Ω) (r : ℕ), (Fin (r + 2) → Q) → (Ge M →* Q) → Set (Set Q) → Prop) : Prop :=
  ForAllOpenCurves fun p _ Ω Q _ _ _ _ _ M r x h 𝓘 => ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M ∅ p → T p Ω Q M r x h 𝓘
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (K κ Ω Q E : Type) [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E]
    (M : IntermediateField (PadicAlgCl p) Ω) (r : ℕ), (Fin (r + 2) → Q) → Set (Set Q) → (κ →+* PadicAlgCl p) → (Ge M →* Q) → (Q →* E) → (E →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ForAllCurveExtensions fun p _ K κ Ω Q E _ _ _ _ _ _ _ _ _ _ M r x 𝓘 ι h j π => ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M ∅ p → T p K κ Ω Q E M r x 𝓘 ι h j π
def OpenCurveAtPlaceIsCurve : Prop := AV fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x 𝓘 ι h j π => HasRigidCharacterBalls x ι h j π → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π
def RigidBallConclusion : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ AV fun p _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ ι h j π => p = q → NumberField K → ¬ HasRigidCharacterBalls x ι h j π
end ProPGrothendieck.CurveTowers.A
