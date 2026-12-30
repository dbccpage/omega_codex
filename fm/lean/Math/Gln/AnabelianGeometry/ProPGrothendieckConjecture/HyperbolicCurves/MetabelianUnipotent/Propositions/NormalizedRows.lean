import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q)
def Cu.HasNormalizedRows {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (l : Q → ℂ_[p]) (V : Fin r → A.P) : Prop := ∃ (R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (f : Fin r → ℂ_[p]⟦X⟧), (∀ j, f j ∈ ExponentialSumRing (Set.range l) ∧ f j ≠ 0) ∧ (∀ j k, R j k ∈ ExponentialSumRing (Set.range l)) ∧ R.det ≠ 0 ∧
  HoldsNearIdentity₃ X fun s => ∀ κ (g : Fin r → X.Au) (o : CharacterSpace₂ p (⊤ : Subgroup Q)) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → o.1 = 1 →
    (∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) → ∀ j, ∃ (c : ℂ_[p]⟦X⟧) (a : Fin r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ ∀ k,
      c * (zC p (X.χ s) • ex (l (A.π (g j))) * ga (X.res s) (f j) * (R * M) j k - f j * (ex (l (x i)) - 1) ^ 2 * ga (X.res s) (R j k)) = ∑ n with n < j, a n * ga (X.res s) (R n k)
end
def J3 : Prop := A1' fun _ _ X _ A h x => ∀ r i (e : Fin r → Ix h) l G, EnumeratesComplementOfPair₂ i e → IsBoundedHom ⊤ l → A.HasWeight₂ ⊤ 1 l → l (x i) ≠ 0 → A.Lw ⊤ G → (∀ W, A.IsRegularAtPlace ⊤ G W) → (∀ W, A.bz 1 l W = X.ev W G) →
  ∃ V : Fin r → A.P, (∀ j, X.ev (V j) G = 0) ∧ A.HasNormalizedRows x i e l V
def M4 : Prop := A2' fun _ _ _ _ _ A₀ A u _ _ => J3 ∨ IsBasePointFree₂ A₀ u → LiftsToCocyclesOverFiniteSet A₀ A u → ¬ ScalarActionNearOne A₀ A → ∀ R, L3 A₀ A u R → ∃ (z : Fin 3 → A₀.P) (z' : Fin 3 → A.P), ∀ j l, j ≠ l → ¬ A.AreConjugatePlaces₂ ⊤ (z' j) (z' l) ∧ R ![z j, z l] ![z' j, z' l]
def U4c : Prop := A2' fun _ _ X Y₀ Y A₀ A u _ _ => J3 ∨ IsBasePointFree₂ A₀ u → LiftsToCocyclesOverFiniteSet A₀ A u → NoBasePointOverMarkedValues A₀ u → ¬ ScalarActionNearOne A₀ A → ∃ (ψ : Y₀.Q →* Y.Q) (A₁ : Cu X Y.Q) (θ : _), A₁.IsComposedWith A₀ ψ ∧ A₁.Im A θ ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A₀.bz 1 (u l - l ∘ ψ) = 0
def SurjectionOnFormsOfNormalizedRows : Prop := ForAllMapsToUnipotentCompletion fun _ i o g _ w => ScalarOnFormsGeneral ∨ ScalarOnFormsFullDisc ∧ w → J3 ∨ o → i → g
def NormalizedRowImplications : Prop := (SubdiscAnalyticVanishing → NonscalarActionConsequence → R9 → J1 → Y6 → M4) ∧ (FrequentParallelPair → GeometricMapLineCondition → M4 → MapFromParallelPairs → U4c) ∧ (NS' → U4c → SurjectionOnFormsOfNormalizedRows) ∧ (SurjectionOnFormsOfNormalizedRows → J3 → ScalarOnFormsGeneral → SurjectionGeometricOnForms) ∧ (NS' → SurjectionOnFormsOfNormalizedRows → U1c → IsomorphismOnHomologyOfScalar)
end ProPGrothendieck.HyperbolicCurves
