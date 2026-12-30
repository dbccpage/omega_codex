import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (A₀ : Cu X P) (A : Cu X Q) (u : (Q → ℂ_[p]) → P → ℂ_[p])
def Cu.HasTriangularEigenrowBasis {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (l : Q → ℂ_[p]) (V : Fin r → A.P) : Prop := ∃ R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧, (∀ j k, R j k ∈ ExponentialSumRing (Set.range l)) ∧ R.det ≠ 0 ∧
  HoldsNearIdentity₃ X fun s => ∀ κ (g : Fin r → X.Au) (o : CharacterSpace₂ p (⊤ : Subgroup Q)) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → o.1 = 1 →
    (∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) → ∀ j, ∃ (c : ℂ_[p]⟦X⟧) (a : Fin r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ ∀ k,
      c * (zC p (X.χ s) • ex (l (A.π (g j))) * (R * M) j k - (ex (l (x i)) - 1) ^ 2 * ga (X.res s) (R j k)) = ∑ n with n < j, a n * ga (X.res s) (R n k)
def LiftsToCocyclesOverFiniteSet : Prop := ∃ S : Set X.Ω, S.Finite ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∃ β : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] P → ℂ_[p]⟦X⟧, (∀ c, IsFormalCocycle l c → IsFormalCocycle (u l) (β c) ∧ (fun a => coeff 0 (β c a)) = u fun a => coeff 0 (c a)) ∧ β (ex ∘ l - 1) = ex ∘ u l - 1 ∧
  ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ μ κ, A₀.IsCompatibleAutomorphismPair s μ → A.IsCompatibleAutomorphismPair s κ → IsTrivialOnHoms p ⊤ μ → ∃ e : ℂ_[p], ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ex e • β c ∘ μ + b • (ex ∘ u l - 1)
def IsBasePointFree₂ : Prop := ∀ V, ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A₀.bz 1 (u l) V ≠ 0
def L3 (R : (Fin 2 → A₀.P) → (Fin 2 → A.P) → Prop) : Prop := ∃ (l : Q → ℂ_[p]) (m : ℕ) (V : Fin m → A.P) (G : X.Ω), A.StableLineWithZeros ⊤ l V ∧ A.HasCommonWeightOneKernel l ∧ IsBoundedHom ⊤ (u l) ∧ A₀.Lw ⊤ G ∧ (∀ W, A₀.IsRegularAtPlace ⊤ G W) ∧ (IsBasePointFree₂ A₀ u → A₀.Gd ⊤ G) ∧ (∀ W, A₀.bz 1 (u l) W = X.ev W G) ∧
  ∀ (z : Fin 2 → A₀.P) (j : Fin 2 → Fin m), j 0 ≠ j 1 → (∀ k, X.ev (z k) G = 0) → Q2' A₀ A u l z (V ∘ j) → R z (V ∘ j)
end
def FrequentParallelPair : Prop := A2' fun _ _ _ _ _ A₀ A u _ _ => NoBasePointOverMarkedValues A₀ u → ∀ S ∈ A₀.𝓩, L3 A₀ A u fun z z' => ∃ k, z k ∈ S ∧ IsParallelPair A₀ A u (z k) (z' 0)
def GeometricMapLineCondition : Prop := A2' fun _ _ X Y₀ Y A₀ A u _ _ => NoBasePointOverMarkedValues A₀ u → ∀ (ψ : Y₀.Q →* Y.Q) (A₁ : Cu X Y.Q) θ (ρ : A₀.P → _), A₁.IsComposedWith A₀ ψ → A₁.Im A θ → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ᶠ V in A₀.𝓩, A₀.bz 1 (u l) V = ρ V * A₀.bz 1 (l ∘ ψ) V) →
  (∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A₀.bz 1 (u l - l ∘ ψ) ≠ 0) → L3 A₀ A u fun z z' => IsParallelPair A₀ A u (z 1) (z' 0)
def J1 : Prop := A1' fun _ _ X _ A h x => ∀ r i (e : Fin r → Ix h) l G, EnumeratesComplementOfPair₂ i e → IsBoundedHom ⊤ l → A.HasWeight₂ ⊤ 1 l → l (x i) ≠ 0 → A.Gd ⊤ G → (∀ W, A.IsRegularAtPlace ⊤ G W) → (∀ W, A.bz 1 l W = X.ev W G) →
  ∃ V : Fin r → A.P, (∀ j, X.ev (V j) G = 0) ∧ A.HasTriangularEigenrowBasis x i e l V
def J2 : Prop := A1' fun _ _ X _ A h x => ∀ r i (e : Fin r → Ix h) l G, EnumeratesComplementOfPair₂ i e → IsBoundedHom ⊤ l → A.HasWeight₂ ⊤ 1 l → l (x i) ≠ 0 → A.Lw ⊤ G → (∀ W, A.IsRegularAtPlace ⊤ G W) → (∀ W, A.bz 1 l W = X.ev W G) →
  ∃ V : Fin r → A.P, (∀ j, X.ev (V j) G = 0) ∧ A.HasTriangularEigenrowBasis x i e l V
def Y6 : Prop := ∀ (K L G E : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [Group G] (a r : ℕ) (ρ : G →* Matrix (Fin a) (Fin a) K) (τ : G →* Matrix (Fin r) (Fin r) K) (B : Matrix (Fin a) (Fin r) L) (𝓔 : Filter E)
  (σ : E → K ≃+* K) (v : E → Matrix (Fin a) (Fin a) K) (w : E → Fin r → Kˣ), 2 ≤ r → B ≠ 0 → HasMaximalConjugationSpan (Set.range τ) → (∀ g, ∃ c : L, (ρ g).map (algebraMap K L) * B = c • B * (τ g).map (algebraMap K L)) →
  (∀ᶠ e in 𝓔, (∀ i j, v e i i ≠ 0 ∧ (i < j → v e i j = 0)) ∧ ∃ k : MulAut G, ∀ g, ρ (k g) * v e = v e * (ρ g).map (σ e) ∧ ∀ i j, τ (k g) i j * w e j = w e i * σ e (τ g i j)) →
  ∃ (z : Fin r → Fin a) (f : Fin r → Kˣ), ∀ᶠ e in 𝓔, ∀ j l, v e (z j) (z j) * w e l * σ e (f j) * f l = v e (z l) (z l) * w e j * σ e (f l) * (f j : K)
def M3 : Prop := A2' fun _ _ _ _ _ A₀ A u _ _ => J2 ∨ IsBasePointFree₂ A₀ u → LiftsToCocyclesOverFiniteSet A₀ A u → ¬ ScalarActionNearOne A₀ A → ∀ R, L3 A₀ A u R → ∃ (z : Fin 3 → A₀.P) (z' : Fin 3 → A.P), ∀ j l, j ≠ l → ¬ A.AreConjugatePlaces₂ ⊤ (z' j) (z' l) ∧ R ![z j, z l] ![z' j, z' l]
def U3c : Prop := A2' fun _ _ X Y₀ Y A₀ A u _ _ => J2 ∨ IsBasePointFree₂ A₀ u → LiftsToCocyclesOverFiniteSet A₀ A u → NoBasePointOverMarkedValues A₀ u → ¬ ScalarActionNearOne A₀ A → ∃ (ψ : Y₀.Q →* Y.Q) (A₁ : Cu X Y.Q) (θ : _), A₁.IsComposedWith A₀ ψ ∧ A₁.Im A θ ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A₀.bz 1 (u l - l ∘ ψ) = 0
def SurjectionOnFormsOfEigenrows : Prop := ForAllMapsToUnipotentCompletion fun _ i o g _ w => ScalarOnFormsGeneral ∨ ScalarOnFormsFullDisc ∧ w → J2 ∨ o → i → g
def EigenrowBasisImplications : Prop := (DiscClassesNotFinitelyGenerated → GenericZerosParallelPair → FrequentParallelPair ∧ GeometricMapLineCondition) ∧ (B9 → J2) ∧ (SubdiscAnalyticVanishing → NonscalarActionConsequence → R9 → J1 → Y6 → M3) ∧ (FrequentParallelPair → GeometricMapLineCondition → M3 → MapFromParallelPairs → U3c) ∧ (NS' → U3c → SurjectionOnFormsOfEigenrows) ∧ (SurjectionOnFormsOfEigenrows → J2 → (ScalarOnFormsGeneral → SurjectionGeometricOnForms) ∧ (ScalarOnFormsFullDisc → UHc))
end ProPGrothendieck.HyperbolicCurves
