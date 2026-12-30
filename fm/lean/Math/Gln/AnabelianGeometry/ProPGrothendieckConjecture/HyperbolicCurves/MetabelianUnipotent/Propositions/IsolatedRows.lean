import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.InvariantSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.VanishingOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (A₀ : Cu X P) (A : Cu X Q)
def Cu.HasIsolatedRows {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (l : Q → ℂ_[p]) (V : Fin r → A.P) (T : Set (Fin r)) (R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (f : Fin r → ℂ_[p]⟦X⟧) : Prop := (∀ j, f j ∈ ExponentialSumRing (Set.range l) ∧ f j ≠ 0) ∧ (∀ j k, R j k ∈ ExponentialSumRing (Set.range l)) ∧ R.det ≠ 0 ∧
  HoldsNearIdentity₃ X fun s => ∀ κ (g : Fin r → X.Au) (o : CharacterSpace₂ p (⊤ : Subgroup Q)) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → o.1 = 1 →
    (∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) → ∀ j, ∃ (c : ℂ_[p]⟦X⟧) (a : Fin r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ (∀ n, j ∈ T ∨ n ∈ T → a n = 0) ∧ ∀ k,
      c * (zC p (X.χ s) • ex (l (A.π (g j))) * ga (X.res s) (f j) * (R * M) j k - f j * (ex (l (x i)) - 1) ^ 2 * ga (X.res s) (R j k)) = ∑ n with n < j, a n * ga (X.res s) (R n k)
def HasCocycleCoordinates {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (l : Q → ℂ_[p]) (d : Q → ℂ_[p]⟦X⟧) (a : ℂ_[p]⟦X⟧) (v : Fin r → ℂ_[p]⟦X⟧) : Prop :=
  IsFormalCocycle l d ∧ a ≠ 0 ∧ ∃ b : ℂ_[p]⟦X⟧, a • d ∘ x = ∑ k, v k • kv i (e k) (ex ∘ l ∘ x - 1) + b • (ex ∘ l ∘ x - 1)
def Cu.IsRowAtPoint {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (l : Q → ℂ_[p]) (V : A.P) (g : Fin r → ℂ_[p]⟦X⟧) : Prop :=
  ∀ (o : CharacterSpace₂ p (⊤ : Subgroup Q)) k, o.1 = 1 → IsGermAt l o (fun ψ => A.bz ψ.1 (kc ⊤ x i ψ.1 (e k)) V) (g k)
def ZerosMatchOnStableLines (u : (Q → ℂ_[p]) → P → ℂ_[p]) : Prop := ∀ l m (V : Fin m → A.P) G G₀, IsBoundedHom ⊤ l → IsBoundedHom ⊤ (u l) → HasMinimalKernel ⊤ l → A.HasWeight₂ ⊤ 1 l → A.IsZeroSetRepresentatives ⊤ G V → (∀ W, A.bz 1 l W = X.ev W G) → A₀.Gd ⊤ G₀ → (∀ W, A₀.bz 1 (u l) W = X.ev W G₀) →
  ∃ z : Fin m → A₀.P, (∀ j, X.ev (z j) G₀ = 0) ∧ ∀ j k, Q2' A₀ A u l ![z j, z k] ![V j, V k]
end
def Y7 : Prop := ∀ (K L G E : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [Group G] (a r : ℕ) (ρ : G →* Matrix (Fin a) (Fin a) K) (τ : G →* Matrix (Fin r) (Fin r) K) (B : Matrix (Fin a) (Fin r) L) (𝓔 : Filter E)
  (σ : E → K ≃+* K) (v : E → Matrix (Fin a) (Fin a) K) (w : E → Fin r → Kˣ), 2 ≤ r → HasMaximalConjugationSpan (Set.range τ) → (∀ g, ∃ c : L, (ρ g).map (algebraMap K L) * B = c • B * (τ g).map (algebraMap K L)) →
  (∀ᶠ e in 𝓔, (∀ i j, v e i i ≠ 0 ∧ (i < j → v e i j = 0)) ∧ ∃ k : MulAut G, ∀ g, ρ (k g) * v e = v e * (ρ g).map (σ e) ∧ ∀ i j, τ (k g) i j * w e j = w e i * σ e (τ g i j)) →
  ∀ R : Fin a → Fin r → Prop, (∀ (z : Fin r → Fin a) (f : Fin r → Kˣ), (∀ᶠ e in 𝓔, ∀ j l, v e (z j) (z j) * w e l * σ e (f j) * f l = v e (z l) (z l) * w e j * σ e (f l) * (f j : K)) → ∀ j, R (z j) j) →
  (∀ᶠ e in 𝓔, ∀ i j n, R i j → n ≠ i → v e i n = 0 ∧ v e n i = 0) → ∀ i j, B i j ≠ 0 → R i j
def O1 : Prop := A1' fun _ _ _ _ A h x => ∀ r i (e : Fin r → Ix h) l V g d a v, IsBoundedHom ⊤ l → A.bz 1 l V = 0 → A.IsRowAtPoint x i e l V g → HasCocycleCoordinates x i e l d a v →
  ∃ E, g ⬝ᵥ v = a * E ∧ coeff 0 E = A.bz 1 (fun y => coeff 0 (d y)) V ∧ coeff 1 E = A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) V
def J4 : Prop := A1' fun _ _ X _ A h x => ∀ r i (e : Fin r → Ix h) l G, EnumeratesComplementOfPair₂ i e → IsBoundedHom ⊤ l → A.HasWeight₂ ⊤ 1 l → l (x i) ≠ 0 → A.Lw ⊤ G → (∀ W, A.IsRegularAtPlace ⊤ G W) → (∀ W, A.bz 1 l W = X.ev W G) →
  ∃ (V : Fin r → A.P) (T : _) (R : _) (f : _), (∀ j, X.ev (V j) G = 0 ∧ (j ∈ T ↔ (V j).1.valuation G = (V j).1.valuation (A.t - X.c (X.ev (V j) A.t))) ∧ (j ∈ T → f j = 1 ∧ A.IsRowAtPoint x i e l (V j) (R j))) ∧ A.HasIsolatedRows x i e l V T R f ∧
    ∀ d a v, HasCocycleCoordinates x i e l d a v → A.bz 1 (fun y => coeff 0 (d y)) = 0 → (∀ j ∉ T, R j ⬝ᵥ v = 0) → (∀ j ∈ T, A.co 1 l (fun y => coeff 0 (d y)) (fun y => coeff 1 (d y)) (V j) = 0) → ∀ y, coeff 0 (d y) = 0
def H1c : Prop := A2' fun _ _ X Y₀ Y A₀ A u _ _ => LiftsToCocyclesOverFiniteSet A₀ A u → NoBasePointOverMarkedValues A₀ u → ¬ ScalarActionNearOne A₀ A → ∀ (ψ : Y₀.Q →* Y.Q) (A₁ : Cu X Y.Q) θ, A₁.IsComposedWith A₀ ψ → A₁.Im A θ → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A₀.bz 1 (u l - l ∘ ψ) = 0) → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → u l = l ∘ ψ
def BigGroupZariskiDense : Prop := ForAllMatrixRepresentations fun p _ r _ _ _ ρ => HasMaximalConjugationSpan (Set.range ρ) → ∀ (f : MvPolynomial (Fin r × Fin r) ℂ_[p]) n, f.IsHomogeneous n → (∀ g, MvPolynomial.eval (fun k => ρ g k.1 k.2) f = 0) → f = 0
def A0' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Cu X Q) (r : ℕ), (Fin (r + 1) → Q) → Prop) : Prop :=
  AL' fun p _ X Q _ _ A O r x => O = ⊤ → A.IsProPGroupOfCurve₂ → 5 ≤ r → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → l = 0) → T p X Q A r x
def ForAllCurvePairsWithMap (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (P Q : Type) [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q], Cu X P → Cu X Q → ((Q → ℂ_[p]) → P → ℂ_[p]) → Prop) : Prop :=
  A0' fun p _ X Q _ _ A r _ => ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (A₀ : Cu X P) (y : Fin (r + 1) → P) u, A₀.IsProPGroupOfCurve₂ → Fr p ⊤ y → IsInjectiveLinearOnHoms A₀ A u → T p X P Q A₀ A u
def Z1 : Prop := A0' fun _ _ _ _ _ _ A _ _ => CurveLayerCondition A ⊤
def Z2' : Prop := A0' fun p _ _ Q _ _ A _ x => ∀ N : Subgroup (MulAut Q), (∀ n ∈ N, IsTrivialOnHoms p ⊤ n) → A.AutomorphismSubgroupCondition₂ ⊤ N → (∀ n ∈ N, ActsByScalars p ⊤ n) ∨ HoldsOffThinTorsionSet (AutomorphismSetConditionAt (p := p) ⊤ x N)
def Z3 : Prop := ForAllCurvePairsWithMap fun _ _ _ _ _ _ _ _ _ A₀ A u => LiftsToCocyclesOverFiniteSet A₀ A u → ¬ A.Bad ⊤ → ZerosMatchOnStableLines A₀ A u
def Z4 : Prop := A0' fun _ _ X _ _ _ A _ _ => A.Bad ⊤ → HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → IsInjectiveLinearOnHoms A A (· ∘ κ) ∧ ZerosMatchOnStableLines A A (· ∘ κ)
def Z5 : Prop := ForAllCurvePairsWithMap fun _ _ X P Q _ _ _ _ A₀ A u => ZerosMatchOnStableLines A₀ A u → ∃ (ψ : P →* Q) (A₁ : Cu X Q) (θ : _), A₁.IsComposedWith A₀ ψ ∧ A₁.Im A θ ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → u l = l ∘ ψ
def Z6 : Prop := A0' fun _ _ _ _ _ _ A _ _ => ¬ A.Bad ⊤
def IsolatedRowImplications : Prop := (O1 → Y7 → J4 → H1c) ∧ (SurjectionGeometricOnForms → H1c → SurjectionGeometricOnHomology) ∧ (BigGroupZariskiDense → NonhyperellipticGaloisAction) ∧ (Z1 → Z2') ∧ (Z2' → Z3) ∧ (Z4 → Z5 → Z6) ∧ (Z3 → Z5 → Z6 → PuncturedLineMapsGeometric)
end ProPGrothendieck.HyperbolicCurves
