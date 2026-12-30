import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {C : Type} [NormedField C]
def Bd {I : Type} (U : Ultrafilter I) (f : I → C) : Prop := ∃ M, ∀ᶠ i in U, ‖f i‖ ≤ M
def Chr {I E : Type} [NormedField E] [Algebra C E] (U : Ultrafilter I) (χ : (I → C) → E) : Prop := (∃ n : I → ℕ, Tendsto n U atTop) ∧ (∀ c, χ (fun _ => c) = algebraMap C E c) ∧
  ∀ f g, Bd U f → Bd U g → χ (f + g) = χ f + χ g ∧ χ (f * g) = χ f * χ g ∧ Tendsto (fun i => ‖f i‖) U (𝓝 ‖χ f‖)
def IsUltrafilterLimitPoint {X E : Type} [NormedField E] [Algebra C E] (Y : Set X) (ξ : (X → C) → E) : Prop :=
  ∃ (I : Type) (U : Ultrafilter I) (x : I → X) (χ : (I → C) → E), Chr U χ ∧ (∀ᶠ i in U, x i ∈ Y) ∧ ∀ f, ξ f = χ (f ∘ x)
def Lim {X : Type} (Y : Set X) (A : Set (X → C)) (R : ∀ (E : Type) [NormedField E], ((X → C) → E) → ((X → C) → E) → Prop) : Prop :=
  ∀ (E : Type) [NormedField E] [NormedAlgebra C E] [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E] (ξ ξ' : (X → C) → E), IsUltrafilterLimitPoint Y ξ → IsUltrafilterLimitPoint Y ξ' → (∀ f ∈ A, ξ f = ξ' f) → R E ξ ξ'
def IsClosedDiscsLessOpenDiscs (W : Set C) : Prop := ∃ P N : Finset (C × C), P.Nonempty ∧ (∀ x ∈ P, x.2 ≠ 0) ∧ W = {t | (∀ x ∈ P, ‖t - x.1‖ ≤ ‖x.2‖) ∧ ∀ x ∈ N, ‖x.2‖ ≤ ‖t - x.1‖}
def DiscLessResidueDiscs (a c : C) (F : Finset C) : Set C := {t | ‖t - a‖ ≤ ‖c‖ ∧ ∀ f ∈ F, ‖c‖ ≤ ‖t - f‖}
def ev (r : RatFunc C) (t : C) : C := r.eval (RingHom.id C) t
def HasNoPoleOn (r : RatFunc C) (A : Set C) : Prop := ∀ t ∈ A, r.denom.eval t ≠ 0
def Gd (c : C → C) (ε : ℝ) (A : Set C) : Prop := ∃ r, HasNoPoleOn r A ∧ ∀ t ∈ A, ‖c t - ev r t‖ ≤ ε
def IsRationallyApproximableOn (c : C → C) (A : Set C) : Prop := ∀ ε > 0, Gd c ε A
def IsNormBoundedOn {X : Type} (c : X → C) (A : Set X) : Prop := ∃ M, ∀ t ∈ A, ‖c t‖ ≤ M
def IsBoundedApproximableOn (c : C → C) (A : Set C) : Prop := IsNormBoundedOn c A ∧ IsRationallyApproximableOn c A
def GluesAlongCircles (G : Set C → Prop) : Prop := G ∅ ∧ (∀ A B, A ⊆ B → G B → G A) ∧
  ∀ A B a c F, c ≠ 0 → G A → G B → Disjoint A (ball a ‖c‖) → DiscLessResidueDiscs a c F ⊆ A ∩ B → G (A ∪ B ∩ ball a ‖c‖)
def Cov (G : Set C → Prop) (Y : Set C) : Prop := ∃ 𝒴 : Finset (Set C), (∀ W ∈ 𝒴, IsClosedDiscsLessOpenDiscs W ∧ G W) ∧ ∀ t ∈ Y, ∃ W ∈ 𝒴, t ∈ W
def gp (f : C[X]) (a : C) (ρ : ℝ) : ℝ := ‖f.leadingCoeff‖ * (f.roots.map fun z => max ρ ‖a - z‖).prod
def gv (r : RatFunc C) (a : C) (ρ : ℝ) : ℝ := gp r.num a ρ / gp r.denom a ρ
def dg (r : RatFunc C) (A : Set C) : ℤ := (r.num.roots.filter (· ∈ A)).card - (r.denom.roots.filter (· ∈ A)).card
def IsKernelOfAnalyticMatrix {n : Type} [Fintype n] (J : C → Submodule C (n → C)) (A : Set C) : Prop :=
  ∃ (m : ℕ) (N : C → Matrix (Fin m) n C), (∀ i j, IsBoundedApproximableOn (fun t => N t i j) A) ∧ ∀ t ∈ A, ∀ v, v ∈ J t ↔ (N t).mulVec v = 0
def IsStableMatrixKernel {X G n : Type} [Group G] [MulAction G X] [Fintype n] (H : Subgroup G) (J : X → Submodule C (n → C)) (Y : Set X) (A : Set (X → C)) : Prop :=
  ∃ (m : ℕ) (N : X → Matrix (Fin m) n C) (δ : ℝ), 0 < δ ∧ (∀ i j, IsNormBoundedOn (fun x => N x i j) Y) ∧
    (∀ x ∈ Y, (∃ i j, δ ≤ ‖N x i j‖) ∧ (∀ s ∈ H, ∃ c : C, N (s • x) = c • N x) ∧ ∀ v, v ∈ J x ↔ (N x).mulVec v = 0) ∧
    Lim Y A fun _ _ ξ ξ' => ∀ i j k l, ξ (fun x => N x i j) * ξ' (fun x => N x k l) = ξ (fun x => N x k l) * ξ' (fun x => N x i j)
end
def ForallCompleteUltrametricFields (T : ∀ (C : Type) [NormedField C], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C],
  ‖(p : C)‖ = (p : ℝ)⁻¹ → T C
def ValuationRingsMaximalIdealSurvives : Prop := ∀ (k L M : Type) [NormedField k] [NormedField L] [NormedField M] [IsUltrametricDist L] [IsUltrametricDist M] [NormedAlgebra k L] [NormedAlgebra k M] (w : k), 0 < ‖w‖ → ‖w‖ < 1 →
  ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (V : ValuationSubring E) (e : L →ₐ[k] E) (f : M →ₐ[k] E), (∀ x, e x ∈ V ↔ ‖x‖ ≤ 1) ∧ ∀ x, f x ∈ V ↔ ‖x‖ ≤ 1
def RankOnePartOfValuation : Prop := ∀ (E : Type) [Field E] (V : ValuationSubring E) (w : E) (ρ : ℝ), w ≠ 0 → V.valuation w < 1 → 0 < ρ → ρ < 1 →
  ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F) (_ : CompleteSpace F) (_ : IsAlgClosed F) (R : Subring E) (q : R →+* F), (∀ x, x ∈ R ↔ ∃ n : ℕ, w ^ n * x ∈ V) ∧
    (∀ x : R, x.1 = w → ‖q x‖ = ρ) ∧ ∀ x : R, x.1 ∈ V → ‖q x‖ ≤ 1
def UltrametricFieldAmalgamation : Prop := ∀ (k L M : Type) [NormedField k] [NormedField L] [NormedField M] [IsUltrametricDist L] [IsUltrametricDist M] (i : k →+* L) (j : k →+* M) (w : k), 0 < ‖w‖ → ‖w‖ < 1 → Isometry i → Isometry j →
  ∃ (E : Type) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E) (_ : IsAlgClosed E) (e : L →+* E) (f : M →+* E), Isometry e ∧ Isometry f ∧ e.comp i = f.comp j
def OutsideClosureIsMoved : Prop := ForallCompleteUltrametricFields fun E _ => ∀ (K : Subfield E) (m : E), m ∉ closure (K : Set E) → ∃ (F : Type) (_ : NormedField F) (_ : IsUltrametricDist F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
  (e f : E →+* F), Isometry e ∧ Isometry f ∧ (∀ x ∈ K, e x = f x) ∧ e m ≠ f m
def ST : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (I : Type) (U : Ultrafilter I), (∃ n : I → ℕ, Tendsto n U atTop) → ∃ (k : Type) (_ : NormedField k) (_ : NormedAlgebra C k) (_ : IsUltrametricDist k) (_ : CompleteSpace k)
  (_ : IsAlgClosed k) (l : (I → C) → k), Chr U l ∧ (∀ y, ∃ f, Bd U f ∧ l f = y) ∧
    ∀ (E : Type) [NormedField E] [Algebra C E] (χ : (I → C) → E), Chr U χ → ∃ e : k →ₐ[C] E, Isometry e ∧ ∀ f, Bd U f → e (l f) = χ f
def DiscCoverCompactness : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S Y : Set C) (𝒢 : Set (Set C)), Dense S → IsClosedDiscsLessOpenDiscs Y →
  (∀ (E : Type) [NormedField E] [NormedAlgebra C E] [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E] (ξ : (C → C) → E), IsUltrafilterLimitPoint (Y ∩ S) ξ → ∃ G ∈ 𝒢,
    ∀ (F : Type) [NormedField F] [NormedAlgebra C F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (e : E →ₐ[C] F) (ξ' : (C → C) → F), Isometry e → IsUltrafilterLimitPoint ((Y ∩ S) \ G) ξ' → ξ' id ≠ e (ξ id)) →
  Cov (fun W => W ⊆ Y ∧ ∃ G ∈ 𝒢, W ∩ S ⊆ G) Y
def GaussNormOnDisc : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (a c : C), c ≠ 0 → (∀ F, (DiscLessResidueDiscs a c F).Nonempty ∧ IsOpen (DiscLessResidueDiscs a c F)) ∧ ∀ r : RatFunc C, (∃ F, HasNoPoleOn r (DiscLessResidueDiscs a c F) ∧ ∀ t ∈ DiscLessResidueDiscs a c F, ‖ev r t‖ = gv r a ‖c‖) ∧
  (HasNoPoleOn r (ball a ‖c‖) → ∀ t ∈ ball a ‖c‖, ‖ev r t‖ ≤ gv r a ‖c‖) ∧ (∀ s, gv (r - s) a ‖c‖ < gv r a ‖c‖ → dg r (ball a ‖c‖) = dg s (ball a ‖c‖) ∧ dg r (closedBall a ‖c‖) = dg s (closedBall a ‖c‖)) ∧
  ∀ ρ, ‖c‖ < ρ → HasNoPoleOn r (ball a ρ \ closedBall a ‖c‖) → gv r a ‖c‖ * (ρ / ‖c‖) ^ dg r (closedBall a ‖c‖) ≤ gv r a ρ ∧ gv r a ρ ≤ gv r a ‖c‖ * (ρ / ‖c‖) ^ dg r (ball a ρ)
def PolePartSplitting : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (a c : C) (r : RatFunc C), c ≠ 0 → ∃ u : RatFunc C, HasNoPoleOn u (ball a ‖c‖)ᶜ ∧ HasNoPoleOn (r - u) (ball a ‖c‖) ∧ ∀ t ∉ ball a ‖c‖, ‖ev u t‖ ≤ gv r a ‖c‖
def ApproximationGlues : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S : Set C) c ε, Dense S → GluesAlongCircles fun A => Gd c ε (A ∩ S)
def GluingOverCover : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (G : Set C → Prop) Y, GluesAlongCircles G → IsClosedDiscsLessOpenDiscs Y → Cov G Y → G Y
def BoundedFunctionLocality : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S Y : Set C) c, Dense S → IsClosedDiscsLessOpenDiscs Y → IsNormBoundedOn c (Y ∩ S) → (Lim (Y ∩ S) {id} fun _ _ ξ ξ' => ξ c = ξ' c) → IsBoundedApproximableOn c (Y ∩ S)
def BoundedTupleLocality : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S Y : Set C) (m : ℕ) (c : Fin m → C → C), Dense S → IsClosedDiscsLessOpenDiscs Y → (∀ i, IsNormBoundedOn (c i) (Y ∩ S)) → (∀ t ∈ Y ∩ S, ∃ i, 1 ≤ ‖c i t‖) →
  (Lim (Y ∩ S) {id} fun _ _ ξ ξ' => ∀ i, ‖ξ (c i)‖ = ‖ξ' (c i)‖) → Cov (fun W => W ⊆ Y ∧ ∃ i, ∀ t ∈ W ∩ S, 1 / 2 ≤ ‖c i t‖) Y
def IsDiscLessDisjointBalls {C : Type} [NormedField C] (W : Set C) (x : C × C) (N : Finset (C × C)) : Prop := x.2 ≠ 0 ∧ W = closedBall x.1 ‖x.2‖ \ ⋃ y ∈ N, ball y.1 ‖y.2‖ ∧
  ∀ y ∈ N, y.2 ≠ 0 ∧ closedBall y.1 ‖y.2‖ ⊆ closedBall x.1 ‖x.2‖ ∧ ∀ z ∈ N, z ≠ y → Disjoint (ball y.1 ‖y.2‖) (ball z.1 ‖z.2‖)
def DiscDomainNormalFormMaximumPrinciple : Prop := ForallCompleteUltrametricFields fun C _ => ∀ W : Set C, IsClosedDiscsLessOpenDiscs W → IsClopen W ∧ (W.Nonempty → ∃ x N, IsDiscLessDisjointBalls W x N) ∧
  (∀ x N r M, IsDiscLessDisjointBalls W x N → HasNoPoleOn r W → (∀ y ∈ insert x N, gv r y.1 ‖y.2‖ ≤ M) → ∀ t ∈ W, ‖ev r t‖ ≤ M) ∧
  ∀ S, Dense S → (∀ r, HasNoPoleOn r (W ∩ S) → IsNormBoundedOn (ev r) (W ∩ S) → HasNoPoleOn r W) ∧ ∀ a b, IsBoundedApproximableOn a (W ∩ S) → IsBoundedApproximableOn b (W ∩ S) → IsBoundedApproximableOn (a + b) (W ∩ S) ∧ IsBoundedApproximableOn (a * b) (W ∩ S) ∧ ∀ δ > 0, (∀ t ∈ W ∩ S, δ ≤ ‖b t‖) → IsBoundedApproximableOn b⁻¹ (W ∩ S)
def NonzeroAnalyticApproximation : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S W : Set C) b x N, Dense S → IsDiscLessDisjointBalls W x N → IsBoundedApproximableOn b (W ∩ S) → (∃ t ∈ W ∩ S, b t ≠ 0) →
  ∃ δ > 0, ∀ r, HasNoPoleOn r W → (∀ t ∈ W ∩ S, ‖b t - ev r t‖ ≤ δ) → ∀ y ∈ insert x N, δ < gv r y.1 ‖y.2‖
def PolynomialLowerBound : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S W : Set C) b, Dense S → IsClosedDiscsLessOpenDiscs W → IsBoundedApproximableOn b (W ∩ S) → (∃ t ∈ W ∩ S, b t ≠ 0) → ∃ P : C[X], P ≠ 0 ∧ ∀ t ∈ W ∩ S, ‖P.eval t‖ ≤ ‖b t‖
def AnalyticDifferenceQuotient : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S W : Set C) a, Dense S → IsClosedDiscsLessOpenDiscs W → IsBoundedApproximableOn a (W ∩ S) → ∀ z ∈ W, ∃ c, IsBoundedApproximableOn (fun t => (a t - c) / (t - z)) (W ∩ (S \ {z}))
def ApproximablePairStatement : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S W : Set C) a b, Dense S → IsClosedDiscsLessOpenDiscs W → IsBoundedApproximableOn a (W ∩ S) → IsBoundedApproximableOn b (W ∩ S) → (∃ t ∈ W ∩ S, b t ≠ 0) →
  ∃ Z : Finset C, (∀ t ∈ W ∩ (S \ Z), b t ≠ 0) ∧ IsRationallyApproximableOn (a / b) (W ∩ (S \ Z))
def ApproximableIsRational : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (S : Set C) c, Dense S → IsRationallyApproximableOn c S → ∃ r, HasNoPoleOn r S ∧ ∀ t ∈ S, c t = ev r t
def MeromorphicOnLineIsRational : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (n : Type) [Fintype n] (S : Set C) (J : C → Submodule C (n → C)) (c : C), Dense S → c ≠ 0 → Cov (fun W => IsKernelOfAnalyticMatrix J (W ∩ S)) (closedBall 0 ‖c‖) →
  Cov (fun W => IsKernelOfAnalyticMatrix (fun t => J t⁻¹) (W ∩ {t | t⁻¹ ∈ S})) (closedBall 0 ‖c⁻¹‖) →
  ∃ (Z : Finset C) (m : ℕ) (v : Fin m → n → C[X]), ∀ t ∈ S \ Z, J t = Submodule.span C (Set.range fun a i => (v a i).eval t)
def SumsOverFibre : Prop := ForallCompleteUltrametricFields fun C _ => ∀ (X G n : Type) [Group G] [MulAction G X] [Fintype n] (H : Subgroup G) [H.FiniteIndex] (O : Set X) (t β w : X → C) (Y : Set C) (A : Set (X → C))
  (J : X → Submodule C (n → C)) (J' : C → Submodule C (n × Fin H.index → C)), Dense (t '' O) → IsClosedDiscsLessOpenDiscs Y → (∀ x ∈ O, ∀ y, (y ∈ O ∧ t y = t x) ↔ ∃ s : G, y = s • x) →
  (∀ x ∈ O, ∀ s : G, w x ≠ 0 ∧ w (s • x) = w x ∧ (β (s • x) = β x ↔ ∃ h ∈ H, s • x = h • x)) → (∀ f ∈ A, IsNormBoundedOn f (O ∩ t ⁻¹' Y) ∧ ∀ s : G, (fun x => f (s • x)) ∈ A) →
  (∃ f ∈ A, ∃ g ∈ A, ∀ x ∈ O, f x = w x ∧ g x = w x * β x) → (Lim (O ∩ t ⁻¹' Y) {t} fun _ _ ξ ξ' => ∃ s : G, ∀ f ∈ A, ξ' f = ξ fun x => f (s • x)) → IsStableMatrixKernel H J (O ∩ t ⁻¹' Y) A →
  (∀ τ v, v ∈ J' τ ↔ ∀ x ∈ O, t x = τ → (fun i => ∑ j : Fin H.index, β x ^ (j : ℕ) * v (i, j)) ∈ J x) → Cov (fun W => IsKernelOfAnalyticMatrix J' (W ∩ t '' O)) Y
section
open scoped Pointwise IntermediateField
variable {k Ω C : Type} [Field k] [Field Ω] [Algebra k Ω] [NormedField C] (ι : k →+* C)
def vl (f : Ω) (V : ValuationSubring Ω) : C := if h : ∃ c : k, V.valuation (f - algebraMap k Ω c) < 1 then ι h.choose else 0
def PlacesOffFiniteSet (t : Ω) (B : Finset C) : Set (ValuationSubring Ω) := {V | IsPlaceTrivialOnConstants k V ∧ t ∈ V ∧ vl ι t V ∉ B}
def Rb (Y : Set (ValuationSubring Ω)) : Set (ValuationSubring Ω → C) := {g | ∃ f : Ω, g = vl ι f ∧ (∀ V ∈ Y, f ∈ V) ∧ IsNormBoundedOn g Y}
def ForAllFunctionFieldCharts (T : ∀ (k Ω C : Type) [Field k] [Field Ω] [Algebra k Ω] [NormedField C], (k →+* C) → Ω → Finset C → Prop) : Prop := ForallCompleteUltrametricFields fun C _ =>
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (ι : k →+* C) (t : Ω) [IsAlgClosed Ω] [Algebra.IsAlgebraic k⟮t⟯ Ω] B, DenseRange ι → Transcendental k t → T k Ω C ι t B
def LimitPlacesConjugate : Prop := ForAllFunctionFieldCharts fun k Ω _ _ _ _ _ ι t B => ∀ Y, IsClosedDiscsLessOpenDiscs Y → Lim (PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y) {vl ι t} fun _ _ ξ ξ' => ∃ s : Ω ≃ₐ[k⟮t⟯] Ω, ∀ f ∈ Rb ι (PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y), ξ' f = ξ fun x => f (s • x)
def IsStableKernelForOpenSubgroup {n : Type} [Fintype n] (t : Ω) (B : Finset C) (J : ValuationSubring Ω → Submodule C (n → C)) (W : Set C) : Prop :=
  ∃ H : OpenSubgroup (Ω ≃ₐ[k⟮t⟯] Ω), IsStableMatrixKernel H.toSubgroup J (PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' W) (Rb ι (PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' W))
end
def SubspaceFamilyIsAlgebraic : Prop := ForAllFunctionFieldCharts fun _ Ω C _ _ _ _ ι t B => ∀ (n : Type) [Fintype n] (J : ValuationSubring Ω → Submodule C (n → C)) (c : C), c ≠ 0 → Cov (IsStableKernelForOpenSubgroup ι t B J) (closedBall 0 ‖c‖) → IsStableKernelForOpenSubgroup ι t B J (ball 0 ‖c‖)ᶜ →
  ∃ (Z : Finset C) (m : ℕ) (v : Fin m → n → Ω), ∀ V ∈ PlacesOffFiniteSet ι t (B ∪ Z), (∀ a i, v a i ∈ V) ∧
    (J V ≤ Submodule.span C {u ∈ J V | ∀ i, u i ∈ ι.range} → J V = Submodule.span C (Set.range fun a i => vl ι (v a i) V))
def LineThroughOneTExample : Prop := ForAllFunctionFieldCharts fun _ _ C _ _ _ _ ι t B => Cov (IsStableKernelForOpenSubgroup ι t B fun V => C ∙ ![1, vl ι t V]) (closedBall 0 ‖(1 : C)‖) ∧ IsStableKernelForOpenSubgroup ι t B (fun V => C ∙ ![1, vl ι t V]) (ball 0 ‖(1 : C)‖)ᶜ
def AnalyticLinesImplications : Prop := (ValuationRingsMaximalIdealSurvives → RankOnePartOfValuation → UltrametricFieldAmalgamation) ∧ (UltrametricFieldAmalgamation → OutsideClosureIsMoved) ∧ (UltrametricFieldAmalgamation → ST → DiscDomainNormalFormMaximumPrinciple → DiscCoverCompactness) ∧ (GaussNormOnDisc → PolePartSplitting) ∧ (GaussNormOnDisc → PolePartSplitting → ApproximationGlues) ∧ (GaussNormOnDisc → GluingOverCover) ∧ (OutsideClosureIsMoved → DiscCoverCompactness → ApproximationGlues → GluingOverCover → BoundedFunctionLocality) ∧ (DiscCoverCompactness → BoundedTupleLocality) ∧ (GaussNormOnDisc → PolePartSplitting → DiscDomainNormalFormMaximumPrinciple) ∧ (GaussNormOnDisc → DiscDomainNormalFormMaximumPrinciple → NonzeroAnalyticApproximation) ∧
  (GaussNormOnDisc → DiscDomainNormalFormMaximumPrinciple → NonzeroAnalyticApproximation → PolynomialLowerBound) ∧ (GaussNormOnDisc → DiscDomainNormalFormMaximumPrinciple → AnalyticDifferenceQuotient) ∧ (DiscDomainNormalFormMaximumPrinciple → PolynomialLowerBound → AnalyticDifferenceQuotient → ApproximablePairStatement) ∧ (GaussNormOnDisc → ApproximationGlues → GluingOverCover → DiscDomainNormalFormMaximumPrinciple → ApproximablePairStatement → ApproximableIsRational → MeromorphicOnLineIsRational) ∧ (BoundedFunctionLocality → BoundedTupleLocality → DiscDomainNormalFormMaximumPrinciple → SumsOverFibre) ∧ (DiscDomainNormalFormMaximumPrinciple → LimitPlacesConjugate) ∧ (LimitPlacesConjugate → SumsOverFibre → MeromorphicOnLineIsRational → SubspaceFamilyIsAlgebraic)
end ProPGrothendieck.SurfaceActionLimitTower.A
