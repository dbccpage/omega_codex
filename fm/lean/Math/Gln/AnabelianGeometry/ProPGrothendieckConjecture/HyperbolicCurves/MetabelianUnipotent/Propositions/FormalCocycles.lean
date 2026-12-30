import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.PolynomialFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (A₀ : Cu X P) (A : Cu X Q)
def IsFormalCocycle (l : Q → ℂ_[p]) (c : Q → ℂ_[p]⟦X⟧) : Prop := (∀ k, Continuous fun a => coeff k (c a)) ∧ ∀ a b, c (a * b) = c a + ex (l a) * c b
def IsHomTrivialGaloisPair (s : X.Au) (κ : MulAut Q) : Prop := A.IsCompatibleAutomorphismPair s κ ∧ ∃ μ, A₀.IsCompatibleAutomorphismPair s μ ∧ IsTrivialOnHoms p ⊤ μ
variable (u : (Q → ℂ_[p]) → P → ℂ_[p])
def IsInjectiveLinearOnHoms : Prop := (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (u l) ∧ (u l = 0 → l = 0) ∧ ∀ (a : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → u (a • l + m) = a • u l + u m) ∧
  HoldsNearIdentity₃ X fun s => ∀ μ κ, A₀.IsCompatibleAutomorphismPair s μ → A.IsCompatibleAutomorphismPair s κ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → u (l ∘ κ) = u l ∘ μ ∧ u (X.res s • l) = X.res s • u l
def LiftsToFormalCocycles : Prop := ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∃ β : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] P → ℂ_[p]⟦X⟧, (∀ c, IsFormalCocycle l c → IsFormalCocycle (u l) (β c) ∧ (fun a => coeff 0 (β c a)) = u fun a => coeff 0 (c a)) ∧ β (ex ∘ l - 1) = ex ∘ u l - 1 ∧
  HoldsNearIdentity₃ X fun s => ∀ μ κ, A₀.IsCompatibleAutomorphismPair s μ → A.IsCompatibleAutomorphismPair s κ → IsTrivialOnHoms p ⊤ μ → ∃ e : ℂ_[p], ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ex e • β c ∘ μ + b • (ex ∘ u l - 1)
def Cu.KillsWeightOneKernel (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) : Prop := ∀ a ∈ CommonHomKernel ⊤ {l | A.HasWeight₂ ⊤ 1 l}, ψ.1 a = 1
def Cu.HasCommonWeightOneKernel (l : Q → ℂ_[p]) : Prop := IsBoundedHom ⊤ l ∧ ∀ a, l a = 0 ↔ a ∈ CommonHomKernel ⊤ {l | A.HasWeight₂ ⊤ 1 l}
def Cu.ActsByScalarsOnSubdisc (n : MulAut Q) : Prop := ∀ ψ, A.KillsWeightOneKernel ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 c → CharacterCochainCondition ⊤ ψ.1 (c ∘ n - a • c)
def Cu.HoldsGenericallyOnSubdisc (R : CharacterSpace₂ p (⊤ : Subgroup Q) → Prop) : Prop := ∃ δ ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q), (∃ ψ, A.KillsWeightOneKernel ψ ∧ δ ψ ≠ 0) ∧ ∀ ψ, A.KillsWeightOneKernel ψ → δ ψ ≠ 0 → R ψ
def ScalarActionNearOne : Prop := HoldsNearIdentity₃ X fun s => ∀ κ, IsHomTrivialGaloisPair A₀ A s κ → A.ActsByScalarsOnSubdisc κ
def Cu.NonhyperellipticSeparation : Prop := ∀ V W : A.P, (∀ G, A.Lw ⊤ G → X.ev V G = 0 → X.ev W G = 0) → A.AreConjugatePlaces₂ ⊤ V W
def Cu.HasEigenrowBasis {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (l : Q → ℂ_[p]) (V : Fin r → A.P) : Prop := ∃ R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧, (∀ j k, R j k ∈ ExponentialSumRing (Set.range l)) ∧ R.det ≠ 0 ∧
  HoldsNearIdentity₃ X fun s => ∀ κ (g : Fin r → X.Au) (o : CharacterSpace₂ p (⊤ : Subgroup Q)) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → o.1 = 1 →
    (∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) → ∀ j k, zC p (X.χ s) • ex (l (A.π (g j))) * (R * M) j k = (ex (l (x i)) - 1) ^ 2 * ga (X.res s) (R j k)
def Q2' (l : Q → ℂ_[p]) (z : Fin 2 → A₀.P) (z' : Fin 2 → A.P) : Prop := ∃ a b, HoldsNearIdentity₃ X fun s => ∀ g g' : Fin 2 → X.Au, (∀ j, g j ∈ A₀.J ∧ s • (z j).1 = g j • (z j).1 ∧ g' j ∈ A.J ∧ s • (z' j).1 = g' j • (z' j).1) →
  u l (A₀.π (g 0)) - l (A.π (g' 0)) - u l (A₀.π (g 1)) + l (A.π (g' 1)) = zC p (X.χ s) * X.res s • (l a + u l b) - (l a + u l b)
def IsParallelPair (z : A₀.P) (z' : A.P) : Prop := ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (A₀.bz 1 (u l) z = 0 ↔ A.bz 1 l z' = 0)
def L2 (R : (Fin 2 → A₀.P) → (Fin 2 → A.P) → Prop) : Prop := ∃ (l : Q → ℂ_[p]) (m : ℕ) (V : Fin m → A.P) (G : X.Ω), A.StableLineWithZeros ⊤ l V ∧ A.HasCommonWeightOneKernel l ∧ IsBoundedHom ⊤ (u l) ∧ A₀.Lw ⊤ G ∧ (∀ W, A₀.IsRegularAtPlace ⊤ G W) ∧ (∀ W, A₀.bz 1 (u l) W = X.ev W G) ∧
  ∀ (z : Fin 2 → A₀.P) (j : Fin 2 → Fin m), j 0 ≠ j 1 → (∀ k, X.ev (z k) G = 0) → Q2' A₀ A u l z (V ∘ j) → R z (V ∘ j)
def NoBasePointOverMarkedValues : Prop := ∀ W, ∃ l G, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A₀.Lw ⊤ G ∧ A₀.IsRegularAtPlace ⊤ G W ∧ ∀ V, A₀.bz 1 (u l) V = X.ev V G
def ScalarOnFormsNearOne : Prop := HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∃ μ : ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (l ∘ κ) = μ • A.bz 1 l
end
def A1' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p) (_ : Cu X Y.Q) (h : ℕ), (Ix h → Y.Q) → Prop) : Prop := AT' fun p _ X Y A O h x => O = ⊤ → T p X Y A h x
def A2' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y₀ Y : ClosedProPSurfaceGroup p) (_ : Cu X Y₀.Q) (_ : Cu X Y.Q) (_ : (Y.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]) (h : ℕ), (Ix h → Y.Q) → Prop) : Prop :=
  A1' fun p _ X Y A h x => ∀ (Y₀ : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y₀.Q Y₀.g) (A₀ : Cu X Y₀.Q) u, A₀.IsProPGroupOfCurve₂ → (∀ V, ¬ A₀.IsCuspPlace V) → A.NonhyperellipticSeparation → 6 ≤ h → IsInjectiveLinearOnHoms A₀ A u → T p X Y₀ Y A₀ A u h x
def DiscClassesNotFinitelyGenerated : Prop := AO' fun p _ X Q _ _ A O => ∀ Γ V ρ b n (l : Fin n → Q → ℂ_[p]) (T : Finset (Fin n → ℂ_[p])), A.IsLayerInertiaGroup O Γ → A.IsOrbitStablePlace O Γ V → A.LayerPlaceCondition O V ρ b → (∃ i, A.bz 1 (l i) ≠ 0) →
  (∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l i) ∧ ∀ s ∈ Γ, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ a ∈ O, l i (κ a) = zC p (X.χ s) * X.res s • l i a) → ∃ W, A.IsNearbyPlace V ρ b W ∧ A.IsOrbitStablePlace O Γ W ∧ ∀ c ∈ closure (AddSubgroup.closure (T : Set (Fin n → ℂ_[p])) : Set (Fin n → ℂ_[p])),
    ∃ s ∈ Γ, ∃ g ∈ A.LayerAutomorphismSet O, ∃ i, s • V.1 = V.1 ∧ s • W.1 = g • W.1 ∧ l i (A.π g) ≠ zC p (X.χ s) * X.res s • c i - c i
def GenericZerosParallelPair : Prop := ForAllClosedCurveFields fun p _ X => ∀ n (g G : Fin n → X.Ω), 6 ≤ n → LinearIndependent (Qb p) g → LinearIndependent (Qb p) G →
  ∃ F : Set (MvPolynomial (Fin n) (Qb p)), F.Countable ∧ 0 ∉ F ∧ ∀ a : Fin n → Qb p, (∀ f ∈ F, MvPolynomial.eval a f ≠ 0) → ∀ (V : Fin 4 → X.ValuationRings) (y : Fin 4 → Fin n → X.Ω),
    (∀ k, IsPlaceTrivialOnConstants ℚ_[p] (V k) ∧ (y k = g ∨ y k = G) ∧ (∀ i, y k i ∈ V k) ∧ ∑ i, a i * X.ev (V k) (y k i) = 0) → (fun i => X.ev (V 0) (y 0 i)) ∈ Submodule.span (Qb p) (Set.range fun (k : Fin 3) i => X.ev (V k.succ) (y k.succ i)) →
      ∃ (k : Fin 3) (c : Qb p), ∀ i, X.ev (V 0) (y 0 i) = c * X.ev (V k.succ) (y k.succ i)
def LA : Prop := A2' fun _ _ _ _ _ A₀ A u _ _ => NoBasePointOverMarkedValues A₀ u → ∀ S ∈ A₀.𝓩, L2 A₀ A u fun z z' => ∃ k, z k ∈ S ∧ IsParallelPair A₀ A u (z k) (z' 0)
def LB' : Prop := A2' fun _ _ X Y₀ Y A₀ A u _ _ => NoBasePointOverMarkedValues A₀ u → ∀ (ψ : Y₀.Q →* Y.Q) (A₁ : Cu X Y.Q) θ (ρ : A₀.P → _), A₁.IsComposedWith A₀ ψ → A₁.Im A θ → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ᶠ V in A₀.𝓩, A₀.bz 1 (u l) V = ρ V * A₀.bz 1 (l ∘ ψ) V) →
  (∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A₀.bz 1 (u l - l ∘ ψ) ≠ 0) → L2 A₀ A u fun z z' => IsParallelPair A₀ A u (z 1) (z' 0)
def NonhyperellipticGenusSixCondition : Prop := A1' fun _ _ _ _ A h _ => A.NonhyperellipticSeparation → 6 ≤ h → CurveLayerCondition A ⊤
def R9 : Prop := A1' fun _ _ _ _ A h x => ∀ r i (e : Fin r → Ix h) l m (V : Fin m → A.P), EnumeratesComplementOfPair₂ i e → A.StableLineWithZeros ⊤ l V → l (x i) ≠ 0 → ∃ k : Fin r → Fin m, k.Injective ∧ A.HasEigenrowBasis x i e l (V ∘ k)
def B9 : Prop := A1' fun p _ X _ A _ _ => ∀ G ψ c (z : ℂ_[p]), A.Lw ⊤ G → (∀ W, A.IsRegularAtPlace ⊤ G W) → z ≠ 0 → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c → (∀ V, A.bz ψ (ψ - 1) V = z * X.ev V G) →
  (∀ V : A.P, ∃ ρ b, ∃ M : ℝ, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ c W‖ ≤ M * ‖X.ev W G‖) → CharacterCochainCondition ⊤ ψ c
def JetStatement : Prop := A1' fun _ _ X _ A h x => ∀ r i (e : Fin r → Ix h) l G, EnumeratesComplementOfPair₂ i e → IsBoundedHom ⊤ l → A.HasWeight₂ ⊤ 1 l → l (x i) ≠ 0 → A.Lw ⊤ G → (∀ W, A.IsRegularAtPlace ⊤ G W) → (∀ W, A.bz 1 l W = X.ev W G) →
  ∃ V : Fin r → A.P, (∀ j, X.ev (V j) G = 0) ∧ A.HasEigenrowBasis x i e l V
def SubdiscAnalyticVanishing : Prop := A1' fun p _ _ _ A _ _ => ∀ φ ∈ AnalyticFunctionAlgebra₂ p ⊤, (∀ l ζ, A.HasCommonWeightOneKernel l → Tr ζ → A.KillsWeightOneKernel ζ → IsGermAt l ζ φ 0 → ∀ ψ, A.KillsWeightOneKernel ψ → φ ψ = 0) ∧ ((∀ ζ, Tr ζ → A.KillsWeightOneKernel ζ → φ ζ = 0) → ∀ ψ, A.KillsWeightOneKernel ψ → φ ψ = 0) ∧ ∃ l, A.HasCommonWeightOneKernel l
def SubdiscAutomorphismSubgroup : Prop := A1' fun p _ _ Y A h x => CurveLayerCondition A ⊤ → ∀ r i (e : Fin r → Ix h) (N : Subgroup (MulAut Y.Q)), EnumeratesComplementOfPair₂ i e → (∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1) → (∀ n ∈ N, IsTrivialOnHoms p ⊤ n) → A.AutomorphismSubgroupCondition₂ ⊤ N → (∀ n ∈ N, A.ActsByScalarsOnSubdisc n) ∨ A.HoldsGenericallyOnSubdisc (MatricesSpanTop ⊤ x i e N)
def NonscalarActionConsequence : Prop := A2' fun _ _ X _ _ A₀ A _ h x => ¬ ScalarActionNearOne A₀ A → ∀ r i (e : Fin r → Ix h) (S : Set X.Ω), EnumeratesComplementOfPair₂ i e → S.Finite → (∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1) → A.HoldsGenericallyOnSubdisc (HasBigImageAt ⊤ x i e {κ | ∃ s ∈ X.PointwiseFixingSubgroup S, IsHomTrivialGaloisPair A₀ A s κ})
def D2' : Prop := A2' fun p _ X Y₀ Y A₀ A _ _ _ => ScalarActionNearOne A₀ A → ∃ S : Set X.Ω, S.Finite ∧ (∀ s ∈ X.PointwiseFixingSubgroup S, ∃ μ κ, A₀.IsCompatibleAutomorphismPair s μ ∧ A.IsCompatibleAutomorphismPair s κ ∧ ActsTriviallyOnFrattiniQuotient p ⊤ μ ∧ ActsTriviallyOnFrattiniQuotient p ⊤ κ) ∧ ∀ θ : MulAut Y₀.Q × MulAut Y.Q →₀ ℂ_[p],
  (∀ k ∈ θ.support, ∃ s ∈ X.PointwiseFixingSubgroup S, A₀.IsCompatibleAutomorphismPair s k.1 ∧ A.IsCompatibleAutomorphismPair s k.2) → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → lw (θ.mapDomain Prod.fst) l = 0) → ∀ ψ, A.KillsWeightOneKernel ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 c → CharacterCochainCondition ⊤ ψ.1 (lw (θ.mapDomain Prod.snd) c - a • c)
def D4 : Prop := A2' fun _ _ X _ _ A₀ A _ _ _ => ScalarActionNearOne A₀ A → HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ A₁, A₁.IsComposedWith A κ → ∀ ζ, IsNontrivialFiniteOrder ζ → A.KillsWeightOneKernel ζ → A.HaveEqualCocycleKernels ⊤ A₁ ζ.1
def ScalarOnFormsFullDisc : Prop := A2' fun _ _ _ _ _ A₀ A _ _ _ => (∀ ψ, A.KillsWeightOneKernel ψ) → ScalarActionNearOne A₀ A → ScalarOnFormsNearOne A
def ScalarOnFormsGeneral : Prop := A2' fun _ _ _ _ _ A₀ A _ _ _ => ScalarActionNearOne A₀ A → ScalarOnFormsNearOne A
def F9 : Prop := A1' fun p _ X Y A h _ => A.NonhyperellipticSeparation → 6 ≤ h → ∀ (n : MulAut Y.Q) (A₁ : Cu X Y.Q) (μ : ℂ_[p]), Continuous n → A₁.IsComposedWith A n → (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (l ∘ n) = μ • A.bz 1 l) →
  (∀ ζ, IsNontrivialFiniteOrder ζ → A.KillsWeightOneKernel ζ → A.HaveEqualCocycleKernels ⊤ A₁ ζ.1) → ∀ ζ c c' (V : A.P) (W : A₁.P), IsNontrivialFiniteOrder ζ → A.KillsWeightOneKernel ζ → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c' → W.1 = V.1 → A.bz ζ.1 c V * A₁.bz ζ.1 c' W = A.bz ζ.1 c' V * A₁.bz ζ.1 c W
def TwistedCanonicalSystemsSameRatios : Prop := A1' fun p _ _ _ A h _ => A.NonhyperellipticSeparation → 6 ≤ h → ∀ (ζ ξ : CharacterSpace₂ p ⊤) (R : _ → _ → Prop), IsNontrivialFiniteOrder ζ → IsNontrivialFiniteOrder ξ → (∀ a b, R a b ↔ ∃ f : A.P → ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ a c → ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ b c' ∧ ∀ᶠ V in A.𝓩, A.bz a c V = f V * A.bz b c' V) →
  R ζ.1 ξ.1 → R ζ.1⁻¹ ξ.1⁻¹ → ζ = ξ
def NS' : Prop := A2' fun _ _ _ _ _ A₀ A _ _ _ => ScalarOnFormsNearOne A → ¬ ScalarActionNearOne A₀ A
def Y5 : Prop := ∀ (K L G E : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [Group G] (a r : ℕ) (ρ : G →* Matrix (Fin a) (Fin a) K) (τ : G →* Matrix (Fin r) (Fin r) K) (B : Matrix (Fin a) (Fin r) L) (𝓔 : Filter E)
  (σ : E → K ≃+* K) (v : E → Fin a → Kˣ) (w : E → Fin r → Kˣ), 2 ≤ r → B ≠ 0 → HasMaximalConjugationSpan (Set.range τ) → (∀ g, ∃ c : L, (ρ g).map (algebraMap K L) * B = c • B * (τ g).map (algebraMap K L)) →
  (∀ᶠ e in 𝓔, ∃ k : MulAut G, ∀ g, (∀ i j, ρ (k g) i j * v e j = v e i * σ e (ρ g i j)) ∧ ∀ i j, τ (k g) i j * w e j = w e i * σ e (τ g i j)) →
  ∃ (z : Fin r → Fin a) (f : Fin r → Kˣ), ∀ᶠ e in 𝓔, ∀ j l, v e (z j) * w e l * σ e (f j) * f l = v e (z l) * w e j * σ e (f l) * (f j : K)
def M9 : Prop := A2' fun _ _ _ _ _ A₀ A u _ _ => LiftsToFormalCocycles A₀ A u → ¬ ScalarActionNearOne A₀ A → ∀ R, L2 A₀ A u R → ∃ (z : Fin 3 → A₀.P) (z' : Fin 3 → A.P), ∀ j l, j ≠ l → ¬ A.AreConjugatePlaces₂ ⊤ (z' j) (z' l) ∧ R ![z j, z l] ![z' j, z' l]
def MapFromParallelPairs : Prop := A2' fun _ _ X Y₀ Y A₀ A u _ _ => (∃ᶠ z in A₀.𝓩, ∃ z', IsParallelPair A₀ A u z z') → ∃ (ψ : Y₀.Q →* Y.Q) (A₁ : Cu X Y.Q) (θ : _) (ρ : A₀.P → _), A₁.IsComposedWith A₀ ψ ∧ A₁.Im A θ ∧
  ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ᶠ V in A₀.𝓩, A₀.bz 1 (u l) V = ρ V * A₀.bz 1 (l ∘ ψ) V
def U0c : Prop := A2' fun _ _ X Y₀ Y A₀ A u _ _ => LiftsToFormalCocycles A₀ A u → NoBasePointOverMarkedValues A₀ u → ¬ ScalarActionNearOne A₀ A → ∃ (ψ : Y₀.Q →* Y.Q) (A₁ : Cu X Y.Q) (θ : _), A₁.IsComposedWith A₀ ψ ∧ A₁.Im A θ ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A₀.bz 1 (u l - l ∘ ψ) = 0
def SurjectionOnFormsOfScalar : Prop := ForAllMapsToUnipotentCompletion fun _ i _ g _ w => ScalarOnFormsGeneral ∨ ScalarOnFormsFullDisc ∧ w → i → g
def FormalCocycleImplications : Prop := (DiscClassesNotFinitelyGenerated → GenericZerosParallelPair → LA ∧ LB') ∧ (GenericZerosParallelPair → NonhyperellipticGenusSixCondition) ∧ (B9 → JetStatement) ∧ (SubdiscAnalyticVanishing → SubdiscAutomorphismSubgroup) ∧ (PowersReducibleOfScalarOpenSubgroup → B2 → NonhyperellipticGenusSixCondition → SubdiscAnalyticVanishing → SubdiscAutomorphismSubgroup → NonscalarActionConsequence) ∧ (NonhyperellipticGenusSixCondition → D2' → D4) ∧ (D4 → ScalarOnFormsFullDisc) ∧ (DiscClassesNotFinitelyGenerated → GenericZerosParallelPair → NonhyperellipticGenusSixCondition → D2' → D4 → ScalarOnFormsGeneral) ∧ (SubdiscAnalyticVanishing → B9 → F9) ∧
  (SubdiscAnalyticVanishing → D4 → F9 → TwistedCanonicalSystemsSameRatios → NS') ∧ (SubdiscAnalyticVanishing → NonscalarActionConsequence → R9 → JetStatement → Y5 → M9) ∧ (LA → LB' → M9 → MapFromParallelPairs → U0c) ∧ (NS' → U0c → SurjectionOnFormsOfScalar) ∧ (SurjectionOnFormsOfScalar → (ScalarOnFormsGeneral → SurjectionGeometricOnForms) ∧ (ScalarOnFormsFullDisc → UHc))
end ProPGrothendieck.HyperbolicCurves
