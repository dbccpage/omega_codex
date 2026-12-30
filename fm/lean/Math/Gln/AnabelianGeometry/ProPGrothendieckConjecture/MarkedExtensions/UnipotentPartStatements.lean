import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] (W : FrobeniusGroupData₂ p E)
def IsInUnipotentPart {O : Type} [Group O] [TopologicalSpace O] (κ : E →* MulAut O) (x : O) : Prop := ∃ (U : OpenSubgroup E) (k : ℕ), ∀ u : List E, u.length = k → (∀ y ∈ u, y ∈ U ∧ y ∈ W.G) →
  ∀ l : O →ₜ* Multiplicative ℤ_[p], l (u.foldr (fun y z => κ y z * z⁻¹) x) = 1
structure ProfiniteLayer where
  O : Type
  [o1 : Group O] [o2 : TopologicalSpace O] [o3 : Pf O]
  (h d : ℕ)
  S : CuspidalExtension.ProPSurfaceGroup p (h + 2) 0 O
  j : O →ₜ* E
  κ : E →* MulAut O
  l : O →ₜ* Multiplicative (Fin d → ℤ_[p])
  inj : Function.Injective j
  act : ∀ e x, j (κ e x) = e * j x * e⁻¹
  ex : ∀ e, S.HasCuspExponent (κ e) (W.χ e)
  fib : (∀ x, j x ∈ W.Z) ∧ ∀ᶠ z in nhds 1, z ∈ W.Z → z ∈ Set.range j
  onto : Function.Surjective l
  ker : ∀ x, l x = 1 ↔ IsInUnipotentPart W κ x
  four : 4 ≤ d
attribute [instance] ProfiniteLayer.o1 ProfiniteLayer.o2 ProfiniteLayer.o3
def IsIntegersOfFiniteExtension (o : Subring (PadicAlgCl p)) : Prop := ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ ∀ x, x ∈ o ↔ x ∈ L ∧ ‖x‖ ≤ 1
def IsTorsionPointEvaluation {o : Subring (PadicAlgCl p)} {σ : Type} (a : MvPowerSeries σ o →+* (PadicAlgCl p)) : Prop := Continuous a ∧ (∀ x, a (C x) = x) ∧ ∃ n, ∀ i, a (1 + X i) ^ p ^ n = 1
end
section
variable {O R K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [CommRing K] (θ : O →* R) (a : R →+* K)
def IsContinuousCocycle₃ (z : O → R) : Prop := Continuous z ∧ ∀ x y, z (x * y) = z x + θ x * z y
def CocycleSpan : Submodule K (O → K) := .span K {w | ∃ z, IsContinuousCocycle₃ θ z ∧ w = a ∘ z}
def CoboundarySpan : Submodule K (O → K) := .span K {fun x => a (θ x) - 1}
def SpansCohomologyEndomorphisms (κ : M → O → O) : Prop := ∀ f : Module.End K (O → K), (∀ z ∈ CocycleSpan θ a, f z ∈ CocycleSpan θ a) → (∀ z ∈ CoboundarySpan θ a, f z ∈ CoboundarySpan θ a) →
  ∃ c : M →₀ K, ∀ z ∈ CocycleSpan θ a, f z - c.sum (fun u t => t • z ∘ κ u) ∈ CoboundarySpan θ a
variable (χ : O →* R) (m : O → R)
def ExtensionCocycleSpan : Submodule K ((O → K) × (O → K)) := .span K {w | ∃ c b, IsContinuousCocycle₃ θ b ∧ Continuous c ∧ (∀ x y, c (x * y) = c x + χ x * θ x * c y + m x * θ x * b y) ∧ w = (a ∘ c, a ∘ b)}
def CocycleExtensionSplits (κ : M → O → O) : Prop := ∃ s : Module.End K (O → K), (∀ b ∈ CocycleSpan θ a, (s b, b) ∈ ExtensionCocycleSpan θ a χ m ∧ ∀ u, s (b ∘ κ u) - s b ∘ κ u ∈ CoboundarySpan (χ * θ) a) ∧
  s (fun x => a (θ x) - 1) - (fun x => a (m x * θ x)) ∈ CoboundarySpan (χ * θ) a
def HasNoEquivariantMap (θ' : O →* R) (κ : M → O → O) : Prop := ∀ s : Module.End K (O → K), (∀ b ∈ CocycleSpan θ a, s b ∈ CocycleSpan θ' a ∧ ∀ u, s (b ∘ κ u) - s b ∘ κ u ∈ CoboundarySpan θ' a) →
  (∀ b ∈ CoboundarySpan θ a, s b ∈ CoboundarySpan θ' a) → ∀ b ∈ CocycleSpan θ a, s b ∈ CoboundarySpan θ' a
end
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
def ProfiniteLayer.IsFiniteOrderMovingCharacter {R : Type} [Monoid R] (ψ : L.O →* R) : Prop := ∃ n, ∀ x, (∀ i, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd i) → ψ x = 1
def ProfiniteLayer.k (N : Subgroup E) : N → L.O → L.O := fun u => L.κ u
def ProfiniteLayer.P1 (ψ : L.O →* (PadicAlgCl p)) : Prop := ∀ x q z α, (x, q) ∈ W.Ph → ψ ∘ L.κ x = ψ → IsContinuousCocycle₃ ψ z → z ∉ CoboundarySpan ψ (RingHom.id _) → z ∘ L.κ x - α • z ∈ CoboundarySpan ψ (RingHom.id _) → ‖W.ι α‖ ^ 2 = q
def ProfiniteLayer.FixesCocycles (N : Subgroup E) (ψ : L.O →* (PadicAlgCl p)) : Prop := ∀ u ∈ N, ∀ z, IsContinuousCocycle₃ ψ z → z ∘ L.κ u = z
def ProfiniteLayer.SpansForSomeCharacter (N : Subgroup E) : Prop := ∃ ψ : L.O →* (PadicAlgCl p), L.IsFiniteOrderMovingCharacter ψ ∧ ψ ≠ 1 ∧ SpansCohomologyEndomorphisms ψ (RingHom.id _) (L.k N)
def ProfiniteLayer.OpenPartsSpanAt (N : Subgroup E) (ψ : L.O →* (PadicAlgCl p)) : Prop := ∀ U : OpenSubgroup E, SpansCohomologyEndomorphisms ψ (RingHom.id _) (L.k (N ⊓ U))
variable (W) in
def IsClosedWithOpenNormalizer (N : Subgroup E) : Prop := N ≤ W.G ∧ IsClosed (N : Set E) ∧ IsOpen (Subgroup.normalizer (N : Set E) : Set E)
variable (W) in
def IsLargeSubgroupClass [IsTopologicalGroup E] (T : Set (Subgroup E)) : Prop := T.Nonempty ∧ ∀ N ∈ T, IsClosedWithOpenNormalizer W N ∧ (⁅N, N⁆ ⊔ Subgroup.closure ((· ^ p) '' N)).topologicalClosure ∈ T ∧
  ∀ (U : OpenSubgroup E) (n : ℕ) (ρ : U →* Matrix (Fin n) (Fin n) ℚ_[p]), Continuous ρ → N ⊓ ρ.toHomUnits.ker.map U.toSubgroup.subtype ∈ T
def ProfiniteLayer.SpanningInductionStatement (T : Set (Subgroup E)) : Prop := L.P1 1 ∧ ∀ N ∈ T, L.FixesCocycles N 1 → L.SpansForSomeCharacter N
def ProfiniteLayer.IsLayerInclusion (L' : ProfiniteLayer W) (i : L'.O →ₜ* L.O) : Prop := ∀ x, L.j (i x) = L'.j x
structure UniversalCharacter₂ (o : Subring (PadicAlgCl p)) where
  θ : L.O →* MvPowerSeries (Fin L.d) o
  γ : E →* (MvPowerSeries (Fin L.d) o ≃ₐ[o] MvPowerSeries (Fin L.d) o)
  oi : IsIntegersOfFiniteExtension o
  ct : Continuous θ ∧ Continuous fun z : E × MvPowerSeries (Fin L.d) o => γ z.1 z.2
  val : ∀ x, (L.l x = 1 → θ x = 1) ∧ ∀ i, L.l x = ofAdd (Pi.single i 1) → θ x = 1 + X i
  eqv : ∀ e x, γ e (θ x) = θ (L.κ e x)
variable {L} {o : Subring (PadicAlgCl p)}
abbrev ge (σ : Type) (o : Subring (PadicAlgCl p)) := algebraMap (MvPowerSeries σ o) (FractionRing (MvPowerSeries σ o))
abbrev cs (χ : L.O →* o) : L.O →* MvPowerSeries (Fin L.d) o := (C : o →+* _).toMonoidHom.comp χ
abbrev up (χ : L.O →* o) : L.O →* (PadicAlgCl p) := o.subtype.toMonoidHom.comp χ
end
def ForAllWeightData (T : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E], FrobeniusGroupData₂ p E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (W : FrobeniusGroupData₂ p E), p ≠ 2 → W.Ax → T p E W
def ForAllProfiniteLayers (T : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (W : FrobeniusGroupData₂ p E), ProfiniteLayer W → Prop) : Prop := ForAllWeightData fun p _ E _ _ _ W => ∀ L, T p E W L
def ForAllUniversalCharacters (T : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (W : FrobeniusGroupData₂ p E) (L : ProfiniteLayer W) (o : Subring (PadicAlgCl p)), UniversalCharacter₂ L o → Prop) : Prop :=
  ForAllProfiniteLayers fun p _ E _ _ _ W L => ∀ o Φ, T p E W L o Φ
def ForAllIntegerRings (T : ∀ (p : ℕ) [Fact p.Prime], Subring (PadicAlgCl p) → ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] o d, IsIntegersOfFiniteExtension o → T p o d
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
def ProfiniteLayer.z : Fin (L.h + 2) ⊕ Fin (L.h + 2) → L.O := Sum.elim L.S.a L.S.b
def mu {A : Type} [CommRing A] {g : ℕ} (x y : Fin g ⊕ Fin g → A) : A := ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))
def ProfiniteLayer.IsCohomologyOfCharacter (ψ : L.O →* (PadicAlgCl p)) (U : Subgroup E) {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : U →* Module.End (PadicAlgCl p) V) (π : (L.O → (PadicAlgCl p)) →ₗ[(PadicAlgCl p)] V) : Prop :=
  (∀ x, x ∈ U ↔ ψ ∘ L.κ x = ψ) ∧ W.IsSheafRepresentation ρ ∧ (∀ v, ∃ z, IsContinuousCocycle₃ ψ z ∧ π z = v) ∧ ∀ z, IsContinuousCocycle₃ ψ z → (π z = 0 ↔ z ∈ CoboundarySpan ψ (RingHom.id _)) ∧ ∀ x : U, ρ x⁻¹ (π z) = π (z ∘ L.κ x)
def ProfiniteLayer.StandingHypotheses₄ (N : Subgroup E) : Prop := L.P1 1 ∧ IsClosedWithOpenNormalizer W N ∧ L.FixesCocycles N 1 ∧ L.SpansForSomeCharacter N
def ProfiniteLayer.IsKernelModPrimePow (L' : ProfiniteLayer W) (i : L'.O →ₜ* L.O) (n : ℕ) : Prop := L.IsLayerInclusion L' i ∧ ∀ x, x ∈ Set.range i ↔ ∀ k, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd k
def pb {B : Type} [Group B] [TopologicalSpace B] (W : FrobeniusGroupData₂ p B) (π : E →ₜ* B) : FrobeniusGroupData₂ p E :=
  ⟨W.G.comap π.toMonoidHom, π.toMonoidHom.ker, {z | (π z.1, z.2) ∈ W.Ph}, W.ι, W.χ.comp π.toMonoidHom⟩
end
def WeightDataPullback : Prop := ForAllWeightData fun _ _ B _ _ _ W => ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] (π : E →ₜ* B), W.Z = ⊥ → Function.Surjective π → (pb W π).Ax
def W1 : Prop := ForAllWeightData fun p _ E _ _ _ W => ∀ (U : Subgroup E) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (V' : Type) [AddCommGroup V'] [Module (PadicAlgCl p) V'] (V'' : Type) [AddCommGroup V''] [Module (PadicAlgCl p) V'']
  (ρ : U →* Module.End _ V) (ρ' : U →* Module.End _ V') (ρ'' : U →* Module.End _ V'') (w' w'' : ℝ), W.IsSheafRepresentation ρ' → W.IsSheafRepresentation ρ'' → W.WeightsSatisfy ρ' (· = w') → W.WeightsSatisfy ρ'' (· = w'') →
  (W.IsSheafRepresentation (Representation.tprod ρ' ρ'') ∧ W.WeightsSatisfy (Representation.tprod ρ' ρ'') (· = w' + w'')) ∧ ∀ (i : V' →ₗ[(PadicAlgCl p)] V) (t : V →ₗ[(PadicAlgCl p)] V''), W.IsSheafRepresentation ρ → w'' - 1 < w' →
    Function.Injective i → Function.Exact i t → Function.Surjective t → (∀ x, ρ x ∘ₗ i = i ∘ₗ ρ' x ∧ t ∘ₗ ρ x = ρ'' x ∘ₗ t) →
    ∃ s : V'' →ₗ[(PadicAlgCl p)] V, t ∘ₗ s = .id ∧ ∀ x : U, (x.1 ∈ W.G ∨ w'' < w') → ρ x ∘ₗ s = s ∘ₗ ρ'' x
def W2 : Prop := ForAllWeightData fun p _ E _ _ _ W => ∀ (U : Subgroup E) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : U →* Module.End (PadicAlgCl p) V), W.IsSheafRepresentation ρ →
  (W.WeightsSatisfy ρ (1 ≤ ·) ∨ ∃ (A : Submodule (PadicAlgCl p) V) (w : ℝ), A ≠ ⊥ ∧ w < 1 ∧ (∀ x, ∀ v ∈ A, ρ x v ∈ A) ∧ ∀ (x : U) q α, ∀ v ∈ A, (x.1, q) ∈ W.Ph → v ≠ 0 → ρ x⁻¹ v = α • v → ‖W.ι α‖ ^ 2 = q ^ w) ∧
  ((∀ (x : U) q, (x.1, q) ∈ W.Ph → ‖W.ι (ρ x⁻¹).det‖ ^ 2 = q ^ Module.finrank (PadicAlgCl p) V) → HasNoProperStableSubspace ρ ∨ W.WeightsSatisfy ρ (1 ≤ ·) → W.WeightsSatisfy ρ (· = 1))
def GeometricDeterminantsFinite : Prop := ForAllWeightData fun p _ E _ _ _ W => ∀ (U : Subgroup E) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : U →* Module.End (PadicAlgCl p) V) (U' : OpenSubgroup U) (A : Submodule (PadicAlgCl p) V), W.IsSheafRepresentation ρ →
  ∀ h : ∀ x ∈ U', x.1 ∈ W.G → ∀ v ∈ A, ρ x v ∈ A, ∀ x a b, IsOfFinOrder ((ρ x).restrict (h x a b)).det
def R0 : Prop := (∀ (p : ℕ) [Fact p.Prime], ∃ o, IsIntegersOfFiniteExtension (p := p) o) ∧ ForAllIntegerRings fun p _ o _ => IsDiscreteValuationRing o ∧ CompactSpace o ∧ (∀ x : o, IsUnit x ↔ ‖x.1‖ = 1) ∧
  (∀ t : ℤ_[p], algebraMap ℚ_[p] _ t ∈ o) ∧ ∀ S : Finset (PadicAlgCl p), ∃ o' ≥ o, IsIntegersOfFiniteExtension o' ∧ ∃ n, ∀ x ∈ S, (p : (PadicAlgCl p)) ^ n * x ∈ o' ∧ (‖x‖ ≤ 1 → x ∈ o')
def PowerSeriesUniqueFactorization : Prop := ForAllIntegerRings fun _ _ o d => UniqueFactorizationMonoid (MvPowerSeries (Fin d) o)
def SubstitutionsAndPoints : Prop := ForAllIntegerRings fun p _ o d => (∀ (o' : Subring (PadicAlgCl p)) (h : o ≤ o') (σ : Type) [Finite σ] (y : Fin d → MvPowerSeries σ o'), IsIntegersOfFiniteExtension o' → (∀ i, ‖(constantCoeff (y i)).1‖ < 1) →
    ∃! b : MvPowerSeries (Fin d) o →+* MvPowerSeries σ o', Continuous b ∧ (∀ x, b (C x) = C (Subring.inclusion h x)) ∧ ∀ i, b (X i) = y i) ∧
  (∀ (ζ : Fin d → (PadicAlgCl p)) n, (∀ i, ζ i ^ p ^ n = 1) → ∃! a : MvPowerSeries (Fin d) o →+* (PadicAlgCl p), IsTorsionPointEvaluation a ∧ ∀ i, a (1 + X i) = ζ i) ∧
  IsProPGroup₃ p (Multiplicative (MvPowerSeries (Fin d) o)) ∧ ∀ u : MvPowerSeries (Fin d) o, ‖(constantCoeff u).1 - 1‖ < 1 → Tendsto (fun k : ℕ => u ^ p ^ k) atTop (nhds 1)
def TorsionPointsDense : Prop := ForAllIntegerRings fun p _ o d => ∀ f : MvPowerSeries (Fin d) o, f ≠ 0 → ∃ n ≥ 1, (∃ a, IsTorsionPointEvaluation a ∧ a f ≠ 0) ∧ ∀ ζ : Fin d → (PadicAlgCl p), ζ ^ p ^ n = 1 →
  ζ ∈ Submonoid.closure {ξ : Fin d → (PadicAlgCl p) | ξ ^ p ^ n = 1 ∧ ∃ a, IsTorsionPointEvaluation a ∧ a f ≠ 0 ∧ ∀ i, a (1 + X i) = ξ i}
def LeadingForms : Prop := ForAllIntegerRings fun p _ o d => ∀ (γ : MvPowerSeries (Fin d) o →ₐ[o] MvPowerSeries (Fin d) o) (f u : _), Continuous γ → (∀ i, constantCoeff (γ (X i)) = 0) → f ≠ 0 → constantCoeff f = 0 →
  γ f = u * f → ∃ s : List (PadicAlgCl p), s ≠ [] ∧ s.prod = constantCoeff u ∧ ∀ α ∈ s, (Matrix.of fun i k => (coeff (.single k 1) (γ (X i))).1).charpoly.IsRoot α
def LA : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G] (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℚ_[p]), p ≠ 2 → Continuous ρ →
  ∃ g : Submodule ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]), (∀ A ∈ g, ∀ B ∈ g, A * B - B * A ∈ g) ∧
    (∀ A ∈ g, ∃ c : ℝ, ∀ᶠ s : ℚ_[p] in nhds 0, ∃ x, ∀ i k, ‖(ρ x - 1 - s • A) i k‖ ≤ c * ‖s‖ ^ 2) ∧
    (∀ x A, Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (ρ (x ^ p ^ k) - 1)) atTop (nhds A) → A ∈ g) ∧
    (∀ S : NonUnitalSubalgebra ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]), (∀ A ∈ g, A ∈ S) → ∀ᶠ x in nhds 1, ρ x - 1 ∈ S) ∧
    ∀ V : Submodule ℚ_[p] (Fin d → ℚ_[p]), (∀ x, ∀ v ∈ V, (ρ x).mulVec v ∈ V) → ∀ A ∈ g, (∀ v ∈ V, A.mulVec v = 0) →
      A ∈ Submodule.span ℚ_[p] {B | ∃ x, (∀ v ∈ V, (ρ x).mulVec v = v) ∧ B = ρ x - 1}
def ClosedSubgroupChains : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G] (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℚ_[p]) (H : ℕ → Subgroup G), p ≠ 2 → Continuous ρ → Antitone H →
  (∀ m, IsClosed (H m : Set G)) → ∀ᶠ m in atTop, ∀ x ∈ H m, ∃ k > 0, ∃ y ∈ H (m + 1), ρ (x ^ k) = ρ y
def O2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G] (d : ℕ) (τ : G →* Matrix (Fin d) (Fin d) ℤ_[p]) (ρ : G → Module.End (PadicAlgCl p) (Fin d → (PadicAlgCl p))), p ≠ 2 → Continuous τ →
  (∀ x, ρ x = Matrix.toLin' ((τ x).map fun t => algebraMap ℚ_[p] _ t)) → (∀ v, (∀ᶠ x in nhds 1, ρ x v = v) → v = 0) →
  (∀ (U : OpenSubgroup G) (A : Submodule (PadicAlgCl p) _) (h : ∀ x ∈ U, ∀ v ∈ A, ρ x v ∈ A) x a, IsOfFinOrder ((ρ x).restrict (h x a)).det) →
  ∀ m k : ℕ, ∀ᶠ n in atTop, ∀ (v : Fin d → ℤ_[p]) (S : Subgroup G), (¬ ∀ i, (p : ℤ_[p]) ^ m ∣ v i) → (∀ x, x ∈ S ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ ((τ x).mulVec v - v) i) → p ^ (n + k) ∣ S.index
def LayerOrbitStatement : Prop := ForAllProfiniteLayers fun p _ E _ _ _ W L => ∀ (U : OpenSubgroup E) (m k : ℕ), ∀ᶠ n in atTop, ∀ (x : L.O) (S : Subgroup E), (¬ ∀ i, (p : ℤ_[p]) ^ m ∣ (L.l x).toAdd i) →
  (∀ u, u ∈ S ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ (L.l (L.κ u x / x)).toAdd i) → p ^ (n + k) ∣ S.relIndex (W.G ⊓ U)
def UniversalCharacterExists : Prop := ForAllProfiniteLayers fun _ _ _ _ _ _ _ L => (Continuous fun z : _ × L.O => L.κ z.1 z.2) ∧ ∀ o, IsIntegersOfFiniteExtension o → Nonempty (UniversalCharacter₂ L o)
def CocyclesFromValues : Prop := ForAllProfiniteLayers fun p _ _ _ _ _ _ L => ∀ (o : Subring (PadicAlgCl p)) (σ : Type) [Finite σ] (θ χ : L.O →* MvPowerSeries σ o), IsIntegersOfFiniteExtension o → Continuous θ → Continuous χ →
  (∀ v, mu (θ ∘ L.z - 1) v = 0 ↔ ∃ z, IsContinuousCocycle₃ θ z ∧ z ∘ L.z = v) ∧ (∃ J : L.O → _ → MvPowerSeries σ o, (∀ z, IsContinuousCocycle₃ θ z → ∀ x, z x = ∑ i, J x i * z (L.z i)) ∧
    ∀ z, IsContinuousCocycle₃ (constantCoeff.toMonoidHom.comp θ) z → ∀ x, z x = ∑ i, constantCoeff (J x i) * z (L.z i)) ∧
  ∀ m, IsContinuousCocycle₃ χ m → ∃ u : _ → MvPowerSeries σ o, ∀ b, IsContinuousCocycle₃ θ b → ∀ v, mu ((χ * θ) ∘ L.z - 1) v = ∑ i, u i * b (L.z i) ↔
    ∃ c, Continuous c ∧ (∀ x y, c (x * y) = c x + χ x * θ x * c y + m x * θ x * b y) ∧ c ∘ L.z = v
def UniversalCharacterBaseChange : Prop := ForAllUniversalCharacters fun p _ _ _ _ _ _ L o _ => ∀ θ χ : L.O →* MvPowerSeries (Fin L.d) o, Continuous θ → Continuous χ →
  (∀ (o' : Subring (PadicAlgCl p)) (σ K : Type) [Finite σ] [Field K] (b : MvPowerSeries (Fin L.d) o →+* MvPowerSeries σ o') (a : _ →+* K), IsIntegersOfFiniteExtension o' → Continuous b → (∃ x, a (b (θ x)) ≠ 1) →
    CocycleSpan θ (a.comp b) = CocycleSpan (b.toMonoidHom.comp θ) a ∧ Module.finrank K (CocycleSpan θ (a.comp b)) = 2 * L.h + 3 ∧ ∀ z ∈ CocycleSpan θ (a.comp b), z ∘ L.z = 0 → z = 0) ∧
  ∀ a, IsTorsionPointEvaluation a → (∃ x, a (θ x) ≠ 1) → CocycleSpan θ a = CocycleSpan (a.toMonoidHom.comp θ) (RingHom.id _) ∧ ∀ m, IsContinuousCocycle₃ χ m → (∃ x, a (χ x * θ x) ≠ 1) →
    ExtensionCocycleSpan θ a χ m = ExtensionCocycleSpan (a.toMonoidHom.comp θ) (RingHom.id _) (a.toMonoidHom.comp χ) (a ∘ m)
def SpanningIffMinorNonvanishing : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ N, L.FixesCocycles N 1 → ∃ S : Set (MvPowerSeries (Fin L.d) o), ∀ (K : Type) [Field K] (a : _ →+* K), (∃ x, a (Φ.θ x) ≠ 1) → (SpansCohomologyEndomorphisms Φ.θ a (L.k N) ↔ ∃ f ∈ S, a f ≠ 0)
def PowerSeriesCharacterStatement : Prop := ForAllProfiniteLayers fun p _ _ _ _ _ _ L => ∀ N (o : Subring (PadicAlgCl p)) (σ K : Type) [Finite σ] [Field K] (θ : L.O →* MvPowerSeries σ o) (a : _ →+* K), IsIntegersOfFiniteExtension o → L.FixesCocycles N 1 → Continuous θ →
  (∀ x, L.l x = 1 → θ x = 1) → (∃ x, a (θ x) ≠ 1) → SpansCohomologyEndomorphisms θ a (L.k N) → L.SpansForSomeCharacter N
def SpansForUniversalCharacter : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ N (χ : L.O →* o), L.FixesCocycles N 1 → L.SpansForSomeCharacter N → L.IsFiniteOrderMovingCharacter χ → SpansCohomologyEndomorphisms (cs χ * Φ.θ) (ge _ o) (L.k N) ∧
  ∃ f ≠ 0, ∀ a, IsTorsionPointEvaluation a → a f ≠ 0 → ∀ ψ, ψ = a.toMonoidHom.comp (cs χ * Φ.θ) → L.IsFiniteOrderMovingCharacter ψ ∧ ψ ≠ 1 ∧ SpansCohomologyEndomorphisms ψ (RingHom.id _) (L.k N)
def HS : Prop := ForAllProfiniteLayers fun p _ E _ _ _ W L => ∀ ψ : L.O →* (PadicAlgCl p), IsLocallyConstant ψ → (∃ (U : Subgroup E) (V : Type) (_ : AddCommGroup V) (_ : Module (PadicAlgCl p) V) (ρ : U →* Module.End _ V) (π : _), L.IsCohomologyOfCharacter ψ U ρ π) ∧
  (∀ T, IsLargeSubgroupClass W T → ∀ N ∈ T, ∃ N' ∈ T, N' ≤ N ∧ L.FixesCocycles N' ψ) ∧ ∀ U (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : _ →* Module.End _ V) π, L.IsCohomologyOfCharacter ψ U ρ π → (L.P1 ψ ↔ W.WeightsSatisfy ρ (· = 1)) ∧
    (ψ ≠ 1 → Module.finrank (PadicAlgCl p) V = 2 * L.h + 2) ∧ (ψ = 1 → Module.finrank (PadicAlgCl p) V = 2 * L.h + 4) ∧
    ∀ N ≤ U, SpansCohomologyEndomorphisms ψ (RingHom.id _) (L.k N) ↔ Submodule.span (PadicAlgCl p) (ρ '' N.subgroupOf U) = ⊤
def DeterminantOfComplex : Prop := ForAllUniversalCharacters fun p _ E _ _ _ W L o Φ => ∃ j : E → (MvPowerSeries (Fin L.d) o)ˣ, (∀ x y, (j (x * y)).1 = j x * Φ.γ x (j y)) ∧ ∀ a, IsTorsionPointEvaluation a → ∀ U (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : _ →* Module.End _ V) π,
  L.IsCohomologyOfCharacter (a.toMonoidHom.comp Φ.θ) U ρ π → ∀ x : U, ((∃ y, a (Φ.θ y) ≠ 1) → a (j x) = (ρ x).det) ∧ ((∀ y, a (Φ.θ y) = 1) → a (j x) = (ρ x).det * algebraMap ℚ_[p] _ (W.χ x : ℤ_[p]))
def LL : Prop := ForAllUniversalCharacters fun _ _ E _ _ _ W L o Φ => ∀ (U : OpenSubgroup E) (j : U → (MvPowerSeries (Fin L.d) o)ˣ), (∀ x y, (j (x * y)).1 = j x * Φ.γ x (j y)) →
  (∀ᶠ x in nhds 1, ‖(constantCoeff (j x).1).1 - 1‖ < 1) → (∀ a, IsTorsionPointEvaluation a → ∀ x : U, a ∘ Φ.γ x = a → x.1 ∈ W.G → IsOfFinOrder (a (j x))) →
  ∀ a, IsTorsionPointEvaluation a → ∀ x : U, a ∘ Φ.γ x = a → IsOfFinOrder (a (j x) / (constantCoeff (j x).1).1)
def LayerDeterminantStatement : Prop := ForAllProfiniteLayers fun p _ _ _ _ _ W L => ∀ ψ U (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : _ →* Module.End _ V) π, L.P1 1 → L.IsFiniteOrderMovingCharacter ψ → L.IsCohomologyOfCharacter ψ U ρ π →
  ∀ (x : U) q, (x.1, q) ∈ W.Ph → ‖W.ι (ρ x⁻¹).det‖ ^ 2 = q ^ Module.finrank (PadicAlgCl p) V
def StableDivisorMissesTorsionPoints : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ f : MvPowerSeries (Fin L.d) o, L.P1 1 → f ≠ 0 → (∀ᶠ x in nhds 1, Associated f (Φ.γ x f)) → ∀ a, IsTorsionPointEvaluation a → a f ≠ 0
def BU : Prop := ∀ (K M D : Type) [Field K] [Monoid M] [Finite D] (V : D → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
  (ρ : ∀ i, M →* Module.End K (V i)), (∀ i, Submodule.span K (Set.range (ρ i)) = ⊤ ↔ HasNoProperStableSubspace (ρ i) ∧ ∀ s, (∀ u, Commute s (ρ i u)) → ∃ c : K, s = c • 1) ∧
  ((∀ i, Submodule.span K (Set.range (ρ i)) = ⊤) → (∀ i k, i ≠ k → ∀ s : V i →ₗ[K] V k, (∀ u, s ∘ₗ ρ i u = ρ k u ∘ₗ s) → s = 0) → Submodule.span K (Set.range fun u i => ρ i u) = ⊤)
def CommutatorSpansCohomology : Prop := ForAllProfiniteLayers fun p _ _ _ _ _ W L => ∀ N ψ, IsClosedWithOpenNormalizer W N → L.FixesCocycles N 1 → L.IsFiniteOrderMovingCharacter ψ → SpansCohomologyEndomorphisms ψ (RingHom.id _) (L.k (⁅N, N⁆ ⊔ Subgroup.closure ((· ^ p) '' N)).topologicalClosure) → L.OpenPartsSpanAt N ψ
def LowOrderTerms : Prop := ∀ (K I : Type) [Field K] (V : Submodule K (I → K)) (w₀ : I → I → K) (w : V →ₗ[K] I → I → K), Finite I → 4 ≤ Module.finrank K V → CharZero K →
  ((∀ i k, w₀ i k = -w₀ k i) → (∀ y : V, ∀ i k l, w₀ i k * y.1 l + w₀ k l * y.1 i + w₀ l i * y.1 k = 0) → w₀ = 0) ∧
  ((∀ y i k, w y i k = -w y k i) → (∀ y i k l, w y i k * y.1 l + w y k l * y.1 i + w y l i * y.1 k = 0) → ∃ c : I → K, ∀ y i k, w y i k = c i * y.1 k - c k * y.1 i)
def CohomologyNotFreeAtOrigin : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ x, x = Φ.θ ∘ L.z - 1 → (∀ (c : _ → FractionRing (MvPowerSeries (Fin L.d) o)) (w : _ → _ → MvPowerSeries (Fin L.d) o) (u : MvPowerSeries (Fin L.d) o),
    (∀ i k, ge _ o (w i k) = c i * ge _ o (x k) - c k * ge _ o (x i)) → mu (ge _ o ∘ x) c = ge _ o u → constantCoeff u = 0) ∧
  ∀ (n : ℕ) (c e : Fin n → _ → FractionRing (MvPowerSeries (Fin L.d) o)) (f : MvPowerSeries (Fin L.d) o), (∀ s, mu (ge _ o ∘ x) (c s) = 0 ∧ ∀ i k, c s i * ge _ o (x k) - c s k * ge _ o (x i) ∈ (ge _ o).range ∧
    e s i * ge _ o (x k) - e s k * ge _ o (x i) ∈ (ge _ o).range) → (∀ v, mu (ge _ o ∘ x) v = 0 → ∃ t : FractionRing (MvPowerSeries (Fin L.d) o), ∑ s, mu (e s) v • c s = ge _ o f • v + t • (ge _ o ∘ x)) →
    constantCoeff f = 0
def N3 : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ N (χ χ' : L.O →* o), L.StandingHypotheses₄ N → L.IsFiniteOrderMovingCharacter χ → L.IsFiniteOrderMovingCharacter χ' → χ ≠ χ' → HasNoEquivariantMap (cs χ * Φ.θ) (ge _ o) (cs χ' * Φ.θ) (L.k N)
def CupProductPerfect : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ (χ χ' : L.O →* o) (m : L.O → o), L.IsFiniteOrderMovingCharacter χ → χ ≠ 1 → χ * χ' = 1 → IsContinuousCocycle₃ χ m → (↑) ∘ m ∉ CoboundarySpan (up χ) (RingHom.id _) →
  ∃ b u, IsContinuousCocycle₃ (cs χ' * Φ.θ) b ∧ constantCoeff u ≠ 0 ∧ ∀ c, (c, ge _ o ∘ b) ∈ ExtensionCocycleSpan (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m) → mu (ge _ o ∘ (Φ.θ ∘ L.z - 1)) (c ∘ L.z) = ge _ o u
def TT : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ N (χ χ' : L.O →* o) (M : Set (L.O → o)), L.StandingHypotheses₄ N → L.FixesCocycles N (up χ) → L.IsFiniteOrderMovingCharacter χ → L.IsFiniteOrderMovingCharacter χ' → χ ≠ 1 → (∀ᶠ x in nhds 1, ∀ m ∈ M, m ∘ L.κ x ∈ M) →
  (∀ m ∈ M, IsContinuousCocycle₃ χ m ∧ CocycleExtensionSplits (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m) (L.k N)) → ∀ m ∈ M, (↑) ∘ m ∈ CoboundarySpan (up χ) (RingHom.id _)
def WeightsSplitExtension : Prop := ForAllProfiniteLayers fun p _ _ _ _ _ W L => ∀ N (χ ψ : L.O →* (PadicAlgCl p)) U (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : _ →* Module.End _ V) π (A : Submodule (PadicAlgCl p) V) (w : ℝ), IsClosedWithOpenNormalizer W N → L.FixesCocycles N 1 → L.FixesCocycles N χ →
  L.IsFiniteOrderMovingCharacter χ → L.IsFiniteOrderMovingCharacter ψ → χ ≠ 1 → ψ ≠ 1 → χ * ψ ≠ 1 → L.P1 ψ → L.P1 (χ * ψ) → L.IsCohomologyOfCharacter χ U ρ π → w < 1 → (∀ x, ∀ v ∈ A, ρ x v ∈ A) →
  (∀ (x : U) q α, ∀ v ∈ A, (x.1, q) ∈ W.Ph → v ≠ 0 → ρ x⁻¹ v = α • v → ‖W.ι α‖ ^ 2 = q ^ w) → ∀ m, IsContinuousCocycle₃ χ m → π m ∈ A → CocycleExtensionSplits ψ (RingHom.id _) χ m (L.k N)
def ExtensionCocycleStatement : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ _ L o Φ => ∀ N (χ : L.O →* o) (m : L.O → o) (f : MvPowerSeries (Fin L.d) o), L.FixesCocycles N 1 → L.FixesCocycles N (up χ) → L.IsFiniteOrderMovingCharacter χ → IsContinuousCocycle₃ χ m → f ≠ 0 →
  (∀ a, IsTorsionPointEvaluation a → a f ≠ 0 → CocycleExtensionSplits (a.toMonoidHom.comp Φ.θ) (RingHom.id _) (up χ) ((↑) ∘ m) (L.k N)) → CocycleExtensionSplits Φ.θ (ge _ o) (cs χ) (C ∘ m) (L.k N)
def P4 : Prop := ForAllProfiniteLayers fun _ _ _ _ _ _ W L => ∀ T, IsLargeSubgroupClass W T → L.SpanningInductionStatement T → ∀ ψ, L.IsFiniteOrderMovingCharacter ψ → L.P1 ψ
def NextLayerExists : Prop := ForAllProfiniteLayers fun _ _ _ _ _ _ W L => (∀ n, ∃ (L' : ProfiniteLayer W) (i : _), L.IsKernelModPrimePow L' i n) ∧ ∀ L' i, L.IsLayerInclusion L' i → (∀ e x, i (L'.κ e x) = L.κ e (i x)) ∧ (∀ x, L'.l x = 1 → L.l (i x) = 1) ∧
  (∀ N, L'.FixesCocycles N 1 → L.FixesCocycles N 1) ∧ ∀ N ψ, N ≤ W.G → L.FixesCocycles N 1 → L.IsFiniteOrderMovingCharacter ψ → ψ ≠ 1 → L.OpenPartsSpanAt N ψ → (∀ x, ψ (i x) = 1) → ∀ z, IsContinuousCocycle₃ ψ z → ∀ x, L'.l x = 1 → z (i x) = 0
def RestrictionToNextLayer : Prop := ForAllProfiniteLayers fun p _ _ _ _ _ W L => ∀ (L' : ProfiniteLayer W) i n (R K : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsDomain R] [Field K] [CharZero K]
  (θ : L.O →* R) (a : R →+* K) (D : Finset (L.O →* R)) (ζ : R), L.IsKernelModPrimePow L' i n → Continuous θ → Function.Injective a → IsPrimitiveRoot ζ (p ^ n) → (∀ χ, χ ∈ D ↔ ∀ x, χ (i x) = 1) →
  (∀ z ∈ CocycleSpan (θ.comp i.toMonoidHom) a, ∃ y : D → L.O → K, (∀ χ, y χ ∈ CocycleSpan (χ.1 * θ) a) ∧ z - ∑ χ, y χ ∘ i ∈ CoboundarySpan (θ.comp i.toMonoidHom) a) ∧
  ∀ y : D → L.O → K, (∀ χ, y χ ∈ CocycleSpan (χ.1 * θ) a) → ∑ χ, y χ ∘ i ∈ CoboundarySpan (θ.comp i.toMonoidHom) a → ∀ χ, y χ ∈ CoboundarySpan (χ.1 * θ) a
def ExtensionSplittingStatement : Prop := ForAllUniversalCharacters fun _ _ _ _ _ _ W L o Φ => ∀ N N₀ (χ χ' : L.O →* o) (m : L.O → o), L.StandingHypotheses₄ N → L.FixesCocycles N (up χ) → IsClosedWithOpenNormalizer W N₀ → L.FixesCocycles N₀ 1 → L.IsFiniteOrderMovingCharacter χ → L.IsFiniteOrderMovingCharacter χ' → χ ≠ 1 → L.OpenPartsSpanAt N₀ (up χ) → IsContinuousCocycle₃ χ m →
  CocycleExtensionSplits (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m) (L.k N) → (↑) ∘ m ∈ CoboundarySpan (up χ) (RingHom.id _)
def FirstOrderTermsJoinBlocks : Prop := ∀ (K M D I : Type) [Field K] [Monoid M] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] (ρ : M →* Matrix (D × I) (D × I) (PowerSeries K)) (r : M → D → Matrix I I K),
  (∀ u s t, (ρ u s t).coeff 0 = if s.1 = t.1 then r u s.1 s.2 t.2 else 0) → Submodule.span K (Set.range r) = ⊤ →
  (∀ S : Set D, S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ k ∉ S, ¬ ∃ s : Matrix I I K, ∀ u, (Matrix.of fun a b => (ρ u (k, a) (i, b)).coeff 1) = s * r u i - r u k * s) →
  Submodule.span (FractionRing (PowerSeries K)) (Set.range fun u => (ρ u).map (algebraMap _ (FractionRing (PowerSeries K)))) = ⊤
def S5 : Prop := ForAllUniversalCharacters fun p _ _ _ _ _ W L o Φ => ∀ (L' : ProfiniteLayer W) i n N (ζ : o) (D : Finset (L.O →* o)) (m : (L.O →* o) → L.O → o), L.IsKernelModPrimePow L' i n → L.StandingHypotheses₄ N → L'.FixesCocycles N 1 → IsPrimitiveRoot ζ (p ^ n) →
  (∀ χ ∈ D, (∀ x, χ (i x) = 1) ∧ χ ≠ 1 ∧ L.FixesCocycles N (up χ) ∧ IsContinuousCocycle₃ χ (m χ) ∧ (∀ x, L'.l x = 1 → m χ (i x) = 0) ∧
    ∀ χ', L.IsFiniteOrderMovingCharacter χ' → ¬ CocycleExtensionSplits (cs χ' * Φ.θ) (ge _ o) (cs χ) (C ∘ m χ) (L.k N)) → (∀ χ : L.O →* o, (∀ x, χ (i x) = 1) → χ ∈ Submonoid.closure (D : Set _)) → L'.SpansForSomeCharacter N
def ST : Prop := ForAllProfiniteLayers fun _ _ _ _ _ _ W L => ∀ T, IsLargeSubgroupClass W T → L.SpanningInductionStatement T → ∃ n ≥ 1, ∃ (L' : ProfiniteLayer W) (i : _), L.IsKernelModPrimePow L' i n ∧ L'.SpanningInductionStatement T
def C6 : Prop := ForAllUniversalCharacters fun p _ _ _ _ _ _ L o Φ => ∀ (x : L.O) (f : MvPowerSeries (Fin L.d) o), f ≠ 0 → (∀ a z, IsTorsionPointEvaluation a → a f ≠ 0 → IsContinuousCocycle₃ Φ.θ z → a (z x) = 0) → ∀ l : L.O →ₜ* Multiplicative ℤ_[p], l x = 1
def LayersAreCofinal : Prop := ForAllProfiniteLayers fun _ _ E _ _ _ W L => ∀ T, IsLargeSubgroupClass W T → L.SpanningInductionStatement T → ∀ U : OpenSubgroup E, ∃ L' : ProfiniteLayer W, L'.P1 1 ∧ ∀ x, L'.j x ∈ U
def ForAllFirstLayerSettings (T : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (_ : FrobeniusGroupData₂ p X.E), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (W : FrobeniusGroupData₂ p X.E), p ≠ 2 → W.Ax →
  W.Z = X.M.π.toMonoidHom.ker → W.χ = X.χ.comp X.M.π.toMonoidHom → X.IsZariskiDenseInSymplectic W.G → T p g X W
def L0 : Prop := ForAllFirstLayerSettings fun p _ _ _ W => ∃ L : ProfiniteLayer W, Set.range L.j = W.Z ∧ L.P1 1 ∧ ∀ x, L.l x = 1 → ∀ l : L.O →ₜ* Multiplicative ℤ_[p], l x = 1
def B1 : Prop := ForAllFirstLayerSettings fun p _ g X W => ∃ (s : Fin g) (θ : X.F →* PowerSeries ℤ_[p]) (u : X.E) (z : X.F → PowerSeries ℤ_[p]), Continuous (Y := MvPowerSeries Unit ℤ_[p]) θ ∧
  (∀ i, θ (Sum.elim X.M.S.a X.M.S.b i) = if i = .inl s then 1 + PowerSeries.X else 1) ∧ u ∈ W.G ∧ (∀ (l : X.F →ₜ* Multiplicative ℤ_[p]) x, l (KernelConj X.M u x) = l x) ∧
  IsContinuousCocycle₃ (R := MvPowerSeries Unit ℤ_[p]) θ z ∧ ∃ x y, θ x = 1 ∧ θ y = 1 ∧ z (KernelConj X.M u x) * z y ≠ z (KernelConj X.M u y) * z x
def ExistsLargeSubgroupClass : Prop := ForAllFirstLayerSettings fun p _ _ _ W => ∃ T, IsLargeSubgroupClass W T ∧ ∀ L : ProfiniteLayer W, Set.range L.j = W.Z → (∀ x, L.l x = 1 → ∀ l : L.O →ₜ* Multiplicative ℤ_[p], l x = 1) → ∀ N ∈ T, L.FixesCocycles N 1 → L.SpansForSomeCharacter N
def UnipotentPartImplications : Prop := (W1 → W2) ∧ (R0 → PowerSeriesUniqueFactorization ∧ SubstitutionsAndPoints ∧ LeadingForms) ∧ (R0 → SubstitutionsAndPoints → TorsionPointsDense ∧ UniversalCharacterExists ∧ CocyclesFromValues) ∧ (LA → O2) ∧ (GeometricDeterminantsFinite → O2 → UniversalCharacterExists → LayerOrbitStatement) ∧ (R0 → SubstitutionsAndPoints → UniversalCharacterExists → CocyclesFromValues → UniversalCharacterBaseChange ∧ SpanningIffMinorNonvanishing ∧ HS ∧ CupProductPerfect) ∧
  (R0 → SubstitutionsAndPoints → TorsionPointsDense → UniversalCharacterExists → UniversalCharacterBaseChange → SpanningIffMinorNonvanishing → PowerSeriesCharacterStatement ∧ SpansForUniversalCharacter) ∧ (R0 → SubstitutionsAndPoints → CocyclesFromValues → UniversalCharacterBaseChange → HS → DeterminantOfComplex) ∧ (R0 → SubstitutionsAndPoints → LayerOrbitStatement → LL) ∧ (R0 → SubstitutionsAndPoints → UniversalCharacterExists → HS → DeterminantOfComplex → LL → LayerDeterminantStatement) ∧ (R0 → SubstitutionsAndPoints → TorsionPointsDense → UniversalCharacterExists → LeadingForms → LL → StableDivisorMissesTorsionPoints) ∧
  (SurfaceGroupAffineActions → UniversalCharacterExists → BU → HS → CommutatorSpansCohomology) ∧ (LowOrderTerms → CohomologyNotFreeAtOrigin) ∧ (R0 → PowerSeriesUniqueFactorization → SubstitutionsAndPoints → CocyclesFromValues → UniversalCharacterBaseChange → SpansForUniversalCharacter → StableDivisorMissesTorsionPoints → BU → CohomologyNotFreeAtOrigin → N3) ∧ (R0 → PowerSeriesUniqueFactorization → SubstitutionsAndPoints → CocyclesFromValues → UniversalCharacterBaseChange → StableDivisorMissesTorsionPoints → CohomologyNotFreeAtOrigin → N3 → CupProductPerfect → TT) ∧ (R0 → W1 → UniversalCharacterExists → CocyclesFromValues → UniversalCharacterBaseChange → HS → WeightsSplitExtension) ∧
  (R0 → TorsionPointsDense → CocyclesFromValues → UniversalCharacterBaseChange → ExtensionCocycleStatement) ∧ (R0 → W2 → UniversalCharacterExists → CocyclesFromValues → SpansForUniversalCharacter → HS → LayerDeterminantStatement → BU → TT → WeightsSplitExtension → ExtensionCocycleStatement → P4) ∧ (UniversalCharacterExists → HS → BU → NextLayerExists) ∧ (R0 → CocyclesFromValues → UniversalCharacterBaseChange → HS → BU → TT → ExtensionSplittingStatement) ∧ (BU → FirstOrderTermsJoinBlocks) ∧
  (R0 → SubstitutionsAndPoints → CocyclesFromValues → UniversalCharacterBaseChange → PowerSeriesCharacterStatement → SpansForUniversalCharacter → BU → N3 → NextLayerExists → RestrictionToNextLayer → FirstOrderTermsJoinBlocks → S5) ∧ (R0 → SubstitutionsAndPoints → TorsionPointsDense → UniversalCharacterExists → CocyclesFromValues → SpansForUniversalCharacter → HS → CommutatorSpansCohomology → P4 → NextLayerExists → RestrictionToNextLayer → ExtensionSplittingStatement → S5 → ST) ∧ (R0 → TorsionPointsDense → CocyclesFromValues → C6) ∧
  (R0 → UniversalCharacterExists → SpansForUniversalCharacter → HS → CommutatorSpansCohomology → NextLayerExists → ST → C6 → LayersAreCofinal) ∧ (W2 → UniversalCharacterExists → HS → L0) ∧ (LA → B1) ∧ (R0 → UniversalCharacterExists → CocyclesFromValues → BU → ClosedSubgroupChains → PowerSeriesCharacterStatement → B1 → ExistsLargeSubgroupClass) ∧ (WeightDataPullback → L0 → ExistsLargeSubgroupClass → LayersAreCofinal → B0)
end ProPGrothendieck.MarkedExtensions₂.B
