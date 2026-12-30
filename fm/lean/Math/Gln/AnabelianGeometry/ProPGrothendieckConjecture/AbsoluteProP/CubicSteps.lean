import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicStatement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃)
def FX : Prop := ForAllLineReductions fun K Ω K₀ Ω₀ _ _ _ _ _ _ t t₀ O π M M₀ => ∃ T : (Ω ≃ₐ[K⟮t⟯] Ω) → (Ω₀ ≃ₐ[K₀⟮t₀⟯] Ω₀) → Prop, (∀ (Q Q₀ : Type) [Group Q] [TopologicalSpace Q] [Pf Q] [Group Q₀] [TopologicalSpace Q₀] [Pf Q₀] (h : _ →* Q) (h₀ : _ →* Q₀),
    Continuous h → Continuous h₀ → Function.Surjective h → Function.Surjective h₀ → h.ker = fixingSubgroup _ M → h₀.ker = fixingSubgroup _ M₀ → ∃ i : Q ≃ₜ* Q₀, ∀ u u₀, T u u₀ ↔ i (h u) = h₀ u₀) ∧
  ∀ (s : Ω ≃+* Ω) (σ : K ≃+* K) a b, (∀ c, s (algebraMap K Ω c) = algebraMap K Ω (σ c)) → PreservesValuationSubring₃ σ O → O.valuation a = 1 → b ∈ O → s t = algebraMap K Ω a * t + algebraMap K Ω b → s '' M = M →
    ∃ s₀ : Ω₀ ≃+* Ω₀, (∀ c ∈ O, s₀ (algebraMap K₀ Ω₀ (π c)) = algebraMap K₀ Ω₀ (π (σ c))) ∧ s₀ t₀ = algebraMap K₀ Ω₀ (π a) * t₀ + algebraMap K₀ Ω₀ (π b) ∧
      ∀ u v u₀ v₀, (∀ z, v (s z) = s (u z)) → (∀ z, v₀ (s₀ z) = s₀ (u₀ z)) → T u u₀ → T v v₀
def TowerDeterminedByCusps : Prop := ForAllPuncturedLines fun p _ K Ω _ _ _ t _ => IsAlgClosed K → ∀ (s : Ω ≃+* Ω) (σ : K ≃+* K) t' (f f' : K[X]), (∀ c, s (algebraMap K Ω c) = algebraMap K Ω (σ c)) → K⟮s t⟯ = K⟮t'⟯ →
  (∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → (V.valuation (s (aeval t f)) = 1 ↔ V.valuation (aeval t' f') = 1)) → s '' ProPTowerField p t f = ProPTowerField p t' f'
def PrimeToPCocycles : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P : Type) [Group G] [Group P] [Finite P] (ρ : G →* MulAut P) (H : Subgroup G) (c : G → P), IsPGroup p P → H.Normal → ¬ p ∣ H.index → (∀ x y, c (x * y) = c x * ρ x (c y)) →
  (∀ h ∈ H, c h = 1) → ∃ a, ∀ x, c x = a * (ρ x a)⁻¹
def UnobstructedLifting : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] (W : Subgroup G) Γ (π π' : G →* E), W = (ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p)).subgroupOf G → Continuous π → Continuous π' → (W ⊓ (WildInertia₂ p).subgroupOf G).map π = Γ → IsFinitelyGeneratedProP p Γ → ProjectiveWithCharacterBasis Γ p →
  (∀ f : Γ →* Multiplicative (ZMod p), IsLocallyConstant f → (∀ w ∈ W, ∀ u v : Γ, v.1 = π w * u * (π w)⁻¹ → f v = f u) → f = 1) → (∀ g, π' g * (π g)⁻¹ ∈ CharacterKernelMod (p ^ 2) (CharacterKernelMod p Γ)) → ∃ β : G ≃ₜ* G, ∀ g, π (β g) = π' g
section
variable (k : Type) [Field k]
def jj : RatFuncAlgebraicClosure₃ k := (tt k ^ 2 - tt k + 1) ^ 3 / (tt k * (1 - tt k)) ^ 2
abbrev CubicJLineGaloisGroup : Type := RatFuncAlgebraicClosure₃ k ≃ₐ[k⟮jj k⟯] RatFuncAlgebraicClosure₃ k
variable {k} {p : ℕ} [Fact p.Prime] (ι : Qb p →+* RatFuncAlgebraicClosure₃ k) (a : Fin 3 → Qb p)
def PermutesCubicRoots (s : CubicJLineGaloisGroup k) (g : G0 p) : Prop := (∀ z, s (ι z) = ι (g z)) ∧ ∃ σ : Equiv.Perm (Fin 3), g ∘ a = a ∘ σ ∧ s (tt k) = cr (![0, 1, tt k] ∘ σ)
def IsCubicValuationSection {E : Type} [Group E] [TopologicalSpace E] (j : CubicJLineGaloisGroup k →* E) {G : Subgroup (G0 p)} (V : ValuationSubring (RatFuncAlgebraicClosure₃ k)) (s : G →* E) : Prop := Continuous s ∧ ∀ g : G, (∃ b : CubicJLineGaloisGroup k, PreservesValuationSubring₃ b V ∧ PermutesCubicRoots ι a b g) ∧ ∀ b : CubicJLineGaloisGroup k, PreservesValuationSubring₃ b V → PermutesCubicRoots ι a b g → j b = s g
end
def IsCubicJLineGroup {p : ℕ} {k E : Type} [Field k] [Group E] [TopologicalSpace E] {S : Finset k} (j : CubicJLineGaloisGroup k →* E) (m : GeometricProPGroup p (pb S) →* E) : Prop := Continuous j ∧ Function.Surjective j ∧ Continuous m ∧ Function.Injective m ∧
  (∀ (u : Au k) (b : CubicJLineGaloisGroup k), (∀ z, b z = u z) → j b = m (mq p _ u)) ∧ j.ker = fixingSubgroup _ (ProPTowerField p (tt k) (pb S))
def Y1 : Prop := ForAllPuncturedBaseLines fun p _ k _ S _ _ _ => (S : Set k) = {0, 1} → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : CubicJLineGaloisGroup k →* E) (m : GeometricProPGroup p (pb S) →* E), IsCubicJLineGroup j m
def ForAllCubicJLineGroups (T : ∀ (p : ℕ) [Fact p.Prime] (k E : Type) [Field k] [Group E] [TopologicalSpace E], (k →+* Qb p) → (Qb p →+* RatFuncAlgebraicClosure₃ k) → (CubicJLineGaloisGroup k →* E) → Subgroup E → Subgroup E → Prop) : Prop := ForAllPuncturedBaseLines fun p _ k _ S e ι q =>
  ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] j m, p ≠ 3 → (S : Set k) = {0, 1} → IsCubicJLineGroup j m → T p k E e ι j (q.ker.map m) ((ProPResidual₃ p ((RootsOfUnityFixer p p).comap q)).map m)
def Tr {p : ℕ} [Fact p.Prime] (G : Subgroup (G0 p)) (a : Fin 3 → Qb p) : Prop := a.Injective ∧ ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin 3), g ∘ a = a ∘ σ
def Y2 : Prop := ForAllCubicJLineGroups fun _ _ k _ _ _ _ e ι j Γ Z => Γ.Normal ∧ Z.Normal ∧ ∀ a V, Tr (EmbeddedFieldGaloisGroup e) a → PlaceLiesOver₇ ι k (tt k) (cr a) V → ∃ s : EmbeddedFieldGaloisGroup e →* _, IsCubicValuationSection ι a j V s
def Y3 : Prop := ForAllCubicJLineGroups fun _ _ k E _ _ _ e ι j Γ _ => ∀ a V (s : EmbeddedFieldGaloisGroup e →* E) (U : OpenNormalSubgroup E), Tr (EmbeddedFieldGaloisGroup e) a → PlaceLiesOver₇ ι k (tt k) (cr a) V → IsCubicValuationSection ι a j V s →
  ∀ᶠ a' in 𝓝 a, Tr (EmbeddedFieldGaloisGroup e) a' → ∃ (V' : _) (s' : EmbeddedFieldGaloisGroup e →* E), PlaceLiesOver₇ ι k (tt k) (cr a') V' ∧ IsCubicValuationSection ι a' j V' s' ∧ ∀ g, s' g * (s g)⁻¹ ∈ Γ ⊓ U.toSubgroup
def Y4 : Prop := ForAllCubicJLineGroups fun p _ k E _ _ _ e ι j Γ Z => ∀ a V (s : EmbeddedFieldGaloisGroup e →* E), Tr (EmbeddedFieldGaloisGroup e) a → PlaceLiesOver₇ ι k (tt k) (cr a) V → IsCubicValuationSection ι a j V s → (∀ i i', ∃ g ∈ EmbeddedFieldGaloisGroup e ⊓ RootsOfUnityFixer p p, g (a i) = a i') →
  (∀ (i i' : ℕ) y, IsFixedBySubgroup₅ (EmbeddedFieldGaloisGroup e ⊓ fixingSubgroup _ (Set.range a)) y → cr a ^ i * (1 - cr a) ^ i' = y ^ p → p ∣ i ∧ p ∣ i') →
  ∃ U : OpenNormalSubgroup E, ∀ s' : EmbeddedFieldGaloisGroup e →* E, Continuous s' → (∀ g, s' g * (s g)⁻¹ ∈ Γ ⊓ U.toSubgroup) → ∃ β : EmbeddedFieldGaloisGroup e ≃ₜ* EmbeddedFieldGaloisGroup e, ∀ g, s (β g) * (s' g)⁻¹ ∈ Z
def Fn {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (e : k →+* Qb p) (ι : Qb p →+* RatFuncAlgebraicClosure₃ k) {M : Type} [Group M] [TopologicalSpace M] (π : M →* CubicJLineGaloisGroup k) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (e' : K →+* Qb p) (f : K[X]) (a : Fin 3 → Qb p) V ι' q', e'.comp (algebraMap k K) = e → a.Injective → f.map e' = ∏ i, (X - C (a i)) → PlaceLiesOver₇ ι k (tt k) (cr a) V → IsActionOnConstants e' ι' (mq p f) q' →
    ∃ i : π.ker ≃ₜ* q'.ker, ∀ y, ∀ g ∈ EmbeddedFieldGaloisGroup e', PreservesValuationSubring₃ (π y) V → PermutesCubicRoots ι a (π y) g → ∃ y', q' y' = g ∧ ∀ u v : π.ker, v.1 = y * u * y⁻¹ → (i v).1 = y' * i u * y'⁻¹
def FT : Prop := ForAllCubicJLineGroups fun p _ k _ _ _ _ e ι _ _ _ => ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (_ : Pf M) (π : M →* CubicJLineGaloisGroup k), Continuous π ∧ Function.Surjective π ∧ IsCenterFreeProPSubgroup p π.ker ∧
  (∀ h, π h (tt k) = tt k → (∀ z, z ^ p = 1 → π h z = z) → ∀ u ∈ π.ker, h * u * h⁻¹ * u⁻¹ ∈ CharacterKernelMod p π.ker) ∧ Fn e ι π
def CubicFamilyGroupExists : Prop := ForAllCubicJLineGroups fun _ _ k _ _ _ _ e ι j _ Z => ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (π : M →* CubicJLineGaloisGroup k), Function.Surjective π ∧ Z.comap (j.comp π) ≤ π.ker ⊔ centralizer π.ker ∧ Fn e ι π
def Q1 : Prop := ForAllPadicFields fun p _ K _ _ => p ≠ 3 → (∃ ω : K, IsPrimitiveRoot ω 3) → ∃ c : K × K × K, IsFullCubic p (cb c)
def Q2 : Prop := ForAllPadicFields fun p _ K _ _ => p ≠ 3 → (¬ ∃ ω : K, IsPrimitiveRoot ω 3) → ∃ c : K × K × K, IsFullCubic p (cb c)
def IsomorphicCubicComplements : Prop := ForAllPadicFields fun _ _ K _ _ => ∀ (f : K[X]) (a b : K), a ^ 2 ≠ 3 * b → {c | Irreducible (cb (a, b, c)) ∧ Nonempty (Localization.Away f ≃+* Localization.Away (cb (a, b, c)))}.Finite
def M5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] (f : K[X]) (a b : RatFuncAlgebraicClosure₃ K), p ≠ 2 → Nonempty (K →+* Qb p) → f ≠ 0 → a ≠ b → aeval a f = 0 → aeval b f = 0 → Pf (GeometricProPGroup p f) ∧ IsHyperbolicCurveProPGroup p (mq p f)
def OfQ : Prop := (NormalClosedSubgroupCover → G1 → G2 → G4 → FX) ∧ (NormalClosedSubgroupCover → M1 → GaloisGroupStatement → ConstantBaseChange₂ → LinearFactorRootsInTower → FX → GenericCurveGroupExists ∧ (TowerDeterminedByCusps → M5 → FT)) ∧ (NormalClosedSubgroupCover → ConstantBaseChange₂ → PuncturedLineFreeProP → M5) ∧ (L1 → L4 → BU → TM → O1 → OpenSubgroupGeneration → PrimeToPCocycles → LF → UnobstructedLifting) ∧ (NormalClosedSubgroupCover → ConstantBaseChange₂ → TowerDeterminedByCusps → Y1 ∧ (L1 → BU → M1 → Y2)) ∧ (M1 → GaloisGroupStatement → BU → NearbyPointSections → PrimeToPCocycles → Y2 → Y3) ∧
  (L1 → BU → O2 → OpenSubgroupGeneration → TrivialOnFrattiniQuotient → M1 → GaloisGroupStatement → LinearFactorRootsInTower → KummerCocyclesExist → Y2 → UnobstructedLifting → Y4) ∧ (L1 → BU → NormalClosedSubgroupCover → HyperbolicCurveGaloisComparison → M5 → TrivialOnFrattiniQuotient → FT → CubicFamilyGroupExists) ∧ (M1 → M5 → HyperbolicCurveGaloisComparison → GaloisGroupStatement → EqualOuterActions → PlaceSectionsExist → DisjointFieldsAndGroups → Y1 → Y2 → Y3 → Y4 → CubicFamilyGroupExists → CubicGroupLocallyConstant) ∧ (L1 → L2 → L3 → Q1 ∧ Q2) ∧ (M5 → Q1 → Q2 → CubicExamplesExist) ∧ (RingHomPreservesConstants → IsomorphicCubicComplements) ∧ (CubicGroupLocallyConstant → CubicExamplesExist → IsomorphicCubicComplements → UncountableCubicComplements)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
