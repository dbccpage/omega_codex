import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FourthRootStatement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients.H
open Subgroup Polynomial IntermediateField Filter Topology
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
def c4 {F : Type} [Field F] (a : Fin 4 → F) : F := (a 2 - a 0) / (a 1 - a 0)
section
variable (k : Type) [Field k]
def jj : RatFuncAlgebraicClosure₃ k := (tt k ^ 2 + 1) ^ 4 / (tt k * (tt k ^ 2 - 1)) ^ 2
abbrev HarmonicJLineGaloisGroup : Type := RatFuncAlgebraicClosure₃ k ≃ₐ[k⟮jj k⟯] RatFuncAlgebraicClosure₃ k
variable {k} {p : ℕ} [Fact p.Prime] (ι : Qb p →+* RatFuncAlgebraicClosure₃ k) (a : Fin 4 → Qb p)
def IsHarmonicQuadruple : Prop := a.Injective ∧ (a 1 - a 0) * (a 2 - a 3) + (a 1 - a 3) * (a 2 - a 0) = 0
def Tr (G : Subgroup (G0 p)) : Prop := IsHarmonicQuadruple a ∧ ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin 4), g ∘ a = a ∘ σ
def PermutesHarmonicPoints (s : HarmonicJLineGaloisGroup k) (g : G0 p) : Prop := (∀ z, s (ι z) = ι (g z)) ∧ ∃ σ : Equiv.Perm (Fin 4), g ∘ a = a ∘ σ ∧ s (tt k) = c4 (![0, 1, tt k, 2 * tt k / (1 + tt k)] ∘ σ)
def IsHarmonicValuationSection {E : Type} [Group E] [TopologicalSpace E] (j : HarmonicJLineGaloisGroup k →* E) {G : Subgroup (G0 p)} (V : ValuationSubring (RatFuncAlgebraicClosure₃ k)) (s : G →* E) : Prop := Continuous s ∧ ∀ g : G, (∃ b : HarmonicJLineGaloisGroup k, PreservesValuationSubring₃ b V ∧ PermutesHarmonicPoints ι a b g) ∧ ∀ b : HarmonicJLineGaloisGroup k, PreservesValuationSubring₃ b V → PermutesHarmonicPoints ι a b g → j b = s g
end
def IsHarmonicJLineGroup {p : ℕ} {k E : Type} [Field k] [Group E] [TopologicalSpace E] {S : Finset k} (j : HarmonicJLineGaloisGroup k →* E) (m : GeometricProPGroup p (pb S) →* E) : Prop := Continuous j ∧ Function.Surjective j ∧ Continuous m ∧ Function.Injective m ∧
  (∀ (u : Au k) (b : HarmonicJLineGaloisGroup k), (∀ z, b z = u z) → j b = m (mq p _ u)) ∧ j.ker = fixingSubgroup _ (ProPTowerField p (tt k) (pb S))
def Z1 : Prop := ForAllPuncturedBaseLines fun p _ k _ S _ _ _ => (S : Set k) = {0, 1, -1} → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : HarmonicJLineGaloisGroup k →* E) (m : GeometricProPGroup p (pb S) →* E), IsHarmonicJLineGroup j m
def ForAllHarmonicJLineGroups (T : ∀ (p : ℕ) [Fact p.Prime] (k E : Type) [Field k] [Group E] [TopologicalSpace E], (k →+* Qb p) → (Qb p →+* RatFuncAlgebraicClosure₃ k) → (HarmonicJLineGaloisGroup k →* E) → Subgroup E → Subgroup E → Prop) : Prop := ForAllPuncturedBaseLines fun p _ k _ S e ι q =>
  ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] j m, (S : Set k) = {0, 1, -1} → IsHarmonicJLineGroup j m → T p k E e ι j (q.ker.map m) ((ProPResidual₃ p ((RootsOfUnityFixer p p).comap q)).map m)
def Z2 : Prop := ForAllHarmonicJLineGroups fun _ _ k _ _ _ _ e ι j Γ Z => Γ.Normal ∧ Z.Normal ∧ ∀ a V, Tr a (EmbeddedFieldGaloisGroup e) → PlaceLiesOver₇ ι k (tt k) (c4 a) V → ∃ s : EmbeddedFieldGaloisGroup e →* _, IsHarmonicValuationSection ι a j V s
def Z3 : Prop := ForAllHarmonicJLineGroups fun _ _ k E _ _ _ e ι j Γ _ => ∀ a V (s : EmbeddedFieldGaloisGroup e →* E) (U : OpenNormalSubgroup E), Tr a (EmbeddedFieldGaloisGroup e) → PlaceLiesOver₇ ι k (tt k) (c4 a) V → IsHarmonicValuationSection ι a j V s →
  ∀ᶠ a' in 𝓝 a, Tr a' (EmbeddedFieldGaloisGroup e) → ∃ (V' : _) (s' : EmbeddedFieldGaloisGroup e →* E), PlaceLiesOver₇ ι k (tt k) (c4 a') V' ∧ IsHarmonicValuationSection ι a' j V' s' ∧ ∀ g, s' g * (s g)⁻¹ ∈ Γ ⊓ U.toSubgroup
def IsFullHarmonicQuadruple {p : ℕ} [Fact p.Prime] (G : Subgroup (G0 p)) (a : Fin 4 → Qb p) : Prop := (∀ i i', ∃ g ∈ ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p), g (a i) = a i') ∧ ∀ (i i' i'' : ℕ) y r, IsFixedBySubgroup₅ (G ⊓ fixingSubgroup _ (Set.range a)) y →
  IsFixedBySubgroup₅ (ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p)) r → c4 a ^ i * (c4 a - 1) ^ i' * (c4 a + 1) ^ i'' = y ^ p * r → p ∣ i ∧ p ∣ i' ∧ p ∣ i''
def Z4 : Prop := ForAllHarmonicJLineGroups fun _ _ k E _ _ _ e ι j Γ Z => ∀ a V (s : EmbeddedFieldGaloisGroup e →* E), Tr a (EmbeddedFieldGaloisGroup e) → PlaceLiesOver₇ ι k (tt k) (c4 a) V → IsHarmonicValuationSection ι a j V s → IsFullHarmonicQuadruple (EmbeddedFieldGaloisGroup e) a →
  ∃ U : OpenNormalSubgroup E, ∀ s' : EmbeddedFieldGaloisGroup e →* E, Continuous s' → (∀ g, s' g * (s g)⁻¹ ∈ Γ ⊓ U.toSubgroup) → ∃ β : EmbeddedFieldGaloisGroup e ≃ₜ* EmbeddedFieldGaloisGroup e, ∀ g, s (β g) * (s' g)⁻¹ ∈ Z
def Fn {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (e : k →+* Qb p) (ι : Qb p →+* RatFuncAlgebraicClosure₃ k) {M : Type} [Group M] [TopologicalSpace M] (π : M →* HarmonicJLineGaloisGroup k) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (e' : K →+* Qb p) (f : K[X]) (a : Fin 4 → Qb p) d V ι' q', e'.comp (algebraMap k K) = e → IsHarmonicQuadruple a → d ≠ 0 → f.map e' = C d * ∏ i, (X - C (a i)) → PlaceLiesOver₇ ι k (tt k) (c4 a) V → IsActionOnConstants e' ι' (mq p f) q' →
    ∃ i : π.ker ≃ₜ* q'.ker, ∀ y, ∀ g ∈ EmbeddedFieldGaloisGroup e', PreservesValuationSubring₃ (π y) V → PermutesHarmonicPoints ι a (π y) g → ∃ y', q' y' = g ∧ ∀ u v : π.ker, v.1 = y * u * y⁻¹ → (i v).1 = y' * i u * y'⁻¹
def HarmonicGenericGroupExists : Prop := ForAllHarmonicJLineGroups fun p _ k _ _ _ _ e ι _ _ _ => ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (_ : Pf M) (π : M →* HarmonicJLineGaloisGroup k), Continuous π ∧ Function.Surjective π ∧ IsCenterFreeProPSubgroup p π.ker ∧
  (∀ h, π h (tt k) = tt k → (∀ z, z ^ p = 1 → π h z = z) → ∀ u ∈ π.ker, h * u * h⁻¹ * u⁻¹ ∈ CharacterKernelMod p π.ker) ∧ Fn e ι π
def HarmonicFamilyGroupExists : Prop := ForAllHarmonicJLineGroups fun _ _ k _ _ _ _ e ι j _ Z => ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (π : M →* HarmonicJLineGaloisGroup k), Function.Surjective π ∧ Z.comap (j.comp π) ≤ π.ker ⊔ centralizer π.ker ∧ Fn e ι π
def Z0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] (a : Fin 4 → Qb p) (D : Set (Equiv.Perm (Fin 4))) (e : Fin 4 → RatFuncAlgebraicClosure₃ k), IsHarmonicQuadruple a → D = {σ | σ 3 = (σ 0).rev} → e = ![0, 1, tt k, 2 * tt k / (1 + tt k)] →
  (∀ σ, σ ∈ D ↔ IsHarmonicQuadruple (a ∘ σ)) ∧ (∀ s : HarmonicJLineGaloisGroup k, ∃! σ ∈ D, s (tt k) = c4 (e ∘ σ)) ∧ (∀ σ ∈ D, ∃ s : HarmonicJLineGaloisGroup k, (∀ x, IsAlgebraic k x → s x = x) ∧ s (tt k) = c4 (e ∘ σ)) ∧
    (∀ (s : HarmonicJLineGaloisGroup k), ∀ σ ∈ D, s (tt k) = c4 (e ∘ σ) → ∀ i, s (e i) = (e (σ i) - e (σ 0)) / (e (σ 1) - e (σ 0))) ∧ ∀ s : HarmonicJLineGaloisGroup k, p ≠ 2 → Nonempty (k →+* Qb p) → s '' ProPTowerField p (tt k) (X * (X - 1) * (X + 1) : k[X]) = ProPTowerField p (tt k) (X * (X - 1) * (X + 1) : k[X])
def Z5 : Prop := ForAllPadicFields fun p _ K _ _ => ∀ (e : K →ₐ[ℚ_[p]] Qb p) (c x : K) (r w : Qb p), IsFullFourthRootPoint p c x → r ^ 4 = e c → w ^ 2 = -1 → IsFullHarmonicQuadruple (EmbeddedFieldGaloisGroup e.toRingHom) fun i => (![r, w * r, -w * r, -r] i - e x)⁻¹
def Z6 : Prop := ForAllPadicFields fun p _ K _ _ => p % 4 = 3 → ∃ c : K, IsFullFourthRootPoint p c 1
def Z7 : Prop := ForAllPadicFields fun _ _ K _ _ => ∀ (f : K[X]) (c : K), Irreducible (X ^ 4 - C c) → (∀ x, Irreducible (qf c x) ∧ (qf c x).natDegree = 4) ∧ {x | Nonempty (Localization.Away f ≃+* Localization.Away (qf c x))}.Finite
def OfH : Prop := (Z0 → Z1 ∧ Z2 ∧ (Z2 → Z3 ∧ Z4) ∧ HarmonicGenericGroupExists) ∧ (HarmonicGenericGroupExists → HarmonicFamilyGroupExists) ∧ (Z1 → Z2 → Z3 → Z4 → Z5 → HarmonicFamilyGroupExists → FourthRootGroupLocallyConstant) ∧ (Z6 → FourthRootExamplesExist) ∧ (FourthRootGroupLocallyConstant → Z6 → Z7 → UncountablyManyCurvesOneGroup)
theorem fourthRootReduction_join (v : OfH) (z0 : Z0) (z5 : Z5) (z6 : Z6) (z7 : Z7) : FourthRootGroupLocallyConstant ∧ UncountablyManyCurvesOneGroup ∧ FourthRootExamplesExist :=
  have ⟨z1, z2, z3, zt⟩ := v.1 z0
  have ah := v.2.2.1 z1 z2 (z3 z2).1 (z3 z2).2 z5 (v.2.1 zt)
  ⟨ah, v.2.2.2.2 ah z6 z7, v.2.2.2.1 z6⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients.H
