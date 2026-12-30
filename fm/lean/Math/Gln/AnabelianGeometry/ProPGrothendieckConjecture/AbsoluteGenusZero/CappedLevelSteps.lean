import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def DK : Prop := ∀ (p : ℕ) [Fact p.Prime] (k F P N : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [Pf P] [Group N] [TopologicalSpace N]
  (M Y : IntermediateField k F) C (h : Ge M →* P) 𝓘 (i : N →* P), IsHyperbolicCurveProGroup p {p} 𝓘 M C h → Topology.IsOpenEmbedding i → M ≤ Y → (∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) →
  Cv Y ∅ ∧ ∃ f : Ge Y →* N, Function.Surjective f ∧ (∀ (s : Ge Y) (s' : Ge M), (∀ z, s.1 z = s'.1 z) → i (f s) = h s') ∧ Set.BijOn (· ∘ f) (PadicComplexHoms p {x | i x ∈ ⋃₀ 𝓘}) (PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y)))
def MarkedGroupConstantExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Ω' F P : Type) [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F]
  [Group P] [TopologicalSpace P] [Pf P] (ι : Ω →+* PadicAlgCl p) (J : Ω' →+* F) (M : IntermediateField Ω Ω') (M' : IntermediateField (PadicAlgCl p) F) C (h : Ge M →* P) 𝓘, p ≠ 2 →
  (∀ c, J (algebraMap Ω Ω' c) = algebraMap _ F (ι c)) → IsHyperbolicCurveProGroup p {p} 𝓘 M C h → Cv M' ∅ → M' = adjoin _ (J '' M) → ∃ (r : Ge M' →* Ge M) (C' : _), (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ IsHyperbolicCurveProGroup p {p} 𝓘 M' C' (h.comp r)
def CurveAtPlaceOfCurve : Prop := ForAllGenusZeroExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ X => IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom → IsCurveAtPadicPlace X
def GeometricExtensionMotivicLayers : Prop := ForAllGenusZeroExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ X => IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom → HasMotivicLayers X
def PuncturedLineExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], p ≠ 2 → ∃ (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P)
  (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (X : Mx (cy p K Ω) 0 (n + 3) P E), IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom
def CurveGroupCharacterization : Prop := ∀ (p : ℕ) [Fact p.Prime], WildCyclicCoverRigidity p → AA p fun _ v c m => c ↔ m ∧ v
def GenusZeroExamplesExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], p ≠ 2 → ∃ (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P)
  (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (X : Mx (cy p K Ω) 0 (n + 3) P E), HasMotivicLayers X ∧ IsCurveAtPadicPlace X
theorem curveGroupCharacterization_of (zl : GenusZeroOfWildRigidity) (nv : CurveAtPlaceOfCurve) (nt : GeometricExtensionMotivicLayers) : CurveGroupCharacterization := by
  intro p _ ln n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X I p2 e
  refine ⟨fun c => ?_, fun h => zl p ln n K Ω P E X I p2 e h.1 h.2⟩
  subst e
  exact ⟨nt p n K Ω P E X p2 c, nv p n K Ω P E X p2 c⟩
theorem genusZeroExamplesExist_of (ze : PuncturedLineExample) (nv : CurveAtPlaceOfCurve) (nt : GeometricExtensionMotivicLayers) : GenusZeroExamplesExist := by
  intro p _ n K Ω _ _ _ _ _ p2
  obtain ⟨P, E, _, _, _, _, _, _, X, c⟩ := ze p n K Ω p2
  exact ⟨P, E, _, _, ‹_›, _, _, ‹_›, X, nt p n K Ω P E X p2 c, nv p n K Ω P E X p2 c⟩
theorem curveGroupsExist_of (ze : PuncturedLineExample) (p : ℕ) [Fact p.Prime] : CurveGroupsExist p := fun p2 h => by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨P, E, _, _, _, _, _, _, X, c⟩ := ze p 0 ℚ (AlgebraicClosure ℚ) p2
  exact h 0 ℚ _ P E X _ p2 rfl c
def OfN : Prop := (MarkedGroupConstantExtension → CurveAtPlaceOfCurve) ∧ (DK → GeometricExtensionMotivicLayers)
end ProPGrothendieck.AbsoluteGenusZero
