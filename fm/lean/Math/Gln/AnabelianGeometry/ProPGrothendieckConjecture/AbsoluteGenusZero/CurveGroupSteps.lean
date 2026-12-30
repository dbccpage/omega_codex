import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {K Ω P E κ : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {χ : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ} (X : Mx χ 0 r P E)
  (k : Type) [Field k] [Field κ] [Algebra k κ] (ι : Ω →+* κ) (d : (Ω ≃ₐ[K] Ω) → E)
section
variable {k} {F : Type} [Field F] [Algebra k F] {M : IntermediateField k F} (θ : κ →ₐ[k] F) (h : Ge M →* P) (i : (F ≃ₐ[M] F) →* E)
def IsGroupOfCurve₂ : Prop := (∃ C, IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups X.S) M C h) ∧ Continuous i ∧ (∀ s, X.j (h s) = i s.1) ∧ ∀ s y, θ (ι (X.π (i s) y)) = s (θ (ι y))
def IsRationalPointSection : Prop := ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants k V ∧ InertiaImage h V = {1} ∧ (∀ s : F ≃ₐ[M] F, (∀ z, s z ∈ V ↔ z ∈ V) → d (X.π (i s)) = i s) ∧
  ∀ σ : κ ≃ₐ[k] κ, ∃ s : F ≃ₐ[M] F, (∀ z, s z ∈ V ↔ z ∈ V) ∧ ∀ y, θ (σ y) = s (θ y)
end
def IsCurveGroupOver₂ : Prop := ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F) (M : IntermediateField k F) (θ : κ →ₐ[k] F) (h : Ge M →* P) (i : _), IsGroupOfCurve₂ X ι θ h i
def IsPointSectionOver : Prop := ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F) (M : IntermediateField k F) (θ : κ →ₐ[k] F) (h : Ge M →* P) (i : _), IsGroupOfCurve₂ X ι θ h i ∧ IsRationalPointSection X d θ h i
def ConjugationActionCondition : Prop := IsHyperbolicCurveOuterAction p {p} (CuspidalInertiaGroups X.S) fun (σ : κ ≃ₐ[k] κ) c => ∃ e, (∀ y, ι (X.π e y) = σ (ι y)) ∧ ∀ x, X.j (c x) = e * X.j x * e⁻¹
def IsPointSectionAtPlace : Prop := ∃ (L κ : Type) (_ : Field L) (_ : Algebra ℚ_[p] L) (_ : Field κ) (_ : Algebra L κ) (ι : Ω →+* κ), FiniteDimensional ℚ_[p] L ∧ IsAlgClosure L κ ∧
  (∀ a : K, ι (algebraMap K Ω a) ∈ (algebraMap L κ).range) ∧ IsPointSectionOver X L ι d
end
def ForAllSectionsWithMovingCusp (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω P E P' E' : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group P'] [TopologicalSpace P'] [Group E'] [TopologicalSpace E'],
    Mx (cy p K Ω) 0 r P E → ((Ω ≃ₐ[K] Ω) → E) → Mx (cy p K Ω) 0 (r + 1) P' E' → Prop) : Prop := ForAllGenusZeroExtensions fun p _ r K Ω P E _ _ _ _ _ _ _ X =>
  ∀ (P' E' P'' E'' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P''] [TopologicalSpace P''] [Pf P''] [Group E''] [TopologicalSpace E''] [Pf E'']
    (d : (Ω ≃ₐ[K] Ω) →* E) (A : AddedCusp X d P' E') (U : AddedCusp X (MonoidHom.id E) P'' E'') α (N : Mx (cy p K Ω) 0 (r + 1) P' E'), Continuous d → (∀ g, X.π (d g) = g) → IsAddedCuspEquivariantIso A U d ⊤ α →
    N.S = A.N.S → N.j = A.N.j → N.π = A.N.π → T p r K Ω P E P' E' X d N
def SectionLocalGlobalCriterion : Prop := ForAllSectionsWithMovingCusp fun p _ _ K Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X d N => WildCyclicCoverRigidity p → (IsPointSectionOver X K (.id Ω) d ↔ HasMotivicLayers N ∧ IsPointSectionAtPlace X d)
def SectionCriterionOnCurve : Prop := ForAllSectionsWithMovingCusp fun p _ _ K Ω P _ _ _ _ _ _ _ _ _ _ _ _ _ _ X d N => WildCyclicCoverRigidity p → ∀ (F : Type) [Field F] [Algebra K F] [IsAlgClosed F] (M : IntermediateField K F) (θ : Ω →ₐ[K] F) (h : Ge M →* P) i,
  IsGroupOfCurve₂ X (.id Ω) θ h i → (IsRationalPointSection X d θ h i ↔ HasMotivicLayers N ∧ IsPointSectionAtPlace X d)
def PointSectionsExist : Prop := ∀ q n : ℕ, q.Prime → q ≠ 2 → ¬ ForAllSectionsWithMovingCusp fun p _ r K Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X d _ => p = q → r = n + 3 → ¬ IsPointSectionOver X K (.id Ω) d
def HasLargeCyclotomicCharacter (p : ℕ) [Fact p.Prime] (K k : Type) {Ω κ : Type} [Field K] [Field Ω] [Algebra K Ω] [Field k] [Field κ] [Algebra k κ] (ι : Ω →+* κ) : Prop := IsAlgClosure k κ ∧
  (∀ a : K, ι (algebraMap K Ω a) ∈ (algebraMap k κ).range) ∧ Nonempty (κ →+* PadicAlgCl p) ∧ ∃ σ, ¬ IsOfFinOrder (cy p k κ σ)
def PuncturedLineGeneratorStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ], (NumberField k ∨ ∃ _ : Algebra ℚ_[p] k, FiniteDimensional ℚ_[p] k) →
  Nonempty (κ →+* PadicAlgCl p) ∧ ∃ σ, ¬ IsOfFinOrder (cy p k κ σ)
def CurveGroupIffAction : Prop := ForAllGenusZeroExtensions fun p _ _ K Ω _ _ _ _ _ _ _ _ _ X => (IsCurveGroupOver₂ X K (.id Ω) ↔ IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom) ∧
  ∀ (k κ : Type) [Field k] [Field κ] [Algebra k κ] (ι : Ω →+* κ), HasLargeCyclotomicCharacter p K k ι → (ConjugationActionCondition X k ι ↔ IsCurveGroupOver₂ X k ι)
def PointOfFilledCusp : Prop := ForAllSectionsWithMovingCusp fun p _ _ K Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X d N => ∀ (k κ : Type) [Field k] [Field κ] [Algebra k κ] (ι : Ω →+* κ), HasLargeCyclotomicCharacter p K k ι → IsCurveGroupOver₂ N k ι → IsPointSectionOver X k ι d
def CurveLessPointStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (k κ P E : Type) [Field k] [Field κ] [Algebra k κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p k κ) 0 (n + 3) P E)
  (d : (κ ≃ₐ[k] κ) →* E), p ≠ 2 → HasLargeCyclotomicCharacter p k k (.id κ) → (∀ g, X.π (d g) = g) → IsPointSectionOver X k (.id κ) d → ∃ (P' E' : Type) (_ : Group P') (_ : TopologicalSpace P') (_ : Pf P') (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E')
    (A : AddedCusp X d P' E'), IsCurveGroupOver₂ A.N k (.id κ) ∧ IsImageOfCurveGroupOver A.N ⊤
def ExtensionBaseChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (B B' P E P' E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (χ : B →* ℤ_[p]ˣ) (χ' : B' →* ℤ_[p]ˣ) (ρ : B' →* B) (X : Mx χ 0 r P E) (U : AddedCusp X (MonoidHom.id E) P' E'), Continuous ρ → χ' = χ.comp ρ → ∃ (D D' : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (_ : Group D') (_ : TopologicalSpace D') (_ : Pf D')
    (Y : Mx χ' 0 r P D) (W : AddedCusp Y (MonoidHom.id D) P' D') (m : D →* E) (m' : D' →* E'), Y.S = X.S ∧ W.N.S = U.N.S ∧ W.φ = U.φ ∧ Topology.IsEmbedding (fun x => (m x, Y.π x)) ∧
      (∀ e b, X.π e = ρ b ↔ ∃ x, m x = e ∧ Y.π x = b) ∧ (∀ q, m (Y.j q) = X.j q) ∧ (∀ q, m' (W.N.j q) = U.N.j q) ∧ ∀ x, U.N.π (m' x) = m (W.N.π x)
def PointSectionComparison : Prop := ForAllSectionsWithMovingCusp fun p _ _ K Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X d N => ∀ (k κ : Type) [Field k] [Field κ] [Algebra k κ] (ι : Ω →+* κ), HasLargeCyclotomicCharacter p K k ι → IsPointSectionOver X k ι d → ConjugationActionCondition N k ι
def CurveUniqueness₂ : Prop := ForAllGenusZeroExtensions fun _ _ _ K Ω P _ _ _ _ _ _ _ _ X => ∀ d (F : Type) [Field F] [Algebra K F] [IsAlgClosed F] (M : IntermediateField K F) (θ : Ω →ₐ[K] F) (h : Ge M →* P) i,
  IsGroupOfCurve₂ X (.id Ω) θ h i → IsPointSectionOver X K (.id Ω) d → IsRationalPointSection X d θ h i
theorem sectionLocalGlobalCriterion_of (zi : CurveGroupCharacterization) (ch : PuncturedLineGeneratorStatement) (cg : CurveGroupIffAction) (gp : PointOfFilledCusp) (pc : PointSectionComparison) : SectionLocalGlobalCriterion := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 P' E' P'' E'' _ _ _ _ _ _ _ _ _ _ _ _ d A U α N a b c e f g ln
  have cg := cg p (n + 1) K Ω P' E' N p2
  have q : ∀ (k κ : Type) [Field k] [Field κ] [Algebra k κ] (ι : Ω →+* κ), HasLargeCyclotomicCharacter p K k ι → (IsPointSectionOver X k ι d ↔ ConjugationActionCondition N k ι) := fun k κ _ _ _ ι h =>
    ⟨pc p n K Ω P E X p2 P' E' P'' E'' d A U α N a b c e f g k κ ι h, fun x => gp p n K Ω P E X p2 P' E' P'' E'' d A U α N a b c e f g k κ ι h ((cg.2 k κ ι h).1 x)⟩
  have bk : HasLargeCyclotomicCharacter p K K (.id Ω) := ⟨‹_›, fun a => ⟨a, rfl⟩, ch p K Ω (.inl ‹_›)⟩
  refine ((q K Ω _ bk).trans ((cg.2 K Ω _ bk).trans cg.1)).trans ((zi p ln (n + 1) K Ω P' E' N _ p2 rfl).trans (and_congr_right fun _ => ⟨?_, ?_⟩))
  all_goals rintro ⟨L, κ, _, _, _, _, ι, u, v, w, x⟩
  · exact ⟨L, κ, _, _, _, _, ι, u, v, w, (q L κ ι ⟨v, w, ch p L κ (.inr ⟨_, u⟩)⟩).2 x⟩
  · exact ⟨L, κ, _, _, _, _, ι, u, v, w, (q L κ ι ⟨v, w, ch p L κ (.inr ⟨_, u⟩)⟩).1 x⟩
theorem sectionCriterionOnCurve_of (zs : SectionLocalGlobalCriterion) (tx : CurveUniqueness₂) : SectionCriterionOnCurve := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 P' E' P'' E'' _ _ _ _ _ _ _ _ _ _ _ _ d A U α N a b c e f g ln F _ _ _ M θ h i gi
  exact Iff.trans ⟨fun x => ⟨F, _, _, ‹_›, M, θ, h, i, gi, x⟩, tx p n K Ω P E X p2 d F M θ h i gi⟩ (zs p n K Ω P E X p2 P' E' P'' E'' d A U α N a b c e f g ln)
def OfS : Prop := (CurveLessPointStatement → ExtensionBaseChange → PointSectionComparison) ∧ (CurveGroupIffAction → CurveUniqueness₂) ∧ (PuncturedLineGeneratorStatement → CurveGroupIffAction → PointOfFilledCusp → PointSectionsExist)
end ProPGrothendieck.AbsoluteGenusZero
