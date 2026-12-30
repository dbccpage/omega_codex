import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.ConstantCurve
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.WordLengthFiltration
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂ FrattiniFrame

noncomputable section

abbrev ClosedCyclicSubgroup₃ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (z : H) : Subgroup H := (Subgroup.zpowers z).topologicalClosure
section
variable {K : Type} [Field K] (p l : ℕ)
def N1 (X : MarkedExtension K 1) (F : HE.GK K) (Q : ℕ) : Prop := Continuous X.π ∧ Function.Surjective X.π ∧ (∀ (g : HE.GK K) (x : HE.Cl K), x ^ Q = x → g x = x) ∧
  (∀ e : X.E, Geo p (X.π e) → ∃ f : X.π.ker, MulAut.conjNormal e (X.c 0) = f * X.c 0 * f⁻¹) ∧ (∀ (e : X.E) (x : X.π.ker), x⁻¹ * MulAut.conjNormal e x ∈ frattiniSeries₂ X.π.ker l 1) ∧
  ∃ (C : MultiplicityOne₂.Cv l) (lab : Fin 1 → HPlace C.k C.L) (al : _) (ph : _) (e : X.E), X.π e = F ∧ IsGenus C.k C.L 1 ∧ MultiplicityOne₂.FrobeniusMarkingWitness X.π X.c C (Set.range lab) lab Q al ph e
def IsCurveModelOfGenus {n : ℕ} (X : MarkedExtension K n) (g : ℕ) : Prop := ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A) (S : Fin n → HPlace (HE.Cl K) L),
  IsHyperbolicCurveData (HE.Cl K) L A g S ∧ ∃ al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* X.π.ker, IsInertiaMarking X.π.ker X.c l S al ∧ ∃ mA : HE.GK K → L ≃+* L,
    (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧ (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧ (∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x}) ∧
    (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧ ∀ (g₁ : HE.GK K) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) → ∃ e : X.E, X.π e = g₁ ∧ MarkingIntertwinesConj X.π.ker l S gh al e
end
def ProTwoExtensionIsCurveOffFinite : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => l = 2 → ∀ X : MarkedExtension K 1, N1 p l X F Q → ∀ S : Set (ValuationSubring K), S.Finite → InertiaInnerOutside X.π S → IsCurveModelOfGenus l X 1
section
variable {H U : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
def IsCuspRootExtension (l : ℕ) (c : H) (j : H →* U) (t : U) (f : Fin 4 → H) : Prop := Continuous j ∧ Function.Injective j ∧ j.range.index = 2 ∧ t ∉ j.range ∧
  (∃ z : H, t * t = j z ∧ ClosedCyclicSubgroup₃ z = ClosedCyclicSubgroup₃ c) ∧ (∀ h : H, ∃ h' ∈ (commutator H).topologicalClosure, t * j h * t⁻¹ = j (h⁻¹ * h')) ∧ ∀ h : H, ∃! i : Fin 4, (f i)⁻¹ * h ∈ frattiniSeries₂ H l 1
def FrattiniRootSubgroup (l : ℕ) (j : H →* U) (t : U) : Subgroup U := (frattiniSeries₂ H l 1).map j ⊔ Subgroup.zpowers t
def IsFourCuspFrobenius (l : ℕ) (P : Subgroup U) (c : Fin 4 → U) (Q : ℕ) (φ : MulAut U) : Prop := ∃ (C : MultiplicityOne₂.Cv l) (lab : Fin 4 → HPlace C.k C.L) (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* P)
    (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)), IsGenus C.k C.L 0 ∧ Function.Injective lab ∧ twFrob Q ph ∧ (∀ i, CurveTraceFormula.phFix ph (lab i) ∧
      ∃ W : towerPlace C.k C.L C.A l (Set.range lab), CurveTraceFormula.lies W (lab i) ∧ ∀ σ, σ ∈ twStab W ↔ (al σ : U) ∈ ClosedCyclicSubgroup₃ (c i)) ∧ ∀ σ σ', twIsConj ph σ σ' → (al σ' : U) = φ (al σ : U)
end
def NGe : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => l = 2 → ∀ X : MarkedExtension K 1, N1 p l X F Q → CgProL l X.π.ker ∧ (∃ x : Fin 2 → X.π.ker, CgFreeOn l x ∧ ClosedCyclicSubgroup₃ (x 0 * x 1 * (x 0)⁻¹ * (x 1)⁻¹) = ClosedCyclicSubgroup₃ (X.c 0)) ∧
  ∃ (U : Type) (_ : Group U) (_ : TopologicalSpace U) (_ : IsTopologicalGroup U) (_ : CompactSpace U) (_ : T2Space U) (_ : TotallyDisconnectedSpace U) (j : X.π.ker →* U) (t : U) (f : Fin 4 → X.π.ker) (φ : MulAut U) (e : X.E), IsCuspRootExtension l (X.c 0) j t f ∧ X.π e = F ∧
    (∀ h : X.π.ker, φ (j h) = j (MulAut.conjNormal e h)) ∧ φ t = t ^ Q ∧ IsFourCuspFrobenius l (FrattiniRootSubgroup l j t) (fun i => j (f i) * t * (j (f i))⁻¹) Q φ
def NIv : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] (x : Fin 2 → H), CgProL l H → CgFreeOn l x → ∀ z : H, z = x 0 * x 1 * (x 0)⁻¹ * (x 1)⁻¹ →
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (Kb : Subgroup Γ) (F : Γ) (Q : ℕ) (α : Γ →* MulAut H) (ι : MulAut H), Kb.Normal → IsClosed (Kb : Set Γ) → (Continuous fun w : Γ × H => α w.1 w.2) → Continuous ι →
  ι z = z → (∀ h : H, h * ι h ∈ (commutator H).topologicalClosure) → (∃ y ∈ ClosedCyclicSubgroup₃ z, ι * ι = MulAut.conj y) → (∀ γ ∈ Kb, α γ z = z) → 2 ≤ Q → α F z = z ^ Q →
  (∃ y ∈ ClosedCyclicSubgroup₃ z, α F * ι = MulAut.conj y * ι * α F) → (∀ Γ' : Subgroup Γ, IsOpen (Γ' : Set Γ) → ∀ (m r : ℕ) (e : Γ → ℤ_[l]), 1 ≤ m → F ^ m ∈ Γ' → 2 ≤ r →
    ContinuousOn e ((Kb ⊓ Γ' : Subgroup Γ) : Set Γ) → (∀ γ ∈ Kb ⊓ Γ', (∀ δ ∈ Kb ⊓ Γ', e (γ * δ) = e γ + e δ) ∧ e (F ^ m * γ * (F ^ m)⁻¹) = ((Q : ℤ_[l]) ^ m) ^ r * e γ) →
      ∀ γ ∈ Kb ⊓ Γ', e γ = 0) → ∀ γ ∈ Kb, α γ * ι = ι * α γ
def IsInvolutionExtensionEmbedding {K : Type} [Field K] (l : ℕ) (X : MarkedExtension K 1) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (ψ : X.E →* E) (j : X.π.ker →* π.ker) (t : π.ker)
    (f : Fin 4 → X.π.ker) : Prop := Continuous π ∧ Continuous ψ ∧ π.comp ψ = X.π ∧ (∀ h : X.π.ker, (j h : E) = ψ h) ∧ IsCuspRootExtension l (X.c 0) j t f
def NUx : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => l = 2 → ∀ X : MarkedExtension K 1, N1 p l X F Q → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (ψ : X.E →* E) (j : X.π.ker →* π.ker) (t : π.ker) (f : Fin 4 → X.π.ker) (e : X.E), IsInvolutionExtensionEmbedding l X π ψ j t f ∧ X.π e = F ∧
  MulAut.conjNormal (ψ e) t = t ^ Q ∧ IsFourCuspFrobenius l (FrattiniRootSubgroup l j t) (fun i => j (f i) * t * (j (f i))⁻¹) Q (MulAut.conjNormal (ψ e))
def IsFourCuspSubextension {K : Type} [Field K] (l : ℕ) {X : MarkedExtension K 1} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (j : X.π.ker →* π.ker) (t : π.ker)
    (f : Fin 4 → X.π.ker) (Z : MarkedExtension K 4) (μ : Z.E →* E) : Prop := Continuous μ ∧ Function.Injective μ ∧ IsOpen (μ.range : Set E) ∧ π.comp μ = Z.π ∧
  (∀ y : π.ker, (y : E) ∈ μ.range ↔ y ∈ FrattiniRootSubgroup l j t) ∧ (List.ofFn Z.c).prod ∈ (commutator Z.π.ker).topologicalClosure ∧ ∀ i, μ (Z.c i) = (j (f i) * t * (j (f i))⁻¹ : π.ker)
def NZp : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => l = 2 → ∀ X : MarkedExtension K 1, N1 p l X F Q → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (ψ : X.E →* E) (j : X.π.ker →* π.ker) (t : π.ker) (f : Fin 4 → X.π.ker) (Z : MarkedExtension K 4) (μ : Z.E →* E),
  IsInvolutionExtensionEmbedding l X π ψ j t f ∧ IsFourCuspSubextension l π j t f Z μ ∧ H1 p l Z F Q ∧ ∀ S : Set (ValuationSubring K), InertiaInnerOutside X.π S → InertiaInnerOutside Z.π S
def NRc : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (Z : MarkedExtension K n) (w : Z.π.ker ≃ₜ* Z.π.ker), H1 p l Z F Q → (∀ i, IsConj (Z.c i) (w (Z.c i))) → MatchesOuterAction Z.π Z.π w F →
  ∃ y : Z.π.ker, ∀ x : Z.π.ker, w x = y * x * y⁻¹
def KleinFourLiftsToTower : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (a : Fin 4 → Option (HE.Cl K)) (τ : Equiv.Perm (Fin 4)), PtNorm a → Fxa a → τ * τ = 1 → (∀ i, τ i ≠ i) →
  ∃ θ : RingAut (MarkedLineTower l a), (∀ x : HE.Cl K, θ (cM l a x) = cM l a x) ∧ (∀ i t j : Fin 4, D3 i t j → θ (Y3 l a i t j) = Y3 l a (τ i) (τ t) (τ j))
def ActsOnLineTower {K : Type} [Field K] (l : ℕ) (X : MarkedExtension K 1) (a : Fin 4 → Option (HE.Cl K)) (act : X.E →* RingAut (MarkedLineTower l a)) : Prop := PtNorm a ∧ Function.Injective act ∧
  (∀ (e : X.E) (x : HE.Cl K), act e (cM l a x) = cM l a (X.π e x)) ∧ (∀ y : MarkedLineTower l a, IsOpen {e : X.E | act e y = y}) ∧
  (∃ H : Subgroup (MarkedLineGaloisGroup l a), H.index = 2 ∧ ∀ θ : RingAut (MarkedLineTower l a), (∃ σ ∈ H, ∀ y, θ y = σ y) ↔ ∃ h ∈ frattiniSeries₂ X.π.ker l 1, θ = act h) ∧ ∃ P₀ : TowerPlaceOfMarkedLine l a,
    (∀ h : X.π.ker, (∀ y : MarkedLineTower l a, act h y ∈ P₀.1 ↔ y ∈ P₀.1) ↔ h ∈ ClosedCyclicSubgroup₃ (X.c 0)) ∧ ∀ P : TowerPlaceOfMarkedLine l a, (∃ i, TowerPlaceLiesOverPoint l a (a i) P ∧ ¬ ∀ σ ∈ twStab P, ∃ h : X.π.ker, ∀ y, σ y = act h y) ∧
      (∃ h : X.π.ker, ∀ y : MarkedLineTower l a, act h y ∈ P.1 ↔ y ∈ P₀.1) ∨ (∀ i, ¬ TowerPlaceLiesOverPoint l a (a i) P) ∧ ∀ h : X.π.ker, (∀ y : MarkedLineTower l a, act h y ∈ P.1 ↔ y ∈ P.1) → h = 1
def NAc : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => l = 2 → ∀ X : MarkedExtension K 1, N1 p l X F Q → (∀ Z : MarkedExtension K 4, H1 p l Z F Q → (∀ S : Set (ValuationSubring K), InertiaInnerOutside X.π S → InertiaInnerOutside Z.π S) →
  ∃ (a : Fin 4 → Option (HE.Cl K)) (al : MarkedLineGaloisGroup l a ≃ₜ* Z.π.ker), IsLineModelWithGoodReduction l Z u a al) → ∃ (a : Fin 4 → Option (HE.Cl K)) (act : X.E →* RingAut (MarkedLineTower l a)), ActsOnLineTower l X a act
def NFx : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => l = 2 → ∀ X : MarkedExtension K 1, N1 p l X F Q → ∀ (a : Fin 4 → Option (HE.Cl K)) (act : X.E →* RingAut (MarkedLineTower l a)), ActsOnLineTower l X a act → IsCurveModelOfGenus l X 1
def TowerActionOfOpenSubgroupWeights : Prop := WeightsOnOpenSubgroup → NGe → NIv → NUx
def TowerActionOfDegreeTwoCoordinates : Prop := AuxiliaryStatementFifteen → HGn → NGe → NUx → NZp
def NRcOf : Prop := AuxiliaryStatementFifteen → HGn → LetterClassAutConjugators → HBl → NRc
def NAcOf : Prop := TowerGroupProperties → NGe → HGn → HIs → NZp → NRc → KleinFourLiftsToTower → NAc
def TowerActionFixedPointReduction : Prop := TowerGroupProperties → NGe → NFx
def ProTwoExtensionCurveReduction : Prop := NAc → NFx → DegreeOnePlaceLaw → ProTwoExtensionIsCurveOffFinite

end

end PuncturedLineSections
end G
end PadicSections
