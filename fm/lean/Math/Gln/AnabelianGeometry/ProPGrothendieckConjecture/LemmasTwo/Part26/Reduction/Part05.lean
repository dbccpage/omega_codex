import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
open ProPGrothendieck.CurveTowers.X.E (HasEnoughLayers)
open AbsoluteGrothendieck.L0 (Qb)
def CharacterConditionAlongHom (p : ℕ) [Fact p.Prime] {V W : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] (f : V →* W) (A : (V →* ℂ_[p]) → Prop) : Prop := ∃ (e : V →* Multiplicative ℤ_[p]) (k : ℕ), Continuous e ∧
  ∀ l : W →* Multiplicative ℤ_[p], Continuous l → ∀ᶠ m in atTop, ∃ θ ψ, IsPrimitiveRoot θ (p ^ m) ∧ (∀ y, ψ y = θ ^ ((e y).toAdd + p ^ k * (l (f y)).toAdd).appr m) ∧ A ψ
def SmoothVectorsAlongTorus : Prop := CurveTowers.ForAllActionsAgreeingOnCompact fun p _ Y _ _ _ ρ ρ' G => ∀ (Z : ClosedProPSurfaceGroup p) (f : Y.Q →* Z.Q), Continuous f → CharacterConditionAlongHom p (f.comp (⊤ : Subgroup _).subtype) (ActionPairRelation ⊤ · ρ ρ') → ∃ m ≠ 0, ∀ P,
  P = Subgroup.closure ((· ^ m) '' {k ∈ G | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y}) → ∀ u ∈ ⁅P, P⁆, ∀ a κ (k : Z.Q →* Z.Q), κ = ρ a * (ρ' a)⁻¹ → Continuous k → (∀ y, f (ρ a y) = k (f y)) →
    ∀ ψ : Z.Q →* ℂ_[p], Continuous ψ → ∀ c ∈ ContinuousTwistedCocycles (ψ.comp f), ∀ y ∈ commutator Y.Q, c (κ (u y)) = c (u (κ y))
def AnalyticQuotientKernelDetects : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (κ : D →* MulAut Y.Q) (U : OpenSubgroup D) (e m n : ℕ) (τ : U.toSubgroup →* Matrix (Fin e) (Fin e) ℤ_[p])
  (s : MulAut Y.Q) (P : Subgroup U.toSubgroup), (Continuous fun z : D × Y.Q => κ z.1 z.2) → MulAut.conj.range ≤ κ.range → ActsIrreduciblyOnLayer p (cs κ.range) ⊤ → DetectsOrderPTranslations p (cs κ.range) ⊤ → Continuous τ → m ≠ 0 → n ≠ 0 → Continuous s →
  P = Subgroup.closure ((· ^ m) '' (τ.ker : Set U.toSubgroup)) → (∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, (p : ℤ_[p]) ^ 2 ∣ (l (s y)).toAdd - (l y).toAdd) →
  (∀ u ∈ ⁅P, P⁆, ∀ ψ : Y.Q →* ℂ_[p], Continuous ψ → ψ ^ n ≠ 1 → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator Y.Q, c (s (κ u.1 y)) = c (κ u.1 (s y))) → ∀ c ∈ ContinuousTwistedCocycles (1 : Y.Q →* ℂ_[p]), ∀ y, c (s y) = c y
def ProPQuotientCocyclesPass : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] g (a b : Fin g → V), p ≠ 2 → IsProPSurfaceGroup p a b →
  ∃ (Y : ClosedProPSurfaceGroup p) (r : V →* Y.Q), Y.g = g ∧ Continuous r ∧ Function.Surjective r ∧ r.ker = sInf {U : Subgroup V | U.Normal ∧ IsOpen (U : Set V) ∧ ∃ e, U.index = p ^ e} ∧
    (∀ ψ : Y.Q →* ℂ_[p], IsLocallyConstant ψ → ∀ c ∈ ContinuousTwistedCocycles (ψ.comp r), ∃ c' ∈ ContinuousTwistedCocycles ψ, c = c' ∘ r) ∧ ∀ (A : Type) [Group A] [TopologicalSpace A] (σ : A →* MulAut V), (Continuous fun z : A × V => σ z.1 z.2) →
      ∃ ρ : A →* MulAut Y.Q, (Continuous fun z : A × Y.Q => ρ z.1 z.2) ∧ ∀ a y, r (σ a y) = ρ a (r y)
def LayerFromLayer : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (P A D : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (q : P →* Y.Q) (σ σ' : A →* MulAut P) (ρ ρ' : A →* MulAut Y.Q) (i : D →* A) (O : OpenSubgroup P) (S : OpenSubgroup Y.Q) (f : O.toSubgroup →* S.toSubgroup) g (a b : Fin g → O.toSubgroup),
  Continuous q → Function.Surjective q → (Continuous fun z : A × P => σ z.1 z.2) → (Continuous fun z : A × P => σ' z.1 z.2) → (∀ a y, q (σ a y) = ρ a (q y) ∧ q (σ' a y) = ρ' a (q y)) → Continuous i → σ.comp i = σ'.comp i →
  MulAut.conj.range ≤ (σ.comp i).range → IsProPSurfaceGroup p a b → (∀ y, f y = q y) → ActsIrreduciblyOnLayer p (cs (ρ.comp i).range) S.toSubgroup → DetectsOrderPTranslations p (cs (ρ.comp i).range) S.toSubgroup → CharacterConditionAlongHom p f (ActionPairRelation O.toSubgroup · σ σ') → ActionPairRelation (p := p) S.toSubgroup 1 ρ ρ'
section
variable {p : ℕ} [Fact p.Prime] {Ω P : Type} [Field Ω] [Algebra (Qb p) Ω] [Group P] [TopologicalSpace P] {M : IntermediateField (Qb p) Ω} (h : Ge M →* P)
def InertiaSurjectsOnQuotient (v : AbsoluteValue Ω ℝ) (S : Subgroup P) : Prop := ∀ y, ∃ u : Ge M, (∀ a, v a ≤ 1 → v (u.1 a - a) < 1) ∧ y * (h u)⁻¹ ∈ S
def IsRadicalCoveringWithTails (n : ℕ) (T : Finset Ω) (O : Subgroup P) (ψ : O →* ℂ_[p]) : Prop := ∃ (L : Subfield Ω) (B : Finset Ω) (y : Ω) (ζ : L) (d : Ge M) (o : h d ∈ O) (m : ℕ), T ⊆ B ∧
  L = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧ (∀ u, h u ∈ O ↔ ∀ z ∈ L, u.1 z = z) ∧ y ≠ 0 ∧ y ^ p ^ (m + 1) ∈ L ∧ IsPrimitiveRoot ζ (p ^ (m + 1)) ∧ d.1 y = ζ * y ∧
  IsPrimitiveRoot (ψ ⟨_, o⟩) (p ^ (m + 1)) ∧ (∀ u (o' : h u ∈ O), ψ ⟨_, o'⟩ = 1 ↔ u.1 y = y) ∧ CurveTowers.M.HasConjugateTails {γ | ∀ z ∈ L, γ z = z} (adjoin (Qb p) (insert y L)) d.1.toRingEquiv m n
def RamifiedLayersHaveCharacters (g : ℕ) (v : AbsoluteValue Ω ℝ) : Prop := ∀ (T : Finset Ω) (S : OpenSubgroup P), adjoin (Qb p) (T : Set Ω) = M → (MaxProPUnramifiedKernel M ∅ p).map h ≤ S → InertiaSurjectsOnQuotient h v S →
  ∃ (O : OpenSubgroup P) (le : O.toSubgroup ≤ S), CharacterConditionAlongHom p (Subgroup.inclusion le) (IsRadicalCoveringWithTails h (O.toSubgroup.index * (2 * g - 2)) T O.toSubgroup)
end
def CenterlessWithSurfaceGroupLayers : Prop := ForallGroupOfCompleteCurve fun _ _ g _ P _ _ _ _ _ _ _ => Subgroup.center P = ⊥ ∧ ∀ (O : OpenSubgroup P) l, l.Prime → ∃ a b : Fin (O.toSubgroup.index * (g - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup l a b
def EnoughRamifiedLayers : Prop := ForallGroupOfCompleteCurve fun p _ _ _ P _ _ _ _ _ M h => ∀ v (Y : ClosedProPSurfaceGroup p) (q : P →* Y.Q), HasGoodReductionAt₂ M v → HyperbolicCurves.IsProPCurveGroup p ∅ (q.comp h) → HasEnoughLayers p (InertiaSurjectsOnQuotient (q.comp h) v)
def TailsGiveRigidCharacters₂ : Prop := ForallGaloisExtensionData fun p _ g _ _ Ω P _ _ _ _ _ _ _ _ _ _ _ M ι h j π => IsMotivicExtension p j π → ∃ T : Finset Ω, adjoin (Qb p) (T : Set Ω) = M ∧
  ∀ (O : OpenSubgroup P) ψ, IsRadicalCoveringWithTails h (O.toSubgroup.index * (2 * g - 2)) T O.toSubgroup ψ → ActAlikeOnCohomology ι h j π O.toSubgroup ψ
def RamifiedLayerConclusion : Prop := ForallGaloisExtensionData fun p _ _ K κ _ P E _ _ _ _ _ _ _ _ _ _ M ι h j π => ∀ (Y : ClosedProPSurfaceGroup p) (q : P →* Y.Q) (R : Subgroup Y.Q → Prop), HyperbolicCurves.IsProPCurveGroup p ∅ (q.comp h) → HasEnoughLayers p R →
  (∀ S : OpenSubgroup Y.Q, R S → ∃ (O : OpenSubgroup P) (le : O.toSubgroup ≤ S.toSubgroup.comap q), CharacterConditionAlongHom p (Subgroup.inclusion le) (ActAlikeOnCohomology ι h j π O.toSubgroup)) →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] (φ : E →* E') (π' : E' →* (κ ≃ₐ[K] κ)), Continuous φ → Function.Surjective φ → φ.ker = (MaxProPUnramifiedKernel M ∅ p).map (j.comp h) → π'.comp φ = π → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π'
def SingleOrbitStatement : Prop := ForallGroupOfCompleteCurve fun _ _ g _ _ _ _ _ _ _ M h => ∀ v, HasGoodReductionAt₂ M v → RamifiedLayersHaveCharacters h g v
def O0 : Prop := ForallGroupOfCompleteCurve fun p _ g _ _ _ _ _ _ _ M h => ¬ p ∣ g - 1 → ∀ v, HasGoodReductionAt₂ M v → RamifiedLayersHaveCharacters h g v
def OfE : Prop := (SmoothVectorsLemma → SmoothVectorsAlongTorus) ∧ (IR.NormalSubgroupsSpanEqually → IR.B1 → IR.T3 → AnalyticQuotientKernelDetects) ∧ (SmoothVectorsAlongTorus → AnalyticQuotientKernelDetects → ProPQuotientCocyclesPass → LayerFromLayer) ∧ (CenterlessWithSurfaceGroupLayers → ProPQuotientCocyclesPass → M.LC → TailsGiveRigidCharacters₂) ∧ (L1 → X.E.L2 → LayerAuxiliaryLemma → E2 → E3 → CenterlessWithSurfaceGroupLayers → LayerFromLayer → RamifiedLayerConclusion) ∧ (CenterlessWithSurfaceGroupLayers → ProPQuotientCocyclesPass → EnoughRamifiedLayers → TailsGiveRigidCharacters₂ → RamifiedLayerConclusion → (SingleOrbitStatement → TA) ∧ (O0 → T0))
end ProPGrothendieck.MotivicMarkedExtensions.T1
