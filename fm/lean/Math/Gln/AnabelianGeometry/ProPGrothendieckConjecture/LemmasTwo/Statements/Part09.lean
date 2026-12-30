import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Matrix
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open Subgroup (centralizer)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (j : Q →* E) (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p)
def IsFiniteIndexLocalAction : Prop := p ≠ 2 ∧ ProP p Q ∧ Continuous j ∧ Injective j ∧ Continuous r ∧ IsOpen (r.range : Set (padicAbsGaloisGroup p)) ∧ r.comp j = 1 ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
  (∀ᶠ e in 𝓝 1, r e = 1 → e ∈ j.range) ∧ ∀ e, r e = 1 → ∃ k, e ^ p ^ k ∈ j.range
def SubgroupFunctionCondition (O : Subgroup Q) (m : ℕ) (ψ : Q → ℂ_[p]) : Prop := IsZeroExtendedHom O ψ ∧ ∀ᶠ e in 𝓝 1, ∀ y, ψ (κ e y) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • ψ y
def HasWeightsZeroOneKilling (O : Subgroup Q) (J : Set Q) : Prop := ∀ F, IsZeroExtendedHom O F → (∀ x ∈ J, F x = 0) → F ∈ Submodule.span ℂ_[p] {ψ | (∀ x ∈ J, ψ x = 0) ∧ ∃ m ≤ 1, SubgroupFunctionCondition κ r O m ψ}
def DifferenceIsCoboundary (ψ : Q → ℂ_[p]) (S S' : Subgroup E) : Prop := ∃ b, ∀ᶠ z in 𝓝 (1 : E × Q), z.1 ∈ S → j z.2 * z.1 ∈ S' → ψ z.2 = r z.1 • b - b
def FirstSubgroupCondition (S : Subgroup E) : Prop := IsClosed (S : Set E) ∧ r '' S ∈ 𝓝 1
def AssociatedSubgroup (y : Q) : Subgroup E := Subgroup.normalizer ((Cyc y).map j : Set E)
def SurfaceGroupCondition {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) : Prop := 2 ≤ 2 * g + n ∧ ∀ᶠ e in 𝓝 1, ∀ i, IsConj (S.c i (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ))) (κ e (S.c i (ofAdd 1)))
def ExtensionElementCondition (t : E) : Prop := r t = 1 ∧ orderOf t = p
def Tq (t : E) : Prop := ExtensionElementCondition r t ∧ ∀ d, κ t d = d → d = 1
def SectionsDifferByBoundary (A : E → Prop) : Prop := ∀ ψ t t', SubgroupFunctionCondition κ r ⊤ 0 ψ → A t → A t' → DifferenceIsCoboundary j r ψ (centralizer {t}) (centralizer {t'})
def Fn (𝓙 : Set (Set Q)) : Prop := TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓙) ∧ ∃ U : OpenSubgroup E, MarkedSurfaceGroups.ActsAsOnCurve p κ r U {p} 𝓙
def SetFamilySubgroupCondition (𝓙 : Set (Set Q)) (S : Subgroup E) : Prop := (∃ t, Tq κ r t ∧ S ≤ centralizer {t}) ∨ ∃ y ∈ ⋃₀ 𝓙, y ≠ 1 ∧ S ≤ AssociatedSubgroup j y
def Gd (g : ℕ) : Prop := ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q (k + 1) 0) (U : OpenSubgroup E), G.Good p Fin.elim0 g ∧ G.Rig ∧ (∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) ∧ ∀ v, ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p),
  FiniteDimensional ℚ_[p] L ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) fun (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) c => ∃ e ∈ U, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d
def CuspsFiniteOrderUnder {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) {E' : Type} [Group E'] [TopologicalSpace E'] (r' : E' →* padicAbsGaloisGroup p) (f : E →* E') : Prop := r.ker = j.range ∧ SurfaceGroupCondition κ r S ∧ Continuous f ∧ r'.comp f = r ∧
  ∃ (φ : Q →ₜ* r'.ker) (a : _), OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ a ∧ (∀ q, φ q = f (j q)) ∧ ∀ i, a i ≠ 0
end
def ForallLocalGaloisExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → (E →* padicAbsGaloisGroup p) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] j κ r, IsFiniteIndexLocalAction j κ r → T p Q E j κ r
def ForallLocalActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E], (Y.Q →* E) → (E →* MulAut Y.Q) → (E →* padicAbsGaloisGroup p) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [Pf E] j κ r, IsFiniteIndexLocalAction j κ r → T p Y E j κ r
def ForallExtensionMorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P E Q E' : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group E] [TopologicalSpace E] [Group Q] [TopologicalSpace Q] [Group E'] [TopologicalSpace E'],
    CuspidalExtension.ProPSurfaceGroup p g (n + 1) P → (P →* E) → (E →* MulAut P) → (E →* padicAbsGaloisGroup p) → (Q →* E') → (E' →* MulAut Q) → (E' →* padicAbsGaloisGroup p) → (E →* E') → Prop) : Prop := ForallLocalGaloisExtensions fun p _ P E _ _ _ _ _ j κ r =>
  ∀ g n S (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E' : Type) [Group E'] [TopologicalSpace E'] [Pf E'] j' κ' r' f, IsFiniteIndexLocalAction j' κ' r' → CuspsFiniteOrderUnder j κ r S r' f → T p g n P E Y.Q E' S j κ r j' κ' r' f
def CurveGraphClaim : Prop := ForallLocalGaloisExtensions fun _ _ _ _ _ _ _ _ _ j κ r => ∀ ψ S S', SubgroupFunctionCondition κ r ⊤ 0 ψ → DifferenceIsCoboundary j r ψ S S' → DifferenceIsCoboundary j r ψ S' S ∧ (∀ S'', FirstSubgroupCondition r S' → DifferenceIsCoboundary j r ψ S' S'' → DifferenceIsCoboundary j r ψ S S'') ∧ ∀ q, DifferenceIsCoboundary j r ψ S (S'.map (MulAut.conj (j q)).toMonoidHom)
def SecondStepRelation : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (σ : Q →* Q) (u : ℤ_[p]) (t : Fin (n + 1) → Q) (l m : Q → ℂ_[p]), Continuous σ →
  (∀ i, σ (S.c i (ofAdd 1)) = t i * S.c i (ofAdd u) * (t i)⁻¹) → IsZeroExtendedHom ⊤ l → IsZeroExtendedHom ⊤ m → (∀ i, m (S.c i (ofAdd 1)) = 0) → ∑ i, (m (σ (S.a i)) * l (σ (S.b i)) - m (σ (S.b i)) * l (σ (S.a i))) =
    zC p u * (∑ i, (m (S.a i) * l (S.b i) - m (S.b i) * l (S.a i)) - ∑ i, m (t i) * l (S.c i (ofAdd 1)))
def TA : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (r : E →* padicAbsGaloisGroup p) (c : E → ℂ_[p]), p ≠ 2 → Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → Continuous c →
  (∀ e, r e = 1 → c e = 0) → (∀ e e', c (e * e') = c e + zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • c e') → FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range c)) →
  ∃ b, ∀ᶠ e in 𝓝 1, c e = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • b - b
def D1 : Prop := ForallLocalGaloisExtensions fun p _ Q _ _ _ _ _ _ j κ r => ∀ g n (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q), SurfaceGroupCondition κ r S → HasWeightsZeroOneKilling κ r ⊤ (⋃₀ CuspGroups₄ S) →
  (∀ ψ i, SubgroupFunctionCondition κ r ⊤ 0 ψ → DifferenceIsCoboundary j r ψ (AssociatedSubgroup j (S.c 0 (ofAdd 1))) (AssociatedSubgroup j (S.c i (ofAdd 1)))) → HasWeightsZeroOneKilling κ r ⊤ ∅
def D2 : Prop := ForallLocalGaloisExtensions fun p _ Q _ _ _ _ _ _ j κ r => ∀ g n (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q), SurfaceGroupCondition κ r S → HasWeightsZeroOneKilling κ r ⊤ ∅ → ∀ ψ i i', SubgroupFunctionCondition κ r ⊤ 0 ψ → DifferenceIsCoboundary j r ψ (AssociatedSubgroup j (S.c i (ofAdd 1))) (AssociatedSubgroup j (S.c i' (ofAdd 1)))
def TorsionCentralizers : Prop := ForallExtensionMorphisms fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S j _ _ _ κ' r' f => ∀ i q s s' t, s ≠ 1 → t = f (j (q * S.c i s' * q⁻¹)) → t ≠ 1 → FirstSubgroupCondition r' (centralizer {t}) ∧ (∀ d, κ' t d = d → d = 1) ∧
  (∀ᶠ e in 𝓝 1, e ∈ AssociatedSubgroup j (q * S.c i s * q⁻¹) → f e ∈ centralizer {t}) ∧ ∀ U ∈ 𝓝 1, ∀ᶠ e' in 𝓝 1, e' ∈ centralizer {t} → ∃ e ∈ U, e ∈ AssociatedSubgroup j (q * S.c i s * q⁻¹) ∧ f e = e'
def O1 : Prop := ForallExtensionMorphisms fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S j κ r j' κ' r' f => (∀ i, f (j (S.c i (ofAdd 1))) ≠ 1) → HasWeightsZeroOneKilling κ' r' ⊤ ∅ → (SectionsDifferByBoundary j' κ' r' fun t => Tq κ' r' t ∧ FirstSubgroupCondition r' (centralizer {t})) → HasWeightsZeroOneKilling κ r (j'.range.comap (f.comp j)) ∅
def O2 : Prop := ForallExtensionMorphisms fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ r j' κ' r' _ => HasWeightsZeroOneAlong p (κ ·) r Set.univ → SectionsDifferByBoundary j' κ' r' (ExtensionElementCondition r')
def TowerQuotientOffBranchPoints : Prop := ForallLocalActions fun p _ Y _ _ _ j _ r => ∀ (T : BranchedGaloisCover (PadicAlgCl p) Y.Q) Φ, T.IsFreeOnPlacesWithGenus Y.g → TowerLevels₃.IsSmoothSemilinearAction₂ r Φ → Φ.comp j = T.af → (∀ e, r e = 1 → Φ e = 1 → e = 1) →
  ∃ (g n : ℕ) (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (j₀ : P →* E) (κ₀ : _) (r₀ : _) (f : _),
    IsFiniteIndexLocalAction j₀ κ₀ r₀ ∧ CuspsFiniteOrderUnder j₀ κ₀ r₀ S r f ∧ HasWeightsZeroOneAlong p (κ₀ ·) r₀ Set.univ
def TT : Prop := ForallLocalGaloisExtensions fun p _ Q _ _ _ _ _ _ j κ r => ∀ 𝓙, Fn κ r 𝓙 → ∀ N ∈ 𝓝 (1 : Q), ∃ (l : TowerLevels₃.ProPLevel p (⋃₀ 𝓙)) (T : BranchedGaloisCover (PadicAlgCl p) l.Y.Q) (Φ : _), ↑l.O ⊆ N ∧ TowerLevels₃.IsStableUnderAction κ l.O ∧ l.IsFaithfulLevel ∧ TowerLevels₃.IsSmoothSemilinearAction₂ r Φ ∧ l.ActsOnLevelTower T (Φ.comp j)
def WeightZeroKillsMarks : Prop := ForallLocalGaloisExtensions fun _ _ _ _ _ _ _ _ _ _ κ r => ∀ 𝓙 ψ, Fn κ r 𝓙 → SubgroupFunctionCondition κ r ⊤ 0 ψ → ∀ y ∈ ⋃₀ 𝓙, ψ y = 0
def SingleCurveClaim : Prop := ForallLocalGaloisExtensions fun _ _ _ _ _ _ _ _ _ j κ r => ∀ 𝓙 ψ S S', Fn κ r 𝓙 → SubgroupFunctionCondition κ r ⊤ 0 ψ → SetFamilySubgroupCondition j κ r 𝓙 S → SetFamilySubgroupCondition j κ r 𝓙 S' → DifferenceIsCoboundary j r ψ S S'
def FV : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (k : ℕ) (G : CuspidalGraphOfGroups Y.Q (k + 1) 0) (φ : MulAut Y.Q) (u : ℤ_[p]ˣ) I, G.Good p Fin.elim0 Y.g → G.Rig → Continuous φ →
  φ ^ p = 1 → (∀ d, φ d = d → d = 1) → G.NatBy p G φ u I → ∃! D : Subgroup Y.Q, D.map φ.toMonoidHom = D ∧ ∃ v f, D = (G.D v).map (MulAut.conj f).toMonoidHom
def G1 : Prop := ForallLocalActions fun p _ Y _ _ _ _ κ r => HasWeightsZeroOneAlong p (κ ·) r Set.univ → (∀ᶠ e in 𝓝 1, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) → Fn κ r {{1}} ∨ Gd κ r Y.g
def G2 : Prop := ForallLocalActions fun _ _ Y _ _ _ j κ r => Fn κ r {{1}} ∨ Gd κ r Y.g → SectionsDifferByBoundary j κ r fun t => Tq κ r t ∧ FirstSubgroupCondition r (centralizer {t})
def DeepClosedLevels : Prop := ForallLocalGaloisExtensions fun p _ P _ _ _ _ _ _ j κ r => ∀ g n (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P), r.ker = j.range → SurfaceGroupCondition κ r S → TowerLevels₃.IsStableUnderAction κ (⋃₀ CuspGroups₄ S) → (∀ O : OpenSubgroup P, HasWeightsZeroOneKilling κ r O.toSubgroup (⋃₀ CuspGroups₄ S)) → ∀ O : OpenSubgroup P,
  ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (j' : Y.Q →* E') (κ' : _) (r' : _) (f : _), IsFiniteIndexLocalAction j' κ' r' ∧ CuspsFiniteOrderUnder j κ r S r' f ∧ j'.range.comap (f.comp j) ≤ O ∧ (∀ i, f (j (S.c i (ofAdd 1))) ≠ 1) ∧
    HasWeightsZeroOneKilling κ' r' ⊤ ∅ ∧ HasWeightsZeroOneAlong p (κ' ·) r' Set.univ ∧ ∀ᶠ e in 𝓝 1, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ' e) (padicCyclotomicChar (r' e) : ℤ_[p]ˣ)
def WeightAverages : Prop := ForallLocalGaloisExtensions fun p _ P _ _ _ _ _ _ _ κ r => (∀ O : OpenSubgroup P, ∃ N ≤ O.toSubgroup, N.Normal ∧ IsOpen (N : Set P) ∧ HasWeightsZeroOneKilling κ r N ∅) → HasWeightsZeroOneAlong p (κ ·) r Set.univ
def WeightsFromCompletedLayers : Prop := ForallLocalGaloisExtensions fun p _ P _ _ _ _ _ _ j κ r => ∀ g n (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P), r.ker = j.range → SurfaceGroupCondition κ r S → TowerLevels₃.IsStableUnderAction κ (⋃₀ CuspGroups₄ S) → (∀ O : OpenSubgroup P, HasWeightsZeroOneKilling κ r O.toSubgroup (⋃₀ CuspGroups₄ S)) → HasWeightsZeroOneAlong p (κ ·) r Set.univ
def MotivesHaveWeightsZeroOne : Prop := ForallMarkedExtensions fun p _ _ _ _ _ P E _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (κ : N →* MulAut P), ↑N = PairsOverPlace (p := p) X.π.toMonoidHom ι → (∀ z d, X.j (κ z d) = z.1.1 * X.j d * z.1.1⁻¹) →
  ∀ O : OpenSubgroup P, HasWeightsZeroOneKilling κ ((MonoidHom.snd _ _).comp N.subtype) O.toSubgroup (⋃₀ CuspGroups₄ X.S)
def OfW : Prop := (ShrinkingClaim → CurveGraphClaim) ∧ (ShrinkingClaim → SecondStepRelation → TA → D1) ∧ (SecondStepRelation → D2) ∧ (ShrinkingClaim → TorsionCentralizers) ∧ (ShrinkingClaim → D1 → TorsionCentralizers → O1) ∧ (ShrinkingClaim → CurveGraphClaim → D2 → TorsionCentralizers → O2) ∧ (TT → WeightZeroKillsMarks → TowerQuotientOffBranchPoints → O2 → SingleCurveClaim) ∧ (CurveGraphClaim → FV → SingleCurveClaim → G2) ∧ (SecondStepRelation → DeepClosedLevels) ∧
  (DeepClosedLevels → G1 → G2 → O1 → WeightAverages → WeightsFromCompletedLayers) ∧ (MotivesHaveWeightsZeroOne → WeightsFromCompletedLayers → SecondWeightStatement)
end ProPGrothendieck.MotivicMarkedExtensions.W
