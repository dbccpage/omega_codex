import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.EdgeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.J
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E) (S : NodalCurveWithGroup p Y.Q Y.g) {k : ℕ} (G : CuspidalGraphOfGroups Y.Q k 0)
abbrev ed (i : Fin S.k) : Y.Q := S.y (i, true) (.ofAdd 1)
def IsGraphOf : Prop := Set.range (ed S) = Set.range G.c ∧ ∀ v, ∃ w, S.π w '' S.X.PointwiseFixingSubgroup (S.M w) = G.D v ∧ (fun b => S.y b (.ofAdd 1)) '' {b | S.vx b = w} = G.y '' {b | G.vx b = v}
def PreservesCyclicConjugacyNearOne (z : Y.Q) : Prop := Z.HoldsNearOne A fun e => ∃ q, Z.κ e z ∈ Cyc (q * z * q⁻¹)
def Gd : Prop := ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k ∧ G.Good p Fin.elim0 Y.g ∧ IsGraphOf S G ∧ ∀ z, MaxCyc z → PreservesCyclicConjugacyNearOne Z A z → ∃ i, ConjCyc (G.c i) z
def StabilizesCyclicConjugates {I : Type} (x : I → Y.Q) : Prop := ∀ e i, ∃ l q, Z.κ e (x i) ∈ Cyc (q * x l * q⁻¹)
abbrev ImageNormalizer (D : Subgroup Y.Q) : Subgroup Z.E := Subgroup.normalizer (D.map Z.j : Set Z.E)
end
def GraphTransport : Prop := ∀ (p : ℕ) [Fact p.Prime] (F F' : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] (φ : F ≃* F') k g (G : CuspidalGraphOfGroups F k 0),
  Continuous φ → Continuous φ.symm → G.Good p Fin.elim0 g → ∃ (G' : CuspidalGraphOfGroups F' k 0) (σ : Fin (G'.r + 1) ≃ Fin (G.r + 1)), G'.Good p Fin.elim0 g ∧ G'.y = φ ∘ G.y ∧ G.vx = σ ∘ G'.vx ∧ ∀ v, G'.D v = (G.D (σ v)).map φ.toMonoidHom
def N1 : Prop := SurfaceActionWeightCriterion.ForAllExactActions fun p _ _ Z _ => Z.HasWeightsZeroOne₂ ⊤ → (∀ e, Z.H2 e) → ¬ Z.HasNoStableCyclicClass ⊤ → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine ⊤ X t S ∧ Gd Z ⊤ S
def NodalFibreWithGraph : Prop := SurfaceActionWeightCriterion.AA fun p _ _ Z A => Z.HasWeightsZeroOne₂ A → (∀ e, Z.H2 e) → ¬ Z.HasNoStableCyclicClass A → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine A X t S ∧ Gd Z A S
def EdgesReadOnForms : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)] (r : ∀ l, Y.Q →* G l) (h : ℕ → ℕ) (x : ∀ l, SeriesGrowthTranscendence.Ix (h l) → Y.Q) (S : NodalCurveWithGroup p Y.Q Y.g) (ρ : ∀ l, G l →* _) (F : ∀ _, _),
  IsFrattiniSeries p Y.g r x → (∀ l, (r (l + 1)).ker ≤ (r l).ker ∧ ∃ ω, IsLayerChowData (h := h l) S (r l) ω (ρ l) (F l)) → (∀ i l, r l (ed S i) ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ l) (F l)) ∧
    ∀ q ≠ 1, (∀ l, r l q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ l) (F l)) → ∃ i u, q ∈ Cyc (u * ed S i * u⁻¹)
def EdgesStableAtSomePoint : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun p _ Y Z W => (∀ V ∈ W.P, Z.HasWeightsZeroOne₂ (W.De V) ∧ Z.HoldsNearOne (W.De V) Z.H2) → ∀ R : W.X.ValuationRings → NodalCurveWithGroup p Y.Q Y.g → Prop,
  (∀ V ∈ W.P, ∀ t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine (W.De V) W.X t S ∧ R V S) → ∃ V ∈ W.P, ∃ S, Z.IsVertexArithmeticGroupNearOne (W.De V) S ∧ R V S ∧ StabilizesCyclicConjugates Z (ed S)
def ActionOnGraph : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) k (G : CuspidalGraphOfGroups Y.Q k 0), G.Good p Fin.elim0 Y.g → StabilizesCyclicConjugates Z G.c → (∀ e, Z.H2 e → ∃ I, G.NatBy p G (Z.κ e) (MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) I) ∧
  (∀ i z, ConjCyc (G.c i) z → PreservesCyclicConjugacyNearOne Z ⊤ z) ∧ ∀ v, IsClosed (ImageNormalizer Z (G.D v) : Set Z.E) ∧ (ImageNormalizer Z (G.D v)).comap Z.j = G.D v ∧ IsOpen ((ImageNormalizer Z (G.D v) ⊔ Z.j.range : Subgroup Z.E) : Set Z.E) ∧
    ∀ e ∈ ImageNormalizer Z (G.D v), ∀ x y : G.D v, y.1 = Z.κ e x → x ∈ ⋃₀ SurfaceActionLimitTower.EdgeGroupConjugates G v → y ∈ ⋃₀ SurfaceActionLimitTower.EdgeGroupConjugates G v
def V0 : Prop := SurfaceActionWeightCriterion.AA fun p _ _ Z A => ∀ S w, Z.IsVertexArithmeticGroupNearOne A S → ∃ (k : IntermediateField ℚ_[p] (Qb p)) (_ : Algebra k S.X.Ω) (_ : IsScalarTower k (Qb p) S.X.Ω) (M : IntermediateField k S.X.Ω), FiniteDimensional ℚ_[p] k ∧ Cv M ∅ ∧
  adjoin (Qb p) (M : Set S.X.Ω) = S.M w ∧ ∀ s ∈ S.X.PointwiseFixingSubgroup M, (∀ V, S.IsMarkedPlaceAtVertex w V → S.IsMarkedPlaceAtVertex w (s • V)) ∧ ∃ e ∈ A, Z.pr e = S.X.res s ∧ ∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M w), S.π w (s * γ * s⁻¹) = Z.κ e (S.π w γ)
def GraphVertexFieldExists : Prop := SurfaceActionWeightCriterion.AA fun p _ Y Z A => ∀ S k (G : CuspidalGraphOfGroups Y.Q k 0) v, Z.IsVertexArithmeticGroupNearOne A S → G.Good p Fin.elim0 Y.g → IsGraphOf S G → ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
  SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (SurfaceActionLimitTower.EdgeGroupConjugates G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e ∈ A, ⇑σ = Z.pr e ∧ ∀ d, (c d).1 = Z.κ e d
def MarkedChangeOfConstants : Prop := ∀ (p : ℕ) P (Q k κ k' κ' : Type) [Group Q] [TopologicalSpace Q] 𝓘 [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Field k'] [Field κ'] [Algebra k' κ']
  (f : k →+* k') (ι : κ ≃+* κ') (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) (R' : (κ' ≃ₐ[k'] κ') → (Q → Q) → Prop), (∀ a, ι (algebraMap k κ a) = algebraMap k' κ' (f a)) →
  (∀ σ σ' c, (∀ y, ι (σ y) = σ' (ι y)) → R' σ' c → R σ c) → SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R → SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R'
def NodalOpenImage : Prop := TowerLevels₃.ForAllPointedBaseExtensions fun p _ P k _ F E _ _ _ _ _ _ _ _ _ 𝓘 j π _ => ∃ (L : IntermediateField F k) (ρ : E →* (k ≃ₐ[L] k)), FiniteDimensional F L ∧ (∀ e y, ρ e y = π e y) ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j ρ
def ForAllNormalFormsCentralLifts (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : UnramifiedBaseExtension Z) (F : Type) [Field F] [Algebra F W.X.Ω], (Z.E →* (W.X.Ω ≃ₐ[F] W.X.Ω)) → Prop) : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun p _ Y Z W =>
  ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K W.X.Ω] [IsScalarTower ℚ_[p] K W.X.Ω] (F : IntermediateField K W.X.Ω) D
    (π : Z.E →* (W.X.Ω ≃ₐ[F] W.X.Ω)), Cv F D → Continuous π → Function.Surjective π → (∀ e z, π e z = W.π e z) → (∀ V, V ∈ W.P ↔ SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V) → T p Y Z W F π
def GraphVertexAtPlaceStatement : Prop := ForAllNormalFormsCentralLifts fun p _ Y Z W _ _ _ π => ∀ V ∈ W.P, ∀ S k (G : CuspidalGraphOfGroups Y.Q k 0) v, Z.IsVertexArithmeticGroupNearOne (W.De V) S → G.Good p Fin.elim0 Y.g → IsGraphOf S G → StabilizesCyclicConjugates Z G.c → SurfaceActionLimitTower.IsHyperbolicVertexNormaliser p Z.j π (G.D v) (SurfaceActionLimitTower.EdgeGroupConjugates G v)
def NodalCoreStatement : Prop := ForAllNormalFormsCentralLifts fun p _ Y Z W _ _ _ π => (∀ V ∈ W.P, Z.HasWeightsZeroOne₂ (W.De V)) → (∀ e, Z.H2 e) → ¬ Z.HasNoStableCyclicClass ⊤ → SurfaceActionLimitTower.IsMarkedGraphGroupAction p Z.j π Y.g
def OfN : Prop := (GraphTransport → N1) ∧ (N1 → NodalFibreWithGraph) ∧ (EdgesReadOnForms → EdgesStableAtSomePoint) ∧ (V0 → GraphVertexFieldExists) ∧ (TowerLevels₃.F0 → TowerLevels₃.LA → TowerLevels₃.LevelsBind → TowerLevels₃.TowerFixedField₂ → NodalOpenImage) ∧ (TowerLevels₃.B1 → ActionOnGraph → GraphVertexFieldExists → MarkedChangeOfConstants → NodalOpenImage → GraphVertexAtPlaceStatement) ∧ (NodalFibreWithGraph → EdgesStableAtSomePoint → ActionOnGraph → GraphVertexAtPlaceStatement → NodalCoreStatement) ∧ (SurfaceActionLimitTower.WeightsNoFiniteOrbitCriterion → NodalCoreStatement → SurfaceActionLimitTower.CurveOrGraphOfCurves)
end ProPGrothendieck.NodalFibres
