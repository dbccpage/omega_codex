import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

structure ClosedProPSurfaceGroupAtEveryPrime (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  g : ℕ
  (a b : Fin g → Q)
  odd : 2 ≤ p
  pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e
  sf : IsProPSurfaceGroup p a b
attribute [instance] ClosedProPSurfaceGroupAtEveryPrime.q1 ClosedProPSurfaceGroupAtEveryPrime.q2 ClosedProPSurfaceGroupAtEveryPrime.q3 ClosedProPSurfaceGroupAtEveryPrime.q4 ClosedProPSurfaceGroupAtEveryPrime.q5 ClosedProPSurfaceGroupAtEveryPrime.q6

structure AcAtEveryPrime {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroupAtEveryPrime p) where
  E : Type
  [e1 : Group E] [e2 : TopologicalSpace E] [e3 : IsTopologicalGroup E] [e4 : CompactSpace E] [e5 : T2Space E] [e6 : TotallyDisconnectedSpace E]
  j : Y.Q →* E
  κ : E →* MulAut Y.Q
  pr : E →* padicAbsGaloisGroup p
  con : Continuous j ∧ Function.Injective j ∧ Continuous pr
  inn : ∀ e q, j (κ e q) = e * j q * e⁻¹ ∧ pr (j q) = 1
attribute [instance] AcAtEveryPrime.e1 AcAtEveryPrime.e2 AcAtEveryPrime.e3 AcAtEveryPrime.e4 AcAtEveryPrime.e5 AcAtEveryPrime.e6

section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} (Z : AcAtEveryPrime Y) (A : Subgroup Z.E) {h : ℕ}

def ClosedProPSurfaceGroupAtEveryPrime.IsSurfaceSystemOf (Y : ClosedProPSurfaceGroupAtEveryPrime p) (O : Subgroup Y.Q) (x : Ix h → Y.Q) : Prop := IsOpen (O : Set Y.Q) ∧ ∃ z : Ix h → O, (∀ i, x i = z i) ∧ IsProPSurfaceGroup p (z ∘ .inl) (z ∘ .inr)

def AcAtEveryPrime.HoldsNearOne (R : Z.E → Prop) : Prop := ∃ U : OpenSubgroup Z.E, ∀ e ∈ A, e ∈ U → R e

def AcAtEveryPrime.Lo : Prop := IsClosed (A : Set Z.E) ∧ Z.j.range ≤ A ∧ IsOpen (A.map Z.pr : Set (padicAbsGaloisGroup p)) ∧ ∀ e ∈ A, Z.pr e = 1 → ∃ q, Z.κ e = MulAut.conj q

def AcAtEveryPrime.IsExactOpenImage : Prop := Z.pr.ker = Z.j.range ∧ IsOpen (Z.pr.range : Set (padicAbsGaloisGroup p))

def AcAtEveryPrime.IsDominatedByAction (Z' : AcAtEveryPrime Y) (A' : Subgroup Z'.E) : Prop := (∀ e ∈ A, ∃ e' ∈ A', Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e) ∧
  ∀ U : OpenSubgroup Z'.E, Z.HoldsNearOne A fun e => ∃ e' ∈ A', e' ∈ U ∧ Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e

def AcAtEveryPrime.WeightHomSpan₂ (O : Subgroup Y.Q) (k : ℕ) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := Submodule.span _ {l | NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧
  Z.HoldsNearOne A fun e => ∀ u ∈ O, Z.κ e u ∈ O ∧ l (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • l u}

def AcAtEveryPrime.HasWeightsZeroOneOn (O : Subgroup Y.Q) : Prop := ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1

def AcAtEveryPrime.HasWeightsZeroOne₂ : Prop := ∀ O : OpenSubgroup Y.Q, Z.HasWeightsZeroOneOn A O

def AcAtEveryPrime.H2 (e : Z.E) : Prop := ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ)

def AcAtEveryPrime.HasNoStableCyclicClass : Prop := ∀ x : Y.Q, x ≠ 1 → ¬ Z.HoldsNearOne A fun e => ∃ q, Z.κ e x ∈ Cyc (q * x * q⁻¹)

def AcAtEveryPrime.IsVertexArithmeticGroupNearOne (S : NodalCurveWithGroup p Y.Q Y.g) : Prop := ∀ v (U : OpenSubgroup Z.E), ∃ T : Set S.X.Ω, T.Finite ∧ ∀ s ∈ S.X.PointwiseFixingSubgroup T, ∃ e ∈ A, e ∈ U ∧ Z.pr e = S.X.res s ∧
  ∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M v), s * γ * s⁻¹ ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ S.π v (s * γ * s⁻¹) = Z.κ e (S.π v γ)

def AcAtEveryPrime.IsBoundedFibreOverLine (X : ClosedCurveField p) (t : X.Ω) (S : NodalCurveWithGroup p Y.Q Y.g) : Prop := (⟨S.X, S.t⟩ : Σ X : ClosedCurveField p, X.Ω) = ⟨X, t⟩ ∧ Z.IsVertexArithmeticGroupNearOne A S ∧
  S.r ≤ 20 * Y.g ∧ S.k ≤ 20 * Y.g ∧ S.B.ncard ≤ 20 * Y.g ∧ ∀ v, relfinrank (Qb p)⟮S.t⟯ (S.M v) ≤ 20 * Y.g

end

def AAAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroupAtEveryPrime p) (Z : AcAtEveryPrime Y), Subgroup Z.E → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y Z A, Z.Lo A → T p Y Z A

def ForAllExactActionsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroupAtEveryPrime p) (Z : AcAtEveryPrime Y), (Y.Q ≃* Z.pr.rangeRestrict.ker) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] Y (Z : AcAtEveryPrime Y) (φ : Y.Q ≃* Z.pr.rangeRestrict.ker), Z.IsExactOpenImage → (∀ q, (φ q : Z.E) = Z.j q) → T p Y Z φ

def SystemsCocyclesSecondHomologyAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroupAtEveryPrime p) (O : Subgroup Y.Q), (IsOpen (O : Set Y.Q) → ∃ (h : ℕ) (x : Ix h → _), Y.IsSurfaceSystemOf O x) ∧ ∀ h (x : Ix h → _), Y.IsSurfaceSystemOf O x → h = O.index * (Y.g - 1) + 1 ∧
  (∀ (ζ : Ix h → ℂ_[p]) m, (∀ i, ζ i ^ p ^ m = 1) → ∀ w, sy (ζ - 1) w = 0 ↔ ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ψ ∘ x = ζ ∧ c ∘ x = w) ∧
  (∀ ψ c ψ' c' : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c' → ψ ∘ x = ψ' ∘ x → Set.EqOn ψ ψ' O ∧ (c ∘ x = c' ∘ x → Set.EqOn c c' O)) ∧
  (∀ u ∈ O, ∃ n : Ix h → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i))

def SystemActionOnSecondHomologyAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroupAtEveryPrime p) (O : Subgroup Y.Q) h (x : Ix h → _), Y.IsSurfaceSystemOf O x → (∀ q, ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (MulAut.conj q) 1) ∧
  ∀ (κ : MulAut Y.Q) u, Continuous κ → (∀ v, κ v ∈ O ↔ v ∈ O) → ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ u → ∀ l m, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → sy (l ∘ κ ∘ x) (m ∘ κ ∘ x) = zC p u * sy (l ∘ x) (m ∘ x)

def WeightSpacePropertiesAtEveryPrime : Prop := AAAtEveryPrime fun p _ Y Z A => (∀ c : ℂ_[p], (Z.HoldsNearOne A fun e => ∀ u, u = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) → Z.pr e • c = u * c) → c = 0) ∧ ∀ O : OpenSubgroup Y.Q,
  (∀ l ∈ Z.WeightHomSpan₂ A O 0 ⊓ Z.WeightHomSpan₂ A O 1, Set.EqOn l 0 O) ∧ (∀ k l, Set.EqOn l 0 O → l ∈ Z.WeightHomSpan₂ A O k) ∧ (∀ N : OpenSubgroup Y.Q, N ≤ O → ∀ k, Z.WeightHomSpan₂ A O k ≤ Z.WeightHomSpan₂ A N k) ∧
  ∀ e k, ∀ l ∈ Z.WeightHomSpan₂ A O k, (fun u => Z.pr e • l (Z.κ e⁻¹ u)) ∈ Z.WeightHomSpan₂ (A.map (MulAut.conj e).toMonoidHom) (O.toSubgroup.map (Z.κ e).toMonoidHom) k

def ExactQuotientActionAtEveryPrime : Prop := AAAtEveryPrime fun _ _ Y Z A => ∃ Z' : AcAtEveryPrime Y, Z'.IsExactOpenImage ∧ Z.IsDominatedByAction A Z' ⊤ ∧ Z'.IsDominatedByAction ⊤ Z A

def ExtensionDictionaryAtEveryPrime : Prop := ForAllExactActionsAtEveryPrime fun p _ Y Z φ => Continuous φ ∧ Continuous φ.symm ∧ ProP p Z.pr.rangeRestrict.ker ∧ SurfSys p ⊤ Y.g (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) ∧ (Z.HasWeightsZeroOne₂ ⊤ ↔ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p Z.pr.rangeRestrict) ∧
  (∀ e, Z.H2 e ↔ ActsOnSecondHomologyBy p (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) (MulAut.conjNormal e) (MarkedGraphOfGroups.chE Z.pr.rangeRestrict e))

def NoStableClassDictionaryAtEveryPrime : Prop := ForAllExactActionsAtEveryPrime fun p _ _ Z _ => Z.HasNoStableCyclicClass ⊤ ↔ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p Z.pr.rangeRestrict (nl _)

def CurveGroupComparisonAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ (L : IntermediateField (Qb p) X.Ω) n, IsFunctionFieldOfGenus (Qb p) L n → Algebra.IsAlgebraic L X.Ω ∧ ∃ ψ : (X.Ω ≃ₐ[L] X.Ω) ≃* X.PointwiseFixingSubgroup L, (∀ γ z, (ψ γ).1 z = γ z) ∧
  (∀ N : Subgroup (X.PointwiseFixingSubgroup L), IsOpen (ψ ⁻¹' N) ↔ ∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) ∧ ∀ V : X.ValuationRings, (IsPlaceTrivialOnConstants ℚ_[p] V ↔ ∃ b : Place (Qb p) L, V.comap (algebraMap L _) = b.1) ∧
  ∀ b : Place (Qb p) L, V.comap (algebraMap L _) = b.1 → (∃ u, IsUnif b u) ∧ (∀ u : L, IsUniformiserIn X L V u ↔ IsUnif b u) ∧ (∀ γ, IsCanonicalInertiaGenerator X L V (ψ γ) ↔ CurveSurfaceGroup.NuO p X.ζ b V γ) ∧
    (∀ V' : X.ValuationRings, V'.comap (algebraMap L _) = b.1 ↔ ∃ s ∈ X.PointwiseFixingSubgroup L, s • V = V') ∧ (∀ f ∈ L, f ≠ 0 → f ∈ V → ∃ e : ℕ, ∀ u, IsUniformiserIn X L V u → V.valuation f = V.valuation u ^ e) ∧
    ∀ u, IsUniformiserIn X L V u → ∀ s ∈ X.PointwiseFixingSubgroup (insert u X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup L

def VertexCurveExistsAtEveryPrime : Prop := AV fun p _ X _ _ J _ _ _ _ _ ι pr w g => 2 ≤ p → ∀ t, Transcendental (Qb p) t → ∃ L π P e, ∃ B : Finset (Qb p), B.card ≤ 4 * g + Nat.card J ∧
  relfinrank (Qb p)⟮t⟯ L ≤ g + 1 ∧ IsLocallyEquivariantOverGalois X L π ι pr ∧ ∀ B' ⊇ (B : Set (Qb p)), IsVertexCurve X L t B' π g P e w

def SmoothFibreOfCurveAtEveryPrime : Prop := ForAllExactActionsAtEveryPrime fun p _ Y Z _ => CrossedProductExtension.IsCurveE p Z.pr.rangeRestrict.ker.subtype Z.pr.rangeRestrict (nl _) Y.g → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine ⊤ X t S ∧ S.k = 0

def FibreOfStableClassAtEveryPrime : Prop := ForAllExactActionsAtEveryPrime fun p _ _ Z _ => Z.HasWeightsZeroOne₂ ⊤ → (∀ e, Z.H2 e) → ¬ Z.HasNoStableCyclicClass ⊤ → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine ⊤ X t S

def FibreOfWeightsZeroOneAtEveryPrime : Prop := AAAtEveryPrime fun p _ _ Z A => Z.HasWeightsZeroOne₂ A → Z.HoldsNearOne A Z.H2 → ∀ X t, Transcendental (Qb p) t → ∃ S, Z.IsBoundedFibreOverLine A X t S ∧ (Z.HasNoStableCyclicClass A → S.k = 0)

def SmoothFibreTowerAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroupAtEveryPrime p) (S : NodalCurveWithGroup p Y.Q Y.g), S.k = 0 → S.r = 0 ∧ ∃ (T : BranchedGaloisCover (Qb p) Y.Q) (i : T.KK →ₐ[Qb p] S.X.Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (fx _ T.af ⊤).map i = S.M 0 ∧
  (∀ q, ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), S.π 0 s = q) ∧ (∀ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), ∀ z, i (T.af (S.π 0 s) z) = s (i z)) ∧ ∀ z, (∀ s ∈ S.X.PointwiseFixingSubgroup (S.M 0), S.π 0 s = 1 → s z = z) → z ∈ i.range

end ProPGrothendieck.SurfaceActionWeightCriterion
