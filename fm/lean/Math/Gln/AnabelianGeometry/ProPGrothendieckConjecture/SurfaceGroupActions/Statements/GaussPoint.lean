import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FullTowers

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
instance fmZero {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
def LiesOverGaussPoint (O : ValuationSubring k) (x : L) (R : ValuationSubring L) : Prop := (∀ a, algebraMap k L a ∈ R ↔ a ∈ O) ∧ ∀ a ∈ O, R.valuation (x - algebraMap k L a) = 1
def PreservesValuationSubring₃ (τ : L → L) (R : ValuationSubring L) : Prop := ∀ z, τ z ∈ R ↔ z ∈ R
def IsUnramifiedOutside₄ (x : L) (B : Finset k) : Prop := Transcendental k x ∧ ∀ P : Place k L, ∀ a ∉ B, P.1.valuation (x - algebraMap k L a) < 1 → ∀ z, P.1.valuation z < 1 → P.1.valuation z ≤ P.1.valuation (x - algebraMap k L a)
def ExactlyTwoPointsMeet {k₀ : Type} (O : ValuationSubring k) (π : k → k₀) (B : Finset k) : Prop := (∀ b ∈ B, b ∈ O) ∧ ∃ a ∈ B, ∃ a' ∈ B, a ≠ a' ∧ π a = π a' ∧ Set.InjOn π (B.erase a')
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
abbrev ClosedProPSurfaceGroup.ContinuousPadicHom (Y : ClosedProPSurfaceGroup p) : Type := {l : Y.Q →* Multiplicative ℤ_[p] // Continuous l}
def ClosedProPSurfaceGroup.C1 (Y : ClosedProPSurfaceGroup p) (D : Set Y.Q) : Prop := ∀ l m : Y.ContinuousPadicHom, (∀ d ∈ D, l.1 d = 1 ∧ m.1 d = 1) → ∃ u v : ℤ_[p], (u ≠ 0 ∨ v ≠ 0) ∧ ∀ q, u * (l.1 q).toAdd + v * (m.1 q).toAdd = 0
def LiesOverDoubleCoverInvolution {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Y.Q) (x : T.KK) (ι : RingAut T.KK) (κ : MulAut Y.Q) : Prop :=
  x ∈ fx k T.af ⊤ ∧ relfinrank k⟮x⟯ (fx k T.af ⊤) = 2 ∧ T.LiesOverWithActionFixing id ι κ {x} ∧ ∃ y ∈ fx k T.af ⊤, ι y ≠ y
variable (Z : Ac Y) {X : ClosedCurveField p} (π : Z.E →* X.Au)
def Ac.ActsOnTowerOverBase (T : BranchedGaloisCover X.Ω Y.Q) (Φ : Z.E →* RingAut T.KK) : Prop := T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (Z.κ e) ∅) ∧ (∀ q, Φ (Z.j q) = T.af q) ∧ (∀ z, IsOpen {e | Φ e z = z}) ∧
  π.ker = Z.j.range ∧ Z.pr = X.res.comp π
def Ac.HasOpenImage₂ : Prop := ∃ N : ℕ, ∀ u v : Fin Y.g → Y.Q, (∀ l m : Y.ContinuousPadicHom, om p u v l.1 m.1 = om p Y.a Y.b l.1 m.1) → (∀ (l : Y.ContinuousPadicHom) i, (p : ℤ_[p]) ^ N ∣ (l.1 (u i / Y.a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l.1 (v i / Y.b i)).toAdd) →
  ∃ e, Z.pr e = 1 ∧ ∀ (l : Y.ContinuousPadicHom) i, l.1 (Z.κ e (Y.a i)) = l.1 (u i) ∧ l.1 (Z.κ e (Y.b i)) = l.1 (v i)
end
def ForAllSurfaceTowers (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k], BranchedGaloisCover k Y.Q → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Y.Q), T.IsFreeOnPlacesWithGenus Y.g → S p Y k T
def ForAllTowersWithValuation (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k k₀ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T : BranchedGaloisCover k Y.Q), ValuationSubring k → (k → k₀) → T.KK → Prop) : Prop :=
  ForAllSurfaceTowers fun p _ Y k _ _ _ T => ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] O (π : k → k₀) x, IsResidueMap₂ O π → x ∈ fx k T.af ⊤ → S p Y k k₀ T O π x
def ForAllTowerActions (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (X : ClosedCurveField p), (Z.E →* X.Au) → BranchedGaloisCover X.Ω Y.Q → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y (Z : Ac Y) X π T Φ, Z.ActsOnTowerOverBase π T Φ → S p Y Z X π T
def V0 : Prop := NodalCurveReduction.ForAllGaussFamilies fun K k _ _ _ _ M _ _ _ Φ => ∀ v, (∀ γ : M.F ≃ₐ[RatFunc K] M.F, (∀ f ∈ Φ.R v, (Φ.R v).valuation (γ f - f) < 1) → γ = 1) ∧
  (IsGalois (RatFunc K) M.F → {γ : M.F ≃ₐ[RatFunc K] M.F | PreservesValuationSubring₃ γ (Φ.R v)}.ncard = (Φ.F v).deg ∧ IsGalois (RatFunc k) (Φ.F v).F ∧
    ∀ f ∈ Φ.R v, (∀ γ : M.F ≃ₐ[RatFunc K] M.F, PreservesValuationSubring₃ γ (Φ.R v) → γ f = f) → Φ.r v f ∈ (algebraMap (RatFunc k) _).range)
def V1 : Prop := NodalCurveReduction.ForAllValuationResidueMaps fun K k _ _ O π => ∀ (M : CoordinatisedFunctionField K) (B : Finset K) (Φ : Fa O π M (fun _ : Unit => 0) fun _ => 1), (∀ b ∈ B, b ∈ O) → Set.InjOn π B → M.IsEtaleOutside B →
  Subsingleton Φ.V ∧ ∀ v, (Φ.F v).deg = M.deg ∧ FunctionFieldAdelesRiemannRoch.gen k (Φ.F v).F = FunctionFieldAdelesRiemannRoch.gen K M.F ∧ (Φ.F v).IsEtaleOutside (insert 0 (B.image π))
def V2 : Prop := NodalCurveReduction.ForAllValuationResidueMaps fun K _ _ _ O π => ∀ (M : CoordinatisedFunctionField K) (B : Finset K) R, IsGalois (RatFunc K) M.F → ExactlyTwoPointsMeet O π B → M.IsEtaleOutside B → (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.e P ≤ 2) → LiesOverGaussPoint O M.x R →
  ∀ H₀ : Subgroup (M.F ≃ₐ[RatFunc K] M.F), (∀ γ, γ ∈ H₀ ↔ PreservesValuationSubring₃ γ R) → Nat.card H₀ ≤ 2 → ∃ H₁ : Subgroup (M.F ≃ₐ[RatFunc K] M.F), Nat.card H₁ ∣ 4 ∧ H₀ ⊔ H₁ = ⊤
def TowerUnramifiedOutside₂ : Prop := ForAllSurfaceTowers fun _ _ _ k _ _ _ T => ∀ (x : fx k T.af ⊤) (B : Finset k), IsUnramifiedOutside₄ x B → IsUnramifiedOutside₄ x.1 B
def TowerLevelFields : Prop := ForAllSurfaceTowers fun _ _ Y k _ _ _ T => ∀ x ∈ fx k T.af ⊤, Transcendental k x → ∀ N : OpenSubgroup Y.Q, ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), i.fieldRange = fx k T.af N ∧ i M.x = x ∧
  FunctionFieldAdelesRiemannRoch.gen k M.F = N.toSubgroup.index * (Y.g - 1) + 1 ∧ M.deg = N.toSubgroup.index * relfinrank k⟮x⟯ (fx k T.af ⊤) ∧ (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.e P ≤ relfinrank k⟮x⟯ (fx k T.af ⊤)) ∧ ∀ B, IsUnramifiedOutside₄ x B → M.IsEtaleOutside B
def GaussPointExtension : Prop := ForAllTowersWithValuation fun _ _ Y k _ _ _ _ _ _ _ T O _ x => (Transcendental k x → ∃ R, LiesOverGaussPoint O x R) ∧ ∀ R, LiesOverGaussPoint O x R → Transcendental k x ∧ LiesOverGaussPoint O x⁻¹ R ∧ (∀ d, (∀ z ∈ R, R.valuation (T.af d z - z) < 1) → d = 1) ∧
  ∀ (N : OpenSubgroup Y.Q) (R' : ValuationSubring T.KK), (∀ z ∈ fx k T.af N, z ∈ R' ↔ z ∈ R) → ∃ d ∈ N, ∀ z, T.af d z ∈ R' ↔ z ∈ R
def TowerReduction₃ : Prop := ForAllTowersWithValuation fun _ _ Y k k₀ _ _ _ _ _ _ T O π x => ∀ B : Finset k, IsUnramifiedOutside₄ x B → (∀ b ∈ B, b ∈ O) → Set.InjOn π B → ∃ (R : _) (T₀ : BranchedGaloisCover k₀ Y.Q) (r : T.KK → T₀.KK), (∀ R', LiesOverGaussPoint O x R' ↔ R' = R) ∧ IsResidueMap₂ R r ∧
  (∀ a ∈ O, r (algebraMap k _ a) = algebraMap k₀ _ (π a)) ∧ T₀.IsFreeOnPlacesWithGenus Y.g ∧ ∀ d, ∀ z ∈ R, r (T.af d z) = T₀.af d (r z)
def InertiaCentralisesGaussGroup : Prop := ForAllTowersWithValuation fun _ _ _ k _ _ _ _ _ _ _ T O _ x => ∀ R σ τ κ (F : Subfield T.KK), LiesOverGaussPoint O x R → T.LiesOverWithActionFixing σ τ κ ∅ → Algebra.IsAlgebraic F T.KK → (∀ z ∈ F, z ∈ fx k T.af ⊤ ∧ τ z = z) →
  (∀ z ∈ fx k T.af ⊤, z ∈ R → R.valuation (τ z - z) < 1) → ∃ q, ∀ d, PreservesValuationSubring₃ (T.af d) R → κ d = q * d * q⁻¹
def InvolutionInvertsHom : Prop := ForAllSurfaceTowers fun _ _ Y _ _ _ _ T => ∀ x ι κ, LiesOverDoubleCoverInvolution T x ι κ → ∀ (l : Y.ContinuousPadicHom) q, l.1 (κ q) = (l.1 q)⁻¹
def R1 : Prop := ForAllTowersWithValuation fun _ _ Y _ _ _ _ _ _ _ _ T O π x => ∀ ι κ B R, LiesOverDoubleCoverInvolution T x ι κ → IsUnramifiedOutside₄ x B → ExactlyTwoPointsMeet O π B → LiesOverGaussPoint O x R → Y.C1 {d | PreservesValuationSubring₃ (T.af d) R}
def DoubleCoverResidueField : Prop := NodalCurveReduction.ForAllValuationResidueMaps fun K k _ _ O π => ∀ (L : Type) [Field L] [Algebra K L] (x y : L) R (f : K[X]) (f₀ : k[X]) (σ : K → K) (τ : RingAut L), LiesOverGaussPoint O x R → y ^ 2 = aeval x f →
  (∀ i, f.coeff i ∈ O ∧ f₀.coeff i = π (f.coeff i)) → ¬ IsSquare f₀ → (∀ a, τ (algebraMap K L a) = algebraMap K L (σ a)) → (∀ a ∈ O, O.valuation (σ a - a) < 1) → τ x = x → τ y = y →
  ∀ z ∈ K⟮x, y⟯, z ∈ R → R.valuation (τ z - z) < 1
def CurveMapsLift : Prop := ForAllSurfaceTowers fun p _ _ k _ _ _ T => Nonempty (k →+* Qb p) → ∀ (σ : k ≃+* k) (θ : RingAut (fx k T.af ⊤)), (∀ a, θ (algebraMap k _ a) = algebraMap k _ (σ a)) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ ∀ z : fx k T.af ⊤, τ z = θ z
def FullTowerExistence : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), Nonempty (X.Ω →+* Qb p) ∧ ∀ (M : Type) [Field M] [Algebra X.Ω M] g, p ≠ 2 → 2 ≤ g → IsFunctionFieldOfGenus X.Ω M g →
  ∃ (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover X.Ω Y.Q), Y.g = g ∧ T.IsFreeOnPlacesWithGenus g ∧ Nonempty (M ≃ₐ[X.Ω] fx X.Ω T.af ⊤)
def ModelGroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (X : ClosedCurveField p) (T : BranchedGaloisCover X.Ω Y.Q) (t : X.Ω) (B : Finset T.KK), T.IsFreeOnPlacesWithGenus Y.g → Transcendental (Qb p) t → adjoin X.Ω B = fx X.Ω T.af ⊤ →
  (∀ s ∈ X.PointwiseFixingSubgroup {t}, ∃ τ κ, T.LiesOverWithActionFixing s τ κ B) → ∃ (Z : Ac Y) (π : _) (Φ : _), Z.ActsOnTowerOverBase π T Φ ∧ π.range = X.PointwiseFixingSubgroup {t} ∧ ∀ e, ∀ z ∈ B, Φ e z = z
def CurveCyclotomicOnHomology : Prop := ForAllTowerActions fun _ _ _ Z _ _ _ => ∀ e, Z.H2 e
def UnramifiedCoordinateStatement : Prop := ForAllTowerActions fun p _ _ Z X π T => ∀ x ∈ fx X.Ω T.af ⊤, ∀ (B : Finset X.Ω) V, IsUnramifiedOutside₄ x B → IsPlaceTrivialOnConstants ℚ_[p] V → (∀ b ∈ B, b ∈ V) → Set.InjOn (X.ev V) B → Z.ExistsTowerActedOn ((MulAction.stabilizer X.Au V).comap π)
def TowerActionOfCurve : Prop := ForAllBaseExtensionNormalForms fun _ _ _ Z W _ _ _ _ _ _ _ c => c → ∃ T Φ, Z.ActsOnTowerOverBase W.π T Φ
def PropertyOfTowerActionAtPlace : Prop := ForAllBaseExtensionNormalForms fun _ _ _ Z W _ o _ _ _ _ _ _ => ∀ V ∈ W.P, Z.ExistsTowerActedOn (W.De V) → o V
def T1 : Prop := ∀ (C : Type) [Field C] [CharZero C] g (T : Fin (2 * g + 1) → Module.End C (Ix g → C)), (∀ i v w, sy (T i v) (T i w) = sy v w) → (∀ i, Module.finrank C (T i - 1).range ≤ 1) →
  (List.ofFn T).prod = -1 → ∃ (δ : _ → Ix g → C) (c : _ → C), (∀ i, c i ≠ 0 ∧ ∀ v, T i v = v + (c i * sy (δ i) v) • δ i) ∧ Submodule.span C (Set.range δ) = ⊤ ∧
    ∀ I : Set _, (∀ i ∈ I, ∀ j ∉ I, sy (δ i) (δ j) = 0) → (∀ i ∈ I, δ i = 0) ∨ ∀ j ∉ I, δ j = 0
def T2 : Prop := ∀ (C J : Type) [Field C] [CharZero C] [Finite J] g (δ : J → Ix g → C) (c : J → C) (Δ : Set (Ix g → C)), (∀ i, c i ≠ 0 ∧ δ i ∈ Δ ∧ ∀ v ∈ Δ, v + (c i * sy (δ i) v) • δ i ∈ Δ) →
  Submodule.span C (Set.range δ) = ⊤ → (∀ I : Set J, (∀ i ∈ I, ∀ j ∉ I, sy (δ i) (δ j) = 0) → (∀ i ∈ I, δ i = 0) ∨ ∀ j ∉ I, δ j = 0) →
  ∀ A : Matrix (Ix g) (Ix g) C, (∀ v w, sy (A *ᵥ v) w + sy v (A *ᵥ w) = 0) → A ∈ Submodule.span C {N | ∃ u ∈ Δ, ∀ v, N *ᵥ v = sy u v • u}
def OpenOfUnipotentElements : Prop := ∀ (p g : ℕ) [Fact p.Prime] (G : Submonoid (Matrix (Ix g) (Ix g) ℤ_[p])), p ≠ 2 → IsClosed (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])) → (∀ A ∈ G, ∀ v w, sy (A *ᵥ v) (A *ᵥ w) = sy v w) →
  (∀ A : Matrix (Ix g) (Ix g) ℚ_[p], (∀ v w, sy (A *ᵥ v) w + sy v (A *ᵥ w) = 0) → A ∈ Submodule.span ℚ_[p] {N | ∃ N₀ : Matrix (Ix g) (Ix g) ℤ_[p], N₀ * N₀ = 0 ∧ 1 + N₀ ∈ G ∧ N = N₀.map (↑)}) →
  ∃ n : ℕ, ∀ A : Matrix (Ix g) (Ix g) ℤ_[p], (∀ v w, sy (A *ᵥ v) (A *ᵥ w) = sy v w) → (∀ i j, (p : ℤ_[p]) ^ n ∣ (A - 1) i j) → A ∈ G
def OO : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (e : Fin (2 * Y.g + 1) → Z.E) (ε : _ → ℤˣ), (∀ e, Z.H2 e) → ∏ i, ε i = -1 → (∀ (l : Y.ContinuousPadicHom) q, l.1 (Z.κ (List.ofFn e).prod q) = l.1 q) →
  (∀ i, Z.pr (e i) = 1 ∧ ∃ D, Y.C1 D ∧ ∀ l : Y.ContinuousPadicHom, ∀ d ∈ D, l.1 (Z.κ (e i) d) = l.1 d ^ (ε i : ℤ)) → Z.HasOpenImage₂
def LoopsWithProductOne : Prop := ForAllClosedCurveFields fun p _ X => ∀ t n (a : Fin n → Qb p), Transcendental (Qb p) t → a.Injective → ∃ (V : Fin (n + 1) → X.ValuationRings) (γ : Fin (n + 1) → X.PointwiseFixingSubgroup (insert t X.ConstantField₃)), (∀ i, (γ i).1 • V i = V i) ∧
  (∀ i : Fin n, V i.castSucc ∈ X.PP t {a i}) ∧ IsPlaceTrivialOnConstants ℚ_[p] (V (.last n)) ∧ t ∉ V (.last n) ∧ (∀ r, r ^ 2 = t → (γ (.last n)).1 r = -r) ∧ ∀ N : Subgroup (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)), N.Normal →
    (∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) → (∀ W ∈ X.PP t (Set.range a)ᶜ, ∀ s : X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s.1 • W = W → s ∈ N) → (List.ofFn γ).prod ∈ N
def HyperellipticCurveExists : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (g : ℕ) (B : Finset k), B.card = 2 * g + 1 → 0 ∉ B → ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (x y : M), IsFunctionFieldOfGenus k M g ∧ y ≠ 0 ∧
  y ^ 2 = ∏ b ∈ B, (x - algebraMap k M b) ∧ k⟮x, y⟯ = ⊤ ∧ Module.finrank k⟮x⟯ M = 2 ∧ IsUnramifiedOutside₄ x B ∧ IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))) ∧
  ∀ (σ : k ≃+* k) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ θ : RingAut M, (∀ a, θ (algebraMap k M a) = algebraMap k M (σ a)) ∧ θ x = x ∧ θ y = (u : ℤ) • y
def OpenImageFamilyOverLine : Prop := ForAllClosedCurveFields fun p _ X => ∀ t g, Transcendental (Qb p) t → 2 ≤ g → ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (π : Z.E →* X.Au) (T : _) (Φ : _), Y.g = g ∧ Z.ActsOnTowerOverBase π T Φ ∧ π.range = X.PointwiseFixingSubgroup {t} ∧ Z.HasOpenImage₂ ∧
  ∀ V ∈ X.PP t (Set.range fun i : Fin (2 * g) => ((i : ℕ) + 1 : Qb p))ᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ∃ e, π e = s ∧ Z.κ e = 1
def OpenImageExamples : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ SurfaceActionLimitTower.ForAllSurfaceExtensionsOverCurve fun p g _ _ _ _ _ _ _ _ _ _ h s _ => p = q → g = r → h → ¬ s
def G0 : Prop := NodalCurveReduction.FunctionAndNormValues₂ ∧ NodalCurveReduction.GaussFamilyFirstStatement ∧ NodalCurveReduction.GaussValueGroupApproximation ∧ NodalCurveReduction.GaussValuationsDefectless ∧ NodalCurveReduction.RegionValuesAndResidues ∧ NodalCurveReduction.CharacterMultisetStatement ∧ NodalCurveReduction.ReductionCountFormula ∧ NodalCurveReduction.ConnectednessStatement
def SurfaceGroupTowerFiniteness : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), SurfaceActionLimitTower.C.CurveGroupOfTowerAction p (Qb p) Y.Q (tp Y.a) (tp Y.b)
def OfE : Prop := (G0 → V0 ∧ V1 ∧ (V0 → V2) ∧ (V0 → TowerLevelFields → GaussPointExtension) ∧ (V1 → TowerLevelFields → GaussPointExtension → TowerReduction₃)) ∧ (InertiaLifting → GaussPointExtension → InertiaCentralisesGaussGroup) ∧ (TowerLevelFields → InvolutionInvertsHom) ∧ (V2 → TowerLevelFields → GaussPointExtension → InvolutionInvertsHom → R1) ∧ (PlaceValuesAndConjugacy → ModelGroup) ∧ (FullTowerExistence → CurveCyclotomicOnHomology) ∧ (PlaceValuesAndConjugacy → TowerReduction₃ → UnramifiedCoordinateStatement) ∧
  (FullTowerExistence → TowerActionOfCurve) ∧ (SurfaceGroupTowerFiniteness → ExactQuotientAction → DecompositionLocalConj → CurveChangeOfConstants → PropertyOfTowerActionAtPlace) ∧ (PlaceValuesAndConjugacy → N0 → N1 → F1 → BaseCoordinateStatement → SmallDegreeCoordinate → TowerUnramifiedOutside₂ → CurveCyclotomicOnHomology → UnramifiedCoordinateStatement → TowerActionOfCurve → PropertyOfTowerActionAtPlace → SurfaceActionLimitTower.FV) ∧ (SystemsCocyclesSecondHomology → T1 → T2 → OpenOfUnipotentElements → OO) ∧ (PlaceValuesAndConjugacy → CurveGroupComparison → LoopsWithProductOne) ∧
  (PlaceValuesAndConjugacy → SystemsCocyclesSecondHomology → TowerUnramifiedOutside₂ → GaussPointExtension → TowerReduction₃ → InertiaCentralisesGaussGroup → InvolutionInvertsHom → R1 → DoubleCoverResidueField → CurveMapsLift → FullTowerExistence → ModelGroup → CurveCyclotomicOnHomology → OO → LoopsWithProductOne → HyperellipticCurveExists → OpenImageFamilyOverLine) ∧ (PlaceValuesAndConjugacy → CurveCyclotomicOnHomology → OpenImageFamilyOverLine → OpenImageExamples)
end ProPGrothendieck.SurfaceActionWeightCriterion
