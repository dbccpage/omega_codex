import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X X' : ClosedCurveField p}
variable (X l) in
structure SheetWithZero where
  τ : ℕ → X.Ω
  b : X.Ω
  V : X.ValuationRings
  ρ : Qb p
  c : ℤ_[p]
  cl : ℤ_[l]
  φ : ℕ → ℂ_[p]
  z : ℂ_[p]
variable (A : CurveWithCusps X) (A' : CurveWithCusps X') (η : ℕ → Qb p) (e : X.Au → ℤ_[p]) (f : X.Au → ℤ_[l]) (d : SheetWithZero l X)
def SheetWithZero.P : Set X.ValuationRings := PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b
def IsZeroSheetForClasses : Prop := (∀ m ≠ 0, ∀ n, d.τ (n * m) ^ m = d.τ n) ∧ d.τ 0 = 1 ∧ A.Lo (d.τ 1) d.V d.ρ d.b e d.c d.φ ∧ A.IsKummerClassOnSheet (d.τ 1) d.V d.ρ d.b η f d.cl (fun _ _ w => ‖w - 1‖ < 1) ∧ ‖d.z‖ ≤ ‖d.ρ‖ ∧ IsSimpleZeroOfDlogForm d.c d.φ d.z
def IsInertiaFixingClasses (g : X.Au) : Prop := A.NormalisesGroupAndCusps g ∧ X.res g ∈ padicInertiaSubgroup p ∧ (∀ m, X.res g (X.ζ m) = X.ζ m) ∧ cj ℤ_[p] g e = e ∧ cj ℤ_[l] g f = f
def SheetWithZero.FixesPlaceAndRoots (g : X.Au) : Prop := g • d.V = d.V ∧ ∀ n, g (d.τ n) = d.τ n
def HasValuesAtZero (g : X.Au) (x : ℤ_[p]) (y : ℤ_[l]) : Prop := ∃ u ∈ A.J, ∃ a a' a'', d.FixesPlaceAndRoots (u⁻¹ * g) ∧ HasKummerExponent X.ζ (X.res g) d.z a ∧ HasKummerExponent X.ζ (X.res g) (NormedSpace.exp (ser d.φ d.z)) a' ∧ HasKummerExponent η (X.res g) d.z a'' ∧ x = e u - d.c * a - a' ∧ y = f u - d.cl * a''
def IsNonconjugateZeroFamily {k : ℕ} (d : Fin k → SheetWithZero l X) : Prop := IsCompatibleRootsOfUnity₃ l η ∧ ∀ i, IsZeroSheetForClasses A η e f (d i) ∧ ∀ j, ∀ s ∈ A.J, ∀ W ∈ (d i).P, s • W ∈ (d j).P → i = j
def MatchAlongGraph (R : Subgroup (X.Au × X'.Au)) {M : Type} (e : X.Au → M) (e' : X'.Au → M) : Prop := ∀ g ∈ R, g.1 ∈ A.J → e g.1 = e' g.2
def Gd (t : X.Ω) (V : X.ValuationRings) (k : ℕ) : Prop := (∃ a ≠ 0, A.HasValueAtPlace₅ t V e a) ∧ ∃ (a ρ : Fin k → Qb p) (W : Fin k → X.ValuationRings) (b : Fin k → X.Ω), ∀ i, W i ∉ A.C ∧ A.AllClassesExpandOnSheet (t - X.c (a i)) (W i) (ρ i) (b i) ∧ ‖ρ i‖ < ‖a i‖ ∧ (∀ j ≠ i, ‖ρ i‖ < ‖a i - a j‖) ∧
  ∃ φ z, A.Lo (t - X.c (a i)) (W i) (ρ i) (b i) e 0 φ ∧ ‖z‖ ≤ ‖ρ i‖ ∧ IsSimpleZeroOfDlogForm 0 φ z
def IsRamifiedInertiaFixedClass (V : X.ValuationRings) : Prop := A.IsPadicClass l f ∧ ¬ A.Z0 V f ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun g => X.res g ∈ padicInertiaSubgroup p → cj ℤ_[l] g f = f
def FixesParameterAndClasses (t : X.Ω) (V : X.ValuationRings) (g : X.Au) : Prop := A.NormalisesGroupAndCusps g ∧ A.KeepsUniversalPoint V g ∧ g t = t ∧ ∀ e, A.IsPadicClass p e → cj ℤ_[p] g e = e
def SpansClassesAtPlace (V : X.ValuationRings) {k : ℕ} (e : Fin k → X.Au → ℤ_[p]) : Prop := ∀ x, A.IsPadicClass p x ∧ A.Z0 V x ↔ x ∈ Submodule.span ℤ_[p] (Set.range e)
end
def L1 : Prop := ForallCurvesWithCusps fun p _ X A => ∀ t V ρ b, A.IsDiscSheet₂ t V ρ b → A.AllClassesExpandOnSheet t V (p ^ 2 * ρ) b ∧ ∀ (l : ℕ) [Fact l.Prime] η f, IsCompatibleRootsOfUnity₃ l η → A.IsPadicClass l f → (∃ c, A.IsKummerClassOnSheet t V ρ b η f c fun _ _ w => ‖w - 1‖ < 1) ∧
  ∀ c R, A.IsKummerClassOnSheet t V ρ b η f c R → (c = 0 ↔ A.Z0 V f) ∧ ∀ s ∈ A.J, ∀ x : ℤ_[l], s • V = V → (∀ m y, y ^ l ^ m = t → s y = X.c (η m) ^ x.appr m * y) → f s = c * x
def L2 : Prop := ForallCurvesWithCusps fun p _ X A => ∀ t V ρ b e c φ, A.Lo t V ρ b e c φ → (∀ ρ' b' c' φ', A.Lo t V ρ' b' e c' φ' → c = c' ∧ φ = φ') ∧ (∀ (a : ℤ_[p]) e' c' φ', A.Lo t V ρ b e' c' φ' → A.Lo t V ρ b (e + a • e') (c + a * c') (φ + zC p a • φ')) ∧
  (∀ A₁ ρ' b', A.IsCoveringWithSameCusps A₁ → ‖ρ'‖ ≤ ‖ρ‖ → A₁.IsDiscSheet₂ t V ρ' b' → A₁.Lo t V ρ' b' (Set.indicator A₁.J e) c φ) ∧ (∀ g, A.NormalisesGroupAndCusps g → A.Lo (g t) (g • V) (X.res g ρ) (g b) ((X.χ g).1 • cj ℤ_[p] g e) c fun k => X.res g • φ k) ∧
  ∀ t' ρ' b', A.IsDiscSheet₂ t' V ρ' b' → ∃ u : Qb p, u ≠ 0 ∧ ∀ e' a, A.HasValueAtPlace₅ t V e' a ↔ A.HasValueAtPlace₅ t' V e' (u * a)
def LocalExpansionComparison : Prop := ForallCurvesWithCusps fun p _ X A => ∀ t a V ρ b e c φ B, A.Lo (t - X.c a) V ρ b e c φ → IsUnramifiedContinuousRep X t B A.J (fun s => !![1, zC p (e s); 0, 1]) → ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V ρ b, X.ev W t ∉ B →
  (X.ev W t - a : Qb p) * cr X t 1 (fun s => zC p (e s)) W = zC p c + ser (th φ) (X.ev W t - a : Qb p) ∧ (W = V → cr X t 1 (fun s => zC p (e s)) W = φ 1)
def ClassBasesAndAction : Prop := ForallCurvesWithCusps fun p _ X A => ∀ t ρ b, ∀ V ∈ A.C, A.C4 → A.IsDiscSheet₂ t V ρ b → (∃ (k : ℕ) (e : Fin k → _), SpansClassesAtPlace A V e ∧ LinearIndependent ℤ_[p] e) ∧ ∃ (k : ℕ) (U : OpenSubgroup (padicAbsGaloisGroup p)) (π : U →* GL (Fin k) ℤ_[p]), Continuous π ∧
  ∀ σ : U, (∃ g, X.res g = σ ∧ A.NormalisesGroupAndCusps g ∧ g • V = V ∧ g t = t) ∧ (π σ = 1 → ∀ m, σ.1 (X.ζ m) = X.ζ m) ∧ ∀ g, X.res g = σ → A.NormalisesGroupAndCusps g → A.KeepsUniversalPoint V g → g t = t → (π σ = 1 ↔ FixesParameterAndClasses A t V g)
def GoodClassesGenericAtCusp : Prop := ForallCurvesWithCusps fun p _ _ A => ∀ t ρ b r k (e : Fin k → _), ∀ V ∈ A.C, A.C4 → A.IsDiscSheet₂ t V ρ b → A.HasEulerRank (r + 1) → SpansClassesAtPlace A V e → ∃ F : MvPolynomial (Fin k) ℂ_[p], F ≠ 0 ∧ ∀ a : Fin k → ℤ_[p], MvPolynomial.eval (zC p ∘ a) F ≠ 0 → Gd A (∑ i, a i • e i) t V r
def ForallClassesAndZeroSheets (T : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (X : ClosedCurveField p), CurveWithCusps X → (ℕ → Qb p) → (X.Au → ℤ_[p]) → (X.Au → ℤ_[l]) → SheetWithZero l X → Prop) : Prop :=
  ForallCurvesWithCusps fun p _ X A => ∀ (l : ℕ) [Fact l.Prime] η e f d, l ≠ p → IsCompatibleRootsOfUnity₃ l η → IsZeroSheetForClasses A η e f d → T p l X A η e f d
def VH : Prop := ForallClassesAndZeroSheets fun _ _ _ _ X A η e f d => (HyperbolicCurves.HoldsNearIdentity₃ X fun g => IsInertiaFixingClasses A e f g → (∀ k, X.res g • d.φ k = d.φ k) ∧ (X.res g • d.z = d.z → ∃ x y, HasValuesAtZero A η e f d g x y)) ∧
  ∀ g g' x y x' y', IsInertiaFixingClasses A e f g → IsInertiaFixingClasses A e f g' → HasValuesAtZero A η e f d g x y → HasValuesAtZero A η e f d g' x' y' → HasValuesAtZero A η e f d (g * g') (x + x') (y + y') ∧ (g = g' → x = x' ∧ y = y')
def VertexAtZero : Prop := ForallClassesAndZeroSheets fun p l _ _ X A η e f d => ∀ w, w ^ 2 = ser (th (th d.φ)) d.z → ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ k, ∀ᶠ m in atTop, ∀ χ : X.Au → ZMod (l ^ k * p ^ m * p),
  (∀ s ∈ A.J, ∀ a : ℤ, χ s = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ e s - a ∧ (l : ℤ_[l]) ^ k ∣ f s - a) → ∃ v, IsArtinSchreierVertex A v χ ∧ v.P ⊆ d.P ∧ ∀ g x y, IsInertiaFixingClasses A e f g → X.res g ∈ U → X.res g • w = w → HasValuesAtZero A η e f d g x y →
    ∀ u ∈ A.J, (p : ℤ_[p]) ^ (m + 1) ∣ e u - x → (l : ℤ_[l]) ^ k ∣ f u - y → v.ShiftsReductionBy (u⁻¹ * g) 0
def TransportAlongGraphCoverings : Prop := ForallCurvePairsWithGraphs fun p _ X X' A A' n R => (∀ r, A.HasEulerRank r ↔ A'.HasEulerRank r) ∧ (∀ (M : Type) [AddCommGroup M] 𝓕 e, 𝓕 ≠ ⊥ → A.IsHomExtendedByZero 𝓕 e → (∀ k ∈ A.K, e k = 0) → ∃! e', A'.IsHomExtendedByZero 𝓕 e' ∧ MatchAlongGraph A R (M := M) e e') ∧
  (∀ e', A'.IsPadicClass p e' → ∃ e, A.IsPadicClass p e ∧ MatchAlongGraph A R e e') ∧ (∀ A₁, A.IsCoveringWithSameCusps A₁ → ∃ A₁' R₁, A'.IsCoveringWithSameCusps A₁' ∧ A₁.IsClosedIsomorphismGraph₂ A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧
  ∀ A₁', A'.IsCoveringWithSameCusps A₁' → A.IsCoveringGroup ((R ⊓ A₁'.J.comap (MonoidHom.snd X.Au X'.Au)).map (MonoidHom.fst _ _))
def ZerosHavePartners : Prop := ForallCurvePairsWithGraphs fun p _ X X' A A' _ R => ∀ (l : ℕ) [Fact l.Prime] η e e' f f' k (d : Fin k → SheetWithZero l X) (d' : Fin k → SheetWithZero l X') (N : Subgroup (X.Au × X'.Au)), l ≠ p → A.C.Nonempty → A'.C.Nonempty → A.HasEulerRank k → IsNonconjugateZeroFamily A η e f d → IsNonconjugateZeroFamily A' η e' f' d' →
  MatchAlongGraph A R e e' → MatchAlongGraph A R f f' → e.Surjective → f.Surjective → N ≤ R → (∀ g ∈ N, IsInertiaFixingClasses A e f g.1 ∧ IsInertiaFixingClasses A' e' f' g.2) →
  ∀ i, ∃ j, ∃ N₁ ≤ N, N₁.relIndex N ≠ 0 ∧ ∀ g ∈ N₁, ∃ x y, HasValuesAtZero A η e f (d i) g.1 x y ∧ HasValuesAtZero A' η e' f' (d' j) g.2 x y
def InertiaFixedTameClassExists : Prop := ForallCurvesWithCusps fun p _ _ A => ∀ (l : ℕ) [Fact l.Prime], ∀ V ∈ A.C, l ≠ p → A.C4 → ∃ A₀, A.IsCoveringWithSameCusps A₀ ∧ ∀ A₁, A₀.IsCoveringWithSameCusps A₁ → ∃ f : _ → ℤ_[l], f.Surjective ∧ IsRamifiedInertiaFixedClass A₁ f V
def ForallGraphsWithParameters (T : ∀ (p : ℕ) [Fact p.Prime] (X X' : ClosedCurveField p), CurveWithCusps X → CurveWithCusps X' → Subgroup (X.Au × X'.Au) → X.Ω → X'.Ω → X.ValuationRings → X'.ValuationRings → ℕ → Prop) : Prop := ForallCurvePairsWithGraphs fun p _ X X' A A' _ R => ∀ (l : ℕ) [Fact l.Prime] (f : _ → ℤ_[l]) t t' ρ ρ' b b' r,
  ∀ V ∈ A.C, ∀ V' ∈ A'.C, ∀ g ∈ R.map (X.res.prodMap X'.res), l ≠ p → g.1 ∈ padicInertiaSubgroup p → g.2 ∈ padicInertiaSubgroup p → Tendsto (fun k => g ^ l ^ k) atTop (𝓝 1) → ¬ HasKummerExponent 1 g.1 p (0 : ℤ_[l]) → f.Surjective → IsRamifiedInertiaFixedClass A f V →
    A.C4 → A'.C4 → A.HasEulerRank (r + 1) → A.IsDiscSheet₂ t V ρ b → A'.IsDiscSheet₂ t' V' ρ' b' → (∀ g ∈ R, A.KeepsUniversalPoint V g.1 ↔ A'.KeepsUniversalPoint V' g.2) → T p X X' A A' R t t' V V' r
def InertiaUnitScalingCondition {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X') (R : Subgroup (X.Au × X'.Au)) (t : X.Ω) (t' : X'.Ω) (V : X.ValuationRings) (V' : X'.ValuationRings) (G : (X.Au → ℤ_[p]) → (X'.Au → ℤ_[p]) → Prop) : Prop :=
  ∃ c : ℤ_[p]ˣ, ∀ g ∈ R, X.res g.1 ∈ padicInertiaSubgroup p → X'.res g.2 ∈ padicInertiaSubgroup p → FixesParameterAndClasses A t V g.1 → FixesParameterAndClasses A' t' V' g.2 → ∀ (e : Fin 2 → _) (e' : Fin 2 → _) (a a' : Fin 2 → _) (u u' : ℤ_[p]),
    (∀ i, MatchAlongGraph A R (e i) (e' i) ∧ (e i).Surjective ∧ A.HasValueAtPlace₅ t V (e i) (a i) ∧ A'.HasValueAtPlace₅ t' V' (e' i) (a' i) ∧ G (e i) (e' i)) → HasKummerExponent X.ζ (X.res g.1) (a 0 / a 1) u → HasKummerExponent X'.ζ (X'.res g.2) (a' 0 / a' 1) u' → u = c * u'
def K1 : Prop := ForallGraphsWithParameters fun _ _ _ _ A A' R t t' V V' r => InertiaUnitScalingCondition A A' R t t' V V' fun e e' => Gd A e t V r ∧ Gd A' e' t' V' r
def K2 : Prop := ForallGraphsWithParameters fun _ _ _ _ A A' R t t' V V' _ => InertiaUnitScalingCondition A A' R t t' V V' fun _ _ => True
def T1 : Prop := ForallGraphsWithParameters fun p _ X X' A A' R t t' V V' _ => ∀ I : Subgroup (X.Au × X'.Au), (∀ g, g ∈ I ↔ g ∈ R ∧ X.res g.1 ∈ padicInertiaSubgroup p ∧ X'.res g.2 ∈ padicInertiaSubgroup p) →
  (∀ H : Subgroup (padicAbsGaloisGroup p), ((∀ σ ∈ H, A.FixesValueRatios t V σ) → H.relIndex (I.map (X.res.comp (MonoidHom.fst _ _))) = 0) ∧ ((∀ σ ∈ H, A'.FixesValueRatios t' V' σ) → H.relIndex (I.map (X'.res.comp (MonoidHom.snd _ _))) = 0)) →
  ∃ (τ : padicAbsGaloisGroup p) (c : ℂ_[p]), c ≠ 0 ∧ ∀ e e' a a', MatchAlongGraph A R e e' → A.HasValueAtPlace₅ t V e a → A'.HasValueAtPlace₅ t' V' e' a' → a' = c * τ • a
def H1 : Prop := ForallCurvesWithCusps fun p _ _ A => A.IsHyperbolic₂ → ∀ V ∈ A.C, ∃ A₀, A.IsCoveringWithSameCusps A₀ ∧ ∀ A₁ t ρ b (σ : padicAbsGaloisGroup p), A₀.IsCoveringWithSameCusps A₁ → A₁.IsDiscSheet₂ t V ρ b → (∀ A₂, A₁.IsCoveringWithSameCusps A₂ → (∀ s ∈ A₁.J, s • V = V → s ∈ A₂.J) → A₂.FixesValueRatios t V σ) → σ = 1
def OfC : Prop := (LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) → L1 ∧ TransportAlongGraphCoverings ∧ (L1 → L2) ∧ (L1 → L2 → LocalExpansionComparison ∧ ClassBasesAndAction ∧ VH ∧ VertexAtZero ∧ (LocalExpansionComparison → GoodClassesGenericAtCusp) ∧ (PointValuesInfiniteOrbits → H1) ∧ (ClassBasesAndAction → GoodClassesGenericAtCusp → VertexAtZero → F3 → S5 → M3 → InertiaFixedTameClassExists) ∧
  (TransportAlongGraphCoverings → (VH → VertexAtZero → InertiaFixingCharacterAction → InertiaActionOnFaithfulPart → ZerosHavePartners) ∧ (ClassBasesAndAction → (VH → ZerosHavePartners → K1) ∧ (GoodClassesGenericAtCusp → (K1 → K2) ∧ (K2 → SU → LieExtensionStabilizerUnit → T1) ∧ (CuspsPreserved₂ → PointValuesInfiniteOrbits → TM → InertiaFixedTameClassExists → T1 → H1 → TA)))))
end ProPGrothendieck.CurvesOverTowers
