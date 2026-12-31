import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ApproximateMapsAndLayers.StatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ApproximateMapsAndLayers.Statement
noncomputable section
namespace ProPGrothendieck.FieldOfNormsTowers
open Function Set Filter Topology Polynomial
open scoped Classical
section
variable {k K L : Type} [Field k] [Field K] [NormedField L] [Algebra K L] {G : Subgroup (LaurentSeriesAut k)} (θ : (L ≃ₐ[K] L) ≃* G) (M : ℕ → FiniteGaloisSubextension K L)
def IsLayerSequence : Prop := ∀ m σ, σ ∈ (M m).1.fixingSubgroup ↔ θ σ ∈ Lw G m
def HasAtLeastLinearGrowth (r : ℕ → ℝ) : Prop := ∃ δ > (0 : ℝ), ∀ᶠ m in atTop, δ * m ≤ r m
structure Ap (N : FiniteGaloisSubextension K L) (l : LaurentSeries k → L) (r : ℝ) : Prop where
  me : ∀ a, l a ∈ N.1
  un : IsUniformizerOfSet (N.1 : Set L) (l (tt k))
  vl : l 0 = 0 ∧ ∀ a ≠ 0, ‖l a‖ = ‖l (tt k)‖ ^ a.order
  mu : ∀ a b, IsRelativelyCloseOfOrder (l (tt k)) r (l a * l b) (l (a * b))
  ad : ∀ a b, ‖l (a + b) - l a - l b‖ ≤ max ‖l a‖ ‖l b‖ * ‖l (tt k)‖ ^ r
  eq : ∀ σ a, IsRelativelyCloseOfOrder (l (tt k)) r (σ (l a)) (l ((θ σ).1 a))
  sj : ∀ b ∈ N.1, ∃ a, IsRelativelyCloseOfOrder (l (tt k)) r b (l a)
def IsApproximateTower (l : ℕ → LaurentSeries k → L) : Prop := IsLayerSequence θ M ∧ ∃ r, HasAtLeastLinearGrowth r ∧ ∀ᶠ m in atTop, Ap θ (M m) (l m) (r m) ∧ ∀ a, IsRelativelyCloseOfOrder (l m (tt k)) (r m) (l (m + 1) a ^ (Lw G (m + 1)).relIndex (Lw G m)) (l m a)
def IsJumpBoundedTower : Prop := Monotone M ∧ (∀ N, ∃ m, N ≤ M m) ∧ (∀ m N, M m ≤ N → (M m).1.fixingSubgroup ≤ Lo N m) ∧ ¬ Summable fun m => ((M m).1.fixingSubgroup.index : ℝ)⁻¹
def IsCoefficientwiseMap {k' : Type} [Field k'] (f : k →+* k') (μ : LaurentSeries k →+* LaurentSeries k') : Prop := ∀ a n, (μ a).coeff n = f (a.coeff n)
end
section
variable {C Ω : Type} [NormedField C] [NormedField Ω] (s : C →* Ω)
structure IsTiltSharpMap (p : ℕ) : Prop where
  ch : ‖(p : Ω)‖ < 1
  nm : ∀ c, ‖s c‖ = ‖c‖
  ad : ∀ a b, ‖s (a + b) - s a - s b‖ ≤ ‖(p : Ω)‖ * max ‖a‖ ‖b‖
  sj : ∀ x : ℕ → Ω, (∀ n, x (n + 1) ^ p = x n) → ∃ c : ℕ → C, ∀ n, c (n + 1) ^ p = c n ∧ s (c n) = x n
variable (k : Type) [Field k] [Algebra k C]
def IsLocalSubfieldOverTilt (K : Subfield Ω) (π : Ω) : Prop := Lc (range fun c => s (algebraMap k C c)) K π ∧ HasDenseAlgebraicElements K
def TiltedAutomorphismGroup (K : Subfield Ω) : Subgroup (IsometricAut k C) := .closure {g | ∃ σ : Ω ≃ₐ[K] Ω, ∀ c, s (g • c) = σ (s c)}
variable {k₀ : Type} [Field k₀] (e : LaurentSeries k₀ →+* C)
def E0 : Prop := Gd k (e (tt k₀)) ∧ (∀ a ≠ 0, ‖e a‖ = ‖e (tt k₀)‖ ^ a.order) ∧ ∀ c, e (HahnSeries.C c) ∈ range (algebraMap k C)
def IsGroupOfLifts (G : Subgroup (LaurentSeriesAut k₀)) (E : Subgroup (IsometricAut k C)) : Prop := ∀ g, g ∈ E ↔ ∃ γ ∈ G, g • e (tt k₀) = e (γ (tt k₀))
structure IsEmbeddedTower (p : ℕ) (H : Subfield Ω) {K L : Type} [Field K] [NormedField L] [Algebra K L] {G : Subgroup (LaurentSeriesAut k₀)} (θ : (L ≃ₐ[K] L) ≃* G) (l : ℕ → LaurentSeries k₀ → L) (ι : L →+* Ω) : Prop where
  is : ∀ a, ‖ι a‖ = ‖a‖
  kk : (∀ a, ι (algebraMap K L a) ∈ H) ∧ ∃ a, IsLocalSubfieldOverTilt s k H (ι (algebraMap K L a))
  lt : IsGroupOfLifts k e G (TiltedAutomorphismGroup s k H)
  th : ∀ (g : IsometricAut k C) (σ : Ω ≃ₐ[H] Ω) τ, (∀ c, s (g • c) = σ (s c)) → ((∀ a, ι (τ a) = σ (ι a)) ↔ g • e (tt k₀) = e ((θ τ).1 (tt k₀)))
  ln : ∃ (b : ℕ) (n : ℕ → ℕ) (r : ℕ → ℝ), HasAtLeastLinearGrowth r ∧ ∀ᶠ m in atTop, ∀ a c, c ^ p ^ n m = e a ^ p ^ b → IsRelativelyCloseOfOrder (ι (l m (tt k₀))) (r m) (s c) (ι (l m a))
def IsTeichmullerLift {F : Type} [NormedField F] (τ : k →*₀ F) : Prop := ∃ ρ < (1 : ℝ), ∀ a, ‖τ a‖ ≤ 1 ∧ ∀ b, ‖τ (a + b) - τ a - τ b‖ ≤ ρ
end
def ForallCompleteAlgClosedFields (R : ∀ (Ω : Type) [NormedField Ω] [IsUltrametricDist Ω], Prop) : Prop := ForallUltrametricFields fun Ω _ _ => ∀ [CompleteSpace Ω] [IsAlgClosed Ω], R Ω
def ExistsCompleteAlgClosedField (R : ∀ (Ω : Type) [NormedField Ω] [IsUltrametricDist Ω], Prop) : Prop := ∃ (Ω : Type) (_ : NormedField Ω) (_ : IsUltrametricDist Ω), CompleteSpace Ω ∧ IsAlgClosed Ω ∧ R Ω
def ForallTiltPairs (R : ∀ (p : ℕ) [Fact p.Prime] (k C Ω : Type) [Field k] [NormedField C] [Algebra k C] [IsUltrametricDist C] [NormedField Ω], (C →* Ω) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k], ForallCompleteAlgClosedFields fun C _ _ => ∀ [Algebra k C], (∀ c : k, ‖algebraMap k C c‖ ≤ 1) → ForallCompleteAlgClosedFields fun Ω _ _ => ∀ s, IsTiltSharpMap s p → R p k C Ω s
def ForallTotallyRamifiedExtensions (R : ∀ (_ : ℕ) (K L : Type) [Field K] [NormedField L] [Algebra K L], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [NormedField L] [Algebra K L], IsTotallyRamifiedGaloisLocal K L p → R p K L
def ForallGaloisTowers (R : ∀ (_ : ℕ) (k K L : Type) [Field k] [Field K] [NormedField L] [Algebra K L] (G : Subgroup (LaurentSeriesAut k)), ((L ≃ₐ[K] L) ≃* G) → (ℕ → FiniteGaloisSubextension K L) → Prop) : Prop :=
  ForallLaurentAutSubgroups fun p k _ G => ∀ (K L : Type) [Field K] [NormedField L] [Algebra K L] θ M, IsTotallyRamifiedGaloisLocal K L p → R p k K L G θ M
def T0 : Prop := ForallTotallyRamifiedExtensions fun _ K L _ _ _ => (∀ (σ : L ≃ₐ[K] L) a, ‖σ a‖ = ‖a‖) ∧ ∀ M : FiniteGaloisSubextension K L, (∃ π, IsUniformizerOfSet (M.1 : Set L) π) ∧ (∀ π, IsUniformizerOfSet (M.1 : Set L) π → Lc (range (algebraMap K L)) M.1.toSubfield π ∧
    ∀ n σ, (σ ∈ Lo M n ↔ IsRelativelyCloseOfOrder π n (σ π) π) ∧ (σ ∈ Lo M n → ∀ a ∈ M.1, IsRelativelyCloseOfOrder π n (σ a) a)) ∧ (∀ a ∈ M.1, SubextensionRelativeNorm M M a = a) ∧
  ∀ N, M ≤ N → (∀ a b, SubextensionRelativeNorm M N (a * b) = SubextensionRelativeNorm M N a * SubextensionRelativeNorm M N b) ∧ Continuous (SubextensionRelativeNorm M N) ∧ N.1.fixingSubgroup.relIndex M.1.fixingSubgroup ≠ 0 ∧ (∀ π, IsUniformizerOfSet (N.1 : Set L) π → IsUniformizerOfSet (M.1 : Set L) (SubextensionRelativeNorm M N π)) ∧
    (∀ a, ‖SubextensionRelativeNorm M N a‖ = ‖a‖ ^ N.1.fixingSubgroup.relIndex M.1.fixingSubgroup) ∧ (∀ a ∈ N.1, SubextensionRelativeNorm M N a ∈ M.1 ∧ ∀ σ : L ≃ₐ[K] L, SubextensionRelativeNorm M N (σ a) = σ (SubextensionRelativeNorm M N a)) ∧ (∀ N', N ≤ N' → ∀ a ∈ N'.1, SubextensionRelativeNorm M N (SubextensionRelativeNorm N N' a) = SubextensionRelativeNorm M N' a) ∧
    ∀ π π' (σ : L ≃ₐ[K] L), IsUniformizerOfSet (M.1 : Set L) π → IsUniformizerOfSet (N.1 : Set L) π' → ‖σ π - π‖ = ∏ᶠ q : M.1.fixingSubgroup ⧸ N.1.fixingSubgroup.subgroupOf M.1.fixingSubgroup, ‖σ π' - (q.out : L ≃ₐ[K] L) π'‖
def N1 : Prop := ForallTotallyRamifiedExtensions fun p K L _ _ _ => ∀ (M N : FiniteGaloisSubextension K L) π n, M ≤ N → IsUniformizerOfSet (M.1 : Set L) π → n ≠ 0 → M.1.fixingSubgroup ≤ Lo N n → (∃ e, N.1.fixingSubgroup.relIndex M.1.fixingSubgroup = p ^ e) ∧ (M ≠ N → ‖(p : L)‖ ≤ ‖π‖ ^ (cc p * n)) ∧
  ∀ a ∈ N.1, IsRelativelyCloseOfOrder π (cc p * n) (a ^ N.1.fixingSubgroup.relIndex M.1.fixingSubgroup) (SubextensionRelativeNorm M N a) ∧ (‖a‖ ≤ 1 → ‖SubextensionRelativeNorm M N (1 + a) - 1 - SubextensionRelativeNorm M N a‖ ≤ ‖a‖ * ‖π‖ ^ (cc p * n - 1)) ∧
    ∀ b ∈ N.1, ‖SubextensionRelativeNorm M N (a + b) - SubextensionRelativeNorm M N a - SubextensionRelativeNorm M N b‖ ≤ max ‖SubextensionRelativeNorm M N a‖ ‖SubextensionRelativeNorm M N b‖ * ‖π‖ ^ (cc p * n)
def N2 : Prop := ForallTotallyRamifiedExtensions fun _ K L _ _ _ => ∀ M : ℕ → FiniteGaloisSubextension K L, IsJumpBoundedTower M → ∀ π : ℕ → L, (∀ m, IsUniformizerOfSet ((M m).1 : Set L) (π m)) → ∀ r, HasAtLeastLinearGrowth r → (∀ m (s : ℝ), ∀ᶠ n in atTop, ∀ a ∈ (M n).1, ∀ b ∈ (M n).1, IsRelativelyCloseOfOrder (π n) (r n) a b → IsRelativelyCloseOfOrder (π m) s (SubextensionRelativeNorm (M m) (M n) a) (SubextensionRelativeNorm (M m) (M n) b)) ∧
  ∀ x y : ℕ → L, (∀ m, x m ∈ (M m).1 ∧ y m ∈ (M m).1 ∧ SubextensionRelativeNorm (M m) (M (m + 1)) (x (m + 1)) = x m ∧ SubextensionRelativeNorm (M m) (M (m + 1)) (y (m + 1)) = y m) → (∀ᶠ m in atTop, IsRelativelyCloseOfOrder (π m) (r m) (x m) (y m)) → x = y
def N3 : Prop := ForallTotallyRamifiedExtensions fun _ K L _ _ _ => ∀ M : ℕ → FiniteGaloisSubextension K L, IsJumpBoundedTower M → ∀ π : ℕ → L, (∀ m, IsUniformizerOfSet ((M m).1 : Set L) (π m)) → ∀ r m₀, HasAtLeastLinearGrowth r → ∃ r', HasAtLeastLinearGrowth r' ∧ ∀ y : ℕ → L,
  (∀ m ≥ m₀, y m ∈ (M m).1 ∧ IsRelativelyCloseOfOrder (π m) (r m) (SubextensionRelativeNorm (M m) (M (m + 1)) (y (m + 1))) (y m) ∧ ‖SubextensionRelativeNorm (M m) (M (m + 1)) (y (m + 1))‖ = ‖y m‖) → ∃ x ∈ NormCompatibleFamilies K L, ∀ m ≥ m₀, IsRelativelyCloseOfOrder (π m) (r' m) (x (M m)) (y m) ∧ ‖x (M m)‖ = ‖y m‖
def N4 : Prop := ForallTotallyRamifiedExtensions fun p K L _ _ _ => ∀ M : ℕ → FiniteGaloisSubextension K L, IsJumpBoundedTower M → ∀ m ≠ 0, ∀ π, IsUniformizerOfSet ((M m).1 : Set L) π → ∀ b ∈ (M m).1, ∃ x ∈ NormCompatibleFamilies K L, ‖x (M m)‖ = ‖b‖ ∧ IsRelativelyCloseOfOrder π (cc p * m) (x (M m)) b
def ExistsJumpBoundedTower : Prop := ForallTotallyRamifiedExtensions fun _ K L _ _ _ => (∀ u, IsOpen (Up K L u : Set (L ≃ₐ[K] L))) → ∃ M : ℕ → FiniteGaloisSubextension K L, IsJumpBoundedTower M ∧ ∀ m, ∀ᶠ N in atTop, Lo N m = (M m).1.fixingSubgroup
def JumpBoundedOfApproximateTower : Prop := ForallGaloisTowers fun _ _ K L _ _ _ _ _ θ M => ∀ l, IsApproximateTower θ M l → IsJumpBoundedTower M ∧ ∀ u, IsOpen (Up K L u : Set (L ≃ₐ[K] L))
def FieldOfNormsOfApproximateTower : Prop := ForallGaloisTowers fun p k _ _ _ _ _ _ _ θ M => ∀ l, IsApproximateTower θ M l → ∃ j, IsFieldOfNormsRealisation p θ j ∧ ∃ r, HasAtLeastLinearGrowth r ∧ ∀ᶠ m in atTop, ∀ a, IsRelativelyCloseOfOrder (l m (tt k)) (r m) (j a (M m)) (l m a)
def FT : Prop := ForallFieldOfNormsRealisations fun _ _ _ _ _ _ _ _ _ θ j => ∃ M, IsApproximateTower θ M fun m a => j a (M m)
def A0 : Prop := ForallUltrametricFields fun L _ _ => ∀ K : Subfield L, IsComplete (K : Set L) → (∃ a ∈ K, 1 < ‖a‖) → (∀ a : L, IsAlgebraic K a) → ExistsCompleteAlgClosedField fun Ω _ _ => ∃ ι : L →+* Ω, (∀ a, ‖ι a‖ = ‖a‖) ∧ HasDenseAlgebraicElements (K.map ι)
def NormRescaling : Prop := ForallCompleteAlgClosedFields fun Ω _ _ => ∀ r > (0 : ℝ), ExistsCompleteAlgClosedField fun Ω' _ _ => ∃ f : Ω ≃+* Ω', ∀ a, ‖f a‖ = ‖a‖ ^ r
def ExistsTilt : Prop := ForallCompleteAlgClosedFields fun Ω _ _ => ∀ p : ℕ, p.Prime → ‖(p : Ω)‖ < 1 → ∃ (C : Type) (_ : NormedField C) (s : C →* Ω), IsUltrametricDist C ∧ CompleteSpace C ∧ CharP C p ∧ (Surjective fun c : C => c ^ p) ∧ IsTiltSharpMap s p
def TiltSharpMapProperties : Prop := ForallCompleteAlgClosedFields fun Ω _ _ => ForallUltrametricFields fun C _ _ => ∀ (p : ℕ) [Fact p.Prime] [CharP C p] [CompleteSpace C] (s : C →* Ω), IsTiltSharpMap s p → (Surjective fun c : C => c ^ p) → IsAlgClosed C ∧
  ∀ (k : Type) [Field k] [CharP k p] [PerfectField k] (τ : k →*₀ Ω), IsTeichmullerLift k τ → ∃ i : k →+* C, ∀ a, s (i a) = τ a
def W0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k], ∃ (K : Type) (_ : NormedField K) (τ : k →*₀ K), IsUltrametricDist K ∧ IsTeichmullerLift k τ ∧ Lc (range τ) ⊤ (p : K) ∧
  ForallUltrametricFields fun Ω _ _ => ∀ [CompleteSpace Ω] (τ' : k →*₀ Ω), IsTeichmullerLift k τ' → (p : Ω) ≠ 0 → ∃ (f : K →+* Ω) (r : ℝ), 0 < r ∧ (∀ a, f (τ a) = τ' a) ∧ ∀ a, ‖f a‖ = ‖a‖ ^ r
def SharpMapProperties : Prop := ForallTiltPairs fun p _ _ C Ω _ _ _ _ _ s => Surjective s ∧ Continuous s ∧ (∀ a b, ‖s (a - b) - (s a - s b)‖ ≤ ‖(p : Ω)‖ * max ‖a‖ ‖b‖) ∧ (∀ a b : C, (∀ n a' b', a' ^ p ^ n = a → b' ^ p ^ n = b → s a' = s b') → a = b) ∧
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x : Ω) n, ‖x - 1‖ ^ p ^ n ≤ δ → ‖x ^ p ^ n - 1‖ ≤ ε) ∧ (∀ (x : Ω) n, ‖x - 1‖ ≤ 1 → ‖x ^ p ^ n - 1‖ ≤ max (‖x - 1‖ ^ p ^ n) ‖(p : Ω)‖) ∧
  ForallCompleteAlgClosedFields fun Ω' _ _ => ∀ s' : C →* Ω', IsTiltSharpMap s' p → ∀ (Φ : Ω ≃+* Ω') (r : ℝ), 0 < r → (∀ a, ‖Φ a‖ = ‖a‖ ^ r) → ∃ g : C ≃+* C, ∀ c, s' (g c) = Φ (s c)
def TiltedGroupProperties : Prop := ForallTiltPairs fun _ _ k C Ω _ _ _ _ _ s => ∀ K π, IsLocalSubfieldOverTilt s k K π → MeetsEveryResidueClass (range fun c => s (algebraMap k C c)) univ ∧ IsCompactIsometricSubgroup (TiltedAutomorphismGroup s k K) ∧ (∀ g, g ∈ TiltedAutomorphismGroup s k K ↔ ∃ σ : Ω ≃ₐ[K] Ω, ∀ c, s (g • c) = σ (s c)) ∧
  (∀ a b : Ω, IsAlgebraic K a → aeval b (minpoly K a) = 0 → ∃ (g : IsometricAut k C) (σ : Ω ≃ₐ[K] Ω), (∀ c, s (g • c) = σ (s c)) ∧ σ a = b) ∧
  (∀ N : IntermediateField K Ω, Algebra.IsAlgebraic K N → ∀ τ : N →ₐ[K] Ω, ∃ (g : IsometricAut k C) (σ : Ω ≃ₐ[K] Ω), (∀ c, s (g • c) = σ (s c)) ∧ ∀ a : N, σ a = τ a) ∧
  ∀ W, IsClosedFiniteIndexIn W (TiltedAutomorphismGroup s k K) → ∃ M π', K ≤ M ∧ IsLocalSubfieldOverTilt s k M π' ∧ TiltedAutomorphismGroup s k M = W ∧ ‖π'‖ ^ W.relIndex (TiltedAutomorphismGroup s k K) = ‖π‖ ∧ ∀ c, s c ∈ M ↔ IsSeparable K (s c) ∧ ∀ g ∈ W, s (g • c) = s c
def NearUniformiserComparison : Prop := ForallTiltPairs fun p _ k C Ω _ _ _ _ _ s => ∀ K π (y : C) r, IsLocalSubfieldOverTilt s k K π → 0 < r → ‖(p : Ω)‖ ≤ ‖π‖ ^ r → IsRelativelyCloseOfOrder π r (s y) π → (∀ a ∈ LaurentSubfield k y, ∃ b ∈ K, IsRelativelyCloseOfOrder π r (s a) b) ∧ ∀ b ∈ K, ∃ a ∈ LaurentSubfield k y, IsRelativelyCloseOfOrder π r (s a) b
def CloseFieldsGroupComparison : Prop := ForallTiltPairs fun p _ k C Ω _ _ _ _ _ s => ∀ V φ, IsFiltrationWithHeights V φ → ∀ K π (y : C) x, IsLocalSubfieldOverTilt s k K π → Gd k y → ‖(p : Ω)‖ ≤ ‖π‖ ^ φ (IsometricStabilizer k y) x → IsRelativelyCloseOfOrder π (φ (IsometricStabilizer k y) x) (s y) π → TiltedAutomorphismGroup s k K ⊔ V x = IsometricStabilizer k y ⊔ V x
def GoodPointsFromTowers : Prop := ForallTiltPairs fun p _ k C Ω _ _ _ _ _ s => ∀ K π (t : C), IsLocalSubfieldOverTilt s k K π → (∀ ε > (0 : ℝ), ∃ M π' c n r, K ≤ M ∧ IsLocalSubfieldOverTilt s k M π' ∧ c ^ p ^ n = t ∧ 0 < r ∧ ‖(p : Ω)‖ ≤ ‖π'‖ ^ r ∧ IsRelativelyCloseOfOrder π' r (s c) π' ∧ ‖π'‖ ^ (r * p ^ n) ≤ ε ∧
  (((minpoly K π').aroots Ω).map fun a => max (‖π'‖ * ‖π'‖ ^ r) ‖a - π'‖).prod ≤ ε) → Gd k t ∧ IsometricStabilizer k t ≤ TiltedAutomorphismGroup s k K
def CyclotomicTowerGoodPoint : Prop := ForallTiltPairs fun p _ k C Ω _ _ _ _ _ s => ∀ K (η : C), IsLocalSubfieldOverTilt s k K (p : Ω) → s η ≠ 1 → s (η ^ p) = 1 → Gd k (η - 1) ∧ TiltedAutomorphismGroup s k K = PowerClosureStabilizer k η ∧ ∀ c, s (c ^ p) = 1 ↔ c ∈ closure (range fun n : ℕ => η ^ n)
def U0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k], ExistsCompleteAlgClosedField fun C _ _ => ∃ _ : Algebra k C, IsAmbientField k C ∧ ExistsCompleteAlgClosedField fun Ω _ _ => ∃ (s : C →* Ω) (K : Subfield Ω) (η : C), IsTiltSharpMap s p ∧ IsLocalSubfieldOverTilt s k K p ∧ s η ≠ 1 ∧ s (η ^ p) = 1
def ExistsUntilt : Prop := ForallAmbientFields fun p _ k C _ _ _ _ => ∀ η : C, Gd k (η - 1) → ExistsCompleteAlgClosedField fun Ω _ _ => ∃ (s : C →* Ω) (K : Subfield Ω), IsTiltSharpMap s p ∧ IsLocalSubfieldOverTilt s k K p ∧ s η ≠ 1 ∧ s (η ^ p) = 1
def SeriesGroupLifts : Prop := ForallFiltrationsWithHeights fun _ _ k C _ _ _ _ _ φ => (∀ (k₀ : Type) [Field k₀] (e : LaurentSeries k₀ →+* C) G, E0 k e → IsArithmeticallyProfiniteAutGroup G → ∃ E, IsGroupOfLifts k e G E ∧ IsCompactGroupOfLifts (e (tt k₀)) E ∧ Tendsto (φ E) atTop atTop ∧
    ∀ (γ : G), (∃ g : IsometricAut k C, g • e (tt k₀) = e (γ.1 (tt k₀))) ∧ ∀ g : IsometricAut k C, g • e (tt k₀) = e (γ.1 (tt k₀)) → (∀ a, g • e a = e (γ.1 a)) ∧ ∀ m : ℕ, g ∈ DiscStabilizer k (e (tt k₀)) m ↔ γ ∈ Lw G m) ∧
  ∀ (t : C) E (e : LaurentSeries k →ₐ[k] C), IsCompactGroupOfLifts t E → Tendsto (φ E) atTop atTop → IsLaurentEvaluationAt t e → ∃ G, IsArithmeticallyProfiniteAutGroup G ∧ IsGroupOfLifts k e.toRingHom G E
def TowerOfAmbientPair : Prop := ForallTiltPairs fun p _ k C Ω _ _ _ _ _ s => ∀ K π (t : C) (e : LaurentSeries k →ₐ[k] C) G, IsLocalSubfieldOverTilt s k K π → Gd k t → IsLaurentEvaluationAt t e → IsArithmeticallyProfiniteAutGroup G → IsGroupOfLifts k e.toRingHom G (TiltedAutomorphismGroup s k K) → (Finite G → (p : Ω) = 0) →
  ∃ (L : Subfield Ω) (_ : Algebra K L) (θ : (L ≃ₐ[K] L) ≃* G) (M : ℕ → FiniteGaloisSubextension K L) (l : _), (∀ a, (algebraMap K L a).1 = a.1) ∧ IsTotallyRamifiedGaloisLocal K L p ∧ IsApproximateTower θ M l ∧ IsEmbeddedTower s k e.toRingHom p K θ l L.subtype ∧
    ∀ c, s c ∈ L ↔ IsSeparable K (s c) ∧ ∀ g ∈ IsometricStabilizer k t, s (g • c) = s c
def AmbientPairOfTower : Prop := ForallFieldOfNormsRealisations fun p k₀ _ L _ _ _ _ _ θ j => ∀ M, IsLayerSequence θ M → ExistsCompleteAlgClosedField fun C _ _ => ExistsCompleteAlgClosedField fun Ω _ _ => ∃ (_ : Algebra (AlgebraicClosure k₀) C) (s : C →* Ω) (e : LaurentSeries k₀ →+* C) (H : Subfield Ω) (ι : L →+* Ω),
  IsAmbientField (AlgebraicClosure k₀) C ∧ IsTiltSharpMap s p ∧ E0 (AlgebraicClosure k₀) e ∧ IsEmbeddedTower s (AlgebraicClosure k₀) e p H θ (fun m a => j a (M m)) ι
def SharpPowerOfOpenSubgroup : Prop := ForallTiltPairs fun p _ k C _ _ _ _ _ _ s => ∀ K π (ε : C), IsLocalSubfieldOverTilt s k K π → Gd k (ε - 1) → IsClosedFiniteIndexIn (TiltedAutomorphismGroup s k K) (PowerClosureStabilizer k ε) → ∃ n, s (ε ^ p ^ n) = 1
def CharPOfOpenStabiliser : Prop := ForallTiltPairs fun p _ k C Ω _ _ _ _ _ s => ∀ K π (t : C), IsLocalSubfieldOverTilt s k K π → Gd k t → IsClosedFiniteIndexIn (IsometricStabilizer k t) (TiltedAutomorphismGroup s k K) → (p : Ω) = 0
def PowerLineRealisation : Prop := ForallFiltrationsWithHeights fun p _ k C _ _ _ _ _ φ => ∀ ε : C, Gd k (ε - 1) → (∀ g, g ∈ PowerClosureStabilizer k ε ↔ g • ε ∈ closure (range fun n : ℕ => ε ^ n)) ∧ PowerClosureStabilizer k (ε ^ p) = PowerClosureStabilizer k ε ∧ IsCompactGroupOfLifts (ε - 1) (PowerClosureStabilizer k ε) ∧ (IsometricStabilizer k ε).relIndex (PowerClosureStabilizer k ε) = 0 ∧ Tendsto (φ (PowerClosureStabilizer k ε)) atTop atTop
def CompactGroupRealisationLemma : Prop := ForallAmbientFields fun p _ k C _ _ _ _ => ∀ E W : Subgroup (IsometricAut k C), IsCompactIsometricSubgroup E → IsClosedFiniteIndexIn W E → Fin0 W → ExistsCompleteAlgClosedField fun Ω _ _ => ∃ (s : C →* Ω) (K : Subfield Ω) (π : Ω), IsTiltSharpMap s p ∧ IsLocalSubfieldOverTilt s k K π ∧ TiltedAutomorphismGroup s k K = E
def RealisationLargeAlgClosed : Prop := ForallLaurentAutSubgroups fun p k _ G => IsAlgClosed k → Cardinal.continuum < Cardinal.mk k → IsRealisedByFieldOfNorms p G
def AmbientRealisationUniqueness : Prop := ForallTiltPairs fun p _ k C Ω _ _ _ _ _ s => ForallCompleteAlgClosedFields fun Ω' _ _ => ∀ (s' : C →* Ω') K π K' π', IsTiltSharpMap s' p → IsLocalSubfieldOverTilt s k K π → IsLocalSubfieldOverTilt s' k K' π' → TiltedAutomorphismGroup s k K = TiltedAutomorphismGroup s' k K' →
  ∃ (Φ : Ω ≃+* Ω') (a b : ℕ), (∀ c, Φ (s (c ^ p ^ a)) = s' (c ^ p ^ b)) ∧ K.map (Φ : Ω →+* Ω') = K'
def CoefficientBaseChangeLemma : Prop := ForallLaurentAutSubgroups fun _ k _ G => ∀ (k' : Type) [Field k'] (f : k →+* k'), (∃ μ, IsCoefficientwiseMap f μ) ∧ ∀ μ, IsCoefficientwiseMap f μ → ∃ (G' : Subgroup (LaurentSeriesAut k')) (β : G ≃* G'), IsArithmeticallyProfiniteAutGroup G' ∧ ∀ g, (∀ a, (β g).1 (μ a) = μ (g.1 a)) ∧ ∀ m, β g ∈ Lw G' m ↔ g ∈ Lw G m
def FieldOfNormsRealisationDescent : Prop := FieldOfNormsRealisationUniqueness → RealisationLargeAlgClosed → FieldOfNormsRealisationExistence
end ProPGrothendieck.FieldOfNormsTowers
