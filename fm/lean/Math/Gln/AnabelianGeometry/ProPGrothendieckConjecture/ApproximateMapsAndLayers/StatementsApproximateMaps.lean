import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ApproximateMapsAndLayers.AutomorphismNorms
noncomputable section
namespace ProPGrothendieck.FieldOfNormsTowers
open Function Set Filter Topology Polynomial
open scoped Classical
def L0 : Prop := ForallUltrametricFields fun F _ _ => ∀ (T : Set F) M π, Lc T M π → (∀ a ∈ M, a ≠ 0 → ∃ n : ℤ, ‖a‖ = ‖π‖ ^ n) ∧ M = (Subfield.closure (T ∪ {π})).topologicalClosure ∧
  ∀ σ : M →+* F, (∀ a, ‖σ a‖ = ‖a.1‖) → (∀ a, a.1 ∈ T → σ a = a) → ∀ a b : M, ‖b.1‖ = ‖π‖ → ‖σ a - a‖ * ‖π‖ ≤ ‖a.1‖ * ‖σ b - b‖
def ForallUniformiserPairs (R : ∀ (F : Type) [NormedField F], Set F → (M : Subfield F) → Subfield F → F → F → M[X] → Prop) : Prop :=
  ForallUltrametricFields fun F _ _ => ∀ (T : Set F) M M' π π', Lc T M π → Lc T M' π' → M ≤ M' → R F T M M' π π' (minpoly M π')
def EisensteinPolynomialOfUniformiser : Prop := ForallUniformiserPairs fun _ _ _ M M' π π' P => IsIntegral M π' ∧ ‖π'‖ ^ P.natDegree = ‖π‖ ∧ (∀ i < P.natDegree, ‖(P.coeff i).1‖ ≤ ‖π‖) ∧ ‖(P.coeff 0).1‖ = ‖π‖ ∧
  (∀ a ∈ M', ∃ f : M[X], f.natDegree < P.natDegree ∧ aeval π' f = a) ∧ ∀ f : M[X], f.natDegree < P.natDegree → ∀ i, ‖(f.coeff i).1‖ * ‖π'‖ ^ i ≤ ‖aeval π' f‖
def H0 : Prop := ForallUniformiserPairs fun F _ T _ M' π π' P => ∀ σ : M' →+* F, (∀ a, ‖σ a‖ = ‖a.1‖) → (∀ a, a.1 ∈ T → σ a = a) → ∀ a a' : M', a.1 = π → a'.1 = π' → ‖aeval (σ a') P‖ = ‖σ a - π‖
def N0 : Prop := ForallUniformiserPairs fun F _ _ _ _ π π' P => ∀ (p : ℕ) (r : ℝ), p.Prime → ‖(p : F)‖ < 1 → 0 < r → (P.aroots F).card = P.natDegree → (∀ a ∈ P.aroots F, IsRelativelyCloseOfOrder π' r a π') →
  (∃ e, P.natDegree = p ^ e) ∧ (∀ i, 0 < i → i < P.natDegree → ‖(P.coeff i).1‖ * ‖π'‖ ^ i ≤ ‖π‖ * ‖π‖ ^ (cc p * r)) ∧ (P.natDegree ≠ 1 → ‖(p : F)‖ ≤ ‖π‖ ^ (cc p * r)) ∧ IsRelativelyCloseOfOrder π (cc p * r) (π' ^ P.natDegree) (P.aroots F).prod
def FiniteExtensionNormStatement : Prop := ForallUltrametricFields fun F _ _ => ∀ (T : Set F) M π, Lc T M π → (∀ a b : F, IsAlgebraic M a → aeval b (minpoly M a) = 0 → ‖b‖ = ‖a‖) ∧
  ∀ S : Finset F, (∀ a ∈ S, IsAlgebraic M a) → MeetsEveryResidueClass T (Subfield.closure (M ∪ S : Set F)) → ∃ π', Lc T (.closure (M ∪ S)) π'
def ExtensionOfFieldMaps : Prop := ForallUltrametricFields fun F _ _ => ForallUltrametricFields fun F' _ _ => ∀ [CompleteSpace F] [CompleteSpace F'] [IsAlgClosed F] [IsAlgClosed F'] (M : Subfield F) (f : M →+* F') (r : ℝ), 0 < r → IsComplete (M : Set F) → (∃ a ∈ M, 1 < ‖a‖) → HasDenseAlgebraicElements M →
  (∀ a, ‖f a‖ = ‖a.1‖ ^ r) → ∃ σ : F →+* F', (∀ a : M, σ a = f a) ∧ (∀ a, ‖σ a‖ = ‖a‖ ^ r) ∧ (HasDenseAlgebraicElements f.fieldRange → Surjective σ)
def IsLaurentEvaluationAt {k C : Type} [Field k] [NormedField C] [Algebra k C] (z : C) (e : LaurentSeries k →ₐ[k] C) : Prop :=
  e (HahnSeries.single 1 1) = z ∧ (∀ f ≠ 0, ‖e f‖ = ‖z‖ ^ f.order) ∧ ∀ a, a ∈ LaurentSubfield k z ↔ ∃ f, e f = a
def LaurentSubfieldProperties : Prop := ∀ (k : Type) [Field k], ForallUltrametricFields fun C _ _ => ∀ [Algebra k C] [CompleteSpace C], (∀ c : k, ‖algebraMap k C c‖ ≤ 1) → ∀ z : C, z ≠ 0 → ‖z‖ < 1 → (∃ e : LaurentSeries k →ₐ[k] C, IsLaurentEvaluationAt z e) ∧ Lc (range (algebraMap k C)) (LaurentSubfield k z) z ∧
  (∀ y ∈ LaurentSubfield k z, LaurentSubfield k y ≤ LaurentSubfield k z ∧ (‖y‖ = ‖z‖ → LaurentSubfield k y = LaurentSubfield k z) ∧ IsometricStabilizer k z ≤ IsometricStabilizer k y) ∧ ∀ g : IsometricAut k C, (∀ a, g • a ∈ LaurentSubfield k (g • z) ↔ a ∈ LaurentSubfield k z) ∧ (Gd k z → Gd k (g • z))
def GoodPointHomogeneity : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => ∀ z y : C, Gd k z → ‖y‖ = ‖z‖ → (∃ σ : C →ₐ[k] C, σ z = y ∧ (∀ a, ‖σ a‖ = ‖a‖) ∧ ∀ b, b ∈ LaurentSubfield k y ↔ ∃ a ∈ LaurentSubfield k z, σ a = b) ∧ (Gd k y → ∃ g : IsometricAut k C, g • z = y)
def GoodPointProperties : Prop := ForallAmbientFields fun p _ k C _ _ _ _ => MeetsEveryResidueClass (range (algebraMap k C)) univ ∧ (∀ z : C, IsometricStabilizer k (z ^ p) = IsometricStabilizer k z ∧ (Gd k (z ^ p) ↔ Gd k z)) ∧ ∀ z : C, Gd k z → (∀ w, ‖w‖ < 1 → z ∈ LaurentSubfield k w → IsAlgebraic (LaurentSubfield k z) w) ∧
  ∀ a : C, IsAlgebraic (LaurentSubfield k z) a → (a ≠ 0 → ‖a‖ < 1 → Gd k a) ∧ (∃ w, Gd k w ∧ LaurentSubfield k w = .closure (LaurentSubfield k z ∪ {a})) ∧ (∀ b, aeval b (minpoly (LaurentSubfield k z) a) = 0 ↔ ∃ g ∈ IsometricStabilizer k z, g • a = b) ∧
    (IsometricStabilizer k z ≤ IsometricStabilizer k a → (∃ n, a ^ p ^ n ∈ LaurentSubfield k z) ∧ (IsSeparable (LaurentSubfield k z) a → a ∈ LaurentSubfield k z))
def IsometricAutTopology : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => IsTopologicalGroup (IsometricAut k C) ∧ T2Space (IsometricAut k C) ∧ ContinuousSMul (IsometricAut k C) C ∧ (∀ (z : C) r, z ≠ 0 → IsOpen (DiscStabilizer k z r : Set (IsometricAut k C))) ∧
  (∀ U : Subgroup (IsometricAut k C), IsClosed (U : Set (IsometricAut k C)) → Dense {c : C | TotallyBounded ((· • c) '' (U : Set (IsometricAut k C)))} → IsCompactIsometricSubgroup U) ∧
  ∀ t : C, Gd k t → ∀ N ∈ 𝓝 (1 : IsometricAut k C), ∃ w r, Gd k w ∧ t ∈ LaurentSubfield k w ∧ (DiscStabilizer k w r : Set (IsometricAut k C)) ⊆ N
def ClosedSubgroupDiscStabilizerLemma : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => ∀ (t : C) (U : Subgroup (IsometricAut k C)), Gd k t → IsClosed (U : Set (IsometricAut k C)) → (∀ r, (DiscStabilizer k t r).relIndex U ≠ 0) → IsCompactIsometricSubgroup U
def IsometricGaloisCorrespondence : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => ∀ (w y : C) H, Gd k w → Gd k y → y ∈ LaurentSubfield k w → IsometricStabilizer k w ≤ H → H ≤ IsometricStabilizer k y → (IsometricStabilizer k w).relIndex H ≠ 0 ∧ Gd k (nm (IsometricStabilizer k w) H w) ∧ IsometricStabilizer k (nm (IsometricStabilizer k w) H w) = H ∧
  ‖nm (IsometricStabilizer k w) H w‖ = ‖w‖ ^ (IsometricStabilizer k w).relIndex H ∧ IsSeparable (LaurentSubfield k (nm (IsometricStabilizer k w) H w)) w ∧ ∀ a, a ∈ LaurentSubfield k (nm (IsometricStabilizer k w) H w) ↔ a ∈ LaurentSubfield k w ∧ H ≤ IsometricStabilizer k a
def OpenSubgroupIsStabiliser : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => ∀ (y : C) W, Gd k y → IsClosedFiniteIndexIn W (IsometricStabilizer k y) → ∃ w, Gd k w ∧ IsometricStabilizer k w = W ∧ y ∈ LaurentSubfield k w ∧ ‖w‖ ^ W.relIndex (IsometricStabilizer k y) = ‖y‖ ∧ IsSeparable (LaurentSubfield k y) w
def HerbrandFunctionLemma : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => ∀ z y : C, Gd k z → Gd k y → y ∈ LaurentSubfield k z → StrictMono (av (IsometricStabilizer k y) z) ∧ Surjective (av (IsometricStabilizer k y) z) ∧ (∀ r ≤ 0, av (IsometricStabilizer k y) z r = r) ∧
  ∀ r g, io y (av (IsometricStabilizer k y) z r) g = mn (IsometricStabilizer k z) (IsometricStabilizer k y) (fun a => io z r (g * a)) ∧ (g ∈ DiscStabilizer k y (av (IsometricStabilizer k y) z r) ↔ ∃ a ∈ IsometricStabilizer k y, g * a ∈ DiscStabilizer k z r)
def ExistsDiscRadiusFunction : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => ∃ ρ : C → ℝ → ℝ, IsDiscRadiusFunction k ρ
def ExistsSubgroupFiltration : Prop := ForallAmbientFields fun _ _ k C _ _ _ _ => ∃ V φ, IsFiltrationWithHeights (k := k) (C := C) V φ
def FiltrationStepProperties : Prop := ForallFiltrationsWithHeights fun _ _ k C _ _ _ _ V _ => Antitone V ∧ (∀ x, IsClosed (V x : Set (IsometricAut k C))) ∧ (∀ x ≤ 0, V x = ⊤) ∧ (∀ N ∈ 𝓝 (1 : IsometricAut k C), ∃ x, (V x : Set (IsometricAut k C)) ⊆ N) ∧
  (∀ (z z' : C) x, Gd k z → Gd k z' → ∃ w, Gd k w ∧ z ∈ LaurentSubfield k w ∧ IsometricStabilizer k w ≤ IsometricStabilizer k z' ⊔ V x) ∧ ∀ U, IsCompactIsometricSubgroup U → (∀ x, ∀ u ∈ U, ∀ v ∈ V x, u * v * u⁻¹ ∈ V x) ∧
    ∀ g, (∀ x, g ∈ U ⊔ V x ↔ ∃ u ∈ U, u⁻¹ * g ∈ V x) ∧ ((∀ x, g ∈ U ⊔ V x) → g ∈ U) ∧ ∀ x, (∀ y < x, g ∈ U ⊔ V y) → g ∈ U ⊔ V x
def AdmissibleSubgroupTransfer : Prop := ForallFiltrationsWithHeights fun _ _ k C _ _ _ _ V φ => (∀ z : C, Gd k z → IsAdmissibleSubgroup₂ V (IsometricStabilizer k z)) ∧ ∀ U, IsAdmissibleSubgroup₂ V U → (∀ W, IsClosedFiniteIndexIn W U → IsAdmissibleSubgroup₂ V W) ∧ (∀ W ≤ U, IsAdmissibleSubgroup₂ V W → ∀ x, IsClosedFiniteIndexIn (W ⊔ U ⊓ V x) U) ∧
  (∀ x, ∃ z, Gd k z ∧ IsometricStabilizer k z ≤ U ⊔ V x ∧ ∀ g ∈ U, IsometricStabilizer k (g • z) ⊔ V x = IsometricStabilizer k z ⊔ V x) ∧ ∀ U' x, IsAdmissibleSubgroup₂ V U' → U ⊔ V x = U' ⊔ V x → φ U x = φ U' x ∧
    ∀ W ≤ U, IsAdmissibleSubgroup₂ V W → IsClosedFiniteIndexIn (U' ⊓ (W ⊔ V x)) U' ∧ U' ⊓ (W ⊔ V x) ⊔ V x = W ⊔ V x ∧ (U' ⊓ (W ⊔ V x)).relIndex U' = (W ⊔ U ⊓ V x).relIndex U ∧
      ((W.subgroupOf U).Normal → ((U' ⊓ (W ⊔ V x)).subgroupOf U').Normal)
def HeightFunctionProperties : Prop := ForallFiltrationsWithHeights fun _ _ _ _ _ _ _ _ V φ => ∀ U, IsAdmissibleSubgroup₂ V U → StrictMono (φ U) ∧ Continuous (φ U) ∧ (∀ x ≤ 0, φ U x = x) ∧ ∀ W ≤ U, IsAdmissibleSubgroup₂ V W → ∀ x y, x ≤ y →
  φ W y - φ W x ≤ (W ⊔ U ⊓ V y).relIndex U * (φ U y - φ U x) ∧ ∀ q : ℕ, (∀ s > x, q ≤ (W ⊔ U ⊓ V s).relIndex U) → q * (φ U y - φ U x) ≤ φ W y - φ W x
def ArtinSchreierCharacters : Prop := ForallFiltrationsWithHeights fun p _ k C _ _ _ _ V φ => ∀ z : C, Gd k z → ∃ A : LaurentSubfield k z →+ ContinuousSubgroupCharacters (ZMod p) (IsometricStabilizer k z), Surjective A ∧ (∀ (a : LaurentSubfield k z) (b : C), b ^ p - b = a → ∀ g ∈ IsometricStabilizer k z, g • b - b = ((A a).1 g).cast) ∧
  ∀ a, (A a = 0 ↔ ∃ b, b ^ p - b = a) ∧ (‖a.1‖ ≤ 1 → A a = 0) ∧ (A a = 0 ∨ ∃ a', ∃ N : ℕ, A a' = A a ∧ ¬ p ∣ N ∧ ‖a'.1‖ * ‖z‖ ^ N = 1 ∧ ‖a'.1‖ ≤ ‖a.1‖) ∧
    ∀ N : ℕ, ¬ p ∣ N → ‖a.1‖ * ‖z‖ ^ N = 1 → ∀ x, (∀ g ∈ V x, (A a).1 g = 0) ↔ N < φ (IsometricStabilizer k z) x
def L2 : Prop := ForallFiltrationsAndCardinals fun p _ k C _ _ _ _ V φ κ => ∀ z : C, Gd k z → ∀ x, x ∈ CharacterJumpLevels V p κ (IsometricStabilizer k z) ↔ ∃ N : ℕ, ¬ p ∣ N ∧ φ (IsometricStabilizer k z) x = N
def L1 : Prop := ForallFiltrationsAndCardinals fun p _ _ _ _ _ _ _ V _ κ => ∀ U, IsAdmissibleSubgroup₂ V U → (∀ W, IsClosedFiniteIndexIn W U → CharacterJumpLevels V p κ U ⊆ CharacterJumpLevels V p κ W) ∧ ∀ U' x, IsAdmissibleSubgroup₂ V U' → U ⊔ V x = U' ⊔ V x → ∀ y < x, y ∈ CharacterJumpLevels V p κ U → y ∈ CharacterJumpLevels V p κ U'
def BB : Prop := ForallFiltrationsAndCardinals fun p _ _ _ _ _ _ _ V _ κ => ∀ U U' x q, IsAdmissibleSubgroup₂ V U → IsClosedFiniteIndexIn U' U → x ∈ CharacterJumpLevels V p κ U → ∃ W, IsClosedFiniteIndexIn W U ∧ (W.subgroupOf U).Normal ∧ W.relIndex U = p ^ q ∧ W ⊔ U' ⊓ V x = U ∧ ∀ y > x, U ⊓ V y ≤ W
def NP : Prop := ForallAmbientFields fun p _ k C _ _ _ _ => ∀ (z y : C) r, Gd k z → Gd k y → y ∈ LaurentSubfield k z → 0 < r → IsometricStabilizer k y ≤ DiscStabilizer k z r → (∃ a, (IsometricStabilizer k z).relIndex (IsometricStabilizer k y) = p ^ a) ∧ ∃ e, ∃ u ∈ LaurentSubfield k y, ‖u‖ = ‖y‖ ∧ IsRelativelyCloseOfOrder y (cc p * r) (z ^ p ^ e) u
def DiscsOfEqualStabiliserNear : Prop := ForallFiltrationsWithHeights fun p _ k C _ _ _ _ V φ => ∀ (y y' : C) x, Gd k y → Gd k y' → 0 < x → IsometricStabilizer k y ⊔ V x = IsometricStabilizer k y' ⊔ V x →
  (∃ a b, ‖y‖ ^ p ^ a = ‖y'‖ ^ p ^ b) ∧ (‖y‖ = ‖y'‖ → ∃ u ∈ LaurentSubfield k y, ‖u‖ = ‖y‖ ∧ IsRelativelyCloseOfOrder y (cc p * (φ (IsometricStabilizer k y) x - 2)) y' u)
def EqualStabiliserPowerFields : Prop := ForallAmbientFields fun p _ k C _ _ _ _ => ∀ y y' : C, Gd k y → Gd k y' → IsometricStabilizer k y = IsometricStabilizer k y' → (∃ a b, LaurentSubfield k (y ^ p ^ a) = LaurentSubfield k (y' ^ p ^ b)) ∧ (‖y‖ = ‖y'‖ → LaurentSubfield k y = LaurentSubfield k y')
def ExistsModelAtLevel : Prop := ForallFiltrationsAndCardinals fun p _ k C _ _ _ _ V _ κ => ∀ U x, IsAdmissibleSubgroup₂ V U → x ∈ CharacterJumpLevels V p κ U → ∃ y : C, Gd k y ∧ IsometricStabilizer k y ⊔ V x = U ⊔ V x
def GoodPointLimit : Prop := ForallFiltrationsWithHeights fun _ _ k C _ _ _ _ _ φ => ∀ y : C, (∀ x, ∃ z, Gd k z ∧ IsRelativelyCloseOfOrder z (φ (IsometricStabilizer k z) x) y z) → Gd k y
def F5 : Prop := ForallFiltrationsAndCardinals fun p _ k C _ _ _ _ V _ κ => ∀ U, IsAdmissibleSubgroup₂ V U → (CharacterJumpLevels V p κ U).Infinite → ∃ y : C, Gd k y ∧ IsometricStabilizer k y = U
end ProPGrothendieck.FieldOfNormsTowers
