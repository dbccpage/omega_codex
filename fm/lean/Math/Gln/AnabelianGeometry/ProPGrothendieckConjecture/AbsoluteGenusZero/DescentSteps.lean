import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F} (h : Ge M →* P)
def CuspidalInertiaGroups : Set (Set P) := insert {1} {H | ∃ i q, H = Set.range fun t => q * S.c i t * q⁻¹}
def InertiaImage (V : ValuationSubring F) : Set P := h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}
variable {S} (u : Subgroup P → Cusp₂ S → k) (w : Subgroup P → F)
def wn (O : Subgroup P) (a b c : Cusp₂ S) : F := xr (algebraMap k F (u O a)) (algebraMap k F (u O b)) (algebraMap k F (u O c)) (w O)
def IsLayerCoordinate (O : Subgroup P) (x : F) (v : Cusp₂ S → k) : Prop := M ≤ k⟮x⟯ ∧ (∀ s, h s ∈ O ↔ s.1 x = x) ∧ ∀ V a, IsPlaceTrivialOnConstants k V → InertiaImage h V = Set.range a.1 → V.valuation (x - algebraMap k F (v a)) < 1
def HasKummerCharacters (ζ : ℕ → k) (O : Subgroup P) (x : F) (v : Cusp₂ S → k) : Prop := ∀ a b n y, ¬ SameCuspClass O a b → y ^ p ^ n = (x - algebraMap k F (v a)) / (x - algebraMap k F (v b)) →
  ∀ s, h s ∈ O → ζ n ^ (ps O a b (h s)).appr n • s.1 y = y
def IsLayerCoordinateSystem (ζ : ℕ → k) : Prop := At u ζ ∧ ∀ O, IsLayer₂ S O → IsLayerCoordinate h O (w O) (u O) ∧ HasKummerCharacters h ζ O (w O) (u O) ∧ ∀ a b c n, ThreeDistinctCuspClasses O a b c → wn u w (sb O a b n) a b c ^ p ^ n = wn u w O a b c
def Og (γ : RingAut F) (g : k → k) : Prop := ∀ c, γ (algebraMap k F c) = algebraMap k F (g c)
def ActsByCuspidalAut (γ : RingAut F) (κ : CuspidalAut S) : Prop := (∀ z, γ z ∈ M ↔ z ∈ M) ∧ ∀ s s' : Ge M, (∀ z, s'.1 (γ z) = γ (s.1 z)) → h s' = κ.1.1 (h s)
end
def ForAllGenusZeroCurves (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Field F] [Algebra (PadicAlgCl p) F] (M : IntermediateField (PadicAlgCl p) F), CuspidalExtension.ProPSurfaceGroup p 0 r P → (Ge M →* P) → Prop) : Prop :=
  ForAllGenusZeroSurfaceGroups fun p _ r P _ _ S => ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (M : IntermediateField (PadicAlgCl p) F) C h, p ≠ 2 → IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h → T p r P F M S h
def A0 : Prop := ForAllGenusZeroCurves fun p _ _ P _ _ _ _ _ M _ h => ∀ (O : Subgroup P) (U : Subgroup (Ge M)) e, IsOpen (O : Set P) → IsOpen (U : Set (Ge M)) → (U.subgroupOf (O.comap h)).Normal → U.relIndex (O.comap h) = p ^ e →
  (∀ V, IsPlaceTrivialOnConstants (PadicAlgCl p) V → InertiaImage h V = {1} → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) → h.ker ≤ U
def G0 : Prop := ForAllGenusZeroCurves fun p _ _ _ _ _ _ _ _ M _ _ => ∃ s, M = (PadicAlgCl p)⟮s⟯
def A1 : Prop := ForAllGenusZeroCurves fun p _ _ _ _ _ _ _ _ M S h => ∀ O x, IsLayer₂ S O → M ≤ (PadicAlgCl p)⟮x⟯ → (∀ s, h s ∈ O ↔ s.1 x = x) → ∃ (x' : _) (v : Cusp₂ S → _), IsLayerCoordinate h O x' v ∧ ∀ a b, v a = v b ↔ SameCuspClass O a b
def A2 : Prop := ForAllGenusZeroCurves fun p _ _ _ _ _ _ _ _ _ S h => ∀ (ζ : ℕ → PadicAlgCl p) O x (v : Cusp₂ S → _), (∀ n, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n) → IsLayer₂ S O → IsLayerCoordinate h O x v →
  (∀ a b, v a = v b → SameCuspClass O a b) → ∃ l : ℤ_[p]ˣ, HasKummerCharacters h (fun n => ζ n ^ l.1.appr n) O x v
def LayerCoordinateSystemExists : Prop := ForAllGenusZeroCurves fun _ _ _ _ _ _ _ _ _ _ S h => ∃ (u : _ → Cusp₂ S → _) (w : _) (ζ : _), IsLayerCoordinateSystem h u w ζ
def ForAllCoordinateAutomorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Field F] [Algebra (PadicAlgCl p) F] (M : IntermediateField (PadicAlgCl p) F) (S : CuspidalExtension.ProPSurfaceGroup p 0 r P), (Ge M →* P) →
    (Subgroup P → Cusp₂ S → PadicAlgCl p) → (Subgroup P → F) → RingAut F → RingAut (PadicAlgCl p) → Prop) : Prop :=
  ForAllGenusZeroCurves fun p _ r P F _ _ _ _ M S h => ∀ u w ζ γ (g : RingAut (PadicAlgCl p)), IsLayerCoordinateSystem h u w ζ → Og γ g → T p r P F M S h u w γ g
def FieldMapsMoveCrossRatios : Prop := ForAllCoordinateAutomorphisms fun _ _ _ _ _ _ _ _ _ _ S h u w γ g => ∀ κ, ActsByCuspidalAut h γ κ → TransportsAllCrossRatios u g κ ∧ ∀ O a b c, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c →
  γ (wn u w O a b c) = wn u w (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.2.2 c)
def CoordinateAutomorphismExtension : Prop := ForAllCoordinateAutomorphisms fun p _ _ _ _ _ _ _ _ _ S h u w γ g => ∀ a b c a' b' c', ThreeDistinctCuspClasses ⊤ a b c → ThreeDistinctCuspClasses ⊤ a' b' c' → γ (wn u w ⊤ a b c) = wn u w ⊤ a' b' c' → g '' Set.range (cr u ⊤ a b c) = Set.range (cr u ⊤ a' b' c') →
  ∃ κ : CuspidalAut S, ActsByCuspidalAut h γ κ ∧ κ.1.2.1 = cyclotomicCharacter _ p g ∧ SameCuspClass ⊤ (κ.1.2.2 a) a' ∧ SameCuspClass ⊤ (κ.1.2.2 b) b' ∧ SameCuspClass ⊤ (κ.1.2.2 c) c'
def FixedCoordinateCriterion : Prop := ForAllCoordinateAutomorphisms fun p _ _ _ _ _ _ _ _ _ S h u w γ g => ∀ O a b c, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → γ (wn u w O a b c) = wn u w O a b c → (∀ d, g (cr u O a b c d) = cr u O a b c d) →
  ∃ κ : CuspidalAut S, ActsByCuspidalAut h γ κ ∧ κ.1.2.1 = cyclotomicCharacter _ p g ∧ CuspidalAut.PreservesLayerAndCuspClasses κ O
def CappedLevelCompleteCurve : Prop := ForAllGenusZeroCurves fun p _ _ P F _ _ _ _ M S h => ∀ (Y : IntermediateField (PadicAlgCl p) F) (N : Type) [Group N] [TopologicalSpace N] (i : N →* P), Topology.IsOpenEmbedding i → M ≤ Y → (∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) →
  Cv Y ∅ ∧ ∃ f : Ge Y →* N, Function.Surjective f ∧ (∀ (s : Ge Y) (s' : Ge M), (∀ z, s.1 z = s'.1 z) → i (f s) = h s') ∧ Set.BijOn (· ∘ f) (PadicComplexHoms p {x | i x ∈ ⋃₀ CuspidalInertiaGroups S}) (PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y)))
def MotiveConstantFieldExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Γ H H' : Type) [Field Ω] [IsAlgClosed Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H']
  (π : Γ → Ω → Ω) (η : Γ →* Module.End ℂ_[p] H) Z (ι : Ω →+* PadicAlgCl p) (φ : H' ≃ₗ[ℂ_[p]] H), p ≠ 2 → IsCutOutOfCurves π η Z → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra (PadicAlgCl p) Ω') (_ : IsAlgClosed Ω') (r : ℕ)
    (C : Fin r → IntermediateField (PadicAlgCl p) Ω') (ε : _) (B : _), ∀ (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] (f : Γ' →* Γ) (π' : Γ' →* RingAut (PadicAlgCl p)) (η' : Γ' →* Module.End ℂ_[p] H'),
      Continuous f → (∀ z, IsOpen {γ | π' γ z = z}) → (∀ γ y, ι (π (f γ) y) = π' γ (ι y)) → (∀ γ l, φ (η' γ l) = η (f γ) (φ l)) → IsCurveMotiveRealization C (fun γ => π' γ) η' Z ε B
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {K Ω P E F : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Field F] [Algebra (PadicAlgCl p) F]
  (X : Mx (cy p K Ω) 0 r P E) (κ : E →* CuspidalAut X.S) (ι : Ω →+* PadicAlgCl p) (u : Subgroup P → Cusp₂ X.S → PadicAlgCl p) {M : IntermediateField (PadicAlgCl p) F} (h : Ge M →* P)
def IsCuspidalConjugationAction : Prop := (∀ e, (∀ q, X.j ((κ e).1.1 q) = e * X.j q * e⁻¹) ∧ (κ e).1.2.1 = cy p K Ω (X.π e)) ∧ ∀ O, IsLayer₂ X.S O → IsOpen {e | CuspidalAut.PreservesLayerAndCuspClasses (κ e) O}
def ExtendsGaloisImage (e : E) (g : RingAut (PadicAlgCl p)) : Prop := ∀ y, ι (X.π e y) = g (ι y)
def Lo (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (B : Set F) : Prop := ∀ γ (g : RingAut (PadicAlgCl p)), Og γ g → (∀ x ∈ L, g x = x) → (∀ z ∈ B, γ z = z) → ∃ e, ExtendsGaloisImage X ι e g ∧ ActsByCuspidalAut h γ (κ e)
def HasMotivicLayers : Prop := ∀ (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* Module.End ℂ_[p] H), IsLocallyConstant ψ →
      (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, X.j y = e * X.j x * e⁻¹ ∧ ψ y = ψ x) →
      (∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
      (∀ (e : Γ) (l : H) (x y : ψ.ker), X.j y.1 = e.1 * X.j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ →
      IsCutOutOfCurves (fun e : Γ => X.π e) η (Subfield.closure (Set.range ψ))
def IsCurveAtPadicPlace : Prop := ∃ (L κ : Type) (_ : Field L) (_ : Algebra ℚ_[p] L) (_ : Field κ) (_ : Algebra L κ) (ι : Ω →+* κ), FiniteDimensional ℚ_[p] L ∧ IsAlgClosure L κ ∧
      (∀ a : K, ι (algebraMap K Ω a) ∈ (algebraMap L κ).range) ∧
      IsHyperbolicCurveOuterAction p {p} (CuspidalInertiaGroups X.S) fun (σ : κ ≃ₐ[L] κ) c => ∃ e, (∀ y, ι (X.π e y) = σ (ι y)) ∧ ∀ x, X.j (c x) = e * X.j x * e⁻¹
def Gd : Prop := ∀ O a b c d (t₀ : ℤ), IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → ‖cr u O a b c d - t₀‖ < 1 → ¬ (p : ℤ) ∣ t₀ * (t₀ - 1) → ∃ k, ∀ e g, ExtendsGaloisImage X ι e g → cy p K Ω (X.π e) = 1 →
  CuspidalAut.PreservesLayerAndCuspClasses (κ e) O → CuspidalAut.PreservesLayerAndCuspClasses (κ e) (sb O a b k) → (∀ x, g (cr u (sb O a b k) a b c x) = cr u (sb O a b k) a b c x) → ∀ n, Tr u g (κ e) (sb O a b n) a b c d
def CrossRatiosInRange : Prop := ∀ O a b c d, IsLayer₂ X.S O → cr u O a b c d ∈ Set.range ι
def CrossRatioRootsEquivariantNearOne (O : Subgroup P) (a b c d : Cusp₂ X.S) : Prop := ∃ U : OpenSubgroup E, ∀ e ∈ U, ∀ g, ExtendsGaloisImage X ι e g → cy p K Ω (X.π e) = 1 → ∀ n, Tr u g (κ e) (sb O a b n) a b c d
end
def IsAdmissibleWildDivisor {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (D : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℤ) (Z : Finset (PadicAlgCl p)) : Prop := (∀ u ∈ D, e u ≠ 0) ∧ (∃ u ∈ D, ¬ (p : ℤ) ∣ e u) ∧
  (∃! u, u ∈ D ∧ e u < 0) ∧ 0 < ∑ u ∈ D, e u ∧ Z.card + 1 = D.card ∧ (∀ z, z ∈ Z ↔ z ∉ D ∧ ∑ u ∈ D, (e u : PadicAlgCl p) / (z - u) = 0) ∧
  ∀ z ∈ Z, ∀ z' ∈ Z, (∃ σ ∈ InertiaFixingSet L (D ∪ {x | ∃ m, x ^ p ^ m = 1}), σ z = z') ∧ (IsOfFinOrder (∏ u ∈ D, ((z - u) / (z' - u)) ^ e u) → z = z')
def ForAllGenusZeroExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], Mx (cy p K Ω) 0 r P E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) 0 (n + 3) P E), p ≠ 2 → T p (n + 3) K Ω P E X
def CuspidalActionExists : Prop := ForAllGenusZeroExtensions fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∃ κ, IsCuspidalConjugationAction X κ
def EmbeddingInActions : Prop := ForAllGenusZeroExtensions fun _ _ _ _ _ P _ _ _ _ _ _ _ _ X => ∀ κ, IsCuspidalConjugationAction X κ → Topology.IsEmbedding fun e => (X.π e, ((κ e).1.1 : P → P))
def F0 : Prop := ForAllGenusZeroExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∀ κ, IsCuspidalConjugationAction X κ → IsCurveAtPadicPlace X → ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (_ : IsAlgClosed F) (M : IntermediateField (PadicAlgCl p) F) (C : _) (h : _) (ι : _) (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (B : Set F),
  IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups X.S) M C h ∧ FiniteDimensional ℚ_[p] L ∧ B.Finite ∧ B ⊆ M ∧ Lo X κ ι h L B
def ForAllCuspCoordinateData (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) 0 r P E),
    (E →* CuspidalAut X.S) → (Ω →+* PadicAlgCl p) → (Subgroup P → Cusp₂ X.S → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ForAllGenusZeroExtensions fun p _ r K Ω P E _ _ _ _ _ _ _ X => ∀ κ ι u ζ, IsCuspidalConjugationAction X κ → At u ζ → T p r K Ω P E X κ ι u ζ
def CuspCoordinatesDescent : Prop := ForAllCuspCoordinateData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι u _ => Gd X κ ι u → CrossRatiosInRange X ι u
def CrossRatioTransport : Prop := ForAllCuspCoordinateData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι u _ => CrossRatiosInRange X ι u → ∀ O a b c d e g α, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → ExtendsGaloisImage X ι e g → α = κ e → CrossRatioRootsEquivariantNearOne X κ ι u O a b c d →
  CrossRatioRootsEquivariantNearOne X κ ι u (CuspidalAut.mp α O) (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) (α.1.2.2 d) → IsOfFinOrder (cr u (CuspidalAut.mp α O) (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) (α.1.2.2 d) / g (cr u O a b c d))
def EqualityFromRootsOfUnity : Prop := ForAllCuspCoordinateData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι u _ => Gd X κ ι u → ∀ O a b c d e g α x x', IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → ExtendsGaloisImage X ι e g → α = κ e → x = cr u O a b c d →
  x' = cr u (CuspidalAut.mp α O) (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) (α.1.2.2 d) → 1 ≤ ‖x - 1‖ → 1 ≤ ‖x' - 1‖ → IsOfFinOrder (x' / g x) → ∀ n, Tr u g α (sb O a b (n + 1)) a b c d
def G4 : Prop := ForAllCuspCoordinateData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι u _ => Gd X κ ι u → ∀ e g, ExtendsGaloisImage X ι e g → TransportsAllCrossRatios u g (κ e)
def ForAllCoordinateSystems (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω P E F : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Field F] [Algebra (PadicAlgCl p) F]
    (M : IntermediateField (PadicAlgCl p) F) (X : Mx (cy p K Ω) 0 r P E), (E →* CuspidalAut X.S) → (Ω →+* PadicAlgCl p) → (Ge M →* P) → (Subgroup P → Cusp₂ X.S → PadicAlgCl p) → (Subgroup P → F) → Prop) : Prop :=
  ForAllCuspCoordinateData fun p _ r K Ω P E _ _ _ _ _ _ _ X κ ι u ζ => ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (M : IntermediateField (PadicAlgCl p) F) C h w, IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups X.S) M C h → IsLayerCoordinateSystem h u w ζ → T p r K Ω P E F M X κ ι h u w
def LocalGroupMapsToExtension : Prop := ForAllCoordinateSystems fun p _ _ _ _ _ E F _ _ _ _ _ _ _ _ _ M X κ ι h _ _ => ∀ L (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : F), L ≤ k → M ≤ (PadicAlgCl p)⟮x⟯ → Lo X κ ι h L {x} →
  ∃ (f : (F ≃ₐ[k⟮x⟯] F) →* E) (π : (F ≃ₐ[k⟮x⟯] F) →* RingAut (PadicAlgCl p)), Continuous f ∧ (∀ z, IsOpen {γ | π γ z = z}) ∧ ∀ γ, Og γ.toRingEquiv (π γ) ∧ ExtendsGaloisImage X ι (f γ) (π γ) ∧ ActsByCuspidalAut h γ.toRingEquiv (κ (f γ))
def CoordinateSystemRigidity : Prop := ForAllCoordinateSystems fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι h u w => WildCyclicCoverRigidity p → HasMotivicLayers X → ∀ O a b c (L : IntermediateField ℚ_[p] (PadicAlgCl p)) D e Z ψ, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → FiniteDimensional ℚ_[p] L → Lo X κ ι h L {wn u w O a b c} → IsAdmissibleWildDivisor L D e Z →
  (∀ v ∈ D, ∃ d, ¬ SameCuspClass O d b ∧ cr u O a b c d = v) → IsCuspCharacter O (fun d => if SameCuspClass O d b then -∑ v ∈ D, (e v : ℤ_[p]) else if cr u O a b c d ∈ D then (e (cr u O a b c d) : ℤ_[p]) else 0) ψ →
  ∀ x γ (g : RingAut (PadicAlgCl p)) α, Og γ g → ExtendsGaloisImage X ι x g → ActsByCuspidalAut h γ α → α.1.2.1 = 1 → (κ x).1.2.1 = 1 → CuspidalAut.PreservesLayerAndCuspClasses α O → CuspidalAut.PreservesLayerAndCuspClasses (κ x) O → CuspidalAut.IsEventuallyScalar (α⁻¹ * κ x) O ψ
def NormalisedCoordinateStatement : Prop := ForAllCoordinateSystems fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M X κ ι h u _ => WildCyclicCoverRigidity p → HasMotivicLayers X → ∀ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (B : Set _), FiniteDimensional ℚ_[p] L → B.Finite → B ⊆ M → Lo X κ ι h L B → Gd X κ ι u
def LF : Prop := ForAllCoordinateSystems fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι h u _ => ∀ e g, ExtendsGaloisImage X ι e g → TransportsAllCrossRatios u g (κ e) → ∃ γ, Og γ g ∧ ActsByCuspidalAut h γ (κ e)
def CoordinateSystemDescent : Prop := ForAllCoordinateSystems fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X κ ι h u _ => CrossRatiosInRange X ι u → (∀ e g, ExtendsGaloisImage X ι e g → ∃ γ, Og γ g ∧ ActsByCuspidalAut h γ (κ e)) → IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom
def GenusZeroOfWildRigidity : Prop := ∀ (p : ℕ) [Fact p.Prime], WildCyclicCoverRigidity p → Z0 p
theorem genusZeroOfWildRigidity_of (me : CuspidalActionExists) (f0 : F0) (ta : LayerCoordinateSystemExists) (gd : NormalisedCoordinateStatement) (da : CuspCoordinatesDescent) (g4 : G4) (lf : LF) (ds : CoordinateSystemDescent) : GenusZeroOfWildRigidity := by
  intro p _ ln n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X I p2 e mt vl
  subst e
  obtain ⟨κ, ka⟩ := me p n K Ω P E X p2
  obtain ⟨F, _, _, _, M, C, h, ι, L, B, mc, a, b, c, lo⟩ := f0 p n K Ω P E X p2 κ ka vl
  obtain ⟨u, w, ζ, fm⟩ := ta p n P X.S F M C h p2 mc
  have g := gd p n K Ω P E X p2 κ ι u ζ ka fm.1 F M C h w mc fm ln mt L B a b c lo
  exact ds p n K Ω P E X p2 κ ι u ζ ka fm.1 F M C h w mc fm (da p n K Ω P E X p2 κ ι u ζ ka fm.1 g) fun e t x =>
    lf p n K Ω P E X p2 κ ι u ζ ka fm.1 F M C h w mc fm e t x (g4 p n K Ω P E X p2 κ ι u ζ ka fm.1 g e t x)
def OfF : Prop := (LayersGenusZero → A0 → A1) ∧ (LayersGenusZero → A0 → A2) ∧ (LayersGenusZero → RationalGeneratorsMoebiusRelated → G0 → A1 → A2 → LayerCoordinateSystemExists) ∧ (LayersGenusZero → RationalGeneratorsMoebiusRelated → FieldMapsMoveCrossRatios) ∧ (LayersGenusZero → A0 → CoordinateAutomorphismExtension) ∧ (LayersGenusZero → FieldMapsMoveCrossRatios → CoordinateAutomorphismExtension → FixedCoordinateCriterion) ∧ (A0 → CappedLevelCompleteCurve) ∧ (LayersGenusZero → CuspidalActionExists) ∧ (LayersGenusZero → LayerTowerIntersection → EmbeddingInActions) ∧
  (LayersGenusZero → RootsInFinitelyGeneratedField → CuspCoordinatesDescent) ∧ (LayersGenusZero → SubfieldMapExtension → RootsInFiniteCyclotomicExtension → CrossRatioTransport) ∧ (LayersGenusZero → CrossRatiosDetermineFourthPoint → CuspCoordinatesDescent → CrossRatioTransport → EqualityFromRootsOfUnity) ∧ (LayersGenusZero → CuspCoordinatesDescent → CrossRatioTransport → EqualityFromRootsOfUnity → G4) ∧ (EmbeddingInActions → LocalGroupMapsToExtension) ∧ (LayersGenusZero → RootsMovedByInertia → FieldMapsMoveCrossRatios → CappedLevelCompleteCurve → MotiveConstantFieldExtension → LocalGroupMapsToExtension → CoordinateSystemRigidity) ∧ (LayersGenusZero → ScalarTrivialFirstOrder → SimpleZeroOrbit → SubfieldMapExtension → FieldMapsMoveCrossRatios → FixedCoordinateCriterion → CoordinateSystemRigidity → NormalisedCoordinateStatement) ∧
  (LayersGenusZero → InnerOfCrossRatioPreserving → SubfieldMapExtension → FieldMapsMoveCrossRatios → CoordinateAutomorphismExtension → LF) ∧ (LayersGenusZero → LayerTowerIntersection → SubfieldMapExtension → EmbeddingInActions → FieldMapsMoveCrossRatios → CoordinateSystemDescent)
end ProPGrothendieck.AbsoluteGenusZero
