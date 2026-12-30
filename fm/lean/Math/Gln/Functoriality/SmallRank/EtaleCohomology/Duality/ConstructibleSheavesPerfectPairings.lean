import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.FilteredColimitStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Generators
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
def Cons (F : Sh Λ X) : Prop := ∃ (U : X.Etale) (_ : CompactSpace U.left) (s : F.obj.obj (op U)),
  ∀ (G : Sh Λ X) (a : F ⟶ G), a.hom.app (op U) s = 0 → a = 0
def Bd (K : D Λ X) : Prop := ∃ a b : ℤ, K.IsGE a ∧ K.IsLE b
abbrev hs (K : D Λ X) (n : ℤ) : Sh Λ X := (DerivedCategory.homologyFunctor (Sh Λ X) n).obj K
def IsConstructibleComplex (K : D Λ X) : Prop := Bd K ∧ ∀ n, Cons (hs K n)
variable (Λ) in
structure TD₀ where
  ten : ∀ {X : SmallScheme₂}, D Λ X → D Λ X → D Λ X
  tn : ∀ {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y},
    DerivedArrowOver f n K L →ₗ[Λ] DerivedArrowOver f 0 K' L' →ₗ[Λ] DerivedArrowOver f n (ten K K') (ten L L')
  tensorArrow_id : ∀ {X : SmallScheme₂} (K K' : D Λ X), tn (DerivedArrowOver.id K) (DerivedArrowOver.id K') = DerivedArrowOver.id (ten K K')
  tensorArrow_comp : ∀ {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {n m k : ℤ} (hk : n + m = k)
    {K K' : D Λ X} {L L' : D Λ Y} {M M' : D Λ Z} (a : DerivedArrowOver f n K L) (b : DerivedArrowOver f 0 K' L') (c : DerivedArrowOver g m L M) (d : DerivedArrowOver g 0 L' M'),
    tn (a.comp c fg k) (b.comp d fg 0) = (tn a b).comp (tn c d) fg k
  tensor_isCartesian : ∀ {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y} (a : DerivedArrowOver f n K L) (b : DerivedArrowOver f 0 K' L'),
    a.IsCartesianOfDegree → b.IsCartesianOfDegree → (tn a b).IsCartesianOfDegree
  sw : ∀ {X : SmallScheme₂} (K K' : D Λ X), DerivedArrowOver (𝟙 X) 0 (ten K K') (ten K' K)
  tensorSwapTensorSwap : ∀ {X : SmallScheme₂} (K K' : D Λ X), (sw K K').comp (sw K' K) (𝟙 X) 0 = DerivedArrowOver.id _
  tensorSwapNaturality : ∀ {X Y : SmallScheme₂} {f : X ⟶ Y} {K K' : D Λ X} {L L' : D Λ Y} (a : DerivedArrowOver f 0 K L) (b : DerivedArrowOver f 0 K' L'),
    (sw K K').comp (tn b a) f 0 = (tn a b).comp (sw L L') f 0
  un : ∀ {X : SmallScheme₂} (K : D Λ X), DerivedArrowOver (𝟙 X) 0 K (ten K (done Λ X))
  unitor_isCartesian : ∀ {X : SmallScheme₂} (K : D Λ X), (un K).IsCartesianOfDegree
  unitMapNaturality : ∀ {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (a : DerivedArrowOver f n K L),
    (un K).comp (tn a (DerivedArrowOver.u f)) f n = a.comp (un L) f n
def TD₀.IsDual (T : TD₀ Λ) {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) : Prop :=
  ∀ (M : D Λ X) (n : ℤ), Function.Bijective fun a : DerivedArrowOver (𝟙 X) n E M => π.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 X) n
def TD₀.flip (T : TD₀ Λ) {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) : DerivedArrowOver (𝟙 X) 0 ω (T.ten B E) :=
  π.comp (T.sw E B) (𝟙 X) 0
def TD₀.Adj (T : TD₀ Λ) {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a : DerivedArrowOver (𝟙 X) 0 B₂ B₁) (a' : DerivedArrowOver (𝟙 X) 0 E₁ E₂) : Prop :=
  π₁.comp (T.tn a' (DerivedArrowOver.id B₁)) (𝟙 X) 0 = π₂.comp (T.tn (DerivedArrowOver.id E₂) a) (𝟙 X) 0
variable (Λ) in
structure DerivedTensorData extends TD₀ Λ where
  le : ∀ {X : SmallScheme₂} (K K' : D Λ X) (a b : ℤ), K.IsLE a → K'.IsLE b → (ten K K').IsLE (a + b)
  ge : ∀ {X : SmallScheme₂} (K K' : D Λ X) (a b : ℤ), K.IsGE a → K'.IsGE b → (ten K K').IsGE (a + b)
  ex : ∀ {X : SmallScheme₂} (ω B : D Λ X), Bdd ω → ∃ (E : D Λ X) (π : DerivedArrowOver (𝟙 X) 0 ω (ten E B)), toTD₀.IsDual π
  tri : ∀ {X : SmallScheme₂} {ω B₁ B₂ B₃ E₁ E₂ E₃ : D Λ X} (R : Tri B₁ B₂ B₃) (π₁ : DerivedArrowOver (𝟙 X) 0 ω (ten E₁ B₁))
    (π₂ : DerivedArrowOver (𝟙 X) 0 ω (ten E₂ B₂)) (π₃ : DerivedArrowOver (𝟙 X) 0 ω (ten E₃ B₃)), Bdd ω → toTD₀.IsDual π₁ → toTD₀.IsDual π₂ →
    toTD₀.IsDual π₃ → ∃ R' : Tri E₃ E₂ E₁, toTD₀.Adj π₂ π₃ R.b R'.a ∧ toTD₀.Adj π₁ π₂ R.a R'.b
  et : ∀ {X Y : SmallScheme₂} (g : X ⟶ Y) [Etale g] {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (ten E' B'))
    (π : DerivedArrowOver (𝟙 Y) 0 ω (ten E B)) (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B), w.IsCartesianOfDegree → e.IsCartesianOfDegree → b.IsCartesianOfDegree →
    π'.comp (tn e b) g 0 = w.comp π g 0 → toTD₀.IsDual π → toTD₀.IsDual π'
  fin : ∀ {X Y : SmallScheme₂} (ν : X ⟶ Y) [IsFinite ν] {M' B' : D Λ X} {M B : D Λ Y} (a : DerivedArrowOver ν 0 M' M) (b : DerivedArrowOver ν 0 B' B),
    a.IsCartesianOfDegree → b.IsPush → (tn a b).IsPush
structure DualizingObject (T : DerivedTensorData Λ) (X : SmallScheme₂) where
  ω : D Λ X
  t : EtaleHypercohomology ω 0 →ₗ[Λ] Λ
  perf : PerfOn Set.univ t
  cons : IsConstructibleComplex ω
  auxiliaryComponent₄ : ∀ ⦃E B : D Λ X⦄ (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)), T.IsDual π → IsConstructibleComplex B → IsConstructibleComplex E ∧ T.IsDual (T.flip π)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable (Λ : Type) [Field Λ] (l : ℕ)
def TensorDataExists : Prop := Nonempty (DerivedTensorData Λ)
def ProperPushforwardConstructible : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R], IsUnit (l : R) → (∃ ζ : R, Prim l ζ) →
  ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp R), IsProj f → ∀ ⦃K : D Λ X⦄ ⦃L : D Λ (Sp R)⦄ (φ : DerivedArrowOver f 0 K L), φ.IsPush → IsConstructibleComplex K → IsConstructibleComplex L
def StFin : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  ∀ (K : D Λ X), IsConstructibleComplex K → ∀ n, Finite (EtaleHypercohomology K n)
def StDual : Prop := ∀ (T : DerivedTensorData Λ) (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  Nonempty (DualizingObject T X)
def StPure : Prop := ∀ (T : DerivedTensorData Λ) (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  ∀ (z : DualizingObject T X) ⦃U : SmallScheme₂⦄ (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ) [SmoothOfRelativeDimension n (j ≫ f)],
  ∃ w : DerivedArrowOver j (2 * n) (done Λ U) z.ω, w.IsCartesianOfDegree
def OpenPushforwardConstructible : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃U Y : SmallScheme₂⦄ [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp κ)
  [LocallyOfFiniteType f] (a : U ⟶ Y) [IsOpenImmersion a] ⦃K : D Λ U⦄ ⦃L : D Λ Y⦄ (φ : DerivedArrowOver a 0 K L), φ.IsPush → IsConstructibleComplex K → IsConstructibleComplex L
def HasContractingEndomorphismAt {X : SmallScheme₂} (Z Y : Set X) (x : X) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (g : Sp A ⟶ X) (_ : Etale g) (I : Ideal A) (h : A)
    (R : Type) (_ : CommRing R) (_ : SH R) (s : A →+* R) (φ : R →+* R) (δ : ℕ),
    g ⁻¹' Z = PrimeSpectrum.zeroLocus I ∧ g ⁻¹' Y = PrimeSpectrum.zeroLocus {h} ∧
    IsProEt (specMapOfRingHom₂ s) ∧ (specMapOfRingHom₂ s ≫ g) (IsLocalRing.closedPoint R) = x ∧ φ.Finite ∧
    (I.map s).map φ ≤ (I.map s) ^ 2 ∧ I.map s ≤ ((I.map s).map φ).radical ∧ Associated (φ (s h)) (s h) ∧ ¬ l ∣ δ ∧
    ∀ W : (Sp R).Opens, (W : Set (Sp R)) = (PrimeSpectrum.zeroLocus (I.map s))ᶜ → Etale (specMapOfRingHom₂ φ ∣_ W) ∧
      ∀ y : GPt (Sp R), y.pt ∈ W → Nat.card {z : Sp y.Ω ⟶ Sp R // z ≫ specMapOfRingHom₂ φ = y.x} = δ
def PushPullShriekVanishing : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (f : X ⟶ Sp κ)
  [LocallyOfFiniteType f] (Z Y : Set X), IsClosed Z → ∀ (U : X.Opens), (U : Set X) = (Z ∪ Y)ᶜ →
  ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)],
  (∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∈ Z ∩ Y → HasContractingEndomorphismAt l Z Y (x (IsLocalRing.closedPoint κ))) →
  ∀ ⦃V : SmallScheme₂⦄ (k : V ⟶ X) [IsOpenImmersion k], Set.range k = Yᶜ →
  ∀ ⦃J : D Λ X⦄ (ι : DerivedArrowOver (𝟙 X) 0 (done Λ X) J), IsSub Z ι → ∀ ⦃J' : D Λ V⦄ (χ : DerivedArrowOver k 0 J' J), χ.IsCartesianOfDegree →
  ∀ ⦃K : D Λ X⦄ (φ : DerivedArrowOver k 0 J' K), φ.IsPush → VanOn K Z
def WeakLefschetzOpenVariety : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  ∀ (Z Y : Set X) (U V : X.Opens), (U : Set X) = (Z ∪ Y)ᶜ → (V : Set X) = Yᶜ → IsAffineOpen V →
  ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)], TrLe f V n →
  (∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∈ Z ∩ Y → HasContractingEndomorphismAt l Z Y (x (IsLocalRing.closedPoint κ))) →
  ∀ ⦃X₀ : SmallScheme₂⦄ (j : X₀ ⟶ X) [IsOpenImmersion j], Set.range j = Zᶜ →
  ∀ ⦃J : D Λ X₀⦄ (ι : DerivedArrowOver (𝟙 X₀) 0 (done Λ X₀) J), IsSub (j ⁻¹' Y) ι → ∀ b : ℤ, b < n → Subsingleton (EtaleHypercohomology J b)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
def StSplit : Prop := ∀ ⦃U X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (u : U ⟶ X) [LocallyOfFiniteType u] [QuasiCompact u]
  [LocallyQuasiFinite u] (x : X), ∃ (V : SmallScheme₂) (_ : IsAffine V) (_ : IsNoetherian V) (_ : IsIntegral V) (g : V ⟶ X) (n : ℕ)
  (σ : Fin n → (V ⟶ U)), g (genericPoint V) = x ∧ (∀ i, σ i ≫ u = g) ∧
  (∀ (y : GPt V) (z : Sp y.Ω ⟶ U), z ≫ u = y.x ≫ g → ∃ i, z = y.x ≫ σ i) ∧
  ∀ V' : V.Opens, genericPoint V ∈ V' → ∃ W : X.Opens, x ∈ W ∧ (W : Set X) ∩ closure {x} ⊆ g '' V'
variable (Λ : Type) [Field Λ] (l : ℕ)
def StFam : Prop := (∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ X) (ι : Type) [Finite ι] (U : ι → X.Etale), (∀ i, CompactSpace (U i).left) →
    ∀ s : ∀ i, F.obj.obj (op (U i)), (∀ (G : Sh Λ X) (a : F ⟶ G), (∀ i, a.hom.app (op (U i)) (s i) = 0) → a = 0) → Cons F) ∧
  ∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ X), Cons F → ∃ (U : X.Etale) (_ : IsAffine U.left) (s : F.obj.obj (op U)),
    ∀ (G : Sh Λ X) (a : F ⟶ G), a.hom.app (op U) s = 0 → a = 0
def StBasic : Prop :=
  (∀ ⦃X : SmallScheme₂⦄ ⦃F G : Sh Λ X⦄ (a : F ⟶ G) [Epi a], Cons F → Cons G) ∧
  (∀ ⦃X : SmallScheme₂⦄ (S : ShortComplex (Sh Λ X)), S.Exact → Cons S.X₁ → Cons S.X₃ → Epi S.g → Cons S.X₂) ∧
  (∀ ⦃X Y : SmallScheme₂⦄ (f : X ⟶ Y) [QuasiCompact f] (G : Sh Λ Y), Cons G → Cons ((pb Λ f).obj G)) ∧
  (∀ (X : SmallScheme₂) [CompactSpace X] (M : ModuleCat.{0} Λ) [Module.Finite Λ M], Cons ((cst Λ X).obj M)) ∧
  ∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ X) (ι : Type) [Finite ι] (V : ι → SmallScheme₂) (g : ∀ i, V i ⟶ X) [∀ i, Etale (g i)],
    (∀ i, Cons ((pb Λ (g i)).obj F)) → VanOn ((singleTerm₂ Λ X).obj F) (⋃ i, Set.range (g i))ᶜ → Cons F
def StUnion : Prop := ∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ X), ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (E : J ⥤ Sh Λ X)
  (ι : E ⟶ (Functor.const J).obj F), Nonempty (IsColimit (Cocone.mk F ι)) ∧ ∀ j, Cons (E.obj j) ∧ Mono (ι.app j)
def ConstructibleIffNoetherian : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (F : Sh Λ X), Cons F ↔ IsNoetherianObject F
def NoetherianObjectLocal : Prop :=
  (∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ X) (ι : Type) [Finite ι] (V : ι → SmallScheme₂) (g : ∀ i, V i ⟶ X), (∀ x, ∃ i, x ∈ Set.range (g i)) →
    (∀ i, IsNoetherianObject ((pb Λ (g i)).obj F)) → IsNoetherianObject F) ∧
  (∀ ⦃X : SmallScheme₂⦄ ⦃F G : Sh Λ X⦄ (a : F ⟶ G) [Epi a], IsNoetherianObject F → IsNoetherianObject G) ∧
  (∀ ⦃X : SmallScheme₂⦄ (S : ShortComplex (Sh Λ X)), S.Exact → IsNoetherianObject S.X₁ → IsNoetherianObject S.X₃ →
    IsNoetherianObject S.X₂) ∧
  ∀ (X : SmallScheme₂) [IsNoetherian X], IsNoetherianObject (one Λ X)
def StCover : Prop := ∀ ⦃X : SmallScheme₂⦄ (E : Sh Λ X) (ι : Type) [Finite ι] (P : ι → SmallScheme₂) (g : ∀ i, P i ⟶ X),
  (∀ i, Cons ((pb Λ (g i)).obj E)) → ∃ (G : Sh Λ X) (m : G ⟶ E), Cons G ∧ Mono m ∧ ∀ i, IsIso ((pb Λ (g i)).map m)
def StPushFin : Prop := ∀ ⦃X Y : SmallScheme₂⦄ [IsQuasiCompactSeparated Y] [IsNoetherian Y] (ν : X ⟶ Y) [IsFinite ν],
  (∀ F : Sh Λ X, Cons F ↔ Cons ((push Λ ν).obj F)) ∧
  ∀ ⦃K : D Λ X⦄ ⦃L : D Λ Y⦄ (φ : DerivedArrowOver ν 0 K L), φ.IsPush → (IsConstructibleComplex K ↔ IsConstructibleComplex L)
structure ConstructibleComplexCalculus : Prop where
  singleTerm₂ : ∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ X), IsConstructibleComplex ((singleTerm₂ Λ X).obj F) ↔ Cons F
  done : ∀ (X : SmallScheme₂) [CompactSpace X], IsConstructibleComplex (done Λ X)
  zero : ∀ ⦃X : SmallScheme₂⦄ (K : D Λ X), IsZero K → IsConstructibleComplex K
  cart : ∀ ⦃X Y : SmallScheme₂⦄ (f : X ⟶ Y) [QuasiCompact f] ⦃n : ℤ⦄ ⦃K : D Λ X⦄ ⦃L : D Λ Y⦄ (φ : DerivedArrowOver f n K L), φ.IsCartesianOfDegree →
    IsConstructibleComplex L → IsConstructibleComplex K
  iso : ∀ ⦃X : SmallScheme₂⦄ ⦃n : ℤ⦄ ⦃K L : D Λ X⦄ (φ : DerivedArrowOver (𝟙 X) n K L), φ.IsCartesianOfDegree → (IsConstructibleComplex K ↔ IsConstructibleComplex L)
  tri : ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] ⦃K₁ K₂ K₃ : D Λ X⦄, Tri K₁ K₂ K₃ →
    (IsConstructibleComplex K₂ → IsConstructibleComplex K₃ → IsConstructibleComplex K₁) ∧ (IsConstructibleComplex K₁ → IsConstructibleComplex K₃ → IsConstructibleComplex K₂) ∧ (IsConstructibleComplex K₁ → IsConstructibleComplex K₂ → IsConstructibleComplex K₃)
  trunc : ∀ ⦃X : SmallScheme₂⦄ ⦃K₁ K K₃ : D Λ X⦄ (n : ℤ), Tri K₁ K K₃ → K₁.IsLE n → K₃.IsGE (n + 1) →
    (IsConstructibleComplex K ↔ IsConstructibleComplex K₁ ∧ IsConstructibleComplex K₃)
  loc : ∀ ⦃X : SmallScheme₂⦄ (K : D Λ X) (ι : Type) [Finite ι] (V : ι → SmallScheme₂) (g : ∀ i, V i ⟶ X) [∀ i, Etale (g i)],
    (∀ i, IsConstructibleComplex ((derivedEtalePullback Λ (g i)).obj K)) → VanOn K (⋃ i, Set.range (g i))ᶜ → IsConstructibleComplex K
  ext0 : ∀ ⦃U X : SmallScheme₂⦄ (j : U ⟶ X) [IsOpenImmersion j] ⦃K : D Λ U⦄ ⦃L : D Λ X⦄ (φ : DerivedArrowOver j 0 K L), φ.IsExt0 →
    IsConstructibleComplex K → IsConstructibleComplex L
  res : ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (T : Set X), IsClosed T → ∀ ⦃K : D Λ X⦄, IsConstructibleComplex K →
    (∀ ⦃P : D Λ X⦄ (ρ : DerivedArrowOver (𝟙 X) 0 P K), IsRes T ρ → IsConstructibleComplex P) ∧ ∀ ⦃J : D Λ X⦄ (ι : DerivedArrowOver (𝟙 X) 0 K J), IsSub T ι → IsConstructibleComplex J
  dev : ∀ ⦃X : SmallScheme₂⦄ (P : D Λ X → Prop), (∀ ⦃K L : D Λ X⦄ (n : ℤ) (a : DerivedArrowOver (𝟙 X) n K L), a.IsCartesianOfDegree → (P K ↔ P L)) →
    (∀ ⦃K₁ K₂ K₃ : D Λ X⦄, Tri K₁ K₂ K₃ → IsConstructibleComplex K₁ → IsConstructibleComplex K₃ → P K₁ → P K₃ → P K₂) →
    (∀ F, Cons F → P ((EtaleCohomologyTheory.singleTerm₂ Λ X).obj F)) → ∀ K, IsConstructibleComplex K → P K
def StGen : Prop := ∀ ⦃X : SmallScheme₂⦄ (F : Sh Λ X), Cons F → ∃ (U : SmallScheme₂) (_ : IsAffine U) (u : U ⟶ X) (_ : Etale u) (L : Sh Λ X)
  (η : done Λ U ⟶ (derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj L)) (q : L ⟶ F), IsEtaleShriek η ∧ Cons L ∧ Epi q
def StSpread : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (K : D Λ X), IsConstructibleComplex K →
  (∀ x : GPt X, IsZero ((derivedEtalePullback Λ x.x).obj K) → ∃ W : X.Opens, x.pt ∈ W ∧ VanOn K ((W : Set X) ∩ closure {x.pt})) ∧
  (VanOn K {x | ¬ IsClosed ({x} : Set X)} → ∃ S : Set X, S.Finite ∧ (∀ x ∈ S, IsClosed ({x} : Set X)) ∧ VanOn K Sᶜ)
def StPt : Prop := Finite Λ → ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (K : D Λ (Sp Ω)),
  IsConstructibleComplex K ↔ Bd K ∧ ∀ n, Finite (EtaleHypercohomology K n)
def ClosedPointSupportedSheaves : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
  (Q : Sh Λ X), VanOn ((singleTerm₂ Λ X).obj Q) {x | ¬ IsClosed ({x} : Set X)} →
  (∀ n : ℤ, n ≠ 0 → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj Q) n)) ∧ (Finite (EtaleHypercohomology ((singleTerm₂ Λ X).obj Q) 0) → Cons Q) ∧
  (Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj Q) 0) → IsZero Q)
variable {Λ} in
def Cpt {X : SmallScheme₂} (B : D Λ X) : Prop := ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ Sh Λ X) (c : Cocone F),
  IsColimit c → ∀ n : ℤ,
  (∀ x : DerivedArrowOver (𝟙 X) n ((singleTerm₂ Λ X).obj c.pt) B, ∃ (j : J) (y : DerivedArrowOver (𝟙 X) n ((singleTerm₂ Λ X).obj (F.obj j)) B),
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (c.ι.app j))).comp y (𝟙 X) n = x) ∧
  ∀ (j : J) (y : DerivedArrowOver (𝟙 X) n ((singleTerm₂ Λ X).obj (F.obj j)) B), (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (c.ι.app j))).comp y (𝟙 X) n = 0 →
    ∃ (k : J) (a : j ⟶ k), (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (F.map a))).comp y (𝟙 X) n = 0
def ConstructibleImpliesCompact : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (B : D Λ X), IsConstructibleComplex B → Cpt B
def BoundedCompactConstructible : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (B : D Λ X), Bd B → Cpt B → IsConstructibleComplex B
def StLimHom : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (I : Type) [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over X)
  (c : Cone F), IsLimit c → (∀ i, IsQuasiCompactSeparated (F.obj i).left) → (∀ ⦃i j⦄ (a : i ⟶ j), IsAffineHom (F.map a).left) →
  ∀ (B ω : D Λ X), IsConstructibleComplex B → Bdd ω → ∀ n : ℤ,
  (∀ x : DerivedArrowOver c.pt.hom n ((derivedEtalePullback Λ c.pt.hom).obj ω) B, ∃ (i : I) (y : DerivedArrowOver (F.obj i).hom n ((derivedEtalePullback Λ (F.obj i).hom).obj ω) B),
    (DerivedArrowOver.tr ω (c.π.app i).left (F.obj i).hom c.pt.hom (Over.w _)).comp y c.pt.hom n (Over.w _) = x) ∧
  ∀ (i : I) (y : DerivedArrowOver (F.obj i).hom n ((derivedEtalePullback Λ (F.obj i).hom).obj ω) B),
    (DerivedArrowOver.tr ω (c.π.app i).left (F.obj i).hom c.pt.hom (Over.w _)).comp y c.pt.hom n (Over.w _) = 0 →
    ∃ (j : I) (a : j ⟶ i), (DerivedArrowOver.tr ω (F.map a).left (F.obj i).hom (F.obj j).hom (Over.w _)).comp y (F.obj j).hom n (Over.w _) = 0
def ProjectiveLineFiniteness : Prop := ∀ ⦃S : SmallScheme₂⦄ [IsQuasiCompactSeparated S] [IsNoetherian S], EtaleCohomologyTheory.Inv l S → (∃ ζ : Γ(S, ⊤), Prim l ζ) → ∀ (Q : P1 S)
  ⦃K : D Λ Q.P⦄ ⦃L : D Λ S⦄ (φ : DerivedArrowOver Q.p 0 K L), φ.IsPush → IsConstructibleComplex K → IsConstructibleComplex L
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.FiniteAlgebraPoints
open TensorProduct

theorem prime_point {K E Ω : Type} [Field K] [CommRing E] [Algebra K E] [Module.Finite K E] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] (P : Ideal E) [hP : P.IsPrime] :
    ∃ ρ : E →ₐ[K] Ω, RingHom.ker (ρ : E →+* Ω) = P := by
  have : IsArtinianRing E := IsArtinianRing.of_finite K E
  have : Module.Finite K (E ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K P).toLinearMap (Ideal.Quotient.mkₐ_surjective K P)
  have : Algebra.IsAlgebraic K (E ⧸ P) := Algebra.IsIntegral.isAlgebraic
  let ι : (E ⧸ P) →ₐ[K] Ω := IsAlgClosed.lift
  let ρ : E →ₐ[K] Ω := ι.comp (Ideal.Quotient.mkₐ K P)
  refine ⟨ρ, ?_⟩
  have hle : P ≤ RingHom.ker (ρ : E →+* Ω) := by
    intro w hw
    have : Ideal.Quotient.mk P w = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hw
    change ι (Ideal.Quotient.mk P w) = 0
    rw [this, map_zero]
  have hmax : P.IsMaximal := Ideal.IsPrime.isMaximal' hP
  exact (hmax.eq_of_le (RingHom.ker_ne_top _) hle).symm

theorem exists_kill {B D Ω : Type} [CommRing B] [IsDomain B] [CommRing D] [Algebra B D]
    [Algebra.QuasiFinite B D] [Field Ω] [IsAlgClosed Ω] [Algebra B Ω] [FaithfulSMul B Ω] (F : D)
    (h : ∀ φ : D →ₐ[B] Ω, φ F = 0) : ∃ b : B, b ≠ 0 ∧ ∃ N : ℕ, b • F ^ N = 0 := by
  let K := FractionRing B
  letI : Algebra K Ω := FractionRing.liftAlgebra B Ω
  have : IsScalarTower B K Ω := inferInstance
  let E := K ⊗[B] D
  have : Module.Finite K E := Module.Finite.of_quasiFinite
  have : IsArtinianRing E := IsArtinianRing.of_finite K E
  have hnil : IsNilpotent ((1 : K) ⊗ₜ[B] F : E) := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    have : P.IsPrime := hP
    obtain ⟨ρ, hρ⟩ := prime_point (K := K) (Ω := Ω) P
    let φ : D →ₐ[B] Ω := (ρ.restrictScalars B).comp Algebra.TensorProduct.includeRight
    have h0 : ρ ((1 : K) ⊗ₜ[B] F) = 0 := h φ
    rw [← hρ]
    exact h0
  obtain ⟨N, hN⟩ := hnil
  have hN' : (TensorProduct.mk B K D 1) (F ^ N) = 0 := by
    simpa [Algebra.TensorProduct.tmul_pow] using hN
  have : IsLocalizedModule (nonZeroDivisors B) (TensorProduct.mk B K D 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors B) K _).2 (TensorProduct.isBaseChange B D K)
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors B) _).1 hN'
  exact ⟨c, nonZeroDivisors.ne_zero c.2, N, hc⟩

theorem finite_hom {A C Ω : Type} [CommRing A] [CommRing C] [Algebra A C] [Algebra.QuasiFinite A C]
    [Field Ω] [Algebra A Ω] : Finite (C →ₐ[A] Ω) := by
  have : Module.Finite Ω (Ω ⊗[A] C) := Module.Finite.of_quasiFinite
  have : Finite ((Ω ⊗[A] C) →ₐ[Ω] Ω) := inferInstance
  refine Finite.of_injective (fun φ : C →ₐ[A] Ω =>
    Algebra.TensorProduct.lift (AlgHom.id Ω Ω) φ (fun _ _ => Commute.all _ _)) ?_
  intro φ ψ e
  ext c
  have := congrArg (fun t : (Ω ⊗[A] C) →ₐ[Ω] Ω => t ((1 : Ω) ⊗ₜ[A] c)) e
  simpa using this

theorem exists_b {A B C Ω : Type} [CommRing A] [CommRing B] [IsDomain B] [CommRing C] [Algebra A B]
    [Algebra A C] [Algebra.FiniteType A C] [Algebra.QuasiFinite A C] [Field Ω] [IsAlgClosed Ω]
    [Algebra B Ω] [Algebra A Ω] [IsScalarTower A B Ω] [FaithfulSMul B Ω] (s : Finset (C →ₐ[A] B))
    (hs : ∀ φ : C →ₐ[A] Ω, ∃ τ ∈ s, φ = (IsScalarTower.toAlgHom A B Ω).comp τ) :
    ∃ b : B, b ≠ 0 ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra A Ω'] (y : B →ₐ[A] Ω') (ψ : C →ₐ[A] Ω'),
      y b ≠ 0 → ∃ τ ∈ s, ψ = y.comp τ := by
  classical
  obtain ⟨G, hG⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A C).FG)
  let F (t : s → G) : B ⊗[A] C := ∏ τ : s, ((1 : B) ⊗ₜ[A] (t τ : C) - (τ.1 (t τ : C)) ⊗ₜ[A] (1 : C))
  have h (t : s → G) : ∃ b : B, b ≠ 0 ∧ ∃ N : ℕ, b • F t ^ N = 0 := by
    refine exists_kill (Ω := Ω) (F t) fun φ => ?_
    let φ' : C →ₐ[A] Ω := (φ.restrictScalars A).comp Algebra.TensorProduct.includeRight
    obtain ⟨τ, hτ, e⟩ := hs φ'
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨τ, hτ⟩ : s)) ?_
    have e1 : φ ((1 : B) ⊗ₜ[A] (t ⟨τ, hτ⟩ : C)) = algebraMap B Ω (τ (t ⟨τ, hτ⟩ : C)) := by
      have := DFunLike.congr_fun e (t ⟨τ, hτ⟩ : C)
      simpa [φ'] using this
    have e2 : φ ((τ (t ⟨τ, hτ⟩ : C)) ⊗ₜ[A] (1 : C)) = algebraMap B Ω (τ (t ⟨τ, hτ⟩ : C)) :=
      φ.commutes _
    rw [map_sub, e1, e2, sub_self]
  choose bb hbb N hN using h
  refine ⟨∏ t, bb t, Finset.prod_ne_zero_iff.2 fun t _ => hbb t, ?_⟩
  intro Ω' _ _ y ψ hy
  by_contra hne
  push Not at hne
  have hc (τ : s) : ∃ c : G, ψ (c : C) ≠ y (τ.1 (c : C)) := by
    by_contra hall
    push Not at hall
    refine hne τ.1 τ.2 (AlgHom.ext_of_adjoin_eq_top hG ?_)
    intro c hc
    exact hall ⟨c, hc⟩
  choose t ht using hc
  let ρ : (B ⊗[A] C) →ₐ[A] Ω' := Algebra.TensorProduct.productMap y ψ
  have h1 : y (bb t) ≠ 0 := by
    intro h0
    apply hy
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ t) h0
  have h2 : ρ (F t) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun τ _ => ?_
    simp only [map_sub, ρ, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one]
    exact sub_ne_zero.2 (ht τ)
  have h3 := congrArg ρ (hN t)
  rw [Algebra.smul_def, map_mul, map_pow, map_zero] at h3
  have h4 : ρ (algebraMap B (B ⊗[A] C) (bb t)) = y (bb t) := by
    simp [ρ, Algebra.TensorProduct.algebraMap_apply]
  rw [h4] at h3
  exact (mul_ne_zero h1 (pow_ne_zero _ h2)) h3

theorem cons_nhd {X : Type} [TopologicalSpace X] {T : Set X} (hT : Topology.IsConstructible T) (x : X) (hx : x ∈ T) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ closure {x} ⊆ T := by
  have key : ∀ (S : Set X) (_ : Topology.IsConstructible S), (∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ closure {x} ⊆ S) ∨
      (∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ closure {x} ⊆ Sᶜ) := by
    intro S hS
    induction hS using Topology.IsConstructible.empty_union_induction with
    | open_retrocompact U hU _ =>
      by_cases h : x ∈ U
      · exact Or.inl ⟨U, hU, h, Set.inter_subset_left⟩
      · refine Or.inr ⟨Set.univ, isOpen_univ, trivial, ?_⟩
        rintro y ⟨-, hy⟩ hyU
        exact h ((specializes_iff_mem_closure.2 hy).mem_open hU hyU)
    | union S _ S' _ h h' =>
      rcases h with ⟨W, a, b, c⟩ | ⟨W, a, b, c⟩
      · exact Or.inl ⟨W, a, b, c.trans Set.subset_union_left⟩
      rcases h' with ⟨W', a', b', c'⟩ | ⟨W', a', b', c'⟩
      · exact Or.inl ⟨W', a', b', c'.trans Set.subset_union_right⟩
      refine Or.inr ⟨W ∩ W', a.inter a', ⟨b, b'⟩, ?_⟩
      rintro y ⟨⟨y1, y2⟩, y3⟩ (h | h)
      · exact c ⟨y1, y3⟩ h
      · exact c' ⟨y2, y3⟩ h
    | compl S _ h =>
      rcases h with h | ⟨W, a, b, c⟩
      · exact Or.inr (by simpa using h)
      · exact Or.inl ⟨W, a, b, c⟩
  rcases key T hT with h | ⟨W, _, b, c⟩
  · exact h
  · exact absurd hx (c ⟨b, subset_closure rfl⟩)

theorem alg_split {ι : Type} [Finite ι] {A : Type} [CommRing A] (C : ι → Type) [∀ j, CommRing (C j)]
    [∀ j, Algebra A (C j)] [∀ j, Algebra.FiniteType A (C j)] [∀ j, Algebra.QuasiFinite A (C j)] {Ω : Type}
    [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] :
    ∃ B : Subalgebra A Ω, B.FG ∧ ∃ s : ∀ j, Finset (C j →ₐ[A] B), ∀ (Ω' : Type) [Field Ω'] [Algebra A Ω']
      (y : B →ₐ[A] Ω') (j : ι) (ψ : C j →ₐ[A] Ω'), ∃ τ ∈ s j, ψ = y.comp τ := by
  classical
  cases nonempty_fintype ι
  have hG : ∀ j, ∃ G : Finset (C j), Algebra.adjoin A (G : Set (C j)) = ⊤ := fun j => Algebra.FiniteType.out
  choose G hG using hG
  have : ∀ j, Finite (C j →ₐ[A] Ω) := fun j => finite_hom
  have hf : ∀ j, Nonempty (Fintype (C j →ₐ[A] Ω)) := fun j => nonempty_fintype _
  let inst : ∀ j, Fintype (C j →ₐ[A] Ω) := fun j => (hf j).some
  let S : Finset Ω := Finset.univ.biUnion fun j => Finset.univ.biUnion fun φ : C j →ₐ[A] Ω => (G j).image φ
  let B₀ := Algebra.adjoin A (S : Set Ω)
  have hr : ∀ j (φ : C j →ₐ[A] Ω) c, φ c ∈ B₀ := by
    intro j φ c
    have hc : c ∈ Algebra.adjoin A (G j : Set (C j)) := by rw [hG]; trivial
    have hle : (Algebra.adjoin A (G j : Set (C j))).map φ ≤ B₀ := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨g, hg, rfl⟩
      simp only [S, Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Set.mem_image]
      exact ⟨j, by simp, φ, by simp, g, hg, rfl⟩
    exact hle ⟨c, hc, rfl⟩
  let τ₀ (j : ι) (φ : C j →ₐ[A] Ω) : C j →ₐ[A] B₀ := φ.codRestrict B₀ (hr j φ)
  have : FaithfulSMul B₀ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have key (j : ι) := exists_b (A := A) (B := B₀) (C := C j) (Ω := Ω) (Finset.univ.image (τ₀ j))
    (fun φ => ⟨τ₀ j φ, Finset.mem_image_of_mem _ (Finset.mem_univ _), by ext; rfl⟩)
  choose bb hbb hk using key
  let b : B₀ := ∏ j, bb j
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hbb j
  have hb : (b : Ω) ≠ 0 := fun h => hb0 (Subtype.ext h)
  let B := Algebra.adjoin A (insert (b : Ω)⁻¹ (S : Set Ω))
  have hle : B₀ ≤ B := Algebra.adjoin_mono (Set.subset_insert _ _)
  refine ⟨B, ⟨insert (b : Ω)⁻¹ S, by simp [B]⟩,
    fun j => (Finset.univ.image (τ₀ j)).image (fun t => (Subalgebra.inclusion hle).comp t), ?_⟩
  intro Ω' _ _ y j ψ
  let y₀ : B₀ →ₐ[A] Ω' := y.comp (Subalgebra.inclusion hle)
  have hy : y₀ (bb j) ≠ 0 := by
    intro h0
    have h1 : y₀ b = 0 := by
      simp only [b, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    let binv : B := ⟨(b : Ω)⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    have h2 : Subalgebra.inclusion hle b * binv = 1 := Subtype.ext (mul_inv_cancel₀ hb)
    have h3 := congrArg y h2
    rw [map_mul, map_one] at h3
    change y₀ b * _ = 1 at h3
    rw [h1, zero_mul] at h3
    exact zero_ne_one h3
  obtain ⟨τ, hτ, e⟩ := hk j Ω' y₀ ψ hy
  exact ⟨_, Finset.mem_image_of_mem _ hτ, by rw [e]; rfl⟩

theorem ring_split {ι : Type} [Finite ι] {A : Type} [CommRing A] [IsNoetherianRing A] (C : ι → Type)
    [∀ j, CommRing (C j)] (f : ∀ j, A →+* C j) (hft : ∀ j, (f j).FiniteType) (hqf : ∀ j, (f j).QuasiFinite)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (a : A →+* Ω) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsNoetherianRing B) (β : A →+* B) (e : B →+* Ω)
      (s : ∀ j, Finset (C j →+* B)), β.FinitePresentation ∧ e.comp β = a ∧ Function.Injective e ∧
      (∀ j, ∀ τ ∈ s j, τ.comp (f j) = β) ∧ ∀ (Ω' : Type) [Field Ω'] (y : B →+* Ω') (j : ι) (ψ : C j →+* Ω'),
        ψ.comp (f j) = y.comp β → ∃ τ ∈ s j, ψ = y.comp τ := by
  classical
  letI : ∀ j, Algebra A (C j) := fun j => (f j).toAlgebra
  letI : Algebra A Ω := a.toAlgebra
  have : ∀ j, Algebra.FiniteType A (C j) := hft
  have : ∀ j, Algebra.QuasiFinite A (C j) := hqf
  obtain ⟨B, hB, s, hs⟩ := alg_split (A := A) C (Ω := Ω)
  have hft' : Algebra.FiniteType A B := B.fg_iff_finiteType.1 hB
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  refine ⟨B, inferInstance, inferInstance, inferInstance, algebraMap A B, B.val.toRingHom,
    fun j => (s j).image fun t => t.toRingHom, ?_, rfl, Subtype.val_injective, ?_, ?_⟩
  · exact RingHom.FinitePresentation.of_finiteType.1 hft'
  · intro j τ hτ
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hτ
    exact RingHom.ext fun c => t.commutes c
  · intro Ω' _ y j ψ e
    letI : Algebra A Ω' := (y.comp (algebraMap A B)).toAlgebra
    obtain ⟨τ, hτ, e'⟩ := hs Ω' ⟨y, fun _ => rfl⟩ j ⟨ψ, fun r => congrArg (fun q : A →+* Ω' => q r) e⟩
    refine ⟨_, Finset.mem_image_of_mem _ hτ, ?_⟩
    ext c
    exact DFunLike.congr_fun e' c
end EtaleDuality.FiniteAlgebraPoints
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace NoetherianSheaves
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
theorem subobject_le_of_pullback_le_of_epi {F G : C} (a : F ⟶ G) [Epi a] {S T : Subobject G}
    (h : (Subobject.pullback a).obj S ≤ (Subobject.pullback a).obj T) : S ≤ T := by
  have hS := Subobject.isPullback a S
  have hT := Subobject.isPullback a T
  have : Epi (Subobject.pullbackπ a S) := by
    have e : Subobject.pullbackπ a S = hS.isoPullback.hom ≫ pullback.fst S.arrow a := by simp
    rw [e]; exact epi_comp' inferInstance (Abelian.epi_pullback_of_epi_g _ _)
  refine Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow ?_) (Abelian.monoLift_comp _ _ _)
  rw [← cancel_epi (Subobject.pullbackπ a S), comp_zero, ← Category.assoc, hS.w, Category.assoc,
    ← Subobject.ofLE_arrow h, Category.assoc, ← Category.assoc _ a, ← hT.w]
  simp
theorem isNoetherianObject_quotient {F G : C} (a : F ⟶ G) [Epi a] [IsNoetherianObject F] : IsNoetherianObject G := by
  rw [isNoetherianObject_iff_monotone_chain_condition]
  intro f
  obtain ⟨n, hn⟩ := monotone_chain_condition_of_isNoetherianObject
    (⟨fun n => (Subobject.pullback a).obj (f n), fun i j h => (Subobject.pullback a).monotone (f.monotone h)⟩ : ℕ →o Subobject F)
  refine ⟨n, fun m hm => le_antisymm (f.monotone hm) (subobject_le_of_pullback_le_of_epi a ?_)⟩
  exact (hn m hm).symm.le
theorem le_of_ends {A M B : C} (ι : A ⟶ M) [Mono ι] (q : M ⟶ B) (hk : ∀ {P : C} (d : P ⟶ M), d ≫ q = 0 → ∃ e : P ⟶ A, e ≫ ι = d)
    {S T : Subobject M} (hST : S ≤ T) (h₁ : (Subobject.pullback ι).obj T ≤ (Subobject.pullback ι).obj S)
    (h₃ : imageSubobject (T.arrow ≫ q) ≤ imageSubobject (S.arrow ≫ q)) : T ≤ S := by
  let fS := factorThruImageSubobject (S.arrow ≫ q)
  let fT := factorThruImageSubobject (T.arrow ≫ q)
  let r := fT ≫ Subobject.ofLE _ _ h₃
  let u : pullback fS r ⟶ _ := pullback.snd fS r
  let w : pullback fS r ⟶ _ := pullback.fst fS r
  have : Epi u := Abelian.epi_pullback_of_epi_f _ _
  have hw : w ≫ S.arrow ≫ q = u ≫ T.arrow ≫ q := by
    have := congrArg (· ≫ (imageSubobject (S.arrow ≫ q)).arrow) (pullback.condition (f := fS) (g := r))
    simpa [fS, r, fT, imageSubobject_arrow_comp, Subobject.ofLE_arrow, Category.assoc] using this
  let w₀ : pullback fS r ⟶ _ := u - w ≫ Subobject.ofLE _ _ hST
  have hw₀ : w₀ ≫ T.arrow = u ≫ T.arrow - w ≫ S.arrow := by simp [w₀]
  obtain ⟨e, he⟩ := hk (w₀ ≫ T.arrow) (by rw [hw₀, Preadditive.sub_comp, Category.assoc, Category.assoc, hw, sub_self])
  have hT := Subobject.isPullback ι T
  have hS := Subobject.isPullback ι S
  let e' := hT.lift w₀ e he.symm
  have he' : e' ≫ ((Subobject.pullback ι).obj T).arrow = e := hT.lift_snd _ _ _
  refine Subobject.le_of_comm (Abelian.monoLift S.arrow T.arrow ?_) (Abelian.monoLift_comp _ _ _)
  rw [← cancel_epi u, comp_zero]
  have h1 : u ≫ T.arrow = (w + e' ≫ Subobject.ofLE _ _ h₁ ≫ Subobject.pullbackπ ι S) ≫ S.arrow := by
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, hS.w, Subobject.ofLE_arrow_assoc, ← Category.assoc e', he', he, hw₀]
    abel
  rw [← Category.assoc, h1, Category.assoc, cokernel.condition, comp_zero]
theorem isNoetherianObject_of_exact (S : ShortComplex C) (hS : S.Exact) [IsNoetherianObject S.X₁] [IsNoetherianObject S.X₃] :
    IsNoetherianObject S.X₂ := by
  have : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have : IsNoetherianObject (kernel S.g) := isNoetherianObject_quotient (kernel.lift S.g S.f S.zero)
  rw [isNoetherianObject_iff_monotone_chain_condition]
  intro f
  obtain ⟨n₁, h₁⟩ := monotone_chain_condition_of_isNoetherianObject
    (⟨fun n => (Subobject.pullback (kernel.ι S.g)).obj (f n), fun i j h => (Subobject.pullback _).monotone (f.monotone h)⟩ :
      ℕ →o Subobject (kernel S.g))
  obtain ⟨n₃, h₃⟩ := monotone_chain_condition_of_isNoetherianObject
    (⟨fun n => imageSubobject ((f n).arrow ≫ S.g), fun i j h => by
        dsimp only
        rw [← Subobject.ofLE_arrow (f.monotone h), Category.assoc]
        exact imageSubobject_comp_le _ _⟩ : ℕ →o Subobject S.X₃)
  refine ⟨max n₁ n₃, fun m hm => le_antisymm (f.monotone hm) ?_⟩
  have a₁ := le_trans (le_max_left n₁ n₃) hm
  have a₃ := le_trans (le_max_right n₁ n₃) hm
  refine le_of_ends (kernel.ι S.g) S.g (fun d hd => ⟨kernel.lift _ d hd, kernel.lift_ι _ _ _⟩) (f.monotone hm) ?_ ?_
  · have := (h₁ m a₁).symm.trans (h₁ _ (le_max_left n₁ n₃))
    exact this.le
  · have := (h₃ m a₃).symm.trans (h₃ _ (le_max_right n₁ n₃))
    exact this.le
theorem isNoetherianObject_of_generators {A : C} [IsNoetherianObject A] (n : ℕ) : ∀ {B : C} (t : Fin n → (A ⟶ B)),
    (∀ (G : C) (a : B ⟶ G), (∀ i, t i ≫ a = 0) → a = 0) → IsNoetherianObject B := by
  induction n with
  | zero =>
    intro B t h
    exact isNoetherianObject_of_isZero ((IsZero.iff_id_eq_zero B).2 (h B (𝟙 B) (fun i => i.elim0)))
  | succ n ih =>
    intro B t h
    have : IsNoetherianObject (cokernel (t 0)) := ih (fun i => t i.succ ≫ cokernel.π (t 0)) (fun G a ha => by
      have := h G (cokernel.π (t 0) ≫ a) (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using ha j)
      exact (cancel_epi (cokernel.π (t 0))).1 (by simpa using this))
    exact isNoetherianObject_of_exact (ShortComplex.mk (t 0) (cokernel.π (t 0)) (cokernel.condition _)) (ShortComplex.exact_cokernel (t 0))
theorem isNoetherianObject_of_jointly_mono (n : ℕ) : ∀ {B : C} (A : Fin n → C) (_ : ∀ i, IsNoetherianObject (A i)) (t : ∀ i, B ⟶ A i),
    (∀ (G : C) (a : G ⟶ B), (∀ i, a ≫ t i = 0) → a = 0) → IsNoetherianObject B := by
  induction n with
  | zero =>
    intro B A _ t h
    exact isNoetherianObject_of_isZero ((IsZero.iff_id_eq_zero B).2 (h B (𝟙 B) (fun i => i.elim0)))
  | succ n ih =>
    intro B A hA t h
    have : IsNoetherianObject (A 0) := hA 0
    have : IsNoetherianObject (kernel (t 0)) := ih (fun i => A i.succ) (fun i => hA _)
      (fun i => kernel.ι (t 0) ≫ t i.succ) (fun G a ha => by
      have := h G (a ≫ kernel.ι (t 0)) (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using ha j)
      exact (cancel_mono (kernel.ι (t 0))).1 (by simpa using this))
    exact isNoetherianObject_of_exact (ShortComplex.mk (kernel.ι (t 0)) (t 0) (kernel.condition _)) (ShortComplex.exact_kernel (t 0))
end NoetherianSheaves
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace StalkVanishing
open NoetherianSheaves
variable {Λ : Type} [Field Λ] {X Y V : SmallScheme₂}
theorem isZero_pt {Q : Sh Λ X} (x y : GPt X) (h : x.pt = y.pt) (hx : IsZero ((pb Λ x.x).obj Q)) :
    IsZero ((pb Λ y.x).obj Q) :=
  isZero_pullback_of_isZero_derivedPullback_single y.x (isZero_of_pt_eq ((singleTerm₂ Λ X).obj Q) x y h
    (IsZero.of_iso (Functor.map_isZero (singleTerm₂ Λ (Sp x.Ω)) hx) (((pb Λ x.x).mapDerivedCategorySingleFunctor 0).app Q)))
theorem isZero_pullback_of_isZero (f : V ⟶ X) {Q : Sh Λ X} (h : IsZero Q) : IsZero ((pb Λ f).obj Q) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, (IsZero.iff_id_eq_zero _).1 h,
    CategoryTheory.Functor.map_zero]
theorem isZero_stalk_of_isZero_pullback {g : V ⟶ X} {Q : Sh Λ X} (h : IsZero ((pb Λ g).obj Q)) (z : GPt X) (hz : z.pt ∈ Set.range g) :
    IsZero ((pb Λ z.x).obj Q) := by
  obtain ⟨v, hv⟩ := hz
  obtain ⟨y, hy, -⟩ := exists_small v
  refine isZero_pt (y.map g) z ?_ ?_
  · rw [← hv, ← hy]; exact Scheme.Hom.comp_apply y.x g _
  · exact IsZero.of_iso (isZero_pullback_of_isZero y.x h) ((pbComp Λ y.x g _ rfl).app Q).symm
theorem epi_of_epi_pullback_cover {F G : Sh Λ X} (a : F ⟶ G) (ι : Type) (V : ι → SmallScheme₂) (g : ∀ i, V i ⟶ X)
    (cov : ∀ x, ∃ i, x ∈ Set.range (g i)) (h : ∀ i, Epi ((pb Λ (g i)).map a)) : Epi a := by
  have hz : ∀ i, IsZero ((pb Λ (g i)).obj (cokernel a)) := fun i => by
    have := h i
    refine IsZero.of_epi_eq_zero ((pb Λ (g i)).map (cokernel.π a)) ?_
    rw [← cancel_epi ((pb Λ (g i)).map a), ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
  have : IsZero (cokernel a) := sh_isZero_of_small_3a Λ _ (fun x _ => by
    obtain ⟨i, hi⟩ := cov x.pt
    exact isZero_stalk_of_isZero_pullback (hz i) x hi)
  exact Preadditive.epi_of_cokernel_zero (this.eq_of_tgt _ _)
theorem le_of_epi {C : Type*} [Category* C] [Abelian C] {M : C} {S T : Subobject M} (h : S ≤ T)
    [Epi (Subobject.ofLE S T h)] : T ≤ S := by
  have := isIso_of_mono_of_epi (Subobject.ofLE S T h)
  exact Subobject.le_of_comm (inv (Subobject.ofLE S T h)) (by simp)
theorem isNoetherianObject_of_finite_cover (F : Sh Λ X) (ι : Type) [Finite ι] (V : ι → SmallScheme₂) (g : ∀ i, V i ⟶ X)
    (cov : ∀ x, ∃ i, x ∈ Set.range (g i)) (hN : ∀ i, IsNoetherianObject ((pb Λ (g i)).obj F)) : IsNoetherianObject F := by
  rw [isNoetherianObject_iff_monotone_chain_condition]
  intro f
  let c : ∀ i, ℕ →o Subobject ((pb Λ (g i)).obj F) := fun i =>
    ⟨fun n => Subobject.mk ((pb Λ (g i)).map (f n).arrow), fun a b h =>
      Subobject.mk_le_mk_of_comm ((pb Λ (g i)).map (Subobject.ofLE _ _ (f.monotone h)))
        (by rw [← Functor.map_comp, Subobject.ofLE_arrow])⟩
  have hc : ∀ i, ∃ n, ∀ m, n ≤ m → c i n = c i m := fun i =>
    have := hN i; monotone_chain_condition_of_isNoetherianObject (c i)
  choose N hNc using hc
  obtain ⟨M, hM⟩ := Finite.exists_le N
  refine ⟨M, fun m hm => le_antisymm (f.monotone hm) ?_⟩
  have : Epi (Subobject.ofLE _ _ (f.monotone hm)) := epi_of_epi_pullback_cover _ ι V g cov (fun i => by
    have e : c i m ≤ c i M := ((hNc i m ((hM i).trans hm)).symm.trans (hNc i M (hM i))).le
    let t := Subobject.ofMkLEMk _ _ e
    have ht : t ≫ (pb Λ (g i)).map (f M).arrow = (pb Λ (g i)).map (f m).arrow := Subobject.ofMkLEMk_comp e
    have : IsSplitEpi ((pb Λ (g i)).map (Subobject.ofLE _ _ (f.monotone hm))) := IsSplitEpi.mk' ⟨t, by
      rw [← cancel_mono ((pb Λ (g i)).map (f m).arrow), Category.assoc, ← Functor.map_comp, Subobject.ofLE_arrow, ht,
        Category.id_comp]⟩
    exact IsSplitEpi.epi _)
  exact le_of_epi _
variable (Λ) in
def e1 (X : SmallScheme₂) : (one Λ X).obj.obj (op (top X)) := ((cstAdj Λ X).unit.app (ModuleCat.of Λ Λ)).hom (1 : Λ)
theorem one_ext {G : Sh Λ X} (f g : one Λ X ⟶ G) (h : f.hom.app (op (top X)) (e1 Λ X) = g.hom.app (op (top X)) (e1 Λ X)) :
    f = g := by
  apply ((cstAdj Λ X).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext
  exact h
theorem exists_one {G : Sh Λ X} (c : G.obj.obj (op (top X))) : ∃ f : one Λ X ⟶ G, f.hom.app (op (top X)) (e1 Λ X) = c := by
  refine ⟨((cstAdj Λ X).homEquiv _ _).symm (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ ((Γ' Λ X).obj G) c)), ?_⟩
  have := congrArg (fun b => b.hom (1 : Λ)) (((cstAdj Λ X).homEquiv _ G).apply_symm_apply
    (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ ((Γ' Λ X).obj G) c)))
  rw [Adjunction.homEquiv_unit] at this
  exact this.trans (one_smul Λ c)
theorem isZero_pullback_of_section_one_eq_zero (W : X.Etale) {Q : Sh Λ X} (p : one Λ X ⟶ Q) [Epi p]
    (h : Q.obj.map ((topTerm X).from W).op (p.hom.app (op (top X)) (e1 Λ X)) = 0) : IsZero ((pb Λ (eh W)).obj Q) := by
  let u := (etalePullbackPushAdj Λ (eh W)).unit.app Q
  let P := (pb Λ (eh W)).obj Q
  let c := p.hom.app (op (top X)) (e1 Λ X)
  let r := (topTerm X).from W
  have h1 : P.obj.map ((bcE (eh W)).map r).op (u.hom.app (op (top X)) c) = 0 := by
    have := congrArg (fun b => b.hom c) (u.hom.naturality r.op)
    refine (Eq.symm this).trans ?_
    show u.hom.app (op W) (Q.obj.map r.op c) = 0
    rw [h, map_zero]
  let d : top W.left ⟶ (bcE (eh W)).obj W := etaleHomMk (pullback.lift (𝟙 _) (𝟙 _) rfl) (pullback.lift_snd _ _ _)
  have hT : IsTerminal ((bcE (eh W)).obj (top X)) := IsTerminal.isTerminalObj (bcE (eh W)) _ (topTerm X)
  have h2 : (etaleBaseChangeTopIso (eh W)).hom ≫ d ≫ (bcE (eh W)).map r = 𝟙 _ := hT.hom_ext _ _
  have h3 : u.hom.app (op (top X)) c = 0 := by
    have e : P.obj.map ((etaleBaseChangeTopIso (eh W)).hom ≫ d ≫ (bcE (eh W)).map r).op = 𝟙 _ := by rw [h2]; exact P.obj.map_id _
    let v : P.obj.obj (op ((bcE (eh W)).obj (top X))) := u.hom.app (op (top X)) c
    have key : (P.obj.map (etaleBaseChangeTopIso (eh W)).hom.op) (P.obj.map d.op (P.obj.map ((bcE (eh W)).map r).op v)) = v := by
      have e2 : (P.obj.map (etaleBaseChangeTopIso (eh W)).hom.op) (P.obj.map d.op (P.obj.map ((bcE (eh W)).map r).op v)) =
          (P.obj.map ((etaleBaseChangeTopIso (eh W)).hom ≫ d ≫ (bcE (eh W)).map r).op) v := by
        simp only [op_comp, Functor.map_comp]; rfl
      rw [e2, e]; rfl
    rw [show P.obj.map ((bcE (eh W)).map r).op v = 0 from h1, map_zero, map_zero] at key
    exact key.symm
  have h4 : p ≫ u = 0 := one_ext _ _ (by
    refine Eq.trans h3 ?_
    rfl)
  refine IsZero.of_epi_eq_zero ((pb Λ (eh W)).map p) ?_
  apply ((etalePullbackPushAdj Λ (eh W)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, comp_zero]
  have := (etalePullbackPushAdj Λ (eh W)).unit.naturality p
  simp only [Functor.comp_map, Functor.id_map] at this
  rw [← this]
  exact h4
theorem epi_of_coker {F G : Sh Λ X} (f : V ⟶ X) (a : F ⟶ G) (h : IsZero ((pb Λ f).obj (cokernel a))) :
    Epi ((pb Λ f).map a) := by
  have : IsZero (cokernel ((pb Λ f).map a)) := IsZero.of_iso h (PreservesCokernel.iso (pb Λ f) a).symm
  exact Preadditive.epi_of_cokernel_zero (this.eq_of_tgt _ _)
def Up (S : Subobject (one Λ X)) : Set X :=
  {x | ∃ y : GPt X, y.pt = x ∧ IsZero ((pb Λ y.x).obj (cokernel S.arrow))}
theorem Up_mono {S T : Subobject (one Λ X)} (h : S ≤ T) : Up S ⊆ Up T := by
  rintro x ⟨y, hy, hz⟩
  refine ⟨y, hy, ?_⟩
  let b : cokernel S.arrow ⟶ cokernel T.arrow := cokernel.desc _ (cokernel.π T.arrow) (by
    rw [← Subobject.ofLE_arrow h, Category.assoc, cokernel.condition, comp_zero])
  have : Epi b := epi_of_epi_fac (cokernel.π_desc S.arrow (cokernel.π T.arrow) _)
  have : Epi ((pb Λ y.x).map b) := inferInstance
  exact IsZero.of_epi_eq_zero ((pb Λ y.x).map b) (hz.eq_of_src _ _)
theorem isOpen_Up (S : Subobject (one Λ X)) : IsOpen (Up S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨y, rfl, hz⟩
  let Q := cokernel S.arrow
  let p : one Λ X ⟶ Q := cokernel.π S.arrow
  let c := p.hom.app (op (top X)) (e1 Λ X)
  have hs := (isZero_pb_iff_isZero_stalk y.x Q).1 hz
  let Φ := Scheme.pointSmallEtale y.x
  let e₀ : Φ.fiber.obj (top X) := Over.homMk y.x (by simp [top])
  have hg : Φ.toPresheafFiber (top X) e₀ Q.obj c = Φ.toPresheafFiber (top X) e₀ Q.obj 0 := by
    rw [map_zero]
    exact (ModuleCat.subsingleton_of_isZero hs).elim _ _
  obtain ⟨W, f, g, w, -, -, h⟩ := lc_germ_eq Φ e₀ e₀ c 0 hg
  rw [map_zero] at h
  have hf : f = (topTerm X).from W := (topTerm X).hom_ext _ _
  subst hf
  have hW := isZero_pullback_of_section_one_eq_zero W p h
  refine ⟨Set.range (eh W), ?_, (eh W).isOpenMap.isOpen_range, ?_⟩
  · rintro x' ⟨v, rfl⟩
    obtain ⟨z, hz', -⟩ := exists_small (eh W v)
    exact ⟨z, hz', isZero_stalk_of_isZero_pullback hW z (hz' ▸ ⟨v, rfl⟩)⟩
  · obtain ⟨wl, hw⟩ : ∃ wl : Sp y.Ω ⟶ W.left, wl ≫ eh W = y.x := ⟨_, Over.w w⟩
    exact ⟨wl (IsLocalRing.closedPoint y.Ω), by rw [GPt.pt, ← hw]; exact (Scheme.Hom.comp_apply _ _ _).symm⟩
theorem simple_one (Ω : Type) [Field Ω] [IsSepClosed Ω] : Simple (one Λ (Sp Ω)) := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  have hS : Simple (ModuleCat.of Λ Λ) := inferInstance
  refine ⟨fun {Y} f _ => ?_⟩
  let F := cst Λ (Sp Ω)
  let e := F.objObjPreimageIso Y
  let g := F.preimage (e.hom ≫ f)
  have hg : F.map g = e.hom ≫ f := F.map_preimage _
  have : F.Additive := (cstAdj Λ (Sp Ω)).left_adjoint_additive
  have : Mono g := F.mono_of_mono_map (by rw [hg]; exact mono_comp' (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom e)) ‹Mono f›)
  have h1 := hS.mono_isIso_iff_nonzero g
  constructor
  · intro hf h0
    have : IsIso (e.hom ≫ f) := IsIso.comp_isIso
    rw [← hg] at this
    have : IsIso g := isIso_of_fully_faithful F g
    refine h1.1 this ?_
    apply F.map_injective
    rw [hg, h0, comp_zero, CategoryTheory.Functor.map_zero]
  · intro hf
    have : IsIso g := h1.2 (fun h0 => hf (by
      rw [← cancel_epi e.hom, ← hg, h0, CategoryTheory.Functor.map_zero, comp_zero]))
    have : IsIso (e.hom ≫ f) := hg ▸ inferInstance
    exact IsIso.of_isIso_comp_left e.hom f
theorem stalk_subobject_or_cokernel_isZero (S : Subobject (one Λ X)) (x : GPt X) :
    IsZero ((pb Λ x.x).obj (S : Sh Λ X)) ∨ IsZero ((pb Λ x.x).obj (cokernel S.arrow)) := by
  have hS : Simple ((pb Λ x.x).obj (one Λ X)) :=
    have := simple_one (Λ := Λ) x.Ω
    Simple.of_iso ((constantSheafPullbackIso Λ x.x).app (ModuleCat.of Λ Λ))
  let m := (pb Λ x.x).map S.arrow
  by_cases hm : m = 0
  · exact Or.inl (IsZero.of_mono_eq_zero m hm)
  · have := (hS.mono_isIso_iff_nonzero m).2 hm
    right
    refine IsZero.of_epi_eq_zero ((pb Λ x.x).map (cokernel.π S.arrow)) ?_
    rw [← cancel_epi m, ← Functor.map_comp, cokernel.condition, CategoryTheory.Functor.map_zero, comp_zero]
theorem isNoetherianObject_one (X : SmallScheme₂) [IsNoetherian X] : IsNoetherianObject (one Λ X) := by
  rw [isNoetherianObject_iff_monotone_chain_condition]
  intro f
  obtain ⟨N, hN⟩ := (wellFoundedGT_iff_monotone_chain_condition.1 (inferInstance : WellFoundedGT (TopologicalSpace.Opens X)))
    (⟨fun n => ⟨Up (f n), isOpen_Up _⟩, fun a b h => Up_mono (f.monotone h)⟩ : ℕ →o TopologicalSpace.Opens X)
  refine ⟨N, fun m hm => le_antisymm (f.monotone hm) ?_⟩
  have : Epi (Subobject.ofLE _ _ (f.monotone hm)) := epi_of_small _ (fun x _ => by
    rcases stalk_subobject_or_cokernel_isZero (f m) x with h | h
    · exact h.epi _
    · have hU : x.pt ∈ Up (f N) := by
        have := congrArg (fun U : TopologicalSpace.Opens X => (U : Set X)) (hN m hm)
        change Up (f N) = Up (f m) at this
        rw [this]; exact ⟨x, rfl, h⟩
      obtain ⟨y, hy, hz⟩ := hU
      have hN' := epi_of_coker x.x _ (isZero_pt y x hy hz)
      have hm' := epi_of_coker x.x _ h
      have := isIso_of_mono_of_epi ((pb Λ x.x).map (f m).arrow)
      have e : (pb Λ x.x).map (Subobject.ofLE _ _ (f.monotone hm)) =
          (pb Λ x.x).map (f N).arrow ≫ inv ((pb Λ x.x).map (f m).arrow) := by
        rw [IsIso.eq_comp_inv, ← Functor.map_comp, Subobject.ofLE_arrow]
      rw [e]; exact epi_comp' inferInstance inferInstance)
  exact le_of_epi _
end StalkVanishing
variable (Λ : Type) [Field Λ]
theorem noetherianObject_local : NoetherianObjectLocal Λ :=
  ⟨fun _ F ι _ V g cov hN => StalkVanishing.isNoetherianObject_of_finite_cover F ι V g cov hN, fun _ _ _ a _ _ => NoetherianSheaves.isNoetherianObject_quotient a,
    fun _ S hS _ _ => NoetherianSheaves.isNoetherianObject_of_exact S hS, fun X _ => StalkVanishing.isNoetherianObject_one X⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ConstructibleTriangles
variable {Λ : Type} [Field Λ] {X Y : SmallScheme₂}

theorem cons_of_isZero {F : Sh Λ X} (h : IsZero F) : Cons F := by
  haveI : Etale (initial.to X) := inferInstance
  refine ⟨Scheme.Etale.mk (initial.to X), ?_, 0, fun G a _ => h.eq_of_src _ _⟩
  exact inferInstanceAs (CompactSpace (⊥_ SmallScheme₂))

theorem cons_iso (hB : StBasic Λ) {F G : Sh Λ X} (e : F ≅ G) (h : Cons F) : Cons G := hB.1 e.hom h

variable {K₁ K₂ K₃ : D Λ X}

theorem tri_exact (T : Tri K₁ K₂ K₃) (P : Sh Λ X → Prop)
    (hP : ∀ S : ShortComplex (Sh Λ X), S.Exact → P S.X₁ → P S.X₃ → P S.X₂) (n : ℤ) :
    (P (hs K₁ n) → P (hs K₃ n) → P (hs K₂ n)) ∧ (P (hs K₂ n) → P (hs K₁ (n + 1)) → P (hs K₃ n)) ∧
      (P (hs K₃ n) → P (hs K₂ (n + 1)) → P (hs K₁ (n + 1))) := by
  obtain ⟨a, b, c, hT, -, -, -⟩ := T.dist
  exact ⟨hP _ (DerivedCategory.HomologySequence.exact₂ _ hT n),
    hP _ (DerivedCategory.HomologySequence.exact₃ _ hT n (n + 1) rfl),
    hP _ (DerivedCategory.HomologySequence.exact₁ _ hT n (n + 1) rfl)⟩

theorem isZero_mid (S : ShortComplex (Sh Λ X)) (h : S.Exact) (h₁ : IsZero S.X₁) (h₃ : IsZero S.X₃) : IsZero S.X₂ :=
  h.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

theorem bd_iff (K : D Λ X) : Bd K ↔ ∃ a b : ℤ, (∀ n, n < a → IsZero (hs K n)) ∧ ∀ n, b < n → IsZero (hs K n) := by
  simp only [Bd, DerivedCategory.isGE_iff, DerivedCategory.isLE_iff]

theorem tri_zero (T : Tri K₁ K₂ K₃) (n : ℤ) :
    (IsZero (hs K₁ n) → IsZero (hs K₃ n) → IsZero (hs K₂ n)) ∧ (IsZero (hs K₂ n) → IsZero (hs K₁ (n + 1)) → IsZero (hs K₃ n)) ∧
      (IsZero (hs K₃ n) → IsZero (hs K₂ (n + 1)) → IsZero (hs K₁ (n + 1))) :=
  tri_exact T IsZero isZero_mid n

theorem tri_bd (T : Tri K₁ K₂ K₃) : (Bd K₂ → Bd K₃ → Bd K₁) ∧ (Bd K₁ → Bd K₃ → Bd K₂) ∧ (Bd K₁ → Bd K₂ → Bd K₃) := by
  simp only [bd_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a₂, b₂, l₂, u₂⟩ ⟨a₃, b₃, l₃, u₃⟩
    refine ⟨min a₂ (a₃ + 1), max b₂ (b₃ + 1), fun n hn => ?_, fun n hn => ?_⟩
    · have := (tri_zero T (n - 1)).2.2
      rw [sub_add_cancel] at this
      exact this (l₃ _ (by have := min_le_right a₂ (a₃ + 1); omega)) (l₂ _ (by have := min_le_left a₂ (a₃ + 1); omega))
    · have := (tri_zero T (n - 1)).2.2
      rw [sub_add_cancel] at this
      exact this (u₃ _ (by have := le_max_right b₂ (b₃ + 1); omega)) (u₂ _ (by have := le_max_left b₂ (b₃ + 1); omega))
  · rintro ⟨a₁, b₁, l₁, u₁⟩ ⟨a₃, b₃, l₃, u₃⟩
    refine ⟨min a₁ a₃, max b₁ b₃, fun n hn => ?_, fun n hn => ?_⟩
    · exact (tri_zero T n).1 (l₁ _ (by have := min_le_left a₁ a₃; omega)) (l₃ _ (by have := min_le_right a₁ a₃; omega))
    · exact (tri_zero T n).1 (u₁ _ (by have := le_max_left b₁ b₃; omega)) (u₃ _ (by have := le_max_right b₁ b₃; omega))
  · rintro ⟨a₁, b₁, l₁, u₁⟩ ⟨a₂, b₂, l₂, u₂⟩
    refine ⟨min a₂ (a₁ - 1), max b₂ (b₁ - 1), fun n hn => ?_, fun n hn => ?_⟩
    · exact (tri_zero T n).2.1 (l₂ _ (by have := min_le_left a₂ (a₁ - 1); omega)) (l₁ _ (by have := min_le_right a₂ (a₁ - 1); omega))
    · exact (tri_zero T n).2.1 (u₂ _ (by have := le_max_left b₂ (b₁ - 1); omega)) (u₁ _ (by have := le_max_right b₂ (b₁ - 1); omega))

def cohomologySheafCartesianIso {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) (h : φ.IsCartesianOfDegree) (m k : ℤ) (hk : n + m = k) :
    hs K k ≅ (pb Λ f).obj (hs L m) :=
  haveI : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) := h
  (((DerivedCategory.homologyFunctor (Sh Λ X) 0).shiftIso n m k hk).app K).symm ≪≫
    (DerivedCategory.homologyFunctor (Sh Λ X) m).mapIso (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧)).symm ≪≫
    dHomIso_3a (pb Λ f) L m

theorem cohomologySheafSingleIso_zero (F : Sh Λ X) (n : ℤ) (hn : n ≠ 0) : IsZero (hs ((singleTerm₂ Λ X).obj F) n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 n h
  · exact DerivedCategory.isZero_of_isLE _ 0 n h

def cohomologySheafSingleIso (F : Sh Λ X) : hs ((singleTerm₂ Λ X).obj F) 0 ≅ F :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso (Sh Λ X) 0).app F

end ConstructibleTriangles
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace EtaleDuality
namespace GermVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem stalk_zero_of_germs {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ X) (F : Sh Λ X) (U : X.Etale)
    (s : F.obj.obj (op U)) (hs : ∀ (G : Sh Λ X) (a : F ⟶ G), a.hom.app (op U) s = 0 → a = 0)
    (h : ∀ e : (Scheme.pointSmallEtale x).fiber.obj U,
      (Scheme.pointSmallEtale x).toPresheafFiber U e F.obj s = 0) : IsZero ((stalk Λ x).obj F) := by
  let Φ := Scheme.pointSmallEtale x
  let ad := Φ.skyscraperSheafAdjunction (A := ModuleCat.{0} Λ)
  let M : ModuleCat.{0} Λ := (Φ.presheafFiber (A := ModuleCat.{0} Λ)).obj F.obj
  let a : F ⟶ Φ.skyscraperSheaf M := (ad.homEquiv F M) (𝟙 M)
  have ha : a = 0 := by
    apply hs
    refine Concrete.Pi.map_ext (fun _ : Φ.fiber.obj U => M) (𝟭 _) _ _ (fun e => ?_)
    have h1 : (a.hom.app (op U) ≫ Pi.π _ e) = Φ.toPresheafFiber U e F.obj ≫ 𝟙 M := by
      have h2 := Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (A := ModuleCat.{0} Λ) (F := F) (M := M) (𝟙 M)
      have h3 : a.hom = Φ.skyscraperPresheafHomEquiv (𝟙 M) := h2
      rw [h3]
      exact Φ.skyscraperPresheafHomEquiv_app_π (𝟙 M) U e
    rw [Category.comp_id] at h1
    have h4 := ConcreteCategory.congr_hom h1 s
    refine h4.trans ?_
    exact (h e).trans (map_zero (ConcreteCategory.hom (Pi.π (fun _ : Φ.fiber.obj U => M) e))).symm
  have h0 : 𝟙 M = 0 := by
    have h1 : (ad.homEquiv F M).symm a = 𝟙 M := (ad.homEquiv F M).symm_apply_apply _
    rw [Adjunction.homEquiv_counit, ha] at h1
    have h2 : Φ.sheafFiber.map (0 : F ⟶ Φ.skyscraperSheaf M) = 0 := (stalk Λ x).map_zero _ _
    rw [h2, zero_comp] at h1
    exact h1.symm
  exact (IsZero.iff_id_eq_zero _).2 h0

theorem germ_vanish {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ X) (F : Sh Λ X) (U : X.Etale)
    (s : F.obj.obj (op U)) (h : IsZero ((stalk Λ x).obj F)) (e : (Scheme.pointSmallEtale x).fiber.obj U) :
    ∃ (V : X.Etale) (a : V ⟶ U) (e' : (Scheme.pointSmallEtale x).fiber.obj V),
      (Scheme.pointSmallEtale x).fiber.map a e' = e ∧ F.obj.map a.op s = 0 := by
  let Φ := Scheme.pointSmallEtale x
  have h0 : Φ.toPresheafFiber U e F.obj s = Φ.toPresheafFiber U e F.obj 0 := by
    have : Subsingleton ((Φ.presheafFiber (A := ModuleCat.{0} Λ)).obj F.obj) := ModuleCat.subsingleton_of_isZero h
    exact Subsingleton.elim _ _
  obtain ⟨Y, f, g, y, hf, hg, hfg⟩ := lc_germ_eq Φ e e _ _ h0
  exact ⟨Y, f, y, hf, by simpa using hfg⟩

def U0 (F : Sh Λ X) (U : X.Etale) (s : F.obj.obj (op U)) : Set U.left :=
  {p | ∃ (V : X.Etale) (a : V ⟶ U), p ∈ Set.range a.left ∧ F.obj.map a.op s = 0}

theorem isOpen_U0 (F : Sh Λ X) (U : X.Etale) (s : F.obj.obj (op U)) : IsOpen (U0 F U s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨V, a, hp, h0⟩
  exact ⟨Set.range a.left, fun q hq => ⟨V, a, hq, h0⟩, a.left.isOpenMap.isOpen_range, hp⟩

theorem supp_gen [IsQuasiCompactSeparated X] [IsNoetherian X] (F : Sh Λ X) (U : X.Etale) [IsAffine U.left] (s : F.obj.obj (op U))
    (hs : ∀ (G : Sh Λ X) (a : F ⟶ G), a.hom.app (op U) s = 0 → a = 0) :
    ∃ C : Set X, IsConstructible C ∧ ∀ y : GPt X, IsZero ((pb Λ y.x).obj F) ↔ y.pt ∉ C := by
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian (eh U)
  have : IsNoetherian U.left := {}
  have : QuasiCompact (eh U) := quasiCompact_of_noetherianSpace_source _
  have hc : IsConstructible (U0 F U s)ᶜ := by
    exact (IsRetrocompact.isConstructible (isOpen_U0 F U s) (fun W _ _ => TopologicalSpace.NoetherianSpace.isCompact _)).compl
  refine ⟨eh U '' (U0 F U s)ᶜ, (eh U).isConstructible_image hc, fun y => ?_⟩
  rw [isZero_pb_iff_isZero_stalk]
  let pt : Sp y.Ω := IsLocalRing.closedPoint y.Ω
  constructor
  · rintro h ⟨p, hp, hpy⟩
    obtain ⟨l, hl₁, hl₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (eh U) y.x p
      (hpy.trans (congrArg y.x (Subsingleton.elim _ _)))
    obtain ⟨V, a, e', he', h0⟩ := germ_vanish y.x F U s h (Over.homMk l hl₁)
    refine hp ⟨V, a, ⟨e'.left pt, ?_⟩, h0⟩
    have := congrArg (fun t => t.left pt) he'
    exact this.trans ((congrArg l (Subsingleton.elim _ _)).trans hl₂)
  · intro h
    refine stalk_zero_of_germs y.x F U s hs fun e => ?_
    let l₀ : Sp y.Ω ⟶ U.left := e.left
    have h1 : l₀ ≫ eh U = y.x := Over.w e
    have hp : l₀ pt ∈ U0 F U s := by
      by_contra hp
      refine h ⟨_, hp, ?_⟩
      exact congrArg (fun t => t pt) h1
    obtain ⟨V, a, ⟨v, hv⟩, h0⟩ := hp
    replace hv : a.left v = l₀ default := hv.trans (congrArg l₀ (Subsingleton.elim _ _))
    obtain ⟨l, hl₁, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a.left l₀ v hv
    have hw : l ≫ eh V = y.x := by
      rw [← e_w a, ← Category.assoc, hl₁, h1]
    let e' : (Scheme.pointSmallEtale y.x).fiber.obj V := Over.homMk l hw
    have he : (Scheme.pointSmallEtale y.x).fiber.map a e' = e := by
      apply Over.OverMorphism.ext; exact hl₁
    rw [← he]
    have h2 := ConcreteCategory.congr_hom ((Scheme.pointSmallEtale y.x).toPresheafFiber_w a e' F.obj) s
    refine h2.symm.trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
    rw [h0, map_zero]
end GermVanishing
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace EtaleDuality
namespace ConstructibleSupport
open GermVanishing

theorem exists_open {T : Type*} [TopologicalSpace T] {C : Set T} (hC : IsConstructible C) (x : T) :
    ∃ W : Set T, IsOpen W ∧ x ∈ W ∧ (x ∈ C → W ∩ closure {x} ⊆ C) ∧ (x ∉ C → W ∩ closure {x} ⊆ Cᶜ) := by
  induction hC using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases hx : x ∈ U
    · exact ⟨U, hU, hx, fun _ z hz => hz.1, fun h => absurd hx h⟩
    · refine ⟨Set.univ, isOpen_univ, trivial, fun h => absurd h hx, fun _ z hz hzU => hx ?_⟩
      obtain ⟨p, hp, hpx⟩ := mem_closure_iff.1 hz.2 U hU hzU
      exact (Set.mem_singleton_iff.1 hpx) ▸ hp
  | union s hs t ht h₁ h₂ =>
    obtain ⟨W₁, o₁, x₁, a₁, b₁⟩ := h₁
    obtain ⟨W₂, o₂, x₂, a₂, b₂⟩ := h₂
    refine ⟨W₁ ∩ W₂, o₁.inter o₂, ⟨x₁, x₂⟩, ?_, fun h z hz => ?_⟩
    · rintro (h | h) z hz
      · exact Or.inl (a₁ h ⟨hz.1.1, hz.2⟩)
      · exact Or.inr (a₂ h ⟨hz.1.2, hz.2⟩)
    · rintro (h' | h')
      · exact b₁ (fun q => h (Or.inl q)) ⟨hz.1.1, hz.2⟩ h'
      · exact b₂ (fun q => h (Or.inr q)) ⟨hz.1.2, hz.2⟩ h'
  | compl s hs h =>
    obtain ⟨W, o, xW, a, b⟩ := h
    exact ⟨W, o, xW, fun h => b h, fun h => by simpa using a (by simpa using h)⟩

theorem finite_of_closed {T : Type*} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T] [QuasiSober T]
    {C : Set T} (hC : IsConstructible C) (h : ∀ x ∈ C, IsClosed ({x} : Set T)) : C.Finite := by
  suffices H : ∀ Z : TopologicalSpace.Closeds T, (C ∩ Z).Finite by
    simpa using H ⊤
  intro Z
  apply wellFounded_lt.induction Z
  clear Z
  intro Z ih
  by_cases hZ : IsIrreducible (Z : Set T)
  · obtain ⟨η, hη⟩ := QuasiSober.sober hZ Z.isClosed
    by_cases hc : η ∈ C
    · have : (Z : Set T) = {η} := by rw [← hη.def, (h η hc).closure_eq]
      rw [this]
      exact (Set.finite_singleton η).subset Set.inter_subset_right
    · obtain ⟨W, o, xW, -, b⟩ := exists_open hC η
      have hlt : (⟨(Z : Set T) \ W, Z.isClosed.sdiff o⟩ : TopologicalSpace.Closeds T) < Z := by
        refine lt_of_le_of_ne (fun z hz => hz.1) fun e => ?_
        have : η ∈ (Z : Set T) := hη.mem
        rw [← e] at this
        exact this.2 xW
      refine (ih _ hlt).subset fun z hz => ⟨hz.1, hz.2, fun hw => ?_⟩
      exact b hc ⟨hw, hη.def ▸ hz.2⟩ hz.1
  · by_cases he : (Z : Set T).Nonempty
    · have hp : ¬ IsPreirreducible (Z : Set T) := fun hp => hZ ⟨he, hp⟩
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hp
      push Not at hp
      obtain ⟨z₁, z₂, c₁, c₂, hs, n₁, n₂⟩ := hp
      have l₁ : (⟨(Z : Set T) ∩ z₁, Z.isClosed.inter c₁⟩ : TopologicalSpace.Closeds T) < Z :=
        lt_of_le_of_ne (fun z hz => hz.1) fun e => n₁ fun z hz => by
          have : z ∈ (Z : Set T) := hz
          rw [← e] at this
          exact this.2
      have l₂ : (⟨(Z : Set T) ∩ z₂, Z.isClosed.inter c₂⟩ : TopologicalSpace.Closeds T) < Z :=
        lt_of_le_of_ne (fun z hz => hz.1) fun e => n₂ fun z hz => by
          have : z ∈ (Z : Set T) := hz
          rw [← e] at this
          exact this.2
      refine ((ih _ l₁).union (ih _ l₂)).subset fun z hz => ?_
      rcases hs hz.2 with h' | h'
      · exact Or.inl ⟨hz.1, hz.2, h'⟩
      · exact Or.inr ⟨hz.1, hz.2, h'⟩
    · rw [Set.not_nonempty_iff_eq_empty] at he
      rw [he]; simp

variable {Λ : Type} [Field Λ] {X : SmallScheme₂}

theorem supp_cons [IsQuasiCompactSeparated X] [IsNoetherian X] (hF : StFam Λ) (F : Sh Λ X) (h : Cons F) :
    ∃ C : Set X, IsConstructible C ∧ ∀ y : GPt X, IsZero ((pb Λ y.x).obj F) ↔ y.pt ∉ C := by
  obtain ⟨U, hU, s, hs⟩ := hF.2 F h
  exact supp_gen F U s hs

theorem exists_constructible_support [IsQuasiCompactSeparated X] [IsNoetherian X] (hF : StFam Λ) (K : D Λ X) (hK : IsConstructibleComplex K) :
    ∃ C : Set X, IsConstructible C ∧ ∀ y : GPt X, IsZero ((derivedEtalePullback Λ y.x).obj K) ↔ y.pt ∉ C := by
  obtain ⟨⟨a, b, ha, hb⟩, hc⟩ := hK
  choose C hC hC' using fun n => supp_cons hF (hs K n) (hc n)
  refine ⟨⋃ n ∈ Set.Icc a b, C n, ?_, fun y => ?_⟩
  · exact IsConstructible.biUnion (Set.toFinite _) fun n _ => hC n
  · rw [isZero_map_iff_3a]
    simp only [Set.mem_iUnion, not_exists]
    constructor
    · intro h n hn
      exact (hC' n y).1 (h n)
    · intro h n
      by_cases hn : n ∈ Set.Icc a b
      · exact (hC' n y).2 (h n hn)
      · refine (pb Λ y.x).map_isZero ?_
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hn | hn
        · exact DerivedCategory.isZero_of_isGE K a n hn
        · exact DerivedCategory.isZero_of_isLE K b n hn
end ConstructibleSupport
open ConstructibleSupport
variable {Λ : Type} [Field Λ]

theorem spread_of (_hS : StSplit) (hF : StFam Λ) : StSpread Λ := by
  intro X _ _ K hK
  obtain ⟨C, hC, hy⟩ := exists_constructible_support hF K hK
  refine ⟨fun x hx => ?_, fun hv => ?_⟩
  · obtain ⟨W, o, xW, -, b⟩ := exists_open hC x.pt
    have hn := (hy x).1 hx
    exact ⟨⟨W, o⟩, xW, fun y hyW => (hy y).2 (b hn hyW)⟩
  · have hcl : ∀ p ∈ C, IsClosed ({p} : Set X) := fun p hp => by
      by_contra hn
      obtain ⟨y, rfl, -⟩ := exists_small p
      exact (hy y).1 (hv y hn) hp
    exact ⟨C, finite_of_closed hC hcl, hcl, fun y hyS => (hy y).2 hyS⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
section generic
variable {C : SmallScheme₂ → Type 1} [∀ X, Category.{1} (C X)]
structure PS (C : SmallScheme₂ → Type 1) [∀ X, Category.{1} (C X)] where
  P : ∀ {X Y : SmallScheme₂}, (X ⟶ Y) → (C Y ⥤ C X)
  cmp : ∀ {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z), f ≫ g = fg → (P g ⋙ P f ≅ P fg)
  identityIso : ∀ X : SmallScheme₂, P (𝟙 X) ≅ 𝟭 _
  o : ∀ X : SmallScheme₂, C X
  u : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y), (P f).obj (o Y) ≅ o X
structure TS (p : PS C) (T : ∀ X, C X ⥤ C X ⥤ C X) where
  β : ∀ {X : SmallScheme₂} (K L : C X), ((T X).obj K).obj L ⟶ ((T X).obj L).obj K
  β_nat : ∀ {X : SmallScheme₂} {K K' L L' : C X} (a : K ⟶ K') (b : L ⟶ L'),
    ((T X).map a).app L ≫ ((T X).obj K').map b ≫ β K' L' = β K L ≫ ((T X).map b).app K ≫ ((T X).obj L').map a
  β_β : ∀ {X : SmallScheme₂} (K L : C X), β K L ≫ β L K = 𝟙 _
  ρ : ∀ {X : SmallScheme₂} (K : C X), ((T X).obj K).obj (p.o X) ≅ K
  ρ_nat : ∀ {X : SmallScheme₂} {K K' : C X} (a : K ⟶ K'), ((T X).map a).app _ ≫ (ρ K').hom = (ρ K).hom ≫ a
  μ : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : C Y),
    (p.P f).obj (((T Y).obj K).obj L) ≅ ((T X).obj ((p.P f).obj K)).obj ((p.P f).obj L)
  μ_nat₁ : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) {K K' : C Y} (a : K ⟶ K') (L : C Y),
    (p.P f).map (((T Y).map a).app L) ≫ (μ f K' L).hom = (μ f K L).hom ≫ ((T X).map ((p.P f).map a)).app _
  μ_nat₂ : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : C Y) {L L' : C Y} (b : L ⟶ L'),
    (p.P f).map (((T Y).obj K).map b) ≫ (μ f K L').hom = (μ f K L).hom ≫ ((T X).obj _).map ((p.P f).map b)
  μ_β : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : C Y), (p.P f).map (β K L) ≫ (μ f L K).hom = (μ f K L).hom ≫ β _ _
  μ_ρ : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : C Y),
    (μ f K (p.o Y)).hom ≫ ((T X).obj _).map (p.u f).hom ≫ (ρ _).hom = (p.P f).map (ρ K).hom
  μ_cmp : ∀ {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K L : C Z),
    (p.cmp f g fg h).hom.app (((T Z).obj K).obj L) ≫ (μ fg K L).hom =
      (p.P f).map (μ g K L).hom ≫ (μ f _ _).hom ≫ ((T X).map ((p.cmp f g fg h).hom.app K)).app _ ≫
        ((T X).obj _).map ((p.cmp f g fg h).hom.app L)
  μ_id : ∀ {X : SmallScheme₂} (K L : C X), (μ (𝟙 X) K L).hom ≫ ((T X).map ((p.identityIso X).hom.app K)).app _ ≫
    ((T X).obj _).map ((p.identityIso X).hom.app L) = (p.identityIso X).hom.app (((T X).obj K).obj L)
variable {p : PS C} {T : ∀ X, C X ⥤ C X ⥤ C X}
structure TensorShiftSystem [∀ X, HasShift (C X) ℤ] (pc : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y), (p.P f).CommShift ℤ) (t : TS p T) where
  cs : ∀ {X : SmallScheme₂} (L : C X), ((T X).flip.obj L).CommShift ℤ
  cs_nat : ∀ {X : SmallScheme₂} {L L' : C X} (b : L ⟶ L'), letI := cs L; letI := cs L'; NatTrans.CommShift ((T X).flip.map b) ℤ
  cs_ρ : ∀ {X : SmallScheme₂} (K : C X) (n : ℤ), ((cs (p.o X)).commShiftIso n).hom.app K ≫ (t.ρ K).hom⟦n⟧' = (t.ρ (K⟦n⟧)).hom
  cs_μ : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : C Y) (n : ℤ),
    (p.P f).map (((cs L).commShiftIso n).hom.app K) ≫ ((pc f).commShiftIso n).hom.app _ ≫ (t.μ f K L).hom⟦n⟧' =
      (t.μ f (K⟦n⟧) L).hom ≫ ((T X).map (((pc f).commShiftIso n).hom.app K)).app _ ≫
        ((cs ((p.P f).obj L)).commShiftIso n).hom.app _
def CoUniv {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {L : A} {K : B} (η : K ⟶ F.obj L) : Prop :=
  ∀ N : A, Function.Bijective fun a : L ⟶ N => η ≫ F.map a
def EtaleProjectionFormula (t : TS p T) : Prop := ∀ {X Y : SmallScheme₂} (h : X ⟶ Y) [Etale h] {K : C X} {L : C Y} (η : K ⟶ (p.P h).obj L),
  CoUniv (p.P h) η → ∀ B : C Y, CoUniv (p.P h) (((T X).map η).app ((p.P h).obj B) ≫ (t.μ h L B).inv)
def FiniteProjectionFormula (t : TS p T) : Prop := ∀ {X Y : SmallScheme₂} (ν : X ⟶ Y) [IsFinite ν] {B' : C X} {B : C Y} (c : (p.P ν).obj B ⟶ B'),
  Univ (p.P ν) c → ∀ M : C Y, Univ (p.P ν) ((t.μ ν M B).hom ≫ ((T X).obj ((p.P ν).obj M)).map c)
structure Bil (Λ : Type) [CommRing Λ] [∀ X, Preadditive (C X)] [∀ X, Linear Λ (C X)] (T : ∀ X, C X ⥤ C X ⥤ C X) : Prop where
  a₀ : ∀ X, (T X).Additive
  a₁ : ∀ X L, ((T X).flip.obj L).Additive
  a₂ : ∀ X K, ((T X).obj K).Additive
  l₁ : ∀ X L, ((T X).flip.obj L).Linear Λ
  l₂ : ∀ X K, ((T X).obj K).Linear Λ
structure IsExactCocontinuousBifunctor (T : ∀ X, C X ⥤ C X ⥤ C X) : Prop where
  f₁ : ∀ X L, PreservesFiniteLimits ((T X).flip.obj L)
  f₂ : ∀ X K, PreservesFiniteLimits ((T X).obj K)
  c₁ : ∀ X L, PreservesColimitsOfSize.{0,0} ((T X).flip.obj L)
  c₂ : ∀ X K, PreservesColimitsOfSize.{0,0} ((T X).obj K)
end generic
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
variable (Λ : Type) [CommRing Λ]
abbrev Ch (X : SmallScheme₂) : Type 1 := CochainComplex (Sh Λ X) ℤ
abbrev cpb {X Y : SmallScheme₂} (f : X ⟶ Y) : Ch Λ Y ⥤ Ch Λ X := (pb Λ f).mapHomologicalComplex _
abbrev SheafDerivedLocalization (X : SmallScheme₂) : Ch Λ X ⥤ D Λ X := DerivedCategory.Q
abbrev psS : PS (fun X => Sh Λ X) where
  P f := pb Λ f
  cmp f g fg h := pbComp Λ f g fg h
  identityIso X := etalePullbackIdIso Λ X
  o X := one Λ X
  u f := (constantSheafPullbackIso Λ f).app _
abbrev psC : PS (fun X => Ch Λ X) where
  P f := cpb Λ f
  cmp f g fg h := Functor.mapHomologicalComplexCompIso (pbComp Λ f g fg h) _
  identityIso X := NatIso.mapHomologicalComplex (etalePullbackIdIso Λ X) _ ≪≫ Functor.mapHomologicalComplexIdIso _ _
  o X := (CochainComplex.singleFunctor (Sh Λ X) 0).obj (one Λ X)
  u f := ((pb Λ f).mapCochainComplexSingleFunctor 0).app _ ≪≫ (CochainComplex.singleFunctor _ 0).mapIso ((constantSheafPullbackIso Λ f).app _)
abbrev psD : PS (fun X => D Λ X) where
  P f := derivedEtalePullback Λ f
  cmp f g fg h := derivedPullbackCompIso Λ f g fg h
  identityIso X := derivedPullbackIdIso Λ X
  o X := done Λ X
  u f := uIso Λ f
variable {Λ}
structure BilinearSheafBifunctors (Λ : Type) [CommRing Λ] where
  T : ∀ X, Sh Λ X ⥤ Sh Λ X ⥤ Sh Λ X
  bil : Bil Λ T
instance (s : BilinearSheafBifunctors Λ) (X : SmallScheme₂) : (s.T X).Additive := s.bil.a₀ X
instance (s : BilinearSheafBifunctors Λ) (X : SmallScheme₂) (K) : ((s.T X).obj K).Additive := s.bil.a₂ X K
class HasTC (s : BilinearSheafBifunctors Λ) : Prop where
  h : ∀ X (K L : Ch Λ X), HomologicalComplex.HasMapBifunctor K L (s.T X) (ComplexShape.up ℤ)
attribute [instance] HasTC.h
abbrev BilinearSheafBifunctors.BilinearTotalComplex (s : BilinearSheafBifunctors Λ) [HasTC s] (X : SmallScheme₂) : Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X := (s.T X).map₂CochainComplex
def MuSpec (s : BilinearSheafBifunctors Λ) [HasTC s] (t : TS (psS Λ) s.T) (c : TS (psC Λ) s.BilinearTotalComplex) : Prop :=
  ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Ch Λ Y) (a b n : ℤ) (h : a + b = n),
    (pb Λ f).map (CochainComplex.ιMapBifunctor K L (s.T Y) a b n h) ≫ (c.μ f K L).hom.f n =
      (t.μ f (K.X a) (L.X b)).hom ≫ CochainComplex.ιMapBifunctor ((cpb Λ f).obj K) ((cpb Λ f).obj L) (s.T X) a b n h
structure ComplexBifunctorProperties (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) : Prop where
  bil : Bil Λ T
  exa : IsExactCocontinuousBifunctor T
  hty : ∀ X {K K' : Ch Λ X} (f g : K ⟶ K') (L : Ch Λ X), Nonempty (Homotopy f g) →
    Nonempty (Homotopy (((T X).map f).app L) (((T X).map g).app L))
  le : ∀ X (K L : Ch Λ X) (a b : ℤ), K.IsStrictlyLE a → L.IsStrictlyLE b → (((T X).obj K).obj L).IsStrictlyLE (a + b)
  ge : ∀ X (K L : Ch Λ X) (a b : ℤ), K.IsStrictlyGE a → L.IsStrictlyGE b → (((T X).obj K).obj L).IsStrictlyGE (a + b)
def PreservesQuasiIsoEachVariable (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) : Prop :=
  (∀ X {K K' : Ch Λ X} (f : K ⟶ K') (L : Ch Λ X), QuasiIso f → QuasiIso (((T X).map f).app L)) ∧
  ∀ X (K : Ch Λ X) {L L' : Ch Λ X} (g : L ⟶ L'), QuasiIso g → QuasiIso (((T X).obj K).map g)
structure DerivedBifunctorLift (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) where
  E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X
  θ : ∀ {X : SmallScheme₂} (K L : Ch Λ X), ((E X).obj ((SheafDerivedLocalization Λ X).obj K)).obj ((SheafDerivedLocalization Λ X).obj L) ≅ (SheafDerivedLocalization Λ X).obj (((T X).obj K).obj L)
  θ₁ : ∀ {X : SmallScheme₂} {K K' : Ch Λ X} (a : K ⟶ K') (L : Ch Λ X),
    ((E X).map ((SheafDerivedLocalization Λ X).map a)).app _ ≫ (θ K' L).hom = (θ K L).hom ≫ (SheafDerivedLocalization Λ X).map (((T X).map a).app L)
  θ₂ : ∀ {X : SmallScheme₂} (K : Ch Λ X) {L L' : Ch Λ X} (b : L ⟶ L'),
    ((E X).obj _).map ((SheafDerivedLocalization Λ X).map b) ≫ (θ K L').hom = (θ K L).hom ≫ (SheafDerivedLocalization Λ X).map (((T X).obj K).map b)
def MuD {T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X} (c : TS (psC Λ) T) (e : DerivedBifunctorLift T) (d : TS (psD Λ) e.E) : Prop :=
  ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Ch Λ Y),
    (d.μ f ((SheafDerivedLocalization Λ Y).obj K) ((SheafDerivedLocalization Λ Y).obj L)).hom ≫
      ((e.E X).map ((pb Λ f).mapDerivedCategoryFactors.hom.app K)).app _ ≫
      ((e.E X).obj _).map ((pb Λ f).mapDerivedCategoryFactors.hom.app L) ≫ (e.θ ((cpb Λ f).obj K) ((cpb Λ f).obj L)).hom =
    (derivedEtalePullback Λ f).map (e.θ K L).hom ≫ (pb Λ f).mapDerivedCategoryFactors.hom.app _ ≫ (SheafDerivedLocalization Λ X).map (c.μ f K L).hom
abbrev pcC : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y), ((psC Λ).P f).CommShift ℤ := fun f => inferInstanceAs ((cpb Λ f).CommShift ℤ)
abbrev pcD : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y), ((psD Λ).P f).CommShift ℤ := fun f => inferInstanceAs ((derivedEtalePullback Λ f).CommShift ℤ)
structure DualsAndAmplitudes (E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X) : Prop where
  le : ∀ X (K L : D Λ X) (a b : ℤ), K.IsLE a → L.IsLE b → (((E X).obj K).obj L).IsLE (a + b)
  ge : ∀ X (K L : D Λ X) (a b : ℤ), K.IsGE a → L.IsGE b → (((E X).obj K).obj L).IsGE (a + b)
  ex : ∀ X (ω B : D Λ X), Bdd ω → ∃ (F : D Λ X) (π : ((E X).flip.obj B).obj F ⟶ ω), Univ ((E X).flip.obj B) π
  tri : ∀ X (ω : D Λ X), Bdd ω → ∀ (R : Pretriangulated.Triangle (D Λ X)), R ∈ Pretriangulated.distinguishedTriangles →
    ∀ (F₁ F₂ F₃ : D Λ X) (π₁ : ((E X).flip.obj R.obj₁).obj F₁ ⟶ ω) (π₂ : ((E X).flip.obj R.obj₂).obj F₂ ⟶ ω)
      (π₃ : ((E X).flip.obj R.obj₃).obj F₃ ⟶ ω), Univ ((E X).flip.obj _) π₁ → Univ ((E X).flip.obj _) π₂ →
      Univ ((E X).flip.obj _) π₃ → ∃ (a : F₃ ⟶ F₂) (b : F₂ ⟶ F₁) (c : F₁ ⟶ F₃⟦(1 : ℤ)⟧),
        Pretriangulated.Triangle.mk a b c ∈ Pretriangulated.distinguishedTriangles ∧
        ((E X).map a).app _ ≫ π₂ = ((E X).obj F₃).map R.mor₂ ≫ π₃ ∧ ((E X).map b).app _ ≫ π₁ = ((E X).obj F₂).map R.mor₁ ≫ π₂
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FiniteEtaleCoverSections
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem sec_ext (F : Sh Λ X) {U : X.Etale} {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U)
    (x y : F.obj.obj (op U)) (h : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → F.obj.map f.op x = F.obj.map f.op y) : x = y :=
  (isSheaf_forget_etaleSheaf F S hS).isSeparatedFor.ext fun _ f hf => h f hf

theorem exists_fin (U : X.Etale) [CompactSpace U.left] {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U) :
    ∃ (ι : Type) (_ : Finite ι) (V : ι → X.Etale) (c : ∀ i, V i ⟶ U), (∀ i, IsAffine (V i).left) ∧ (∀ i, S (c i)) ∧
      ∀ x : U.left, ∃ i, x ∈ Set.range (c i).left := by
  obtain ⟨ι, T, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  have h1 : ∀ x : U.left, ∃ (V : X.Etale) (c : V ⟶ U), IsAffine V.left ∧ (Sieve.ofArrows T g) c ∧ x ∈ Set.range c.left := by
    intro x
    have hx : x ∈ ⋃ i, Set.range (g i).left := by rw [hS]; trivial
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, y, rfl⟩ := hx
    obtain ⟨R, f, hf, ⟨z, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
    refine ⟨Scheme.Etale.mk (f ≫ eh (T i)), (etaleHomMk f rfl) ≫ g i, inferInstanceAs (IsAffine (Spec R)),
      Sieve.downward_closed _ (Sieve.ofArrows_mk T g i) _, z, rfl⟩
  choose V c hV hc hx using h1
  have ho : ∀ x, IsOpen (Set.range (c x).left) := fun x => (c x).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (c x).left) ho
    fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨t, inferInstance, fun x => V x, fun x => c x, fun x => hV x, fun x => hc x, fun x => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
  obtain ⟨hit, hi⟩ := Set.mem_iUnion.1 hi
  exact ⟨⟨i, hit⟩, hi⟩

variable {ι : Type} [Finite ι] (U : ι → X.Etale)

def etaleSigma : X.Etale :=
  haveI : IsZariskiLocalAtSource (@Etale.{0}) := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0})
  haveI : Etale (Sigma.desc fun i => eh (U i)) := IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{0}) fun _ => inferInstance
  Scheme.Etale.mk (Sigma.desc fun i => eh (U i))
def etaleSigmaIncl (i : ι) : U i ⟶ etaleSigma U := etaleHomMk (Sigma.ι (fun i => (U i).left) i) (Sigma.ι_desc _ _)

omit [Finite ι] in
lemma sig_cov (x : (etaleSigma U).left) : ∃ i, x ∈ Set.range (etaleSigmaIncl U i).left := by
  obtain ⟨i, y, rfl⟩ := (sigmaOpenCover (fun i => (U i).left)).exists_eq x
  exact ⟨i, y, rfl⟩

instance [∀ i, CompactSpace (U i).left] : CompactSpace (etaleSigma U).left := by
  constructor
  have : (Set.univ : Set (etaleSigma U).left) = ⋃ i, Set.range (etaleSigmaIncl U i).left := by
    ext x; simpa using sig_cov U x
  rw [this]
  exact isCompact_iUnion fun i => isCompact_range (etaleSigmaIncl U i).left.continuous

instance [∀ i, IsAffine (U i).left] : IsAffine (etaleSigma U).left :=
  inferInstanceAs (IsAffine (∐ fun i => (U i).left))

omit [Finite ι] in
lemma sig_mem : Sieve.ofArrows U (etaleSigmaIncl U) ∈ X.smallEtaleTopology (etaleSigma U) := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext x; simpa using sig_cov U x

theorem sig_glue (F : Sh Λ X) (s : ∀ i, F.obj.obj (op (U i))) :
    ∃ t : F.obj.obj (op (etaleSigma U)), ∀ i, F.obj.map (etaleSigmaIncl U i).op t = s i := by
  have h := (isSheaf_forget_etaleSheaf F _ (sig_mem U))
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at h
  have h2 := (Presieve.isSheafFor_arrows_iff (F.obj ⋙ forget (ModuleCat.{0} Λ)) (etaleSigmaIncl U)).1 h s ?_
  · obtain ⟨t, ht, -⟩ := h2
    exact ⟨t, ht⟩
  · intro i j Z gi gj e
    by_cases hij : i = j
    · subst hij
      have : gi = gj := e_ext ((cancel_mono (Sigma.ι (fun i => (U i).left) i)).1 (congrArg (fun a => a.left) e))
      rw [this]
    · have hZ : IsEmpty Z.left := isEmpty_of_commSq_sigmaι_of_ne (g := fun i => (U i).left) ⟨congrArg (fun a => a.left) e⟩ hij
      exact (ModuleCat.subsingleton_of_isZero (isZero_sec_empty3c F Z hZ)).elim _ _

omit [Finite ι] in
lemma nat_app {F G : Sh Λ X} (a : F ⟶ G) {U V : X.Etale} (f : V ⟶ U) (t : F.obj.obj (op U)) :
    a.hom.app (op V) (F.obj.map f.op t) = G.obj.map f.op (a.hom.app (op U) t) :=
  by simpa only [ModuleCat.comp_apply] using ConcreteCategory.congr_hom (a.hom.naturality f.op) t

omit [Finite ι] in
lemma ext_cov (F : Sh Λ X) {W : X.Etale} {V : ι → X.Etale} (c : ∀ i, V i ⟶ W)
    (hc : ∀ x : W.left, ∃ i, x ∈ Set.range (c i).left) {x y : F.obj.obj (op W)}
    (h : ∀ i, F.obj.map (c i).op x = F.obj.map (c i).op y) : x = y := by
  have hm : Sieve.ofArrows V c ∈ X.smallEtaleTopology W := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext p; simpa using hc p
  refine sec_ext F hm x y ?_
  rintro Z f ⟨_, g, _, ⟨i⟩, rfl⟩
  have e := congrArg (F.obj.map g.op) (h i)
  simpa only [op_comp, Functor.map_comp, ModuleCat.comp_apply] using e

theorem cons_of_fam (F : Sh Λ X) (hU : ∀ i, CompactSpace (U i).left) (s : ∀ i, F.obj.obj (op (U i)))
    (h : ∀ (G : Sh Λ X) (a : F ⟶ G), (∀ i, a.hom.app (op (U i)) (s i) = 0) → a = 0) : Cons F := by
  obtain ⟨t, ht⟩ := sig_glue U F s
  refine ⟨etaleSigma U, inferInstance, t, fun G a ha => h G a fun i => ?_⟩
  rw [← ht i, nat_app, ha, map_zero]

theorem affine_of_cons (F : Sh Λ X) (hF : Cons F) : ∃ (U : X.Etale) (_ : IsAffine U.left) (s : F.obj.obj (op U)),
    ∀ (G : Sh Λ X) (a : F ⟶ G), a.hom.app (op U) s = 0 → a = 0 := by
  obtain ⟨U, hU, s, hs⟩ := hF
  obtain ⟨ι, _, V, c, hV, -, hc⟩ := exists_fin U (X.smallEtaleTopology.top_mem U)
  obtain ⟨t, ht⟩ := sig_glue V F fun i => F.obj.map (c i).op s
  refine ⟨etaleSigma V, inferInstance, t, fun G a ha => hs G a (ext_cov G c hc fun i => ?_)⟩
  rw [← nat_app, ← ht i, nat_app, ha, map_zero, map_zero]

theorem lift_epi {F G : Sh Λ X} (a : F ⟶ G) [Epi a] (W : X.Etale) [CompactSpace W.left] (y : G.obj.obj (op W)) :
    ∃ (ι : Type) (_ : Finite ι) (V : ι → X.Etale) (c : ∀ i, V i ⟶ W) (x : ∀ i, F.obj.obj (op (V i))),
      (∀ i, IsAffine (V i).left) ∧ (∀ p : W.left, ∃ i, p ∈ Set.range (c i).left) ∧
      ∀ i, a.hom.app (op (V i)) (x i) = G.obj.map (c i).op y := by
  have h : Sheaf.IsLocallySurjective a := (Sheaf.isLocallySurjective_iff_epi' (φ := a)).2 inferInstance
  have h2 := Presheaf.imageSieve_mem X.smallEtaleTopology a.hom y
  obtain ⟨ι, _, V, c, hV, hS, hc⟩ := exists_fin W h2
  choose x hx using hS
  exact ⟨ι, inferInstance, V, c, x, hV, hc, hx⟩

theorem cons_quot {F G : Sh Λ X} (a : F ⟶ G) [Epi a] (hF : Cons F) : Cons G := by
  obtain ⟨U, hU, s, hs⟩ := hF
  refine ⟨U, hU, a.hom.app (op U) s, fun H b hb => ?_⟩
  have : a ≫ b = 0 := hs H _ hb
  exact (cancel_epi a).1 (this.trans comp_zero.symm)

theorem cons_ext (S : ShortComplex (Sh Λ X)) (hS : S.Exact) (h1 : Cons S.X₁) (h3 : Cons S.X₃) (hg : Epi S.g) : Cons S.X₂ := by
  obtain ⟨U, hU, s, hs⟩ := h1
  obtain ⟨W, hW, y, hy⟩ := h3
  obtain ⟨ι, _, V, c, x, hV, hc, hx⟩ := lift_epi S.g W y
  have hVc : ∀ i, CompactSpace (V i).left := fun i => inferInstance
  let T : Option ι → X.Etale := fun o => o.elim U V
  refine cons_of_fam T (F := S.X₂) (fun o => ?_) (fun o => match o with | none => S.f.hom.app (op U) s | some i => x i) ?_
  · cases o <;> first | exact hU | exact hVc _
  intro G a ha
  have h0 : S.f ≫ a = 0 := hs G _ (ha none)
  obtain ⟨b, rfl⟩ : ∃ b, a = S.g ≫ b := ⟨hS.desc a h0, (hS.g_desc a h0).symm⟩
  have : b = 0 := hy G b (ext_cov G c hc fun i => ?_)
  · rw [this, comp_zero]
  · have := ha (some i)
    rw [map_zero, ← nat_app, ← hx i]
    exact this
end FiniteEtaleCoverSections
end EtaleDuality
end
end
