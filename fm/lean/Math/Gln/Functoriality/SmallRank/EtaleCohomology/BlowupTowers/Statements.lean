import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
abbrev pullbackSectionTuple {T S : SmallScheme₂} (p : T ⟶ S) {r : ℕ} (f : Fin r → Γ(S, ⊤)) : Fin r → Γ(T, ⊤) := fun i => fn p (f i)
abbrev globalSectionFamily {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A) : Fin r → Γ(Sp A, ⊤) := fun i => gf (f i)
def IsoOver {S S' : SmallScheme₂} (g : S' ⟶ S) (U : Set S) : Prop := ∀ W : S.Opens, (W : Set S) = U → IsIso (g ∣_ W)
def LocInt (M : ℕ) {T : SmallScheme₂} {r q : ℕ} (f : Fin r → Γ(T, ⊤)) (h : Fin q → Γ(T, ⊤)) : Prop :=
  ∀ x : T, ∃ (V : SmallScheme₂) (a : V ⟶ T) (_ : IsOpenImmersion a), x ∈ Set.range a ∧
    ∀ e, IsIntegralOverIdealPow (Ideal.span (Set.range (pullbackSectionTuple a f))) M (fn a (h e))
def LocMem {T : SmallScheme₂} {r q : ℕ} (f : Fin r → Γ(T, ⊤)) (h : Fin q → Γ(T, ⊤)) : Prop :=
  ∀ x : T, ∃ (V : SmallScheme₂) (a : V ⟶ T) (_ : IsOpenImmersion a), x ∈ Set.range a ∧
    ∀ e, fn a (h e) ∈ Ideal.span (Set.range (pullbackSectionTuple a f))
structure StInt : Prop where
  map : ∀ {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (I : Ideal R) (I' : Ideal R') (M : ℕ) (a : R),
    I.map ψ ≤ I' → IsIntegralOverIdealPow I M a → IsIntegralOverIdealPow I' M (ψ a)
  anti : ∀ {R : Type} [CommRing R] (I : Ideal R) (M M' : ℕ) (a : R), M' ≤ M → IsIntegralOverIdealPow I M a → IsIntegralOverIdealPow I M' a
  span : ∀ {R : Type} [CommRing R] (I : Ideal R) (M : ℕ) (s : Set R), (∀ a ∈ s, IsIntegralOverIdealPow I M a) → ∀ a ∈ Ideal.span s, IsIntegralOverIdealPow I M a
  rad : ∀ {R : Type} [CommRing R] (I : Ideal R) (M : ℕ) (a : R), 0 < M → IsIntegralOverIdealPow I M a → a ∈ I.radical
  iter : ∀ {R : Type} [CommRing R] (I : Ideal R) (φ : R →+* R), (∀ a ∈ I, IsIntegralOverIdealPow I 2 (φ a)) →
    ∀ (m : ℕ), ∀ a ∈ I, IsIntegralOverIdealPow I (2 ^ m) ((φ ^ m) a)
  div : ∀ {R : Type} [CommRing R] (s : R) (M : ℕ) (a : R) (w : Localization.Away s), IsIntegralOverIdealPow (Ideal.span {s}) M a →
    w * algebraMap R _ s ^ M = algebraMap R _ a → IsIntegral R w
structure BlowupTowerProperties : Prop where
  ex : ∀ {S : SmallScheme₂} {r q : ℕ} (n : ℕ) (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)),
    ∃ (W : SmallScheme₂) (p : W ⟶ S) (C : Ch W r q n), C.IsUniversalBlowup p f h
  map : ∀ {S W T : SmallScheme₂} {r q n m : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S} {p' : T ⟶ S}
    (C : Ch W r q n) (C' : Ch T r q m), n ≤ m → C.IsUniversalBlowup p f h → C'.Sol p' f h → ∃ t : T ⟶ W, t ≫ p = p' ∧ C'.Tr C p' f t
  bc : ∀ {S S' W W' : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S} {p' : W' ⟶ S'}
    {g' : W' ⟶ W} {g : S' ⟶ S} (C : Ch W r q n), IsPullback g' p' p g → C.IsUniversalBlowup p f h →
    ∃ C' : Ch W' r q n, C'.IsUniversalBlowup p' (pullbackSectionTuple g f) (pullbackSectionTuple g h)
  chart : ∀ {S W : SmallScheme₂} {r q n : ℕ} {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)} {p : W ⟶ S} (C : Ch W r q n),
    C.IsUniversalBlowup p f h → (∀ i, IsAffineHom (C.j i ≫ p)) ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧ IsSeparated p ∧
    IsoOver p (Zer f)ᶜ
structure StWp : Prop where
  proj : ∀ {R : Type} [CommRing R] {W : SmallScheme₂} {r : ℕ} {f : Fin r → Γ(Sp R, ⊤)} {h : Fin 0 → Γ(Sp R, ⊤)} {p : W ⟶ Sp R}
    (C : Ch W r 0 0), C.IsUniversalBlowup p f h → IsProj p ∧ IsProper p
  cpt : ∀ {κ : Type} [Field κ] {S W : SmallScheme₂} [IsAffine S] (a : S ⟶ Sp κ) [LocallyOfFiniteType a] {r : ℕ}
    {f : Fin r → Γ(S, ⊤)} {h : Fin 0 → Γ(S, ⊤)} {p : W ⟶ S} (C : Ch W r 0 0), C.IsUniversalBlowup p f h →
    ∃ (X : SmallScheme₂) (b : X ⟶ Sp κ) (j : W ⟶ X), IsProj b ∧ IsOpenImmersion j ∧ j ≫ b = p ≫ a
variable (Λ : Type) [Field Λ] (l : ℕ)
def StMod : Prop := ∀ ⦃R : Type⦄ [CommRing R], IsUnit (l : R) → ∀ ⦃r q M : ℕ⦄ (f : Fin r → Γ(Sp R, ⊤)) (h : Fin q → Γ(Sp R, ⊤))
  ⦃W : SmallScheme₂⦄ (π : W ⟶ Sp R) (C : Ch W r q M), C.IsUniversalBlowup π f h → ∀ ⦃T₀ : SmallScheme₂⦄ [IsQuasiCompactSeparated T₀] (p : T₀ ⟶ Sp R),
  LocInt M (pullbackSectionTuple p f) (pullbackSectionTuple p h) →
  ∃ (T : SmallScheme₂) (t : T ⟶ T₀) (b : T ⟶ W), UniversalPushforwardBaseChange Λ t ∧ IsoOver t (Zer (pullbackSectionTuple p f))ᶜ ∧ b ≫ π = t ≫ p
structure MixedExtensionArrowCalculus : Prop where
  ex : ∀ {S : SmallScheme₂} (P N : Set S), IsClosed P → IsClosed N → Nonempty (MixedExtension Λ S P N)
  arr : ∀ {S S' : SmallScheme₂} {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S),
    IsClosed N → P' = g ⁻¹' P → N' = g ⁻¹' N → ∃! α, x'.IsCanonicalArrow₂ x g α
  comp : ∀ {S S' S'' : SmallScheme₂} {P N : Set S} {P' N' : Set S'} {P'' N'' : Set S''} (x'' : MixedExtension Λ S'' P'' N'') (x' : MixedExtension Λ S' P' N')
    (x : MixedExtension Λ S P N) {f : S'' ⟶ S'} {g : S' ⟶ S} {fg : S'' ⟶ S} (h : f ≫ g = fg) (α β), x''.IsCanonicalArrow₂ x' f α → x'.IsCanonicalArrow₂ x g β →
    x''.IsCanonicalArrow₂ x fg (α.comp β fg 0)
  ge : ∀ {S : SmallScheme₂} {P N : Set S} (x : MixedExtension Λ S P N), x.J.IsGE 0 ∧ x.J.IsLE 0 ∧ x.M.IsGE 0 ∧ x.A.IsGE 0
  cart : ∀ {S S' : SmallScheme₂} {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S) (α),
    IsClosed N → P' = g ⁻¹' P → N' = g ⁻¹' N → x'.IsCanonicalArrow₂ x g α → BCAlong Λ x.k g → α.IsCartesianOfDegree
  qs : ∀ {S : SmallScheme₂} [IsQuasiCompactSeparated S] {r : ℕ} (f : Fin r → Γ(S, ⊤)) {N : Set S} (x : MixedExtension Λ S (Zer f) N), IsQuasiCompactSeparated x.V
  zer : ∀ {S S' : SmallScheme₂} (g : S' ⟶ S) {r : ℕ} (f : Fin r → Γ(S, ⊤)), Zer (pullbackSectionTuple g f) = g ⁻¹' Zer f ∧ IsClosed (Zer f)
  commonZeros_spec : ∀ {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A), Zer (globalSectionFamily f) = PrimeSpectrum.zeroLocus (Set.range f)
def StPush : Prop := ∀ ⦃S S' : SmallScheme₂⦄ [IsQuasiCompactSeparated S] ⦃P N : Set S⦄ ⦃P' N' : Set S'⦄ (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) [IsQuasiCompactSeparated x.V]
  (g : S' ⟶ S) (α), IsClosed N → P' = g ⁻¹' P → N' = g ⁻¹' N → x'.IsCanonicalArrow₂ x g α → UniversalPushforwardBaseChange Λ g → IsoOver g (P ∪ N)ᶜ → α.IsPush
def StInj : Prop := (∀ ⦃S S' : SmallScheme₂⦄ ⦃P N : Set S⦄ ⦃P' N' : Set S'⦄ (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N)
  (g : S' ⟶ S) (α) (U : Set S), IsClosed N → P' = g ⁻¹' P → N' = g ⁻¹' N → x'.IsCanonicalArrow₂ x g α → IsOpen U → (P ∪ N)ᶜ ⊆ U →
  EtP l g U → ∀ ⦃B : SmallScheme₂⦄ (p : S ⟶ B) (L : D Λ B) (m : ℤ) (c : DerivedArrowOver p m x.A L), α.comp c (g ≫ p) m = 0 → c = 0) ∧
  ∀ ⦃S S' T T' : SmallScheme₂⦄ ⦃g : S' ⟶ S⦄ ⦃g' : T' ⟶ T⦄ ⦃a' : T' ⟶ S'⦄ ⦃a : T ⟶ S⦄ (U : Set S), IsPullback a' g' g a → IsOpen U →
    EtP l g U → EtP l g' (a ⁻¹' U)
def MixedExtensionConstructible : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃S : SmallScheme₂⦄ [IsQuasiCompactSeparated S] (a : S ⟶ Sp κ)
  [LocallyOfFiniteType a] ⦃P N : Set S⦄ (x : MixedExtension Λ S P N), IsClosed N → IsConstructibleComplex x.J ∧ IsConstructibleComplex x.M ∧ IsConstructibleComplex x.A
def StK1 : Prop := ∀ (B : Type) [CommRing B] [HenselianLocalRing B] (s : B) (J : Ideal B), s ∈ IsLocalRing.maximalIdeal B →
  J ≤ Ideal.span {s} * J → ∀ K : D Λ (Sp (Localization.Away s)), Bdd K →
  VanOn K (PrimeSpectrum.zeroLocus (J.map (algebraMap B (Localization.Away s)))) → ∀ n, Subsingleton (EtaleHypercohomology K n)
def StNil : Prop := ∀ (c : ℕ) (S : ℕ → SmallScheme₂) (t : ∀ i, S (i + 1) ⟶ S i) (K : ∀ i, D Λ (S i)) (α : ∀ i, DerivedArrowOver (t i) 0 (K (i + 1)) (K i))
  (u : ∀ i, S i ⟶ S 0) (β : ∀ i, DerivedArrowOver (u i) 0 (K i) (K 0)) (hu : ∀ i, t i ≫ u i = u (i + 1)),
  (K 0).IsLE c → (∀ i, (K i).IsGE 0 ∧ IsZeroOnStalkCohomology (α i) ∧ β (i + 1) = (α i).comp (β i) (u (i + 1)) 0 (hu i)) → β (c + 1) = 0
def StTow : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] ⦃P N : Set X⦄ (x : MixedExtension Λ X P N) [IsQuasiCompactSeparated x.V], IsClosed N → IsConstructibleComplex x.A →
  ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over X) (c : Cone F), IsLimit c → (∀ i, IsQuasiCompactSeparated (F.obj i).left) →
  (∀ ⦃i j⦄ (a : i ⟶ j), IsAffineHom (F.map a).left) → ∀ y : MixedExtension Λ c.pt.left (c.pt.hom ⁻¹' P) (c.pt.hom ⁻¹' N), IsZero y.A →
  ∃ i, ∀ (x' : MixedExtension Λ (F.obj i).left ((F.obj i).hom ⁻¹' P) ((F.obj i).hom ⁻¹' N)) (α), x'.IsCanonicalArrow₂ x (F.obj i).hom α → IsZeroOnStalkCohomology α
def AffineTowerStalkVanishing : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃S : SmallScheme₂⦄ [IsAffine S] (a : S ⟶ Sp κ)
  [LocallyOfFiniteType a] ⦃r q : ℕ⦄ (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) ⦃n : ℕ⦄ ⦃W : SmallScheme₂⦄ (p : W ⟶ S) (C : Ch W r q n),
  C.IsUniversalBlowup p f h → ∀ x : MixedExtension Λ W (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h)), ∃ m, n ≤ m ∧ ∀ ⦃W' : SmallScheme₂⦄ (p' : W' ⟶ S) (C' : Ch W' r q m)
  (t : W' ⟶ W), C'.IsUniversalBlowup p' f h → t ≫ p = p' → C'.Tr C p' f t → ∀ (x' : MixedExtension Λ W' (Zer (pullbackSectionTuple p' f)) (Zer (pullbackSectionTuple p' h))) (α),
  x'.IsCanonicalArrow₂ x t α → IsZeroOnStalkCohomology α
def Die {S : SmallScheme₂} {r q : ℕ} (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) : Prop :=
  ∃ (M : ℕ) (W : SmallScheme₂) (p : W ⟶ S) (C : Ch W r q M), C.IsUniversalBlowup p f h ∧
    ∀ (x' : MixedExtension Λ W (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h))) (x : MixedExtension Λ S (Zer f) (Zer h)) (α), x'.IsCanonicalArrow₂ x p α → α = 0
def StK2 : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃S : SmallScheme₂⦄ [IsAffine S] (a : S ⟶ Sp κ)
  [LocallyOfFiniteType a] ⦃r q : ℕ⦄ (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)), Die Λ f h
def Kill {S : SmallScheme₂} {r q : ℕ} (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) : Prop :=
  ∃ M : ℕ, ∀ ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (p : T ⟶ S), LocInt M (pullbackSectionTuple p f) (pullbackSectionTuple p h) →
    ∀ (x' : MixedExtension Λ T (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h))) (x : MixedExtension Λ S (Zer f) (Zer h)) (α), x'.IsCanonicalArrow₂ x p α → α = 0
def StKill : Prop := ∀ ⦃S : SmallScheme₂⦄ [IsQuasiCompactSeparated S] ⦃r q : ℕ⦄ (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)), Die Λ f h →
  ∀ ⦃R : Type⦄ [CommRing R], IsUnit (l : R) → ∀ s : Sp R ⟶ S, IsProEt s → Kill Λ (pullbackSectionTuple s f) (pullbackSectionTuple s h)
structure IsContractingEndomorphism {R : Type} [CommRing R] {r : ℕ} (f : Fin r → R) (h : Fin 1 → R) (φ : R →+* R) : Prop where
  int : ∀ k, IsIntegralOverIdealPow (Ideal.span (Set.range f)) 2 (φ (f k))
  rad : ∀ k, f k ∈ ((Ideal.span (Set.range f)).map φ).radical
  ass : Associated (φ (h 0)) (h 0)
  et : EtP l (specMapOfRingHom₂ φ) (PrimeSpectrum.zeroLocus (Set.range f))ᶜ
def StK4 : Prop := ∀ ⦃R : Type⦄ [CommRing R] ⦃r : ℕ⦄ (f : Fin r → R) (h : Fin 1 → R) (φ : R →+* R), IsContractingEndomorphism l f h φ →
  Kill Λ (globalSectionFamily h) (globalSectionFamily f) → ∀ ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (p : T ⟶ Sp R), LocMem (pullbackSectionTuple p (globalSectionFamily h)) (pullbackSectionTuple p (globalSectionFamily f)) →
  ∀ (x' : MixedExtension Λ T (Zer (pullbackSectionTuple p (globalSectionFamily h))) (Zer (pullbackSectionTuple p (globalSectionFamily f)))) (x : MixedExtension Λ (Sp R) (Zer (globalSectionFamily h)) (Zer (globalSectionFamily f))) (α),
  x'.IsCanonicalArrow₂ x p α → ∀ a : ℤ, Finite (EtaleHypercohomology x.A a) → ∀ c : EtaleHypercohomology x.A a, α.act c a = 0
def StK5 : Prop := ∀ ⦃R : Type⦄ [CommRing R] ⦃r : ℕ⦄ (f : Fin r → R) (h : Fin 1 → R) (φ : R →+* R), IsContractingEndomorphism l f h φ →
  Kill Λ (globalSectionFamily f) (globalSectionFamily h) → ∀ ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (p : T ⟶ Sp R), LocMem (pullbackSectionTuple p (globalSectionFamily f)) (pullbackSectionTuple p (globalSectionFamily h)) →
  ∀ (x' : MixedExtension Λ T (Zer (pullbackSectionTuple p (globalSectionFamily f))) (Zer (pullbackSectionTuple p (globalSectionFamily h)))) (x : MixedExtension Λ (Sp R) (Zer (globalSectionFamily f)) (Zer (globalSectionFamily h))) (α),
  x'.IsCanonicalArrow₂ x p α → α = 0
def ProEtaleExcision : Prop := ∀ ⦃S S' F : SmallScheme₂⦄ [IsQuasiCompactSeparated S] [IsNoetherian S] (g : S' ⟶ S) (i : F ⟶ S) [IsClosedImmersion i] (i' : F ⟶ S'),
  IsProEt g → i' ≫ g = i → ∀ (K L : D Λ S), Bdd K → IsConstructibleComplex L → VanOn L (Set.range i)ᶜ → ∀ (m : ℤ) (c : DerivedArrowOver (𝟙 S) m K L),
  (DerivedArrowOver.cartesianArrow g K).comp c g m = 0 → c = 0
def DualizingOpenBiduality : Prop := ∀ (T : DerivedTensorData Λ) ⦃X U : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (z : DualizingObject T X) (j : U ⟶ X) [IsOpenImmersion j]
  ⦃ω : D Λ U⦄ (w : DerivedArrowOver j 0 ω z.ω), w.IsCartesianOfDegree → T.Bid ω
def MixedExtensionDualShift : Prop := ∀ (T : DerivedTensorData Λ) (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X X' : SmallScheme₂⦄ (b : X ⟶ Sp κ), IsProj b →
  ∀ (z : DualizingObject T X) (j : X' ⟶ X) [IsOpenImmersion j] ⦃ω : D Λ X'⦄ (w : DerivedArrowOver j 0 ω z.ω), w.IsCartesianOfDegree → ∀ (Y Z : Set X') (U : X'.Opens),
  (U : Set X') = (Z ∪ Y)ᶜ → ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ j ≫ b)] (x : MixedExtension Λ X' Y Z) (x' : MixedExtension Λ X' Z Y),
  ∃ (E : D Λ X') (π : DerivedArrowOver (𝟙 X') 0 ω (T.ten E x.A)) (e : DerivedArrowOver (𝟙 X') (2 * n - 1) x'.A E), T.IsDual π ∧ e.IsCartesianOfDegree
def TransposeArrowVanishing : Prop := ∀ (T : DerivedTensorData Λ) ⦃X X' F G W : SmallScheme₂⦄ (z : DualizingObject T X) (j : X' ⟶ X) [IsOpenImmersion j] ⦃ω : D Λ X'⦄
  (w : DerivedArrowOver j 0 ω z.ω), w.IsCartesianOfDegree → ∀ (i : F ⟶ X') [IsClosedImmersion (i ≫ j)] (o : W ⟶ X') [IsOpenImmersion o]
  (e : G ⟶ F) [IsClosedImmersion e], Set.range e = i ⁻¹' (Set.range o)ᶜ →
  ∀ ⦃A A' E L : D Λ X'⦄ (π : DerivedArrowOver (𝟙 X') 0 ω (T.ten E A)) ⦃d : ℤ⦄ (ε : DerivedArrowOver (𝟙 X') d A' E) (ρ : DerivedArrowOver (𝟙 X') 0 L (done Λ X')),
  T.IsDual π → ε.IsCartesianOfDegree → Bd A → IsRes (Set.range i) ρ →
  (∀ (m : ℤ) (c : DerivedArrowOver (𝟙 X') m A' L), (DerivedArrowOver.cartesianArrow o A').comp c o m = 0) →
  ∀ (a : ℤ) (c : PullbackHypercohomologyAlong A i a), c.res e (e ≫ i) = 0 → c = 0
def BlowupTowerStalkVanishing : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃A : Type⦄ [CommRing A] (a : Sp A ⟶ Sp κ)
  [LocallyOfFiniteType a] ⦃r : ℕ⦄ (f : Fin r → A) (h : Fin 1 → A) (U : (Sp A).Opens),
  (U : Set (Sp A)) = (Zer (globalSectionFamily f) ∪ Zer (globalSectionFamily h))ᶜ → ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ a)]
  ⦃R : Type⦄ [CommRing R] [SH R] (s : A →+* R) (φ : R →+* R) (ρ : IsLocalRing.ResidueField R →+* κ), IsProEt (specMapOfRingHom₂ s) →
  specMapOfRingHom₂ ((ρ.comp (IsLocalRing.residue R)).comp s) ≫ a = 𝟙 _ → IsContractingEndomorphism l (s ∘ f) (s ∘ h) φ →
  ∀ x : MixedExtension Λ (Sp A) (Zer (globalSectionFamily h)) (Zer (globalSectionFamily f)), IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ ((ρ.comp (IsLocalRing.residue R)).comp s))).obj x.A)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.StalkVanishingContraction
section
variable {Λ : Type} [CommRing Λ] {S S' V X : SmallScheme₂}

theorem up_zero {f : S' ⟶ S} {K : D Λ S'} {L : D Λ S} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree) (hK : IsZero K) :
    IsZero ((derivedEtalePullback Λ f).obj L) := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  exact (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧)).isZero_iff.2
    (((shiftFunctorZero _ ℤ).app K).isZero_iff.2 hK)

theorem dn_zero {f : S' ⟶ S} {K : D Λ S'} {L : D Λ S} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  exact ((shiftFunctorZero _ ℤ).app K).isZero_iff.1
    ((asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧)).isZero_iff.1 hL)

theorem pull_zero (f : S' ⟶ S) {L : D Λ S} (h : IsZero L) : IsZero ((derivedEtalePullback Λ f).obj L) :=
  (derivedEtalePullback Λ f).map_isZero h

theorem sub_open (k : V ⟶ X) {Z : Set X} {J : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 (done Λ X) J} (hι : IsSub Z ι) {J' : D Λ V}
    {χ : DerivedArrowOver k 0 J' J} (hχ : χ.IsCartesianOfDegree) {ι' : DerivedArrowOver (𝟙 V) 0 (done Λ V) J'}
    (w : ι'.comp χ k 0 = (DerivedArrowOver.u k).comp ι k 0) : IsSub (k ⁻¹' Z) ι' := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : IsZero ((derivedEtalePullback Λ (y.map k).x).obj J) := hι.1 (y.map k) hy
    exact dn_zero (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree y.x J') hχ rfl (zero_add 0)) h1
  · have c2 := DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ k) (done Λ X)
    have c1 : ((DerivedArrowOver.cartesianArrow y.x (done Λ V)).comp (DerivedArrowOver.u k) (y.x ≫ k) 0).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree y.x _) (DerivedArrowOver.cst_isCartesianOfDegree _) rfl (zero_add 0)
    obtain ⟨t, ht⟩ := (c2.bij (𝟙 _) (y.x ≫ k) (Category.id_comp _) 0 0 (zero_add 0) _).2
      ((DerivedArrowOver.cartesianArrow y.x (done Λ V)).comp (DerivedArrowOver.u k) (y.x ≫ k) 0)
    simp only at ht
    have tc : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ht ▸ c1) c2
    have c3 : ((DerivedArrowOver.cartesianArrow (y.x ≫ k) (done Λ X)).comp ι (y.x ≫ k) 0).IsCartesianOfDegree := hι.2 (y.map k) hy
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (ψ := χ) (fg := y.x ≫ k) (k := 0) rfl (add_zero 0) ?_ hχ
    have e : ((DerivedArrowOver.cartesianArrow y.x (done Λ V)).comp ι' y.x 0).comp χ (y.x ≫ k) 0 =
        t.comp ((DerivedArrowOver.cartesianArrow (y.x ≫ k) (done Λ X)).comp ι (y.x ≫ k) 0) (y.x ≫ k) 0 := by
      rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y.x (done Λ V)) ι' χ (Category.comp_id _) (Category.id_comp _) rfl
          (add_zero 0) (add_zero 0) (add_zero 0), w,
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y.x (done Λ V)) (DerivedArrowOver.u k) ι rfl (Category.comp_id _) (Category.comp_id _)
          (add_zero 0) (add_zero 0) (add_zero 0), ← ht,
        DerivedArrowOver.comp_assoc t (DerivedArrowOver.cartesianArrow (y.x ≫ k) (done Λ X)) ι (Category.id_comp _) (Category.comp_id _)
          (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
    rw [e]
    exact DerivedArrowOver.IsCartesianOfDegree.comp tc c3 _ _

theorem lift_pt {y : GPt X} (y' : Sp y.Ω ⟶ V) (k : V ⟶ X) (w : y' ≫ k = y.x) :
    k (GPt.pt ⟨y.Ω, y'⟩) = y.pt := by
  have h : ∀ p : Sp y.Ω, k (y' p) = y.x p := fun p => by rw [← w, Scheme.Hom.comp_apply]
  exact h (IsLocalRing.closedPoint y.Ω)

theorem push_open (k : V ⟶ X) [IsOpenImmersion k] {J' : D Λ V} {K : D Λ X} {φ : DerivedArrowOver k 0 J' K} (hφ : φ.IsPush)
    (hb : Bdd J') : φ.IsCartesianOfDegree := by
  have sq : IsPullback (𝟙 V) (𝟙 V) k k := IsKernelPair.id_of_mono k
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.id J') (DerivedArrowOver.cartesianArrow k K) (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_etale k k φ' φ _ _ hbc hb hφ
  have hc : φ'.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1 hp
  have hw : ∀ (fg : V ⟶ X) (h : 𝟙 V ≫ k = fg), φ'.comp (DerivedArrowOver.cartesianArrow k K) fg 0 h (add_zero 0) =
      (DerivedArrowOver.id J').comp φ fg 0 h (zero_add 0) := by
    rintro _ rfl
    exact hbc.w
  have h1 := hw k (Category.id_comp k)
  rw [DerivedArrowOver.id_comp] at h1
  rw [← h1]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hc (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _

end

theorem exists_fin {κ A : Type} [Field κ] [CommRing A] (a : Sp A ⟶ Sp κ) [LocallyOfFiniteType a] (I : Ideal A) :
    ∃ (r : ℕ) (f : Fin r → A), Ideal.span (Set.range f) = I := by
  have h1 : IsLocallyNoetherian (Sp A) := LocallyOfFiniteType.isLocallyNoetherian a
  have h3 : IsNoetherian (Sp A) := { __ := h1 }
  have h2 : IsNoetherianRing A := isNoetherian_Spec.1 h3
  obtain ⟨r, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  exact ⟨r, f, hf⟩

theorem isContractingEndomorphism_of_associated {l : ℕ} {A R : Type} [CommRing A] [CommRing R] {r : ℕ} (f : Fin r → A) {I : Ideal A}
    (hI : Ideal.span (Set.range f) = I) (h : A) (s : A →+* R) (φ : R →+* R)
    (h5 : ∀ a ∈ I, IsIntegralOverIdealPow (I.map s) 2 (φ (s a))) (h6 : I.map s ≤ ((I.map s).map φ).radical)
    (h7 : Associated (φ (s h)) (s h)) (h8 : EtP l (specMapOfRingHom₂ φ) (PrimeSpectrum.zeroLocus (I.map s))ᶜ) :
    IsContractingEndomorphism l (s ∘ f) (s ∘ fun _ : Fin 1 => h) φ := by
  have e : Ideal.span (Set.range (s ∘ f)) = I.map s := by
    rw [← hI, Ideal.map_span, Set.range_comp]
  have m : ∀ k, f k ∈ I := fun k => hI ▸ Ideal.subset_span ⟨k, rfl⟩
  refine ⟨fun k => ?_, fun k => ?_, h7, ?_⟩
  · rw [e]; exact h5 _ (m k)
  · rw [e]; exact h6 (Ideal.mem_map_of_mem s (m k))
  · rw [← PrimeSpectrum.zeroLocus_span, e]; exact h8

theorem stalk_zero {Λ : Type} [Field Λ] {l : ℕ} (h6 : BlowupTowerStalkVanishing Λ l) (ha : MixedExtensionArrowCalculus Λ) {κ : Type} [Field κ] [IsAlgClosed κ]
    (hl : (l : κ) ≠ 0) {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (Z Y : Set X) (hZ : IsClosed Z)
    (U : X.Opens) (hU : (U : Set X) = (Z ∪ Y)ᶜ) (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)]
    (x0 : Sp κ ⟶ X) (hx : x0 ≫ f = 𝟙 _) (H : StrictLocalisationHypothesis l Z Y x0) (x : MixedExtension Λ X Y Z) :
    IsZero ((derivedEtalePullback Λ x0).obj x.A) := by
  obtain ⟨A, _, g, _, I, h, R, _, _, s, φ, r, e1, e2, e3, e4, e5, e6, e7, e8⟩ := H
  obtain ⟨q, t, ht⟩ := exists_fin (g ≫ f) I
  have z1 : Zer (globalSectionFamily t) = g ⁻¹' Z := by
    rw [ha.commonZeros_spec, ← PrimeSpectrum.zeroLocus_span, ht, e1]
  have z2 : Zer (globalSectionFamily (fun _ : Fin 1 => h)) = g ⁻¹' Y := by
    rw [ha.commonZeros_spec, e2, Set.range_const]
  let UA : (Sp A).Opens := g ⁻¹ᵁ U
  have hUA : (UA : Set (Sp A)) = (Zer (globalSectionFamily t) ∪ Zer (globalSectionFamily (fun _ : Fin 1 => h)))ᶜ := by
    rw [z1, z2, ← Set.preimage_union, ← Set.preimage_compl, ← hU]
    rfl
  have sm : SmoothOfRelativeDimension n (UA.ι ≫ g ≫ f) := by
    have e : UA.ι ≫ g ≫ f = (g ∣_ U) ≫ U.ι ≫ f := by
      rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]
    have h0 : SmoothOfRelativeDimension (0 + n) ((g ∣_ U) ≫ U.ι ≫ f) := inferInstance
    rw [zero_add, ← e] at h0
    exact h0
  obtain ⟨xA⟩ := ha.ex (Zer (globalSectionFamily (fun _ : Fin 1 => h))) (Zer (globalSectionFamily t)) (ha.zer (𝟙 _) _).2 (ha.zer (𝟙 _) _).2
  obtain ⟨α, hα, -⟩ := ha.arr xA x g hZ z2 z1
  have hc := ha.cart xA x g α hZ z2 z1 hα (baseChangeAlong_etale x.k g)
  have hz := h6 κ hl (g ≫ f) t (fun _ => h) UA hUA n s φ r e3 (by rw [← Category.assoc, e4, hx])
    (isContractingEndomorphism_of_associated t ht h s φ e5 e6 e7 e8) xA
  exact up_zero (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ xA.A) hc e4 (zero_add 0)) hz

end EtaleDuality.StalkVanishingContraction
namespace EtaleDuality

theorem strictLocalShriekVanishing_of_arrowCalculus (Λ : Type) [Field Λ] [Finite Λ] (l : ℕ) [Coef Λ l 1] (h6 : BlowupTowerStalkVanishing Λ l) (ha : MixedExtensionArrowCalculus Λ) : StrictLocalShriekVanishing Λ l := by
  intro κ _ _ hl X _ f _ Z Y hZ U hU n _ H V k _ hk J ι hι J' χ hχ K φ hφ
  have hY : IsClosed Y := by
    have h1 := k.isOpenEmbedding.isOpen_range
    rw [hk] at h1
    exact isOpen_compl_iff.1 h1
  obtain ⟨ι', w⟩ := (hχ.bij (𝟙 V) k (Category.id_comp _) 0 0 (zero_add 0) (done Λ V)).2 ((DerivedArrowOver.u k).comp ι k 0)
  simp only at w
  have hs := StalkVanishingContraction.sub_open k hι hχ w
  obtain ⟨J₂, A, R, -, hρ, -, -⟩ := exists_res_tri (hY.inter hZ) K
  let x : MixedExtension Λ X Y Z :=
    { V := V, k := k, hk := hk, J := J', ι := ι', hι := hs, M := K, φ := φ, hφ := hφ,
      A := A, ρ := R.b, hρ := hρ }
  have hA : IsZero A := isZero_of_closed f A fun x0 h0 => by
    by_cases hm : x0 (IsLocalRing.closedPoint κ) ∈ Z ∩ Y
    · exact StalkVanishingContraction.stalk_zero h6 ha hl f Z Y hZ U hU n x0 h0 (H x0 h0 hm) x
    · exact hρ.1 ⟨κ, x0⟩ fun c => hm ⟨c.2, c.1⟩
  have hb : Bdd J' := ⟨0, (ha.ge x).1⟩
  have hc : φ.IsCartesianOfDegree := StalkVanishingContraction.push_open k hφ hb
  intro y hy
  by_cases hyY : y.pt ∈ Y
  · exact StalkVanishingContraction.up_zero (hρ.2 y ⟨hyY, hy⟩) (StalkVanishingContraction.pull_zero _ hA)
  · have hr : Set.range y.x ⊆ Set.range k := by
      rintro _ ⟨p, rfl⟩
      obtain rfl : p = IsLocalRing.closedPoint y.Ω := Subsingleton.elim _ _
      rw [hk]
      exact hyY
    have wy := IsOpenImmersion.lift_fac k y.x hr
    have hv : IsZero ((derivedEtalePullback Λ (IsOpenImmersion.lift k y.x hr)).obj J') := by
      refine hs.1 ⟨y.Ω, IsOpenImmersion.lift k y.x hr⟩ ?_
      exact (Set.mem_preimage (f := k)).2 (Set.mem_of_eq_of_mem (StalkVanishingContraction.lift_pt _ k wy) hy)
    exact StalkVanishingContraction.up_zero (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ J') hc wy (zero_add 0)) hv

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.SmoothClosedComposition

theorem isoOver_mono {S S' : SmallScheme₂} {g : S' ⟶ S} {U U' : Set S} (hg : IsoOver g U) (hU : IsOpen U)
    (h : U' ⊆ U) : IsoOver g U' := by
  intro W' hW'
  let W : S.Opens := ⟨U, hU⟩
  have : IsIso (g ∣_ W) := hg W rfl
  have hle : W' ≤ W := by
    intro x hx
    exact h (hW' ▸ hx)
  have hV : W.ι ''ᵁ (W.ι ⁻¹ᵁ W') = W' := by
    simpa [Scheme.Hom.image_preimage_eq_opensRange_inf] using hle
  have e := morphismRestrictRestrict g W (W.ι ⁻¹ᵁ W')
  rw [hV] at e
  exact ((MorphismProperty.isomorphisms SmallScheme₂).arrow_mk_iso_iff e).1 (inferInstanceAs (IsIso _))

theorem smooth_tr {X S T : SmallScheme₂} (π : X ⟶ S) (a : S ⟶ T) (U : S.Opens) (n : ℕ)
    [SmoothOfRelativeDimension n (U.ι ≫ a)] [IsIso (π ∣_ U)] :
    SmoothOfRelativeDimension n ((π ⁻¹ᵁ U).ι ≫ π ≫ a) := by
  have e : (π ⁻¹ᵁ U).ι ≫ π ≫ a = (π ∣_ U) ≫ U.ι ≫ a := by
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  rw [e]
  have := smoothOfRelativeDimension_comp (n := 0) (m := n) (f := π ∣_ U) (U.ι ≫ a)
  simpa using this

theorem split {κ A : Type} [Field κ] [CommRing A] (a : Sp A ⟶ Sp κ) (ψ : A →+* κ) (h : specMapOfRingHom₂ ψ ≫ a = 𝟙 _) :
    Function.Surjective ψ ∧ ∀ l : ℕ, (l : κ) ≠ 0 → IsUnit (l : A) := by
  obtain ⟨a', rfl⟩ : ∃ a' : κ →+* A, specMapOfRingHom₂ a' = a := ⟨(Spec.preimage a).hom, by rw [specMapOfRingHom₂, CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  have h2 : ψ.comp a' = RingHom.id κ := by
    have h3 : Spec.map (CommRingCat.ofHom (ψ.comp a')) = Spec.map (𝟙 (CommRingCat.of κ)) := by
      rw [Spec.map_id, ← h]
      exact Spec.map_comp (CommRingCat.ofHom a') (CommRingCat.ofHom ψ)
    have h4 := Spec.map_injective h3
    exact congrArg CommRingCat.Hom.hom h4
  refine ⟨fun y => ⟨a' y, congrArg (fun t : κ →+* κ => t y) h2⟩, fun l hl => ?_⟩
  rw [← map_natCast a']
  exact (isUnit_iff_ne_zero.2 hl).map a'

theorem unit_loc {R κ : Type} [CommRing R] [IsLocalRing R] [Field κ] (ρ : IsLocalRing.ResidueField R →+* κ)
    (l : ℕ) (hl : (l : κ) ≠ 0) : IsUnit (l : R) := by
  by_contra hu
  have h0 : IsLocalRing.residue R (l : R) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hu
  apply hl
  rw [← map_natCast ρ, ← map_natCast (IsLocalRing.residue R), h0, map_zero]

theorem closed_comp {F X' X'' T : SmallScheme₂} (i : F ⟶ X') (j : X' ⟶ X'') (b : X'' ⟶ T) (q : F ⟶ T)
    [IsClosedImmersion i] [IsOpenImmersion j] [IsSeparated b] [IsProper q] (h : i ≫ j ≫ b = q) :
    IsClosedImmersion (i ≫ j) := by
  have : IsProper ((i ≫ j) ≫ b) := by rw [Category.assoc, h]; infer_instance
  have : IsProper (i ≫ j) := IsProper.of_comp (i ≫ j) b
  exact .of_isPreimmersion _ (i ≫ j).isClosedMap.isClosed_range

theorem exists_closed {F : SmallScheme₂} (Z : Set F) (hZ : IsClosed Z) :
    ∃ (G : SmallScheme₂) (e : G ⟶ F), IsClosedImmersion e ∧ Set.range e = Z :=
  ⟨_, (Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι, inferInstance, by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl⟩
end EtaleDuality.SmoothClosedComposition
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.CartesianLiftOuterSide
variable {Λ : Type} [CommRing Λ]

theorem exists_factor_through_cartesian₂ {X Y W : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree)
    (e : W ⟶ X) (ef : W ⟶ Y) (h : e ≫ f = ef) {J : D Λ W} (β : DerivedArrowOver ef 0 J L) :
    ∃ α : DerivedArrowOver e 0 J K, α.comp φ ef 0 h = β :=
  (hφ.bij e ef h 0 0 (by simp) J).2 β

theorem extensionByZero_comp_restrict_eq_zero {S X' W WR : SmallScheme₂} (π : X' ⟶ S) (o : W ⟶ X') (g : WR ⟶ W) {A2 : D Λ X'} {As L₀ : D Λ S}
    (α₂ : DerivedArrowOver π 0 A2 As) (hα : α₂.IsPush)
    (hexc : ∀ (m : ℤ) (c : DerivedArrowOver (𝟙 W) m ((derivedEtalePullback Λ o).obj A2) ((derivedEtalePullback Λ (o ≫ π)).obj L₀)),
      (DerivedArrowOver.cartesianArrow g _).comp c g m = 0 → c = 0)
    (hz : (DerivedArrowOver.cartesianArrow g ((derivedEtalePullback Λ o).obj A2)).comp ((DerivedArrowOver.cartesianArrow o A2).comp α₂ (o ≫ π) 0) (g ≫ o ≫ π) 0 = 0)
    (m : ℤ) (c : DerivedArrowOver (𝟙 X') m A2 ((derivedEtalePullback Λ π).obj L₀)) : (DerivedArrowOver.cartesianArrow o A2).comp c o m = 0 := by
  obtain ⟨c₀, hc₀⟩ := (hα m m (by omega) L₀).2 (c.comp (DerivedArrowOver.cartesianArrow π L₀) π m)
  obtain ⟨γ', hγ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (o ≫ π) L₀).bij (𝟙 W) (o ≫ π) (by simp) m m (by omega) _).2
    (((DerivedArrowOver.cartesianArrow o A2).comp α₂ (o ≫ π) 0).comp c₀ (o ≫ π) m)
  simp only at hc₀ hγ'
  have h1 : γ' = 0 := by
    apply hexc
    apply ((DerivedArrowOver.cart_isCartesianOfDegree (o ≫ π) L₀).bij g (g ≫ o ≫ π) rfl m m (by omega) _).1
    simp only [DerivedArrowOver.zero_comp]
    rw [DerivedArrowOver.comp_assoc (a := m) (b := m) (c := m) _ _ _ (Category.comp_id g) (Category.id_comp _) rfl (by omega)
      (by omega) (by omega), hγ', ← DerivedArrowOver.comp_assoc (a := 0) (b := m) (c := m) _ _ _ rfl (Category.comp_id _)
      (Category.comp_id _) (by omega) (by omega) (by omega), hz,
      DerivedArrowOver.zero_comp]
  have h2 : ((DerivedArrowOver.cartesianArrow o A2).comp α₂ (o ≫ π) 0).comp c₀ (o ≫ π) m = 0 := by
    rw [← hγ', h1, DerivedArrowOver.zero_comp]
  apply ((DerivedArrowOver.cart_isCartesianOfDegree π L₀).bij o (o ≫ π) rfl m m (by omega) _).1
  simp only [DerivedArrowOver.zero_comp]
  rw [DerivedArrowOver.comp_assoc (a := m) (b := m) (c := m) _ _ _ (Category.comp_id o) (Category.id_comp _) rfl (by omega)
    (by omega) (by omega), ← hc₀, ← DerivedArrowOver.comp_assoc (a := 0) (b := m) (c := m) _ _ _ rfl (Category.comp_id _)
    (Category.comp_id _) (by omega) (by omega) (by omega), h2]

theorem comp_eq_zero_of_cartesian_comp_eq_zero {S X' W WR : SmallScheme₂} (π : X' ⟶ S) (o : W ⟶ X') (g : WR ⟶ W) {A2 : D Λ X'} {As : D Λ S}
    (α₂ : DerivedArrowOver π 0 A2 As) {K' : D Λ WR} (αW : DerivedArrowOver (g ≫ o) 0 K' A2) (hαW : αW.IsCartesianOfDegree)
    (h0 : αW.comp α₂ (g ≫ o ≫ π) 0 = 0) :
    (DerivedArrowOver.cartesianArrow g ((derivedEtalePullback Λ o).obj A2)).comp ((DerivedArrowOver.cartesianArrow o A2).comp α₂ (o ≫ π) 0) (g ≫ o ≫ π) 0 = 0 := by
  obtain ⟨θ, hθ⟩ := exists_factor_through_cartesian₂ hαW (𝟙 WR) (g ≫ o) (Category.id_comp _)
    ((DerivedArrowOver.cartesianArrow g ((derivedEtalePullback Λ o).obj A2)).comp (DerivedArrowOver.cartesianArrow o A2) (g ≫ o) 0)
  rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ rfl rfl (Category.assoc _ _ _) (by omega) (by omega)
    (by omega), ← hθ, DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ (Category.id_comp _) (Category.assoc _ _ _)
      (Category.assoc _ _ _) (by omega) (by omega) (by omega), h0, DerivedArrowOver.comp_zero]
end EtaleDuality.CartesianLiftOuterSide
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.InnerSideVanishing
open EtaleDuality.CartesianLiftOuterSide
variable {Λ : Type} [CommRing Λ]

theorem fibre_class_restriction_factors {S X' F G OR SR : SmallScheme₂} {κ : Type} [Field κ] (π : X' ⟶ S) {A1 : D Λ X'} {As : D Λ S}
    (απ : DerivedArrowOver π 0 A1 As) (hαπ : απ.IsPush) (hA1 : Bdd A1)
    (x₀ : Sp κ ⟶ S) (i : F ⟶ X') (q : F ⟶ Sp κ) (sq : IsPullback i q π x₀) (hbc : BCAlong Λ π x₀)
    (e : G ⟶ F) (a : ℤ) (hKD : ∀ c : PullbackHypercohomologyAlong A1 i a, c.res e (e ≫ i) = 0 → c = 0)
    (sR : SR ⟶ S) (cl : Sp κ ⟶ SR) (hcl : cl ≫ sR = x₀) (hac : AcycMap Λ cl) {AR : D Λ SR}
    (αR : DerivedArrowOver sR 0 AR As) (hαR : αR.IsCartesianOfDegree) (hAR : Bdd AR)
    (uO : OR ⟶ X') (pO : OR ⟶ SR) (hO : pO ≫ sR = uO ≫ π) {AO : D Λ OR} (αO : DerivedArrowOver uO 0 AO A1)
    (hαO : αO.IsCartesianOfDegree) (α4 : DerivedArrowOver pO 0 AO AR) (h4 : α4.comp αR (uO ≫ π) 0 hO = αO.comp απ (uO ≫ π) 0)
    (hK4 : Finite (EtaleHypercohomology AR a) → ∀ c : EtaleHypercohomology AR a, α4.act c a = 0) (hfin : Finite (EtaleHypercohomology ((derivedEtalePullback Λ x₀).obj As) a))
    (t0 : G ⟶ OR) (ht1 : t0 ≫ uO = e ≫ i) (ht2 : t0 ≫ pO = e ≫ q ≫ cl)
    (d : EtaleHypercohomology ((derivedEtalePullback Λ x₀).obj As) a) : d = 0 := by
  obtain ⟨φ', hφ'⟩ := exists_isBC sq απ (DerivedArrowOver.cartesianArrow i A1) (DerivedArrowOver.cartesianArrow x₀ As) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp' : φ'.Acyc := (hbc φ' απ _ _ hφ' hA1 hαπ).acyc
  obtain ⟨cl', hcl'⟩ := exists_factor_through_cartesian₂ hαR cl x₀ hcl (DerivedArrowOver.cartesianArrow x₀ As)
  have hcc : cl'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp hcl (by simp) (hcl' ▸ DerivedArrowOver.cart_isCartesianOfDegree x₀ As) hαR
  have hca : cl'.Acyc := hac.acyc hcc hAR
  have hfR : Finite (EtaleHypercohomology AR a) := Finite.of_injective _ (hca a a (by omega)).1
  obtain ⟨cR, rfl⟩ := (hca a a (by omega)).2 d
  obtain ⟨t, ht⟩ := exists_factor_through_cartesian₂ hαO t0 (e ≫ i) ht1 (DerivedArrowOver.cartesianArrow (e ≫ i) A1)
  have hw : (e ≫ q ≫ cl) ≫ sR = e ≫ i ≫ π := by
    rw [Category.assoc, Category.assoc, hcl, ← sq.w]
  have key : ((DerivedArrowOver.tr A1 e i (e ≫ i) rfl).comp φ' (e ≫ q) 0).comp cl' (e ≫ q ≫ cl) 0 =
      t.comp α4 (e ≫ q ≫ cl) 0 ht2 := by
    apply (hαR.bij (e ≫ q ≫ cl) (e ≫ i ≫ π) hw 0 0 (by simp) _).1
    simp only
    have w1 : (e ≫ q) ≫ x₀ = e ≫ i ≫ π := by rw [Category.assoc, sq.w]
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ (Category.assoc _ _ _) hcl hw (by omega) (by omega)
      (by omega), hcl', DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ rfl sq.w.symm w1
      (by omega) (by omega) (by omega), hφ'.w, ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ rfl rfl
      (Category.assoc _ _ _) (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ ht2 hO hw (by omega) (by omega) (by omega), h4,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ ht1 rfl (Category.assoc _ _ _) (by omega)
      (by omega) (by omega), ht]
  have hres : PullbackHypercohomologyAlong.res (K := A1) (a := i) (φ'.act (cl'.act cR a) a) e (e ≫ i) = 0 := by
    unfold PullbackHypercohomologyAlong.res
    rw [DerivedArrowOver.act_act (a := a) (b := a) (d := 0) _ _ _ rfl (by omega) (by omega) (by omega),
      DerivedArrowOver.act_act (a := a) (b := a) (d := 0) _ _ _ (Category.assoc _ _ _) (by omega) (by omega) (by omega), key,
      ← DerivedArrowOver.act_act (a := a) (b := a) (d := 0) _ _ _ ht2 (by omega) (by omega) (by omega), hK4 hfR]
    exact DerivedArrowOver.act_zero _ _
  have h0 := hKD _ hres
  apply (hp' a a (by omega)).1
  simp only
  rw [h0]
  exact (DerivedArrowOver.act_zero _ _).symm
end EtaleDuality.InnerSideVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.LocalIdealMembership

theorem fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]
  rfl
theorem fn_id {X : SmallScheme₂} (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by
  simp only [fn, Scheme.Hom.id_appTop]
  rfl
theorem fn_mul {X Y : SmallScheme₂} (a : X ⟶ Y) (t u : Γ(Y, ⊤)) : fn a (t * u) = fn a t * fn a u := map_mul _ _ _
theorem spec_map_app_globalSection {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (a : A) :
    fn (specMapOfRingHom₂ ψ) (gf a) = gf (ψ a) :=
  (congrArg (fun t => t.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))).symm

variable {A R : Type} [CommRing A] [CommRing R] {r : ℕ} {f : Fin r → A} {h : Fin 1 → A} {X' : SmallScheme₂}
  {π : X' ⟶ Sp A} {h0 : Fin 0 → Γ(Sp A, ⊤)}

abbrev gens (f : Fin r → A) (h : Fin 1 → A) : Fin (r + 1) → Γ(Sp A, ⊤) := Fin.cons (gf (h 0)) (globalSectionFamily f)

def unionW (C : Ch X' (r + 1) 0 0) : X'.Opens := ⨆ k : Fin r, (C.j k.succ).opensRange

theorem mem_O (C : Ch X' (r + 1) 0 0) (x : X') (hx : x ∉ unionW C) : x ∈ Set.range (C.j 0) := by
  obtain ⟨i, hi⟩ := C.cov x
  induction i using Fin.cases with
  | zero => exact hi
  | succ k =>
    exact absurd ((le_iSup (fun k : Fin r => (C.j k.succ).opensRange) k) hi) hx

theorem locMem_O (C : Ch X' (r + 1) 0 0) (hC : C.IsUniversalBlowup π (gens f h) h0) (s : A →+* R) {T : SmallScheme₂} (p : T ⟶ Sp R)
    (u : T ⟶ C.A 0) (hu : u ≫ C.j 0 ≫ π = p ≫ specMapOfRingHom₂ s) :
    LocMem (pullbackSectionTuple p (globalSectionFamily (s ∘ h))) (pullbackSectionTuple p (globalSectionFamily (s ∘ f))) := by
  intro x
  refine ⟨T, 𝟙 T, inferInstance, ⟨x, rfl⟩, fun e => ?_⟩
  have hs := (hC.1 0).2.1 e.succ
  simp only [gens, Fin.cons_succ, Fin.cons_zero] at hs
  have k1 : fn (𝟙 T) (pullbackSectionTuple p (globalSectionFamily (s ∘ f)) e) = fn u (C.c 0 e.succ) * fn (𝟙 T) (pullbackSectionTuple p (globalSectionFamily (s ∘ h)) 0) := by
    simp only [fn_id, pullbackSectionTuple, globalSectionFamily, Function.comp_apply]
    rw [← spec_map_app_globalSection, ← spec_map_app_globalSection, ← fn_comp, ← fn_comp, ← hu, fn_comp, fn_comp u, ← hs, fn_mul]
  rw [k1]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

theorem locMem_W (C : Ch X' (r + 1) 0 0) (hC : C.IsUniversalBlowup π (gens f h) h0) (s : A →+* R) {T : SmallScheme₂} (p : T ⟶ Sp R)
    (u : T ⟶ (unionW C : SmallScheme₂)) (hu : u ≫ (unionW C).ι ≫ π = p ≫ specMapOfRingHom₂ s) :
    LocMem (pullbackSectionTuple p (globalSectionFamily (s ∘ f))) (pullbackSectionTuple p (globalSectionFamily (s ∘ h))) := by
  intro x
  have hx : (unionW C).ι (u x) ∈ unionW C := (u x).2
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  refine ⟨pullback (u ≫ (unionW C).ι) (C.j k.succ), pullback.fst _ _, inferInstance, ?_, fun e => ?_⟩
  · rw [Scheme.Pullback.range_fst]
    exact hk
  have he : e = 0 := Subsingleton.elim _ _
  subst he
  have hs := (hC.1 k.succ).2.1 0
  simp only [gens, globalSectionFamily, Fin.cons_succ, Fin.cons_zero] at hs
  have w : (pullback.fst (u ≫ (unionW C).ι) (C.j k.succ) ≫ p) ≫ specMapOfRingHom₂ s =
      pullback.snd (u ≫ (unionW C).ι) (C.j k.succ) ≫ C.j k.succ ≫ π := by
    rw [Category.assoc, ← hu, ← Category.assoc u, ← Category.assoc, pullback.condition, Category.assoc]
  have k1 : fn (pullback.fst (u ≫ (unionW C).ι) (C.j k.succ)) (pullbackSectionTuple p (globalSectionFamily (s ∘ h)) 0) =
      fn (pullback.snd (u ≫ (unionW C).ι) (C.j k.succ)) (C.c k.succ 0) *
        fn (pullback.fst (u ≫ (unionW C).ι) (C.j k.succ)) (pullbackSectionTuple p (globalSectionFamily (s ∘ f)) k) := by
    simp only [pullbackSectionTuple, globalSectionFamily, Function.comp_apply]
    rw [← spec_map_app_globalSection, ← spec_map_app_globalSection, ← fn_comp, ← fn_comp, ← fn_comp, ← fn_comp, w, fn_comp, ← hs, fn_mul]
    simp only [fn_comp]
  rw [k1]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
end EtaleDuality.LocalIdealMembership
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace NoetherianOpenSeparated
theorem noeth {κ : Type} [Field κ] {S : SmallScheme₂} [IsQuasiCompactSeparated S] (a : S ⟶ Sp κ) [LocallyOfFiniteType a] : IsNoetherian S :=
  { __ := LocallyOfFiniteType.isLocallyNoetherian a }
theorem qs_isNoetherian_of_isOpenImmersion {S V : SmallScheme₂} [IsQuasiCompactSeparated S] [IsNoetherian S] (k : V ⟶ S) [IsOpenImmersion k] : IsQuasiCompactSeparated V ∧ IsNoetherian V := by
  have h1 : IsLocallyNoetherian V := isLocallyNoetherian_of_isOpenImmersion k
  have h2 : IsQuasiCompactSeparated V := IsQuasiCompactSeparated.of_hom k
  exact ⟨h2, { __ := h1 }⟩
end NoetherianOpenSeparated
variable {Λ : Type} [Field Λ] {l : ℕ}
theorem mixedExtensionConstructible_of_complexCalculus (hC : ConstructibleComplexCalculus Λ) (hF : OpenPushforwardConstructible Λ l) : MixedExtensionConstructible Λ l := by
  intro κ _ _ hl S _ a _ P N x hN
  have hS : IsNoetherian S := NoetherianOpenSeparated.noeth a
  obtain ⟨hV, hV'⟩ := NoetherianOpenSeparated.qs_isNoetherian_of_isOpenImmersion x.k
  have hP : IsClosed P := by
    rw [← isOpen_compl_iff, ← x.hk]
    exact x.k.isOpenEmbedding.isOpen_range
  have hJ : IsConstructibleComplex x.J := ((hC.res (x.k ⁻¹' N) (hN.preimage x.k.continuous) (hC.done x.V)).2 x.ι x.hι)
  have hM : IsConstructibleComplex x.M := hF κ hl a x.k x.φ x.hφ hJ
  exact ⟨hJ, hM, (hC.res (P ∩ N) (hP.inter hN) hM).1 x.ρ x.hρ⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualOpenPart
variable {Λ : Type} [Field Λ]

theorem claim1 (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (h2 : DualityFunctoriality T) (hO : DualizingOpenBiduality Λ) (hCD : ConstructibleComplexCalculus Λ) {X X' V U : SmallScheme₂} [IsQuasiCompactSeparated X]
    [IsNoetherian X] (z : DualizingObject T X) (j : X' ⟶ X) [IsOpenImmersion j] {ω : D Λ X'} (w : DerivedArrowOver j 0 ω z.ω)
    (hw : w.IsCartesianOfDegree) (k : V ⟶ X') [IsOpenImmersion k] (jo : U ⟶ V) [IsOpenImmersion jo] {J : D Λ V} {M : D Λ X'}
    (b₁ : DerivedArrowOver jo 0 (done Λ U) J) (hb₁ : b₁.IsExt0) (hJ : IsConstructibleComplex J) (φ : DerivedArrowOver k 0 J M) (hφ : φ.IsPush) :
    ∃ (P : D Λ V) (eP : DerivedArrowOver jo 0 ((derivedEtalePullback Λ jo).obj ((derivedEtalePullback Λ k).obj ω)) P) (N : D Λ X') (bN : DerivedArrowOver k 0 P N)
      (π : DerivedArrowOver (𝟙 X') 0 ω (T.ten N M)), eP.IsPush ∧ bN.IsExt0 ∧ IsConstructibleComplex N ∧ T.IsDual π := by
  obtain ⟨⟨c, -, hc, -⟩, -⟩ := z.cons
  have : ω.IsGE c := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hw c c (by omega)
  have hk := DerivedArrowOver.cart_isCartesianOfDegree k ω
  have : ((derivedEtalePullback Λ k).obj ω).IsGE c := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hk c c (by omega)
  have hjo := DerivedArrowOver.cart_isCartesianOfDegree jo ((derivedEtalePullback Λ k).obj ω)
  have : ((derivedEtalePullback Λ jo).obj ((derivedEtalePullback Λ k).obj ω)).IsGE c := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hjo c c (by omega)
  obtain ⟨P, eP, -, heP⟩ := DerivedArrowOver.exists_push jo ((derivedEtalePullback Λ jo).obj ((derivedEtalePullback Λ k).obj ω)) c
  obtain ⟨πV, -, hπV⟩ := h2.ext0 jo (T.un _) (DerivedArrowOver.cartesianArrow jo ((derivedEtalePullback Λ k).obj ω)) eP b₁ hjo heP hb₁ (h1.isDualUnitMap _)
  have hBV : T.Bid ((derivedEtalePullback Λ k).obj ω) := hO T z (k ≫ j) ((DerivedArrowOver.cartesianArrow k ω).comp w (k ≫ j) 0) (hk.comp hw _ _)
  obtain ⟨hP, hfl⟩ := hBV πV hπV hJ
  obtain ⟨N, bN, hbN, -, -⟩ := exists_isExt0 k P
  obtain ⟨πX, -, hπX⟩ := h2.ext0 k (T.flip πV) (DerivedArrowOver.cartesianArrow k ω) φ bN hk hφ hbN hfl
  have hN : IsConstructibleComplex N := hCD.ext0 k bN hbN hP
  obtain ⟨-, hfX⟩ := hO T z j w hw πX hπX hN
  exact ⟨P, eP, N, bN, T.flip πX, heP, hbN, hN, hfX⟩
end DualOpenPart
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace TransposeVanishing
variable {Λ : Type} [CommRing Λ] {X X' F W : SmallScheme₂}

theorem cancel {K L : D Λ X} {d : ℤ} {ε : DerivedArrowOver (𝟙 X) d K L} (hε : ε.IsCartesianOfDegree) {Y : SmallScheme₂} {o : X ⟶ Y} {m k : ℤ} (hk : d + m = k)
    {M : D Λ Y} {x : DerivedArrowOver o m L M} (h : ε.comp x o k (Category.id_comp o) hk = 0) : x = 0 := by
  obtain ⟨η, hη⟩ := (hε.bij (𝟙 X) (𝟙 X) (Category.id_comp _) (-d) 0 (by omega) L).2 (DerivedArrowOver.id L)
  simp only at hη
  have := DerivedArrowOver.comp_assoc η ε x (Category.id_comp _) (Category.id_comp o) (Category.id_comp o) (by omega : -d + d = 0) hk
    (by omega : 0 + m = m)
  rw [hη, DerivedArrowOver.id_comp, h] at this
  rw [this, DerivedArrowOver.comp_zero]

theorem van_res (T : TD₀ Λ) {A A' E L ω : D Λ X} {o : W ⟶ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E A)) {d : ℤ}
    (ε : DerivedArrowOver (𝟙 X) d A' E) (hπ : T.IsDual π) (hε : ε.IsCartesianOfDegree)
    (H : ∀ (m : ℤ) (c : DerivedArrowOver (𝟙 X) m A' L), (DerivedArrowOver.cartesianArrow o A').comp c o m = 0) (m : ℤ) (y : DerivedArrowOver (𝟙 X) m ω (T.ten L A)) :
    (DerivedArrowOver.cartesianArrow o ω).comp y o m = 0 := by
  obtain ⟨y', rfl⟩ := (hπ L m).2 y
  have h1 : (DerivedArrowOver.cartesianArrow o E).comp y' o m = 0 := by
    obtain ⟨εW, hεW⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree o E).bij (𝟙 W) o (Category.id_comp o) d d (add_zero d) _).2
      ((DerivedArrowOver.cartesianArrow o A').comp ε o d)
    simp only at hεW
    have cW0 : (εW.comp (DerivedArrowOver.cartesianArrow o E) o d (Category.id_comp o) (add_zero d)).IsCartesianOfDegree := by
      rw [hεW]
      exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree o A') hε _ _
    have cW : εW.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ cW0 (DerivedArrowOver.cart_isCartesianOfDegree o E)
    apply cancel cW (rfl : d + m = d + m)
    rw [← DerivedArrowOver.comp_assoc εW (DerivedArrowOver.cartesianArrow o E) y' (Category.id_comp o) (Category.comp_id o) (Category.comp_id o) (add_zero d)
      (zero_add m) rfl, hεW, DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow o A') ε y' (Category.comp_id o) (Category.id_comp _)
      (Category.comp_id o) (zero_add d) rfl (rfl : d + m = d + m)]
    exact H _ _
  have hc := T.tensor_isCartesian (DerivedArrowOver.cartesianArrow o E) (DerivedArrowOver.cartesianArrow o A) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨πW, hπW⟩ := (hc.bij (𝟙 W) o (Category.id_comp o) 0 0 (add_zero 0) _).2 ((DerivedArrowOver.cartesianArrow o ω).comp π o 0)
  simp only at hπW
  show (DerivedArrowOver.cartesianArrow o ω).comp (π.comp (T.tn y' (DerivedArrowOver.id A)) (𝟙 X) m) o m = 0
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow o ω) π (T.tn y' (DerivedArrowOver.id A)) (Category.comp_id o) (Category.comp_id _) (Category.comp_id o)
    (add_zero 0) (zero_add m) (zero_add m), ← hπW, DerivedArrowOver.comp_assoc πW (T.tn (DerivedArrowOver.cartesianArrow o E) (DerivedArrowOver.cartesianArrow o A)) (T.tn y' (DerivedArrowOver.id A))
    (Category.id_comp o) (Category.comp_id o) (Category.comp_id o) (add_zero 0) (zero_add m) (zero_add m),
    ← T.tensorArrow_comp (Category.comp_id o) (zero_add m), h1, map_zero, LinearMap.zero_apply, DerivedArrowOver.comp_zero]

theorem exists_b (T : DerivedTensorData Λ) (hv : DualityFunctoriality T) (j : X' ⟶ X) [IsOpenImmersion j] (i : F ⟶ X') [IsClosedImmersion i]
    [IsClosedImmersion (i ≫ j)] {A L : D Λ X'} {ρ : DerivedArrowOver (𝟙 X') 0 L (done Λ X')} (hρ : IsRes (Set.range i) ρ) {C : D Λ X}
    {φ : DerivedArrowOver (i ≫ j) 0 ((derivedEtalePullback Λ i).obj A) C} (hφ : φ.IsPush) : ∃ b : DerivedArrowOver j 0 (T.ten L A) C, b.IsCartesianOfDegree := by
  obtain ⟨φL, -, cL, -⟩ := hρ.exists_push i (χ := DerivedArrowOver.u i) (DerivedArrowOver.cst_isCartesianOfDegree _)
  have c2 := T.tensor_isCartesian φL (DerivedArrowOver.cartesianArrow i A) cL (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have c3 : ((T.lun ((derivedEtalePullback Λ i).obj A)).comp (T.tn φL (DerivedArrowOver.cartesianArrow i A)) i 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DualityArrowLemmas.T.isCartesianOfDegree_lun T.toTD₀ _) c2 _ _
  have p2 := c3.isPush_closed (hv.tensor_vanishesOn L A _ (Or.inl hρ.1))
  obtain ⟨φ₁, h₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j C).bij i (i ≫ j) rfl 0 0 (add_zero 0) _).2 φ
  simp only at h₁
  have c₀ : (φ₁.comp (DerivedArrowOver.cartesianArrow j C) (i ≫ j) 0 rfl (add_zero 0)).IsCartesianOfDegree := by
    rw [h₁]
    exact hφ.isCartesianOfDegree_closed
  have c₁ : φ₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ c₀ (DerivedArrowOver.cart_isCartesianOfDegree j C)
  have hvC : VanOn ((derivedEtalePullback Λ j).obj C) (Set.range i)ᶜ := fun x hx => by
    have := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree j C) hφ.vanOn_closed
    refine this x ?_
    rintro ⟨p, hp⟩
    exact hx ⟨p, j.injective (by simpa using hp)⟩
  have p₁ := c₁.isPush_closed hvC
  obtain ⟨ψ, hψ⟩ := (p2.bij (𝟙 X') i (Category.comp_id i) 0 0 (add_zero 0) _).2 φ₁
  simp only at hψ
  have p₀ : (((T.lun ((derivedEtalePullback Λ i).obj A)).comp (T.tn φL (DerivedArrowOver.cartesianArrow i A)) i 0).comp ψ i 0 (Category.comp_id i)
      (add_zero 0)).IsPush := by
    rw [hψ]
    exact p₁
  have pψ : ψ.IsPush := DerivedArrowOver.IsPush.of_comp _ _ p₀ p2
  exact ⟨ψ.comp (DerivedArrowOver.cartesianArrow j C) j 0, DerivedArrowOver.IsCartesianOfDegree.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ψ).1 pψ) (DerivedArrowOver.cart_isCartesianOfDegree j C) _ _⟩
theorem vanOn_compl_range_of_isSub {F G W : SmallScheme₂} (j : X' ⟶ X) (i : F ⟶ X') (o : W ⟶ X') (e : G ⟶ F) (he : Set.range e = i ⁻¹' (Set.range o)ᶜ)
    {C J : D Λ X} (hC : VanOn C (Set.range (i ≫ j))ᶜ) {ι : DerivedArrowOver (𝟙 X) 0 C J} (hs : IsSub (Set.range (e ≫ i ≫ j)) ι) :
    VanOn J (Set.range (o ≫ j))ᶜ := fun x hx => by
  by_cases h₁ : x.pt ∈ Set.range (e ≫ i ≫ j)
  · exact hs.1 x h₁
  · have c := hs.2 x h₁
    by_cases h₂ : x.pt ∈ Set.range (i ≫ j)
    · exfalso
      obtain ⟨p, hp⟩ := h₂
      by_cases h₃ : p ∈ Set.range e
      · obtain ⟨g, rfl⟩ := h₃
        exact h₁ ⟨g, by simpa using hp⟩
      · have h₄ : i p ∈ Set.range o := by
          by_contra h₅
          exact h₃ (he ▸ h₅)
        obtain ⟨u, hu⟩ := h₄
        exact hx ⟨u, by simpa [hu] using hp⟩
    · exact res_isZero_tgt c (hC x h₂)

theorem perf_zero {Λ : Type} [Field Λ] {X : SmallScheme₂} {ω C : D Λ X} (t : EtaleHypercohomology ω 0 →ₗ[Λ] Λ) (hp : PerfOn Set.univ t) {lo hi : ℤ}
    [C.IsGE lo] [C.IsLE hi] {a : ℤ} (ζ : EtaleHypercohomology C a) (h : ∀ v : DerivedArrowOver (𝟙 X) (-a) ω C, v.act ζ 0 (by omega) = 0) : ζ = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff Λ]
  intro f
  obtain ⟨v, rfl⟩ := (hp C lo hi (fun x hx => absurd (Set.mem_univ _) hx) a (-a) (by omega)).2 f
  show t (v.act ζ 0 _) = 0
  rw [h v, map_zero]
end TransposeVanishing
open TransposeVanishing in
theorem transposeArrowVanishing_of_forall_tensorData (Λ : Type) [Field Λ] (hv : ∀ T : DerivedTensorData Λ, DualityFunctoriality T) : TransposeArrowVanishing Λ := by
  intro T X X' F G W z j _ ω w hw i _ o _ e _ he A A' E L π d ε ρ hπ hε hA hρ H a c hc
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i j
  obtain ⟨lo, hi, hlo, hhi⟩ := hA
  have g₁ : ((derivedEtalePullback Λ i).obj A).IsGE lo := EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree i A) lo lo (add_zero lo)
  have g₂ : ((derivedEtalePullback Λ i).obj A).IsLE hi := EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree i A) hi hi (add_zero hi)
  obtain ⟨C, φ, hφ, hge, hle⟩ := exists_push_integral (i ≫ j) ((derivedEtalePullback Λ i).obj A)
  have g₃ := hge lo g₁
  have g₄ := hle hi g₂
  obtain ⟨b, hb⟩ := exists_b T (hv T) j i (A := A) hρ hφ
  have hT : IsClosed (Set.range (e ≫ i ≫ j)) := (e ≫ i ≫ j).isClosedEmbedding.isClosed_range
  obtain ⟨J, P, R, hs, hr, -, -⟩ := exists_res_tri hT C
  have hJ := vanOn_compl_range_of_isSub j i o e he hφ.vanOn_closed hs
  obtain ⟨ζ, rfl⟩ := (hφ.acyc a a (zero_add a)).2 c
  have cχ : ((DerivedArrowOver.tr A e i (e ≫ i) rfl).comp φ (e ≫ i ≫ j) 0 (by simp) (add_zero 0)).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) hφ.isCartesianOfDegree_closed _ _
  obtain ⟨φG, pG, -, wG⟩ := hr.exists_push (e ≫ i ≫ j) cχ
  have hb₀ : R.b.act ζ a (zero_add a) = 0 := by
    apply (pG.acyc a a (zero_add a)).1
    show φG.act (R.b.act ζ a (zero_add a)) a (zero_add a) = φG.act (0 : EtaleHypercohomology P a) a (zero_add a)
    rw [DerivedArrowOver.act_zero, DerivedArrowOver.act_act φG R.b ζ (Category.comp_id _) (zero_add a) (zero_add a) (add_zero 0), wG,
      ← DerivedArrowOver.act_act (DerivedArrowOver.tr A e i (e ≫ i) rfl) φ ζ (by simp) (zero_add a) (zero_add a) (add_zero 0)]
    exact hc
  have hb₁ : R.b.comp ζ (𝟙 X) a (Category.id_comp _) (zero_add a) = 0 := by
    rw [← DerivedArrowOver.act_id_map R.b ζ (zero_add a)]
    exact hb₀
  obtain ⟨ζ', hζ'⟩ := R.ex₂ a (done Λ X) ζ hb₁
  have hz : ∀ (m : ℤ) (v : DerivedArrowOver (𝟙 X) m z.ω C), v.comp R.a (𝟙 X) m (Category.id_comp _) (add_zero m) = 0 := by
    intro m v
    have cχ' : ((DerivedArrowOver.cartesianArrow o ω).comp w (o ≫ j) 0 rfl (add_zero 0)).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree o ω) hw _ _
    apply (key_bij_3g (o ≫ j) J hJ _ cχ' m).1
    obtain ⟨y, hy⟩ := (hb.bij (𝟙 X') j (Category.id_comp j) m m (add_zero m) _).2 (w.comp v j m)
    simp only at hy
    have h₀ := van_res T.toTD₀ π ε hπ hε H m y
    show ((DerivedArrowOver.cartesianArrow o ω).comp w (o ≫ j) 0).comp (v.comp R.a (𝟙 X) m) (o ≫ j) m = ((DerivedArrowOver.cartesianArrow o ω).comp w (o ≫ j) 0).comp 0 (o ≫ j) m
    rw [DerivedArrowOver.comp_zero, DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow o ω) w (v.comp R.a (𝟙 X) m) rfl (Category.comp_id j) (Category.comp_id _)
      (add_zero 0) (zero_add m) (zero_add m), ← DerivedArrowOver.comp_assoc w v R.a (Category.comp_id j) (Category.comp_id _)
      (Category.comp_id j) (zero_add m) (add_zero m) (add_zero m), ← hy, DerivedArrowOver.comp_assoc y b R.a (Category.id_comp j)
      (Category.comp_id j) (Category.comp_id j) (add_zero m) (add_zero 0) (add_zero m), ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow o ω) y
      (b.comp R.a j 0) (Category.comp_id o) (Category.id_comp j) rfl (zero_add m) (add_zero m) (add_zero m), h₀, DerivedArrowOver.zero_comp]
  have hζ : ζ = 0 := perf_zero z.t z.perf (lo := lo) (hi := hi) ζ fun v => by
    rw [DerivedArrowOver.act_id_map v ζ _, ← hζ', ← DerivedArrowOver.comp_assoc v R.a ζ' (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
      (add_zero _) (zero_add a) (by omega), hz, DerivedArrowOver.zero_comp]
  rw [hζ]
  exact DerivedArrowOver.act_zero _ _
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace BlowupTowerStages
variable {Λ : Type} [Field Λ] {S : SmallScheme₂} {r q : ℕ}
variable (Λ) in
structure Stage (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) where
  m : ℕ
  W : SmallScheme₂
  p : W ⟶ S
  C : Ch W r q m
  hW : C.IsUniversalBlowup p f h
  x : MixedExtension Λ W (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h))
theorem zer_fnv_eq_preimage (hA : MixedExtensionArrowCalculus Λ) {T T' : SmallScheme₂} {e : ℕ} (F : Fin e → Γ(S, ⊤)) {p : T ⟶ S} {p' : T' ⟶ S}
    {t : T' ⟶ T} (w : t ≫ p = p') : Zer (pullbackSectionTuple p' F) = t ⁻¹' Zer (pullbackSectionTuple p F) := by
  subst w
  rw [(hA.zer (t ≫ p) F).1, (hA.zer p F).1]
  ext y
  show (t ≫ p) y ∈ Zer F ↔ p (t y) ∈ Zer F
  rw [Scheme.Hom.comp_apply]
theorem isClosed_zer_fnv (hA : MixedExtensionArrowCalculus Λ) {T : SmallScheme₂} {e : ℕ} (p : T ⟶ S) (F : Fin e → Γ(S, ⊤)) :
    IsClosed (Zer (pullbackSectionTuple p F)) := by
  rw [(hA.zer p F).1]
  exact (hA.zer p F).2.preimage p.continuous
theorem step {l : ℕ} (hK : AffineTowerStalkVanishing Λ l) (hW : BlowupTowerProperties) (hA : MixedExtensionArrowCalculus Λ) (κ : Type) [Field κ] [IsAlgClosed κ]
    (hl : (l : κ) ≠ 0) [IsAffine S] (a : S ⟶ Sp κ) [LocallyOfFiniteType a]
    (f : Fin r → Γ(S, ⊤)) (h : Fin q → Γ(S, ⊤)) (L : Stage Λ f h) :
    ∃ (L' : Stage Λ f h) (t : L'.W ⟶ L.W), t ≫ L.p = L'.p ∧ ∀ α, L'.x.IsCanonicalArrow₂ L.x t α → IsZeroOnStalkCohomology α := by
  obtain ⟨m, hm, H⟩ := hK κ hl a f h L.p L.C L.hW L.x
  obtain ⟨W', p', C', hC'⟩ := hW.ex m f h
  obtain ⟨x'⟩ := hA.ex (Zer (pullbackSectionTuple p' f)) (Zer (pullbackSectionTuple p' h)) (isClosed_zer_fnv hA p' f) (isClosed_zer_fnv hA p' h)
  obtain ⟨t, ht, hT⟩ := hW.map L.C C' hm L.hW hC'.1
  exact ⟨⟨m, W', p', C', hC', x'⟩, t, ht, fun α hα => H p' C' t hC' ht hT x' α hα⟩
section tower
variable {f : Fin r → Γ(S, ⊤)} {h : Fin q → Γ(S, ⊤)}
def tow (next : Stage Λ f h → Stage Λ f h) (L₀ : Stage Λ f h) : ℕ → Stage Λ f h
  | 0 => L₀
  | i + 1 => next (tow next L₀ i)
def down (next : Stage Λ f h → Stage Λ f h) (tr : ∀ L, (next L).W ⟶ L.W) (L₀ : Stage Λ f h) :
    ∀ i, (tow next L₀ i).W ⟶ L₀.W
  | 0 => 𝟙 _
  | i + 1 => tr (tow next L₀ i) ≫ down next tr L₀ i
theorem down_p (next : Stage Λ f h → Stage Λ f h) (tr : ∀ L, (next L).W ⟶ L.W)
    (hp : ∀ L, tr L ≫ L.p = (next L).p) (L₀ : Stage Λ f h) (i : ℕ) :
    down next tr L₀ i ≫ L₀.p = (tow next L₀ i).p := by
  induction i with
  | zero => exact Category.id_comp _
  | succ i ih =>
    show (tr (tow next L₀ i) ≫ down next tr L₀ i) ≫ L₀.p = (next (tow next L₀ i)).p
    rw [Category.assoc, ih, hp]
theorem kill (hN : StNil Λ) (hA : MixedExtensionArrowCalculus Λ) (next : Stage Λ f h → Stage Λ f h)
    (tr : ∀ L, (next L).W ⟶ L.W) (hp : ∀ L, tr L ≫ L.p = (next L).p)
    (hz : ∀ L α, (next L).x.IsCanonicalArrow₂ L.x (tr L) α → IsZeroOnStalkCohomology α) (L₀ : Stage Λ f h) (c : ℕ) (hc : L₀.x.A.IsLE c)
    (x' : MixedExtension Λ (tow next L₀ (c + 1)).W (Zer (pullbackSectionTuple (tow next L₀ (c + 1)).p f)) (Zer (pullbackSectionTuple (tow next L₀ (c + 1)).p h)))
    (x : MixedExtension Λ S (Zer f) (Zer h)) (α) (hα : x'.IsCanonicalArrow₂ x (tow next L₀ (c + 1)).p α) : α = 0 := by
  have ar : ∀ i, ∃ a, (tow next L₀ (i + 1)).x.IsCanonicalArrow₂ (tow next L₀ i).x (tr (tow next L₀ i)) a := fun i =>
    (hA.arr _ _ _ (isClosed_zer_fnv hA _ h) (zer_fnv_eq_preimage hA f (hp _)) (zer_fnv_eq_preimage hA h (hp _))).exists
  choose a ha using ar
  obtain ⟨b₀, hb₀, -⟩ := hA.arr L₀.x L₀.x (𝟙 _) (isClosed_zer_fnv hA _ h) (zer_fnv_eq_preimage hA f (Category.id_comp _))
    (zer_fnv_eq_preimage hA h (Category.id_comp _))
  let β : ∀ i, DerivedArrowOver (down next tr L₀ i) 0 (tow next L₀ i).x.A L₀.x.A := fun i =>
    @Nat.rec (fun i => DerivedArrowOver (down next tr L₀ i) 0 (tow next L₀ i).x.A L₀.x.A) b₀
      (fun i b => (a i).comp b (down next tr L₀ (i + 1)) 0 rfl) i
  have hβ : ∀ i, (tow next L₀ i).x.IsCanonicalArrow₂ L₀.x (down next tr L₀ i) (β i) := by
    intro i
    induction i with
    | zero => exact hb₀
    | succ i ih => exact hA.comp _ _ _ rfl (a i) (β i) (ha i) ih
  have h0 : β (c + 1) = 0 := hN c (fun i => (tow next L₀ i).W) (fun i => tr (tow next L₀ i))
    (fun i => (tow next L₀ i).x.A) a (fun i => down next tr L₀ i) β (fun _ => rfl) hc
    (fun i => ⟨(hA.ge _).2.2.2, hz _ _ (ha i), rfl⟩)
  obtain ⟨γ, hγ, -⟩ := hA.arr L₀.x x L₀.p (hA.zer (𝟙 S) h).2 (hA.zer _ f).1 (hA.zer _ h).1
  obtain ⟨δ, hδ, -⟩ := hA.arr x' (tow next L₀ (c + 1)).x (𝟙 _) (isClosed_zer_fnv hA _ h)
    (zer_fnv_eq_preimage hA f (Category.id_comp _)) (zer_fnv_eq_preimage hA h (Category.id_comp _))
  have e₁ := hA.comp _ _ x (down_p next tr hp L₀ (c + 1)) (β (c + 1)) γ (hβ _) hγ
  have e₂ := hA.comp x' _ x (Category.id_comp _) δ _ hδ e₁
  rw [h0, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero] at e₂
  exact (hA.arr x' x _ (hA.zer (𝟙 S) h).2 (hA.zer _ f).1 (hA.zer _ h).1).unique hα e₂
end tower
end BlowupTowerStages
theorem stK2 (Λ : Type) [Field Λ] (l : ℕ) (hK : AffineTowerStalkVanishing Λ l) (hN : StNil Λ) (hW : BlowupTowerProperties) (hA : MixedExtensionArrowCalculus Λ)
    (hM : MixedExtensionConstructible Λ l) : StK2 Λ l := by
  intro κ _ _ hl S _ a _ r q f h
  obtain ⟨W, p, C, hC⟩ := hW.ex 0 f h
  obtain ⟨x⟩ := hA.ex (Zer (pullbackSectionTuple p f)) (Zer (pullbackSectionTuple p h)) (BlowupTowerStages.isClosed_zer_fnv hA p f) (BlowupTowerStages.isClosed_zer_fnv hA p h)
  obtain ⟨-, hft, hqc, hsep, -⟩ := hW.chart C hC
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace p
  have : W.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  have : IsQuasiCompactSeparated W := ⟨inferInstance, inferInstance⟩
  obtain ⟨-, -, ⟨⟨-, b, -, hb⟩, -⟩⟩ := hM κ hl (p ≫ a) x (BlowupTowerStages.isClosed_zer_fnv hA p h)
  choose next tr hp hz using BlowupTowerStages.step (Λ := Λ) hK hW hA κ hl a f h
  let L₀ : BlowupTowerStages.Stage Λ f h := ⟨0, W, p, C, hC, x⟩
  have hc : L₀.x.A.IsLE (b.toNat : ℤ) :=
    DerivedCategory.TStructure.t.isLE_of_le _ b _ (Int.self_le_toNat b)
  exact ⟨_, _, _, (BlowupTowerStages.tow next L₀ (b.toNat + 1)).C, (BlowupTowerStages.tow next L₀ (b.toNat + 1)).hW,
    fun x' x α hα => BlowupTowerStages.kill hN hA next tr hp hz L₀ b.toNat hc x' x α hα⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.AffineMixedExtensionVanishing
variable {Λ : Type} [Field Λ]

abbrev pt {R : Type} [CommRing R] (𝔭 : PrimeSpectrum R) : Sp R := 𝔭
abbrev pr {R : Type} [CommRing R] (x : Sp R) : PrimeSpectrum R := x

theorem isZero_of_isCartesianOfDegree_of_pullback {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree)
    (hz : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  have h1 : IsZero (K⟦(0 : ℤ)⟧) := hz.of_iso (asIso φ.hom).symm
  exact h1.of_iso ((shiftFunctorZero _ ℤ).app K).symm

theorem stalk_zero {A : Type} [CommRing A] [SH A] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (r : IsLocalRing.ResidueField A →+* Ω) (L : D Λ (Sp A)) (hL : Bdd L) (h : ∀ n, Subsingleton (EtaleHypercohomology L n)) :
    IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)))).obj L) := by
  refine (isZero_iff_hypercohomology _).2 fun n => ?_
  have := h n
  exact ((acycMap_sh (Λ := Λ) A r L hL) n n (zero_add n)).2.subsingleton

theorem asIdeal_spm_eq_comap {R E : Type} [CommRing R] [CommRing E] (ψ : R →+* E) (y : PrimeSpectrum E) :
    (pr (specMapOfRingHom₂ ψ (pt y))).asIdeal = Ideal.comap ψ y.asIdeal := rfl

theorem exists_sq {R E : Type} [CommRing R] [CommRing E] (ψ : R →+* E) (s : R) {V : SmallScheme₂} (k : V ⟶ Sp R)
    [IsOpenImmersion k] (hk : ∀ 𝔭 : PrimeSpectrum R, pt 𝔭 ∈ Set.range k ↔ s ∉ 𝔭.asIdeal) :
    ∃ ι : Sp (Localization.Away (ψ s)) ⟶ V,
      IsPullback ι (specMapOfRingHom₂ (algebraMap E (Localization.Away (ψ s)))) k (specMapOfRingHom₂ ψ) := by
  let e := algebraMap E (Localization.Away (ψ s))
  have : IsOpenImmersion (specMapOfRingHom₂ e) := IsOpenImmersion.of_isLocalization (ψ s)
  have hr : ∀ 𝔮 : PrimeSpectrum E, pt 𝔮 ∈ Set.range (specMapOfRingHom₂ e) ↔ ψ s ∉ 𝔮.asIdeal := by
    intro 𝔮
    have := PrimeSpectrum.localization_away_comap_range (Localization.Away (ψ s)) (ψ s)
    have h2 : 𝔮 ∈ Set.range (PrimeSpectrum.comap e) ↔ 𝔮 ∈ (PrimeSpectrum.basicOpen (ψ s) : Set _) := by rw [← this]
    exact h2
  have hsub : Set.range (specMapOfRingHom₂ e ≫ specMapOfRingHom₂ ψ) ⊆ Set.range k := by
    rintro _ ⟨x, rfl⟩
    refine (hk (pr ((specMapOfRingHom₂ e ≫ specMapOfRingHom₂ ψ) x))).2 ?_
    have h1 := (hr (pr (specMapOfRingHom₂ e x))).1 ⟨x, rfl⟩
    exact h1
  refine ⟨IsOpenImmersion.lift k (specMapOfRingHom₂ e ≫ specMapOfRingHom₂ ψ) hsub, ?_⟩
  refine IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ _).symm ?_
  ext x
  have h3 := hk (pr (specMapOfRingHom₂ ψ x))
  have h4 := hr (pr x)
  exact h3.trans h4.symm

theorem pt_mem_zer_iff_mem_asIdeal (hA : MixedExtensionArrowCalculus Λ) {R : Type} [CommRing R] (s : R) (𝔭 : PrimeSpectrum R) :
    pt 𝔭 ∈ Zer (fun _ : Fin 1 => gf s) ↔ s ∈ 𝔭.asIdeal := by
  have h := hA.commonZeros_spec (fun _ : Fin 1 => s)
  have h2 : pt 𝔭 ∈ Zer (globalSectionFamily (fun _ : Fin 1 => s)) ↔ 𝔭 ∈ PrimeSpectrum.zeroLocus (Set.range fun _ : Fin 1 => s) := by
    rw [h]
    exact Iff.rfl
  refine h2.trans ?_
  simp [PrimeSpectrum.mem_zeroLocus]

theorem vanish (hK1 : StK1 Λ) (hA : MixedExtensionArrowCalculus Λ) {R : Type} [CommRing R] (s : R) {N : Set (Sp R)} (J : Ideal R)
    (hJ : J ≤ Ideal.span {s} * J)
    (hN : ∀ 𝔭 : PrimeSpectrum R, s ∉ 𝔭.asIdeal → J ≤ 𝔭.asIdeal → pt 𝔭 ∈ N)
    (y : MixedExtension Λ (Sp R) (Zer (fun _ : Fin 1 => gf s)) N) : IsZero y.A := by
  have : IsQuasiCompactSeparated (Sp R) := ⟨inferInstance, inferInstance⟩
  have hqs : IsQuasiCompactSeparated y.V := hA.qs _ y
  refine isZero_of_small _ fun z _ => ?_
  by_cases hz : z.pt ∈ Zer (fun _ : Fin 1 => gf s) ∩ N
  swap
  · exact y.hρ.1 z hz
  refine isZero_of_isCartesianOfDegree_of_pullback (y.hρ.2 z hz) ?_
  obtain ⟨E, _, _, g, r, hpe, hg, -⟩ := exists_strLoc z
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* E, specMapOfRingHom₂ ψ = g :=
    ⟨(Spec.preimage g).hom, by
      change Spec.map (CommRingCat.ofHom (Spec.preimage g).hom) = g
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  have hk : ∀ 𝔭 : PrimeSpectrum R, pt 𝔭 ∈ Set.range y.k ↔ s ∉ 𝔭.asIdeal := by
    intro 𝔭
    rw [y.hk]
    exact not_congr (pt_mem_zer_iff_mem_asIdeal hA s 𝔭)
  obtain ⟨ι, sq⟩ := exists_sq ψ s y.k hk
  let e := algebraMap E (Localization.Away (ψ s))
  have hσ : ψ s ∈ IsLocalRing.maximalIdeal E := by
    have h1 : s ∈ (pr z.pt).asIdeal := (pt_mem_zer_iff_mem_asIdeal hA s _).1 hz.1
    have e1 : z.pt = specMapOfRingHom₂ ψ (specMapOfRingHom₂ (r.comp (IsLocalRing.residue E)) (IsLocalRing.closedPoint z.Ω)) := by
      unfold GPt.pt
      rw [← hg]
      rfl
    rw [e1] at h1
    have h2 : r (IsLocalRing.residue E (ψ s)) ∈ IsLocalRing.maximalIdeal z.Ω := h1
    have h3 : r (IsLocalRing.residue E (ψ s)) = 0 := by
      simpa using h2
    have h4 : IsLocalRing.residue E (ψ s) = 0 := by
      simpa using h3
    exact (IsLocalRing.residue_eq_zero_iff _).1 h4
  have hJ0 : y.J.IsGE 0 := (hA.ge y).1
  have hBJ : Bdd y.J := ⟨0, hJ0⟩
  have hBM : Bdd y.M := y.hφ.bdd hBJ
  obtain ⟨φ', hφ'⟩ := exists_isBC sq y.φ (DerivedArrowOver.cartesianArrow ι y.J) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ ψ) y.M) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hpush : φ'.IsPush := bcAlong_of_isProEt y.k (specMapOfRingHom₂ ψ) hpe φ' y.φ _ _ hφ' hBJ y.hφ
  have hBK : Bdd ((derivedEtalePullback Λ ι).obj y.J) := (DerivedArrowOver.cart_isCartesianOfDegree ι y.J).bdd hBJ
  have hBL : Bdd ((derivedEtalePullback Λ (specMapOfRingHom₂ ψ)).obj y.M) := (DerivedArrowOver.cart_isCartesianOfDegree _ y.M).bdd hBM
  have hvan : VanOn ((derivedEtalePullback Λ ι).obj y.J) (PrimeSpectrum.zeroLocus ((J.map ψ).map e)) := by
    intro u hu
    have hu' := (PrimeSpectrum.mem_zeroLocus _ _).1 hu
    have hN' := hN (pr (specMapOfRingHom₂ ψ (specMapOfRingHom₂ e u.pt))) (fun hs => (pr u.pt).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hs (IsLocalization.Away.algebraMap_isUnit (ψ s))))
      (fun x hx => hu' (Ideal.mem_map_of_mem e (Ideal.mem_map_of_mem ψ hx)))
    have e2 : y.k ((u.x ≫ ι) (IsLocalRing.closedPoint u.Ω)) = specMapOfRingHom₂ ψ (specMapOfRingHom₂ e u.pt) := by
      have : (u.x ≫ ι ≫ y.k) (IsLocalRing.closedPoint u.Ω) = (u.x ≫ specMapOfRingHom₂ e ≫ specMapOfRingHom₂ ψ) (IsLocalRing.closedPoint u.Ω) := by
        rw [sq.w]
      exact this
    have hz2 := y.hι.1 ⟨u.Ω, u.x ≫ ι⟩ (by
      change y.k ((u.x ≫ ι) (IsLocalRing.closedPoint u.Ω)) ∈ N
      rw [e2]
      exact hN')
    exact hz2.of_iso ((derivedPullbackCompIso Λ u.x ι _ rfl).app y.J)
  have hK := hK1 E (ψ s) (J.map ψ) hσ (by
    have := Ideal.map_mono (f := ψ) hJ
    rwa [Ideal.map_mul, Ideal.map_span, Set.image_singleton] at this) _ hBK hvan
  have hL : ∀ n, Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (specMapOfRingHom₂ ψ)).obj y.M) n) := fun n => by
    have := hK n
    exact (hpush.acyc n n (zero_add n)).1.subsingleton
  have hz0 := stalk_zero r _ hBL hL
  exact hz0.of_iso ((derivedPullbackCompIso Λ _ _ _ hg).app y.M).symm

theorem vanish' (hK1 : StK1 Λ) (hA : MixedExtensionArrowCalculus Λ) {R : Type} [CommRing R] (s : R) {P N : Set (Sp R)} (J : Ideal R)
    (hP : P = Zer (fun _ : Fin 1 => gf s)) (hJ : J ≤ Ideal.span {s} * J)
    (hN : ∀ 𝔭 : PrimeSpectrum R, s ∉ 𝔭.asIdeal → J ≤ 𝔭.asIdeal → pt 𝔭 ∈ N) (y : MixedExtension Λ (Sp R) P N) : IsZero y.A := by
  subst hP
  exact vanish hK1 hA s J hJ hN y

end EtaleDuality.AffineMixedExtensionVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.StalkVanishingCover
variable {Λ : Type} [CommRing Λ]

theorem ca {E F G H : SmallScheme₂} {e : E ⟶ F} {f : F ⟶ G} {g : G ⟶ H} {J : D Λ E} {K : D Λ F} {L : D Λ G} {M : D Λ H}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : E ⟶ G} {fg : F ⟶ H} {efg : E ⟶ H} (h₁ : e ≫ f = ef)
    (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by simp) (by simp) (by simp)

theorem stalk_arrow_act_eq_zero {S' S : SmallScheme₂} {g : S' ⟶ S} {K : D Λ S'} {L : D Λ S} {α : DerivedArrowOver g 0 K L} (h : IsZeroOnStalkCohomology α) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] (y : Sp Ω ⟶ S') (z : Sp Ω ⟶ S) (e : y ≫ g = z)
    (β : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((derivedEtalePullback Λ y).obj K) ((derivedEtalePullback Λ z).obj L))
    (hβ : β.comp (DerivedArrowOver.cartesianArrow z L) z 0 = (DerivedArrowOver.cartesianArrow y K).comp α z 0 e) (n : ℤ) (c : EtaleHypercohomology ((derivedEtalePullback Λ z).obj L) n) :
    β.act c n = 0 := by
  subst e
  exact h ⟨Ω, y⟩ β hβ n c

theorem stalk {S' S : SmallScheme₂} {g : S' ⟶ S} {K : D Λ S'} {L : D Λ S} (α : DerivedArrowOver g 0 K L) {Ω : Type} [Field Ω]
    (y : Sp Ω ⟶ S') (z : Sp Ω ⟶ S) (e : y ≫ g = z) :
    ∃ β : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((derivedEtalePullback Λ y).obj K) ((derivedEtalePullback Λ z).obj L),
      β.comp (DerivedArrowOver.cartesianArrow z L) z 0 = (DerivedArrowOver.cartesianArrow y K).comp α z 0 e :=
  ((DerivedArrowOver.cart_isCartesianOfDegree z L).bij (𝟙 _) z (by simp) 0 0 (by simp) _).2 _

theorem stalk_arrow_comp_factor {T T₁ X : SmallScheme₂} {g₁ : T ⟶ T₁} {g₂ : T₁ ⟶ X} {fg : T ⟶ X} (hfg : g₁ ≫ g₂ = fg) {K : D Λ T} {K₁ : D Λ T₁}
    {L : D Λ X} (β : DerivedArrowOver g₁ 0 K K₁) (α : DerivedArrowOver g₂ 0 K₁ L) (y : GPt T)
    (γ : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 ((derivedEtalePullback Λ y.x).obj K) ((derivedEtalePullback Λ (y.x ≫ fg)).obj L))
    (hγ : γ.comp (DerivedArrowOver.cartesianArrow (y.x ≫ fg) L) (y.x ≫ fg) 0 = (DerivedArrowOver.cartesianArrow y.x K).comp (β.comp α fg 0 hfg) (y.x ≫ fg) 0) :
    ∃ (e₂ : (y.x ≫ g₁) ≫ g₂ = y.x ≫ fg) (b : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 ((derivedEtalePullback Λ y.x).obj K) ((derivedEtalePullback Λ (y.x ≫ g₁)).obj K₁))
      (a : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 ((derivedEtalePullback Λ (y.x ≫ g₁)).obj K₁) ((derivedEtalePullback Λ (y.x ≫ fg)).obj L)),
      b.comp (DerivedArrowOver.cartesianArrow (y.x ≫ g₁) K₁) (y.x ≫ g₁) 0 = (DerivedArrowOver.cartesianArrow y.x K).comp β (y.x ≫ g₁) 0 ∧
      a.comp (DerivedArrowOver.cartesianArrow (y.x ≫ fg) L) (y.x ≫ fg) 0 = (DerivedArrowOver.cartesianArrow (y.x ≫ g₁) K₁).comp α (y.x ≫ fg) 0 e₂ ∧
      γ = b.comp a (𝟙 _) 0 := by
  have e₂ : (y.x ≫ g₁) ≫ g₂ = y.x ≫ fg := by rw [Category.assoc, hfg]
  obtain ⟨b, hb⟩ := stalk β y.x (y.x ≫ g₁) rfl
  obtain ⟨a, ha⟩ := stalk α (y.x ≫ g₁) (y.x ≫ fg) e₂
  have key : γ = b.comp a (𝟙 _) 0 := by
    refine ((DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ fg) L).bij (𝟙 _) (y.x ≫ fg) (by simp) 0 0 (by simp) _).1 ?_
    change γ.comp _ _ 0 _ _ = (b.comp a (𝟙 _) 0).comp _ _ 0 _ _
    rw [hγ, ← ca (DerivedArrowOver.cartesianArrow y.x K) β α (ef := y.x ≫ g₁) (fg := fg) (efg := y.x ≫ fg) rfl hfg e₂ rfl, ← hb,
      ca b (DerivedArrowOver.cartesianArrow (y.x ≫ g₁) K₁) α (ef := y.x ≫ g₁) (fg := y.x ≫ fg) (efg := y.x ≫ fg) (by simp) e₂ (by rw [Category.assoc, hfg]) (by simp), ← ha,
      ca b a (DerivedArrowOver.cartesianArrow (y.x ≫ fg) L) (ef := 𝟙 _) (fg := y.x ≫ fg) (efg := y.x ≫ fg) (by simp) (by simp) (by simp) (by simp)]
  exact ⟨e₂, b, a, hb, ha, key⟩

theorem isZeroOnStalkCohomology_comp_of_right {T T₁ X : SmallScheme₂} {g₁ : T ⟶ T₁} {g₂ : T₁ ⟶ X} {fg : T ⟶ X} (hfg : g₁ ≫ g₂ = fg) {K : D Λ T} {K₁ : D Λ T₁}
    {L : D Λ X} (β : DerivedArrowOver g₁ 0 K K₁) (α : DerivedArrowOver g₂ 0 K₁ L) (h : IsZeroOnStalkCohomology α) : IsZeroOnStalkCohomology (β.comp α fg 0 hfg) := by
  intro y γ hγ n c
  obtain ⟨e₂, b, a, hb, ha, key⟩ := stalk_arrow_comp_factor hfg β α y γ hγ
  have h0 := stalk_arrow_act_eq_zero h (y.x ≫ g₁) (y.x ≫ fg) e₂ a ha n c
  rw [key, ← DerivedArrowOver.act_act b a c (a := n) (b := n) (d := 0) (by simp) (by simp) (by simp) (by simp), h0]
  exact (DerivedArrowOver.actLinearMap b n n).map_zero

theorem isZeroOnStalkCohomology_comp_of_left {T T₁ X : SmallScheme₂} {g₁ : T ⟶ T₁} {g₂ : T₁ ⟶ X} {fg : T ⟶ X} (hfg : g₁ ≫ g₂ = fg) {K : D Λ T} {K₁ : D Λ T₁}
    {L : D Λ X} (β : DerivedArrowOver g₁ 0 K K₁) (α : DerivedArrowOver g₂ 0 K₁ L) (h : IsZeroOnStalkCohomology β) : IsZeroOnStalkCohomology (β.comp α fg 0 hfg) := by
  intro y γ hγ n c
  obtain ⟨e₂, b, a, hb, ha, key⟩ := stalk_arrow_comp_factor hfg β α y γ hγ
  rw [key, ← DerivedArrowOver.act_act b a c (a := n) (b := n) (d := 0) (by simp) (by simp) (by simp) (by simp)]
  exact stalk_arrow_act_eq_zero h y.x (y.x ≫ g₁) rfl b hb n _

theorem stalk_arrow_act_eq_zero_of_cartesian {A T X : SmallScheme₂} {u : A ⟶ T} {t : T ⟶ X} {K₀ : D Λ A} {K : D Λ T} {L : D Λ X} (αu : DerivedArrowOver u 0 K₀ K)
    (hu : αu.IsCartesianOfDegree) (α : DerivedArrowOver t 0 K L) (H : IsZeroOnStalkCohomology (αu.comp α (u ≫ t) 0 rfl)) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (y' : Sp Ω ⟶ A) (β : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((derivedEtalePullback Λ (y' ≫ u)).obj K) ((derivedEtalePullback Λ ((y' ≫ u) ≫ t)).obj L))
    (hβ : β.comp (DerivedArrowOver.cartesianArrow ((y' ≫ u) ≫ t) L) ((y' ≫ u) ≫ t) 0 = (DerivedArrowOver.cartesianArrow (y' ≫ u) K).comp α ((y' ≫ u) ≫ t) 0)
    (n : ℤ) (c : EtaleHypercohomology ((derivedEtalePullback Λ ((y' ≫ u) ≫ t)).obj L) n) : β.act c n = 0 := by
  obtain ⟨θ, hθ⟩ := stalk αu y' (y' ≫ u) rfl
  have hθc : θ.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (ψ := DerivedArrowOver.cartesianArrow (y' ≫ u) K) (fg := y' ≫ u) (k := 0) (by simp) (by simp) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    rw [hθ]
    exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hu _ _
  have hθa := (DerivedArrowOver.isCartesianOfDegree_iff_acyc θ).1 hθc
  have e₂ : y' ≫ u ≫ t = (y' ≫ u) ≫ t := by simp
  have h0 := stalk_arrow_act_eq_zero H y' ((y' ≫ u) ≫ t) e₂ (θ.comp β (𝟙 _) 0) (by
    rw [ca θ β (DerivedArrowOver.cartesianArrow ((y' ≫ u) ≫ t) L) (ef := 𝟙 _) (fg := (y' ≫ u) ≫ t) (efg := (y' ≫ u) ≫ t) (by simp) (by simp)
        (by simp) (by simp), hβ,
      ← ca θ (DerivedArrowOver.cartesianArrow (y' ≫ u) K) α (ef := y' ≫ u) (fg := (y' ≫ u) ≫ t) (efg := (y' ≫ u) ≫ t) (by simp) rfl rfl (by simp),
      hθ, ca (DerivedArrowOver.cartesianArrow y' K₀) αu α (ef := y' ≫ u) (fg := u ≫ t) (efg := (y' ≫ u) ≫ t) rfl rfl rfl e₂]) n c
  rw [← DerivedArrowOver.act_act θ β c (a := n) (b := n) (d := 0) (by simp) (by simp) (by simp) (by simp)] at h0
  refine (hθa n n (by simp)).1 ?_
  change θ.act _ n _ = θ.act 0 n _
  rw [h0]
  exact ((DerivedArrowOver.actLinearMap θ n n).map_zero).symm

theorem isZeroOnStalkCohomology_of_cover {T X : SmallScheme₂} {t : T ⟶ X} {K : D Λ T} {L : D Λ X} (α : DerivedArrowOver t 0 K L)
    (H : ∀ x : T, ∃ (A : SmallScheme₂) (u : A ⟶ T) (_ : IsOpenImmersion u) (K₀ : D Λ A) (αu : DerivedArrowOver u 0 K₀ K),
      x ∈ Set.range u ∧ αu.IsCartesianOfDegree ∧ IsZeroOnStalkCohomology (αu.comp α (u ≫ t) 0 rfl)) : IsZeroOnStalkCohomology α := by
  rintro ⟨Ω, x⟩ β hβ n c
  obtain ⟨A, u, _, K₀, αu, hr, hc, hz⟩ := H (x (IsLocalRing.closedPoint Ω))
  have hsub : Set.range x ⊆ Set.range u := by
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (IsLocalRing.closedPoint Ω)]
  obtain ⟨y', rfl⟩ : ∃ y', y' ≫ u = x := ⟨IsOpenImmersion.lift u x hsub, IsOpenImmersion.lift_fac _ _ _⟩
  exact stalk_arrow_act_eq_zero_of_cartesian αu hc α hz y' β hβ n c

section via
variable {Λ' : Type} [Field Λ']

theorem isZeroOnStalkCohomology_of_factor (hA : MixedExtensionArrowCalculus Λ') {X T₁ T : SmallScheme₂} {P N : Set X} (x : MixedExtension Λ' X P N) (hPc : IsClosed P) (hNc : IsClosed N)
    (g₂ : T₁ ⟶ X) (g₁ : T ⟶ T₁) (fg : T ⟶ X) (hfg : g₁ ≫ g₂ = fg)
    (H : ∀ (x₁ : MixedExtension Λ' T₁ (g₂ ⁻¹' P) (g₂ ⁻¹' N)) (α), x₁.IsCanonicalArrow₂ x g₂ α → IsZeroOnStalkCohomology α) {P' N' : Set T}
    (x' : MixedExtension Λ' T P' N') (hP : P' = fg ⁻¹' P) (hN : N' = fg ⁻¹' N) (α) (h : x'.IsCanonicalArrow₂ x fg α) : IsZeroOnStalkCohomology α := by
  subst hfg
  have cl : ∀ {Q : Set X}, IsClosed Q → IsClosed (g₂ ⁻¹' Q) := fun hQ => hQ.preimage g₂.continuous
  obtain ⟨x₁⟩ := hA.ex (g₂ ⁻¹' P) (g₂ ⁻¹' N) (cl hPc) (cl hNc)
  obtain ⟨α₁, h₁, -⟩ := hA.arr x₁ x g₂ hNc rfl rfl
  obtain ⟨β, hβ, -⟩ := hA.arr x' x₁ g₁ (cl hNc) hP hN
  have h₂ := hA.comp x' x₁ x rfl β α₁ hβ h₁
  rw [(hA.arr x' x (g₁ ≫ g₂) hNc hP hN).unique h h₂]
  exact isZeroOnStalkCohomology_comp_of_right rfl _ _ (H _ _ h₁)
end via

end EtaleDuality.StalkVanishingCover
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.MixedExtensionArrowUniqueness
variable {Λ : Type} [CommRing Λ] {S S' : SmallScheme₂}

theorem mixedExtension_isClosed {P N : Set S} (x : MixedExtension Λ S P N) : IsClosed P := by
  have h := x.k.isOpenEmbedding.isOpen_range
  rw [x.hk] at h
  exact isOpen_compl_iff.1 h

theorem exists_base {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S)
    (hP : P' = g ⁻¹' P) : ∃ g₀ : x'.V ⟶ x.V, g₀ ≫ x.k = x'.k ≫ g := by
  subst hP
  have hr : Set.range (x'.k ≫ g) ⊆ Set.range x.k := by
    rintro _ ⟨v, rfl⟩
    have h1 : x'.k v ∈ Set.range x'.k := ⟨v, rfl⟩
    rw [x'.hk] at h1
    rw [x.hk]
    simpa using h1
  exact ⟨IsOpenImmersion.lift x.k (x'.k ≫ g) hr, IsOpenImmersion.lift_fac _ _ _⟩

theorem base_isPullback {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S)
    (hP : P' = g ⁻¹' P) {g₀ : x'.V ⟶ x.V} (w : g₀ ≫ x.k = x'.k ≫ g) : IsPullback g₀ x'.k x.k g := by
  subst hP
  refine IsOpenImmersion.isPullback g₀ x'.k x.k g w.symm ?_
  ext y
  have h1 : y ∈ Set.range x'.k ↔ g y ∈ Set.range x.k := by
    rw [x'.hk, x.hk]; rfl
  simpa using h1.symm

theorem base_sets {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S)
    (hN' : N' = g ⁻¹' N) {g₀ : x'.V ⟶ x.V} (w : g₀ ≫ x.k = x'.k ≫ g) :
    x'.k ⁻¹' N' = g₀ ⁻¹' (x.k ⁻¹' N) := by
  subst hN'
  ext v
  have h := congrArg (fun t => t v) w
  simp only [Scheme.Hom.comp_apply] at h
  simp only [Set.mem_preimage, h]

theorem existsUnique_mixedExtension_arrow {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S)
    (hN : IsClosed N) (hP : P' = g ⁻¹' P) (hN' : N' = g ⁻¹' N) : ∃! α, x'.IsCanonicalArrow₂ x g α := by
  subst hP hN'
  obtain ⟨g₀, w⟩ := exists_base x' x g rfl
  have hNc : IsClosed (g ⁻¹' N) := hN.preimage g.continuous
  have hT : IsClosed (x'.k ⁻¹' (g ⁻¹' N)) := hNc.preimage x'.k.continuous
  have hs : x'.k ⁻¹' (g ⁻¹' N) ⊆ g₀ ⁻¹' (x.k ⁻¹' N) := (base_sets x' x g rfl w).le
  obtain ⟨a, ha, ua⟩ := IsSub.lift (DerivedArrowOver.u g₀) x'.hι x.hι hT hs
  obtain ⟨b, hb⟩ := (x'.hφ.bij g (x'.k ≫ g) rfl 0 0 (by simp) x.M).2 (a.comp x.φ (x'.k ≫ g) 0 w)
  have hPN : IsClosed (g ⁻¹' P ∩ g ⁻¹' N) := (mixedExtension_isClosed x').inter hNc
  have hsub : g ⁻¹' P ∩ g ⁻¹' N ⊆ g ⁻¹' (P ∩ N) := fun _ h => h
  obtain ⟨α, hα, uα⟩ := IsRes.lift b x'.hρ x.hρ hPN hsub
  refine ⟨α, ⟨g₀, w, a, b, ha, hb, hα⟩, ?_⟩
  rintro α' ⟨g₁, w₁, a₁, b₁, h1, h2, h3⟩
  obtain rfl : g₁ = g₀ := (cancel_mono x.k).1 (w₁.trans w.symm)
  obtain rfl := ua a₁ h1
  obtain rfl : b₁ = b := (x'.hφ.bij g (x'.k ≫ g) rfl 0 0 (by simp) x.M).1 (h2.trans hb.symm)
  exact uα α' h3

end EtaleDuality.MixedExtensionArrowUniqueness
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.MixedExtensionArrowComp
open EtaleDuality.MixedExtensionArrowUniqueness
variable {Λ : Type} [CommRing Λ] {S S' S'' : SmallScheme₂}

theorem assoc_zero {A B C E : SmallScheme₂} {e : A ⟶ B} {f : B ⟶ C} {g : C ⟶ E} {J : D Λ A} {K : D Λ B} {L : D Λ C} {M : D Λ E}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : A ⟶ C} {fg : B ⟶ E} {efg : A ⟶ E}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)

theorem mixedExtension_arrow_comp {P N : Set S} {P' N' : Set S'} {P'' N'' : Set S''} (x'' : MixedExtension Λ S'' P'' N'') (x' : MixedExtension Λ S' P' N')
    (x : MixedExtension Λ S P N) {f : S'' ⟶ S'} {g : S' ⟶ S} {fg : S'' ⟶ S} (h : f ≫ g = fg) (α β) (hα : x''.IsCanonicalArrow₂ x' f α)
    (hβ : x'.IsCanonicalArrow₂ x g β) : x''.IsCanonicalArrow₂ x fg (α.comp β fg 0) := by
  subst h
  obtain ⟨f₀, w₁, a₁, b₁, p1, p2, p3⟩ := hα
  obtain ⟨g₀, w₂, a₂, b₂, q1, q2, q3⟩ := hβ
  have w : (f₀ ≫ g₀) ≫ x.k = x''.k ≫ f ≫ g := by
    rw [Category.assoc, w₂, ← Category.assoc, w₁, Category.assoc]
  refine ⟨f₀ ≫ g₀, w, a₁.comp a₂ (f₀ ≫ g₀) 0, b₁.comp b₂ (f ≫ g) 0, ?_, ?_, ?_⟩
  · rw [← assoc_zero x''.ι a₁ a₂ (ef := f₀) (fg := f₀ ≫ g₀) (efg := f₀ ≫ g₀) (Category.id_comp _) rfl rfl
      (Category.id_comp _), p1,
      assoc_zero (DerivedArrowOver.u f₀) x'.ι a₂ (ef := f₀) (fg := g₀) (efg := f₀ ≫ g₀) (Category.comp_id _) (Category.id_comp _) rfl rfl,
      q1, ← assoc_zero (DerivedArrowOver.u f₀) (DerivedArrowOver.u g₀) x.ι (ef := f₀ ≫ g₀) (fg := g₀) (efg := f₀ ≫ g₀) rfl (Category.comp_id _)
      (Category.comp_id _) rfl, DerivedArrowOver.cst_comp]
  · rw [← assoc_zero x''.φ b₁ b₂ (ef := x''.k ≫ f) (fg := f ≫ g) (efg := x''.k ≫ f ≫ g) rfl rfl (Category.assoc _ _ _) rfl,
      p2, assoc_zero a₁ x'.φ b₂ (ef := x''.k ≫ f) (fg := x'.k ≫ g) (efg := x''.k ≫ f ≫ g) w₁ rfl (Category.assoc _ _ _)
      (by rw [← Category.assoc, w₁, Category.assoc]),
      q2, ← assoc_zero a₁ a₂ x.φ (ef := f₀ ≫ g₀) (fg := x'.k ≫ g) (efg := x''.k ≫ f ≫ g) rfl w₂ w
      (by rw [← Category.assoc, w₁, Category.assoc])]
  · rw [assoc_zero α β x.ρ (ef := f ≫ g) (fg := g) (efg := f ≫ g) rfl (Category.comp_id _) (Category.comp_id _) rfl,
      q3, ← assoc_zero α x'.ρ b₂ (ef := f) (fg := g) (efg := f ≫ g) (Category.comp_id _) (Category.id_comp _) rfl rfl,
      p3, assoc_zero x''.ρ b₁ b₂ (ef := f) (fg := f ≫ g) (efg := f ≫ g) (Category.id_comp _) rfl rfl (Category.id_comp _)]

theorem nonempty_mixedExtension (P N : Set S) (hP : IsClosed P) (hN : IsClosed N) : Nonempty (MixedExtension Λ S P N) := by
  let U : S.Opens := ⟨Pᶜ, hP.isOpen_compl⟩
  have hk : Set.range U.ι = Pᶜ := Scheme.Opens.range_ι U
  have hT : IsClosed (U.ι ⁻¹' N) := hN.preimage U.ι.continuous
  obtain ⟨J, Q, R, hs, -, -, -⟩ := exists_res_tri hT (done Λ U)
  have : J.IsGE 0 := IsSub.isGE hs 0
  obtain ⟨M, φ, -, hφ⟩ := DerivedArrowOver.exists_push U.ι J 0
  obtain ⟨J₂, A, R', -, hρ, -, -⟩ := exists_res_tri (hP.inter hN) M
  exact ⟨{ V := U, k := U.ι, hk := hk, J := J, ι := R.a, hι := hs, M := M, φ := φ, hφ := hφ, A := A, ρ := R'.b, hρ := hρ }⟩

theorem mixedExtension_degree_bounds {P N : Set S} (x : MixedExtension Λ S P N) : x.J.IsGE 0 ∧ x.J.IsLE 0 ∧ x.M.IsGE 0 ∧ x.A.IsGE 0 := by
  have h1 : x.J.IsGE 0 := IsSub.isGE x.hι 0
  have h2 : x.M.IsGE 0 := push_isGE x.hφ 0
  exact ⟨h1, IsSub.isLE x.hι 0, h2, IsRes.isGE x.hρ 0⟩

theorem mixedExtension_arrow_isCartesianOfDegree {P N : Set S} {P' N' : Set S'} (x' : MixedExtension Λ S' P' N') (x : MixedExtension Λ S P N) (g : S' ⟶ S) (α)
    (hP : P' = g ⁻¹' P) (hN' : N' = g ⁻¹' N) (hα : x'.IsCanonicalArrow₂ x g α) (hbc : BCAlong Λ x.k g) : α.IsCartesianOfDegree := by
  subst hP hN'
  obtain ⟨g₀, w, a, b, h1, h2, h3⟩ := hα
  have sq := base_isPullback x' x g rfl w
  have hJ : IsSub (g₀ ⁻¹' (x.k ⁻¹' N)) x'.ι := base_sets x' x g rfl w ▸ x'.hι
  have ca : a.IsCartesianOfDegree := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.u g₀) hJ x.hι (DerivedArrowOver.cst_isCartesianOfDegree _) h1
  obtain ⟨φ', hb⟩ := exists_isBC sq x.φ a (DerivedArrowOver.cartesianArrow g x.M) ca (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hB : Bdd x.J := ⟨0, (mixedExtension_degree_bounds x).1⟩
  have hp : φ'.IsPush := hbc φ' x.φ a _ hb hB x.hφ
  obtain ⟨e, he, he'⟩ := push_unique x'.hφ hp
  have key : ∀ (fg : x'.V ⟶ S) (t₁ : x'.k ≫ g = fg) (t₂ : g₀ ≫ x.k = fg),
      φ'.comp (DerivedArrowOver.cartesianArrow g x.M) fg 0 t₁ = a.comp x.φ fg 0 t₂ := by
    intro fg t₁ t₂
    subst t₂
    exact hb.w
  have hbe : b = e.comp (DerivedArrowOver.cartesianArrow g x.M) g 0 := by
    refine (x'.hφ.bij g (x'.k ≫ g) rfl 0 0 (by simp) x.M).1 ?_
    show x'.φ.comp b (x'.k ≫ g) 0 = x'.φ.comp (e.comp (DerivedArrowOver.cartesianArrow g x.M) g 0) (x'.k ≫ g) 0
    rw [h2, ← assoc_zero x'.φ e (DerivedArrowOver.cartesianArrow g x.M) (ef := x'.k) (fg := g) (efg := x'.k ≫ g) (Category.comp_id _)
      (Category.id_comp _) rfl rfl, he', key _ rfl w]
  have cb : b.IsCartesianOfDegree := hbe ▸ DerivedArrowOver.IsCartesianOfDegree.comp he (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  exact IsRes.lift_isCartesianOfDegree b (T := P ∩ N) x'.hρ x.hρ cb h3
end EtaleDuality.MixedExtensionArrowComp
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.ClassDiesInLimit
variable {Λ : Type} [CommRing Λ] {X T : SmallScheme₂}

theorem res_cart_act₃ (K : D Λ X) {T T' : SmallScheme₂} (a : T ⟶ X) (b : T' ⟶ T) (a' : T' ⟶ X) (h : b ≫ a = a') {n : ℤ} (c : EtaleHypercohomology K n) :
    PullbackHypercohomologyAlong.res ((DerivedArrowOver.cartesianArrow a K).act c n) b a' h = (DerivedArrowOver.cartesianArrow a' K).act c n := by
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act (DerivedArrowOver.tr K b a a' h) (DerivedArrowOver.cartesianArrow a K) c h (by omega) (by omega) (by omega : (0 : ℤ) + 0 = 0), DerivedArrowOver.tr_comp_cart_eq_cart]

theorem exists_etale_nhd_vanishing [IsQuasiCompactSeparated T] (K : D Λ T) (hK : Bdd K) (n : ℤ) (c : EtaleHypercohomology K n) (y : GPt T) (h : (DerivedArrowOver.cartesianArrow y.x K).act c n = 0) :
    ∃ (W : SmallScheme₂) (w : W ⟶ T) (_ : Etale w) (_ : IsAffine W), y.pt ∈ Set.range w ∧ (DerivedArrowOver.cartesianArrow w K).act c n = 0 := by
  obtain ⟨A, _, _, s, r, ⟨I, _, _, F, π, ⟨hc⟩, hF⟩, hs, -⟩ := exists_strLoc y
  have h0 : (DerivedArrowOver.cartesianArrow s K).act c n = 0 := by
    apply ((acycMap_sh A r).acyc (DerivedArrowOver.tr_isCartesianOfDegree K _ s y.x hs) ((DerivedArrowOver.cart_isCartesianOfDegree s K).bdd hK) n n (by simp)).1
    show DerivedArrowOver.act _ _ _ _ = DerivedArrowOver.act _ _ _ _
    rw [DerivedArrowOver.act_zero]
    exact (res_cart_act₃ K s _ y.x hs c).trans h
  have : ∀ i, IsQuasiCompactSeparated (F.obj i).left := fun i => over_isQuasiCompactSeparated_left (F.obj i) (hF i).2
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left := fun a => over_isAffineHom_left (F.map a) (hF _).2 (hF _).2
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  let p : Sp A ⟶ (F.obj i).left := (π.app i).left
  have hp : p ≫ (F.obj i).hom = s := Over.w (π.app i)
  obtain ⟨j, a, hj⟩ := lim_inj F (Cone.mk _ π) hc K hK n i ((DerivedArrowOver.cartesianArrow (F.obj i).hom K).act c n)
    ((res_cart_act₃ K _ p s hp c).trans h0)
  have hj' : (DerivedArrowOver.cartesianArrow (F.obj j).hom K).act c n = 0 := (res_cart_act₃ K _ _ _ (Over.w (F.map a)) c).symm.trans hj
  have := (hF j).1
  let pj : Sp A ⟶ (F.obj j).left := (π.app j).left
  have hpj : pj ≫ (F.obj j).hom = s := Over.w (π.app j)
  let z : (F.obj j).left := pj (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) (IsLocalRing.closedPoint y.Ω))
  have hz : (F.obj j).hom z = y.pt := by
    have e : specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ pj ≫ (F.obj j).hom = y.x := by rw [hpj, hs]
    exact congrArg (fun q : Sp y.Ω ⟶ T => q (IsLocalRing.closedPoint y.Ω)) e
  obtain ⟨O, hO, hzO, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  refine ⟨O, O.ι ≫ (F.obj j).hom, inferInstance, hO, ?_, ?_⟩
  · have : z ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact hzO
    obtain ⟨o, ho⟩ := this
    exact ⟨o, by rw [Scheme.Hom.comp_apply, ho, hz]⟩
  · rw [← res_cart_act₃ K (F.obj j).hom O.ι _ rfl c, hj']
    exact DerivedArrowOver.act_zero _ _

theorem exists_etale_nhds_act_eq_zero_of_stalk_zero [IsQuasiCompactSeparated T] (K : D Λ T) (hK : Bdd K) (n : ℤ) (c : EtaleHypercohomology K n) (p : T)
    (h : ∀ y : GPt T, y.pt = p → IsZero ((derivedEtalePullback Λ y.x).obj K)) :
    ∃ (W : SmallScheme₂) (w : W ⟶ T) (_ : Etale w) (_ : IsAffine W), p ∈ Set.range w ∧ (DerivedArrowOver.cartesianArrow w K).act c n = 0 := by
  obtain ⟨y, hy, -⟩ := exists_small p
  have := (isZero_iff_hypercohomology _).1 (h y hy) n
  obtain ⟨W, w, h1, h2, h3, h4⟩ := exists_etale_nhd_vanishing K hK n c y (Subsingleton.elim _ _)
  exact ⟨W, w, h1, h2, hy ▸ h3, h4⟩

theorem exists_etale_act_eq_zero_of_isLE [IsQuasiCompactSeparated T] (K : D Λ T) (hK : Bdd K) (b n : ℤ) [K.IsLE b] (hb : b < n) (c : EtaleHypercohomology K n) (p : T) :
    ∃ (W : SmallScheme₂) (w : W ⟶ T) (_ : Etale w) (_ : IsAffine W), p ∈ Set.range w ∧ (DerivedArrowOver.cartesianArrow w K).act c n = 0 := by
  obtain ⟨y, hy, -⟩ := exists_small p
  have hle : ((derivedEtalePullback Λ y.x).obj K).IsLE b := EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree y.x K) b b (by simp)
  have := (isLE_iff_hypercohomology _ b).1 hle n hb
  obtain ⟨W, w, h1, h2, h3, h4⟩ := exists_etale_nhd_vanishing K hK n c y (Subsingleton.elim _ _)
  exact ⟨W, w, h1, h2, hy ▸ h3, h4⟩

section lim
variable {I : Type} [SmallCategory I] [IsCofiltered I] (G : I ⥤ SmallScheme₂) (c : Cone G) (hc : IsLimit c)
  [∀ {i j} (a : i ⟶ j), IsAffineHom (G.map a)]
include hc
theorem exists_level_act_eq_zero_of_limit {l : I} {Y : SmallScheme₂} [IsQuasiCompactSeparated Y] (v : Y ⟶ G.obj l) (K : D Λ Y) (hK : Bdd K) (n : ℤ) (d : EtaleHypercohomology K n)
    (h : (DerivedArrowOver.cartesianArrow (pullback.snd (c.π.app l) v) K).act d n = 0) :
    ∃ (j : I) (a : j ⟶ l), (DerivedArrowOver.cartesianArrow (pullback.snd (G.map a) v) K).act d n = 0 := by
  let s : baseChangeDiagram G v ⟶ (Functor.const (Over l)).obj Y :=
    { app := fun j => pullback.snd (G.map j.hom) v
      naturality := fun j k a => (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm }
  have hp : ∀ j, (baseChangeCone G c v).π.app j ≫ s.app j = pullback.snd (c.π.app l) v := fun j =>
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have : Nonempty (Over l) := ⟨Over.mk (𝟙 l)⟩
  let H := Over.lift (baseChangeDiagram G v) s
  have hH := Over.isLimitLiftCone (baseChangeDiagram G v) s (baseChangeCone G c v) _ hp (baseChangeConeIsLimit G c hc v)
  have : ∀ j, IsQuasiCompactSeparated (H.obj j).left := fun j => qsBaseChangeDiagramObj G v j
  have : ∀ {j k} (a : j ⟶ k), IsAffineHom (H.map a).left := fun a => baseChangeDiagram_aff G v a
  let top : Over l := Over.mk (𝟙 l)
  obtain ⟨j, a, hj⟩ := lim_inj H _ hH K hK n top ((DerivedArrowOver.cartesianArrow (H.obj top).hom K).act d n)
    ((res_cart_act₃ K _ _ _ _ d).trans h)
  refine ⟨j.left, j.hom, ?_⟩
  exact (res_cart_act₃ K _ _ _ _ d).symm.trans hj
end lim
end EtaleDuality.ClassDiesInLimit
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.ActionVanishingLimit
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.ClassDiesInLimit
variable {Λ : Type} [CommRing Λ] {B S : SmallScheme₂} {P N : Set B}

theorem act_comp_degree_zero {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M)
    (fg : X ⟶ Z) (h : f ≫ g = fg) {n : ℤ} (c : EtaleHypercohomology M n) : (φ.comp ψ fg 0 h).act c n = φ.act (ψ.act c n) n :=
  (DerivedArrowOver.act_act φ ψ c h (by omega) (by omega) (by omega)).symm

theorem act_zero_of_fac {P' : Set S} {N' : Set S} (x'' : MixedExtension Λ S P' N') (x : MixedExtension Λ B P N) (g : S ⟶ B) (α) (hα : x''.IsCanonicalArrow₂ x g α)
    {n : ℤ} (τ : EtaleHypercohomology x.M n) {Y : SmallScheme₂} (q : Y ⟶ x.V) {K : D Λ Y} (ξ : DerivedArrowOver q 0 K x.J) (hξ : ξ.IsCartesianOfDegree)
    (hd : ξ.act (x.φ.act τ n) n = 0) (hfac : ∀ g₀ : x''.V ⟶ x.V, g₀ ≫ x.k = x''.k ≫ g → ∃ r : x''.V ⟶ Y, r ≫ q = g₀) :
    α.act (x.ρ.act τ n) n = 0 := by
  obtain ⟨g₀, w, a, b, h1, h2, h3⟩ := hα
  obtain ⟨r, hr⟩ := hfac g₀ w
  obtain ⟨a₂, ha₂⟩ := (hξ.bij r g₀ hr 0 0 (by simp) x''.J).2 a
  have e1 : a.act (x.φ.act τ n) n = 0 := by
    have ha₂' : a₂.comp ξ g₀ 0 hr = a := ha₂
    rw [← ha₂', act_comp_degree_zero, hd]
    exact DerivedArrowOver.act_zero _ _
  have e2 : x''.φ.act (b.act τ n) n = 0 := by
    rw [← act_comp_degree_zero x''.φ b (x''.k ≫ g) rfl, h2, act_comp_degree_zero a x.φ _ w, e1]
  have e3 : b.act τ n = 0 := (x''.hφ.acyc n n (by simp)).1 (e2.trans (DerivedArrowOver.act_zero _ _).symm)
  rw [← act_comp_degree_zero α x.ρ g (Category.comp_id _), h3, act_comp_degree_zero x''.ρ b g (Category.id_comp _), e3]
  exact DerivedArrowOver.act_zero _ _

theorem lim_step {C : SmallScheme₂} {PC NC : Set C} (y : MixedExtension Λ C PC NC) (x : MixedExtension Λ B P N) (g : C ⟶ B) (g₀ : y.V ⟶ x.V)
    (wy : g₀ ≫ x.k = y.k ≫ g) (ay : DerivedArrowOver g₀ 0 y.J x.J) (b : DerivedArrowOver g 0 y.M x.M)
    (h2 : y.φ.comp b (y.k ≫ g) 0 = ay.comp x.φ (y.k ≫ g) 0 wy) (ca : ay.IsCartesianOfDegree) {n : ℤ} (τ : EtaleHypercohomology x.M n)
    {W : SmallScheme₂} (ω : W ⟶ C) (hω : (DerivedArrowOver.cartesianArrow ω y.M).act (b.act τ n) n = 0) {Y : SmallScheme₂} (e : Y ⟶ y.V) (ψ : Y ⟶ W)
    (he : e ≫ y.k = ψ ≫ ω) {K : D Λ Y} (ξ : DerivedArrowOver (e ≫ g₀) 0 K x.J) (hξ : ξ.IsCartesianOfDegree) : ξ.act (x.φ.act τ n) n = 0 := by
  let c₁ := (DerivedArrowOver.cartesianArrow e y.J).comp ay (e ≫ g₀) 0 rfl
  have cc₁ : c₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) ca _ _
  obtain ⟨a₁, ha₁⟩ := (hξ.bij (𝟙 _) (e ≫ g₀) (Category.id_comp _) 0 0 (by simp) ((derivedEtalePullback Λ e).obj y.J)).2 c₁
  have ha₁' : a₁.comp ξ (e ≫ g₀) 0 (Category.id_comp _) = c₁ := ha₁
  have ca₁ : a₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (by simp) (ha₁'.symm ▸ cc₁) hξ
  have ac : a₁.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a₁).2 ca₁).acyc
  obtain ⟨ξ₁, hξ₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree ω y.M).bij ψ (ψ ≫ ω) rfl 0 0 (by simp) ((derivedEtalePullback Λ e).obj y.J)).2
    ((DerivedArrowOver.cartesianArrow e y.J).comp y.φ (ψ ≫ ω) 0 he)
  have hξ₁' : ξ₁.comp (DerivedArrowOver.cartesianArrow ω y.M) (ψ ≫ ω) 0 rfl = (DerivedArrowOver.cartesianArrow e y.J).comp y.φ (ψ ≫ ω) 0 he := hξ₁
  apply (ac n n (by simp)).1
  show a₁.act _ n = a₁.act _ n
  rw [DerivedArrowOver.act_zero, ← act_comp_degree_zero a₁ ξ _ (Category.id_comp _), ha₁', act_comp_degree_zero (DerivedArrowOver.cartesianArrow e y.J) ay _ rfl,
    ← act_comp_degree_zero ay x.φ _ wy, ← h2, act_comp_degree_zero y.φ b _ rfl, ← act_comp_degree_zero (DerivedArrowOver.cartesianArrow e y.J) y.φ _ he, ← hξ₁',
    act_comp_degree_zero ξ₁ _ _ rfl, hω]
  exact DerivedArrowOver.act_zero _ _
end EtaleDuality.ActionVanishingLimit
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace IntegralElementClosure

theorem fnComp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]; rfl
theorem fnMul {X Y : SmallScheme₂} (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul _ _ _
theorem fnPow {X Y : SmallScheme₂} (a : X ⟶ Y) (s : Γ(Y, ⊤)) (n : ℕ) : fn a (s ^ n) = fn a s ^ n := map_pow _ _ _
theorem fnOne {X Y : SmallScheme₂} (a : X ⟶ Y) : fn a (1 : Γ(Y, ⊤)) = 1 := map_one _
theorem fn_spm_gf {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    fn (specMapOfRingHom₂ φ) (gf a) = gf (φ a) :=
  (congrArg (fun u => u a) (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)))).symm

theorem intElem (hI : StInt) {B D : Type} [CommRing B] [CommRing D] (ψ : B →+* D) (s a : B) (M : ℕ)
    (d : D) (hreg : ∀ x : D, ψ s * x = 0 → x = 0) (hi : IsIntegralOverIdealPow (Ideal.span {s}) M a)
    (hd : d * ψ s ^ M = ψ a) : ψ.IsIntegralElem d := by
  have hu : IsUnit (algebraMap B (Localization.Away s) s) := IsLocalization.Away.algebraMap_isUnit s
  obtain ⟨u, hu'⟩ := hu
  let w : Localization.Away s := (↑(u⁻¹) : Localization.Away s) ^ M * algebraMap B _ a
  have hw : w * algebraMap B _ s ^ M = algebraMap B _ a := by
    simp only [w, ← hu']
    rw [mul_comm (_ ^ M), mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  obtain ⟨P, hP, h0⟩ := hI.div s M a w hi hw
  let L := Localization.Away (ψ s)
  have huL : IsUnit (((algebraMap D L).comp ψ) s) := IsLocalization.Away.algebraMap_isUnit (ψ s)
  let φ : Localization.Away s →+* L := IsLocalization.Away.lift s huL
  have hφ : ∀ b, φ (algebraMap B _ b) = algebraMap D L (ψ b) := fun b =>
    IsLocalization.Away.lift_eq s huL b
  have hinj : ∀ z : D, algebraMap D L z = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨m, k, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (ψ s)) L z).1 hz
    dsimp only at hm
    induction k with
    | zero => simpa using hm
    | succ k ih => exact ih (hreg _ (by rw [← hm]; ring))
  have hdw : algebraMap D L d = φ w := by
    have h1 : φ w * (algebraMap D L (ψ s)) ^ M = algebraMap D L d * (algebraMap D L (ψ s)) ^ M := by
      have hs : algebraMap D L (ψ s) ^ M = φ (algebraMap B _ s ^ M) := by rw [map_pow, hφ]
      calc φ w * algebraMap D L (ψ s) ^ M = φ (w * algebraMap B _ s ^ M) := by
            rw [RingHom.map_mul φ w, hs]
        _ = algebraMap D L (ψ a) := by rw [hw, hφ]
        _ = _ := by rw [← hd, map_mul, map_pow]
    exact ((huL.pow M).mul_left_inj.1 h1).symm
  refine ⟨P, hP, hinj _ ?_⟩
  rw [Polynomial.hom_eval₂, hdw]
  have := congrArg φ h0
  rw [Polynomial.hom_eval₂, map_zero] at this
  rw [← this]
  congr 1
  exact RingHom.ext fun b => (hφ b).symm

theorem exists_closure {B D : Type} [CommRing B] [CommRing D] (ψ : B →+* D) :
    ∃ (D' : Type) (_ : CommRing D') (ψ' : B →+* D') (ι' : D' →+* D), Function.Injective ι' ∧
      ι'.comp ψ' = ψ ∧ (∀ d, ψ.IsIntegralElem d → d ∈ ι'.range) ∧
      (Function.Surjective ι' → ψ.IsIntegral) := by
  let _ := ψ.toAlgebra
  refine ⟨integralClosure B D, inferInstance, algebraMap B _, (integralClosure B D).val.toRingHom,
    Subtype.val_injective, ?_, ?_, ?_⟩
  · rfl
  · intro d hd
    exact ⟨⟨d, hd⟩, rfl⟩
  · intro hs d
    obtain ⟨x, rfl⟩ := hs d
    exact x.2
end IntegralElementClosure
end EtaleDuality
end
end
