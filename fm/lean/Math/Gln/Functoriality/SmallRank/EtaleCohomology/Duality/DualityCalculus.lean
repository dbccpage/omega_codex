import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
namespace TD₀
variable (T : TD₀ Λ)
def PairingLiesOver {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B))
    (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B) : Prop := π'.comp (T.tn e b) g 0 = w.comp π g 0
def lun (B : D Λ X) : DerivedArrowOver (𝟙 X) 0 B (T.ten (done Λ X) B) := (T.un B).comp (T.sw B _) (𝟙 X) 0
open Classical in
def leftUnitorInv₂ (B : D Λ X) : DerivedArrowOver (𝟙 X) 0 (T.ten (done Λ X) B) B :=
  if h : ∃ i : DerivedArrowOver (𝟙 X) 0 (T.ten (done Λ X) B) B, i.comp (T.lun B) (𝟙 X) 0 = DerivedArrowOver.id _ then h.choose else 0
def toHom {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (m : ℤ) : EtaleHypercohomology E m →ₗ[Λ] DerivedArrowOver (𝟙 X) m ω B where
  toFun x := (π.comp (T.tn x (DerivedArrowOver.id B)) (𝟙 X) m).comp (T.leftUnitorInv₂ B) (𝟙 X) m
  map_add' x y := by simp only [map_add, LinearMap.add_apply, DerivedArrowOver.comp_add, DerivedArrowOver.add_comp]
  map_smul' r x := by simp only [map_smul, LinearMap.smul_apply, DerivedArrowOver.comp_smul, DerivedArrowOver.smul_comp, RingHom.id_apply]
def Bid (ω : D Λ X) : Prop := ∀ ⦃E B : D Λ X⦄ (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)), T.IsDual π → IsConstructibleComplex B → IsConstructibleComplex E ∧ T.IsDual (T.flip π)
def PullbackPreservesDuals (g : X ⟶ Y) : Prop := ∀ ⦃ω' E' B' : D Λ X⦄ ⦃ω E B : D Λ Y⦄ (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B'))
  (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)) (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B), w.IsCartesianOfDegree → e.IsCartesianOfDegree → b.IsCartesianOfDegree →
  T.PairingLiesOver π' π w e b → Bdd ω → IsConstructibleComplex B → T.IsDual π → T.IsDual π'
end TD₀
def IsUp {ν : X ⟶ Y} {ω' : D Λ X} {P ω : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P) : Prop :=
  φ.IsPush ∧ ∀ ⦃B' : D Λ X⦄ ⦃B : D Λ Y⦄ (b : DerivedArrowOver ν 0 B' B), b.IsPush → ∀ (n : ℤ) (y : DerivedArrowOver (𝟙 Y) n ω B),
    ∃! v : DerivedArrowOver (𝟙 X) n ω' B', ∃ u : DerivedArrowOver (𝟙 Y) n P B, φ.comp u ν n = v.comp b ν n ∧ y = τ.comp u (𝟙 Y) n
def TD₀.IsDirectImagePairing (T : TD₀ Λ) {ν : X ⟶ Y} {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P)
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) : Prop :=
  ∃ u : DerivedArrowOver (𝟙 Y) 0 P (T.ten E B), φ.comp u ν 0 = π'.comp (T.tn e b) ν 0 ∧ π = τ.comp u (𝟙 Y) 0
def Sft (ω : D Λ X) : Prop := ∃ (n : ℤ) (w : DerivedArrowOver (𝟙 X) n (done Λ X) ω), w.IsCartesianOfDegree
structure DualityFormalProperties (T : DerivedTensorData Λ) : Prop where
  flip_flip : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)), T.flip (T.flip π) = π
  adj_ex : ∀ {X : SmallScheme₂} {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a : DerivedArrowOver (𝟙 X) 0 B₂ B₁), T.IsDual π₁ → ∃! a', T.Adj π₁ π₂ a a'
  adj_flip : ∀ {X : SmallScheme₂} {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a : DerivedArrowOver (𝟙 X) 0 B₂ B₁) (a' : DerivedArrowOver (𝟙 X) 0 E₁ E₂), T.Adj π₁ π₂ a a' ↔ T.Adj (T.flip π₂) (T.flip π₁) a' a
  adj_id : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)), T.Adj π π (DerivedArrowOver.id _) (DerivedArrowOver.id _)
  adj_comp : ∀ {X : SmallScheme₂} {ω E₁ B₁ E₂ B₂ E₃ B₃ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (π₃ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₃ B₃)) (a a' b b'), T.Adj π₁ π₂ a a' → T.Adj π₂ π₃ b b' →
    T.Adj π₁ π₃ (b.comp a (𝟙 X) 0) (a'.comp b' (𝟙 X) 0)
  adjoint_isCartesian : ∀ {X : SmallScheme₂} {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a a'), T.Adj π₁ π₂ a a' → a.IsCartesianOfDegree → T.IsDual π₁ → (T.IsDual π₂ ↔ a'.IsCartesianOfDegree)
  adjoint_isCartesian_symm : ∀ {X : SmallScheme₂} {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a a'), T.Adj π₁ π₂ a a' → a.IsCartesianOfDegree → a'.IsCartesianOfDegree → T.IsDual π₂ → T.IsDual π₁
  isDualUnitMap : ∀ {X : SmallScheme₂} (ω : D Λ X), T.IsDual (T.un ω)
  dual_zero : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)), T.IsDual π → IsZero B → IsZero E
  dual_shift : ∀ {X : SmallScheme₂} {ω E B E' B' : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) {n : ℤ} (b : DerivedArrowOver (𝟙 X) n B' B)
    (e : DerivedArrowOver (𝟙 X) n E E'), b.IsCartesianOfDegree → e.IsCartesianOfDegree → ∃ π' : DerivedArrowOver (𝟙 X) 0 ω (T.ten E' B'),
    (T.IsDual π ↔ T.IsDual π') ∧ (T.IsDual (T.flip π) ↔ T.IsDual (T.flip π'))
  ge : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (a b : ℤ), T.IsDual π → ω.IsGE a → B.IsLE b → E.IsGE (a - b)
  toHom_bij : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (m : ℤ), T.IsDual π → Function.Bijective (T.toHom π m)
  toHom_adj : ∀ {X : SmallScheme₂} {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a a'), T.Adj π₁ π₂ a a' → ∀ (m : ℤ) (x : EtaleHypercohomology E₂ m), T.toHom π₁ m (a'.act x m) = (T.toHom π₂ m x).comp a (𝟙 X) m
  toHomOver : ∀ {X Y : SmallScheme₂} {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B'))
    (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)) (w e b), T.PairingLiesOver π' π w e b → ∀ (m : ℤ) (x : EtaleHypercohomology E m),
    (T.toHom (X := X) π' m (DerivedArrowOver.act (f := g) e x m)).comp b g m = w.comp (T.toHom π m x) g m
  toHom_van : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (i m k : ℤ) (h : m + i = k) (x : EtaleHypercohomology B i) (z : EtaleHypercohomology E m),
    T.toHom (T.flip π) i x = 0 → (T.toHom π m z).act x k = 0
  overExists : ∀ {X Y : SmallScheme₂} {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B))
    (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B), e.IsCartesianOfDegree → b.IsCartesianOfDegree → ∃! π', T.PairingLiesOver π' π w e b
  over_flip : ∀ {X Y : SmallScheme₂} {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B'))
    (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)) (w : DerivedArrowOver g 0 ω' ω) (e b), T.PairingLiesOver π' π w e b ↔ T.PairingLiesOver (T.flip π') (T.flip π) w b e
  overComp₂ : ∀ {W X Y : SmallScheme₂} {f : W ⟶ X} {g : X ⟶ Y} {fg : W ⟶ Y} (h : f ≫ g = fg) {ω'' E'' B'' : D Λ W} {ω' E' B' : D Λ X}
    {ω E B : D Λ Y} (π'' : DerivedArrowOver (𝟙 W) 0 ω'' (T.ten E'' B'')) (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B))
    (w' : DerivedArrowOver f 0 ω'' ω') (e' b') (w : DerivedArrowOver g 0 ω' ω) (e b), T.PairingLiesOver π'' π' w' e' b' → T.PairingLiesOver π' π w e b →
    T.PairingLiesOver π'' π (w'.comp w fg 0) (e'.comp e fg 0) (b'.comp b fg 0)
  over_adj : ∀ {X Y : SmallScheme₂} {g : X ⟶ Y} {ω' E₁' B₁' E₂' B₂' : D Λ X} {ω E₁ B₁ E₂ B₂ : D Λ Y}
    (π₁' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E₁' B₁')) (π₂' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E₂' B₂')) (π₁ : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E₁ B₁))
    (π₂ : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E₂ B₂)) (w : DerivedArrowOver g 0 ω' ω) (e₁ b₁ e₂ b₂) (a a' c c'), T.PairingLiesOver π₁' π₁ w e₁ b₁ → T.PairingLiesOver π₂' π₂ w e₂ b₂ →
    e₂.IsCartesianOfDegree → b₁.IsCartesianOfDegree → T.Adj π₁ π₂ a a' → c.comp b₁ g 0 = b₂.comp a g 0 → c'.comp e₂ g 0 = e₁.comp a' g 0 →
    T.Adj π₁' π₂' c c'
structure DualityFunctoriality (T : DerivedTensorData Λ) : Prop where
  tensor_vanishesOn : ∀ {X : SmallScheme₂} (K K' : D Λ X) (S : Set X), VanOn K S ∨ VanOn K' S → VanOn (T.ten K K') S
  ext0 : ∀ {X Y : SmallScheme₂} (j : X ⟶ Y) [IsOpenImmersion j] {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B'))
    (w : DerivedArrowOver j 0 ω' ω) (e : DerivedArrowOver j 0 E' E) (b : DerivedArrowOver j 0 B' B), w.IsCartesianOfDegree → e.IsPush → b.IsExt0 → T.IsDual π' →
    ∃ π, T.PairingLiesOver π' π w e b ∧ T.IsDual π
  van : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (S : Set X), IsOpen S → T.IsDual π → VanOn B S → VanOn E S
  homeo : ∀ {X Y : SmallScheme₂} (g : X ⟶ Y) [IsIntegralHom g] [UniversallyInjective g] [Surjective g], T.PullbackPreservesDuals g
  dp_comp : ∀ {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z), (∀ K : D Λ Z, IsConstructibleComplex K → IsConstructibleComplex ((derivedEtalePullback Λ g).obj K)) → T.PullbackPreservesDuals f → T.PullbackPreservesDuals g → T.PullbackPreservesDuals (f ≫ g)
  loc : ∀ {X : SmallScheme₂} {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)), Bdd ω → (∀ x : X, ∃ (V : SmallScheme₂) (g : V ⟶ X) (_ : Etale g)
    (ω' E' B' : D Λ V) (π' : DerivedArrowOver (𝟙 V) 0 ω' (T.ten E' B')) (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B),
    x ∈ Set.range g ∧ w.IsCartesianOfDegree ∧ e.IsCartesianOfDegree ∧ b.IsCartesianOfDegree ∧ T.PairingLiesOver π' π w e b ∧ T.IsDual π') → T.IsDual π
structure DescendedPairingCalculus (T : DerivedTensorData Λ) : Prop where
  dn_ex : ∀ {X Y : SmallScheme₂} {ν : X ⟶ Y} {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P)
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B), φ.IsPush → ∃ π, T.IsDirectImagePairing φ τ π' π e b
  dn_flip : ∀ {X Y : SmallScheme₂} {ν : X ⟶ Y} {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P)
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B), T.IsDirectImagePairing φ τ π' π e b →
    T.IsDirectImagePairing φ τ (T.flip π') (T.flip π) b e
  dn_dual : ∀ {X Y : SmallScheme₂} {ν : X ⟶ Y} [IsFinite ν] {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P)
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B), IsUp φ τ → Bdd ω' → e.IsPush → b.IsPush →
    T.IsDirectImagePairing φ τ π' π e b → (T.IsDual π' ↔ T.IsDual π)
variable (Λ) in
def StUp : Prop := ∀ ⦃X Y : SmallScheme₂⦄ (ν : X ⟶ Y) [IsFinite ν] (ω : D Λ Y), Bdd ω →
  ∃ (ω' : D Λ X) (P : D Λ Y) (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P), IsUp φ τ ∧ Bdd ω'
def StGeo : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ),
  (∀ ⦃A : SmallScheme₂⦄ (f : A ⟶ Sp κ) (t : Fin N → Γ(A, ⊤)), IsAff f t →
    ∃ j : A ⟶ PP κ N, IsOpenImmersion j ∧ j ≫ ProjSpace.π κ N = f) ∧
  ∃ (ι : Type) (_ : Finite ι) (κ' : Type) (_ : Field κ') (_ : IsAlgClosed κ') (_ : Algebra κ κ') (A' W V : ι → SmallScheme₂)
    (f' : ∀ i, A' i ⟶ Sp κ') (t' : ∀ i, Fin (N - 1) → Γ(A' i, ⊤)) (a : ∀ i, A' i ⟶ W i) (b : ∀ i, W i ⟶ V i)
    (c : ∀ i, V i ⟶ PP κ N), (N = 0 → IsEmpty ι) ∧ (∀ i, IsAff (f' i) (t' i) ∧ IsIntegralHom (a i) ∧ UniversallyInjective (a i) ∧
      Surjective (a i) ∧ IsProEt (b i) ∧ IsAffine (V i) ∧ IsOpenImmersion (c i)) ∧
    ∀ x : PP κ N, ¬ IsClosed {x} → ∃ i, x ∈ Set.range (a i ≫ b i ≫ c i)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
variable {Λ : Type} [Field Λ]
def StProEt (T : DerivedTensorData Λ) : Prop := ∀ ⦃W V : SmallScheme₂⦄ [IsQuasiCompactSeparated V] [IsNoetherian V] (g : W ⟶ V), IsProEt g → T.PullbackPreservesDuals g
def BidualityRestrictsToOpen (T : DerivedTensorData Λ) : Prop := ∀ ⦃U X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (j : U ⟶ X) [IsOpenImmersion j] ⦃ω' : D Λ U⦄ ⦃ω : D Λ X⦄
  (w : DerivedArrowOver j 0 ω' ω), w.IsCartesianOfDegree → Bdd ω → T.Bid ω → T.Bid ω'
structure Glob (T : DerivedTensorData Λ) (X : SmallScheme₂) (ω : D Λ X) where
  κ : Type
  [fld : Field κ]
  [cl : IsAlgClosed κ]
  f : X ⟶ Sp κ
  [qs : IsQuasiCompactSeparated X]
  [lft : LocallyOfFiniteType f]
  bdd : Bdd ω
  e : ℤ
  t : EtaleHypercohomology ω e →ₗ[Λ] Λ
  perf : PerfOn Set.univ t
  d : ℤ
  cd : ∀ (F : Sh Λ X) (n : ℤ), d < n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n)
  fin : ∀ K : D Λ X, IsConstructibleComplex K → ∀ n, Finite (EtaleHypercohomology K n)
  ι : Type
  [fι : Finite ι]
  P : ι → SmallScheme₂
  g : ∀ i, P i ⟶ X
  qc : ∀ i, QuasiCompact (g i)
  dp : ∀ i, T.PullbackPreservesDuals (g i)
  auxiliaryComponent₄ : ∀ i, T.Bid ((derivedEtalePullback Λ (g i)).obj ω)
  cov : ∀ x : X, ¬ IsClosed {x} → ∃ i, x ∈ Set.range (g i)
def StGlob4 (T : DerivedTensorData Λ) : Prop := Finite Λ → ∀ ⦃X : SmallScheme₂⦄ ⦃ω : D Λ X⦄, Glob T X ω →
  ∀ ⦃E B : D Λ X⦄ (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)), T.IsDual π → IsConstructibleComplex B → IsConstructibleComplex E
def StGlob5 (T : DerivedTensorData Λ) : Prop := Finite Λ → ∀ ⦃X : SmallScheme₂⦄ ⦃ω : D Λ X⦄, Glob T X ω → T.Bid ω
def BidualityProjectiveSpace (T : DerivedTensorData Λ) (l : ℕ) : Prop := ∀ (N : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ ω : D Λ (PP κ N), Sft ω → T.Bid ω
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualityArrowLemmas
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem bij_iff {A B C E : Sort*} (g₁ : A → C) (g₂ : B → E) (L : A → B) (h : C → E)
    (hL : Function.Bijective L) (hh : Function.Bijective h) (c : ∀ x, h (g₁ x) = g₂ (L x)) :
    Function.Bijective g₁ ↔ Function.Bijective g₂ := by
  rw [← Function.Bijective.of_comp_iff' hh g₁, show h ∘ g₁ = g₂ ∘ L from funext c,
    Function.Bijective.of_comp_iff g₂ hL]

theorem asM {e : W ⟶ X} {g : X ⟶ Z} {eg : W ⟶ Z} {k m c : ℤ} {J : D Λ W} {K L : D Λ X} {M : D Λ Z}
    (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver (𝟙 X) 0 K L) (ψ : DerivedArrowOver g m L M) (h₁ : e ≫ g = eg) (hc : k + m = c) :
    (α.comp φ e k (by simp) (by simp)).comp ψ eg c h₁ hc =
      α.comp (φ.comp ψ g m (by simp) (by simp)) eg c h₁ hc :=
  DerivedArrowOver.comp_assoc α φ ψ (by simp) (by simp) h₁ (by simp) (by simp) hc

theorem asL {e : W ⟶ X} {g : X ⟶ Z} {eg : W ⟶ Z} {k n a : ℤ} {J : D Λ W} {K L : D Λ X} {M : D Λ Z}
    (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver (𝟙 X) n K L) (ψ : DerivedArrowOver g 0 L M) (h₁ : e ≫ g = eg) (hk : k + n = a) :
    (α.comp φ e a (by simp) hk).comp ψ eg a h₁ (by simp) =
      α.comp (φ.comp ψ g n (by simp) (by simp)) eg a h₁ hk :=
  DerivedArrowOver.comp_assoc α φ ψ (by simp) (by simp) h₁ hk (by simp) (by simp)

theorem asF {f : X ⟶ Y} {n m c : ℤ} {J K : D Λ X} {L : D Λ Y} {M : D Λ Y}
    (α : DerivedArrowOver (𝟙 X) 0 J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver (𝟙 Y) m L M) (hn : n + m = c) :
    (α.comp φ f n (by simp) (by simp)).comp ψ f c (by simp) hn =
      α.comp (φ.comp ψ f c (by simp) hn) f c (by simp) (by simp) :=
  DerivedArrowOver.comp_assoc α φ ψ (by simp) (by simp) (by simp) (by simp) hn hn

theorem asG {f : X ⟶ Y} {k : ℤ} {J K : D Λ X} {L : D Λ Y} {M : D Λ Y}
    (α : DerivedArrowOver (𝟙 X) k J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver (𝟙 Y) 0 L M) :
    (α.comp φ f k (by simp) (by simp)).comp ψ f k (by simp) (by simp) =
      α.comp (φ.comp ψ f 0 (by simp) (by simp)) f k (by simp) (by simp) :=
  DerivedArrowOver.comp_assoc α φ ψ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem asB {p q r : ℤ} {J K L M : D Λ X} (α : DerivedArrowOver (𝟙 X) p J K) (φ : DerivedArrowOver (𝟙 X) q K L) (ψ : DerivedArrowOver (𝟙 X) r L M) (a b c : ℤ)
    (k₁ : p + q = a) (k₂ : q + r = b) (k₃ : a + r = c) :
    (α.comp φ (𝟙 X) a (by simp) k₁).comp ψ (𝟙 X) c (by simp) k₃ =
      α.comp (φ.comp ψ (𝟙 X) b (by simp) k₂) (𝟙 X) c (by simp) (by omega) :=
  DerivedArrowOver.comp_assoc α φ ψ (by simp) (by simp) (by simp) k₁ k₂ k₃

theorem precomp_cartesian_bijective {d : ℤ} {N M : D Λ X} {s : DerivedArrowOver (𝟙 X) d N M} (hs : s.IsCartesianOfDegree) (m k : ℤ) (hk : d + m = k) (J : D Λ X) :
    Function.Bijective fun ψ : DerivedArrowOver (𝟙 X) m M J => s.comp ψ (𝟙 X) k :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree s).2 hs) m k hk J

theorem bijective_comp_of_isCartesianOfDegree {g : X ⟶ Y} {d : ℤ} {N : D Λ X} {M : D Λ Y} {s : DerivedArrowOver g d N M} (hs : s.IsCartesianOfDegree) (m k : ℤ) (hk : m + d = k)
    (J : D Λ X) : Function.Bijective fun α : DerivedArrowOver (𝟙 X) m J N => α.comp s g k :=
  hs.bij (𝟙 X) g (by simp) m k hk J

theorem exists_inv {d d' : ℤ} {N M : D Λ X} {s : DerivedArrowOver (𝟙 X) d N M} (hs : s.IsCartesianOfDegree) (hd : d + d' = 0) :
    ∃ s' : DerivedArrowOver (𝟙 X) d' M N, s'.comp s (𝟙 X) 0 = DerivedArrowOver.id M ∧ s.comp s' (𝟙 X) 0 = DerivedArrowOver.id N ∧ s'.IsCartesianOfDegree := by
  obtain ⟨s', h⟩ := (bijective_comp_of_isCartesianOfDegree hs d' 0 (by omega) M).2 (DerivedArrowOver.id M)
  simp only at h
  refine ⟨s', h, ?_, ?_⟩
  · apply (bijective_comp_of_isCartesianOfDegree hs 0 d (by omega) N).1
    simp only
    have e := DerivedArrowOver.comp_assoc s s' s (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := d)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
    rw [e, h]
    simp
  · have h3 : (s'.comp s (𝟙 X) 0).IsCartesianOfDegree := by rw [h]; exact DerivedArrowOver.id_isCartesianOfDegree M
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h3 hs

theorem exists_isCartesianOfDegree (M : D Λ X) (d : ℤ) : ∃ (N : D Λ X) (s : DerivedArrowOver (𝟙 X) d N M), s.IsCartesianOfDegree := by
  refine ⟨M⟦-d⟧, DerivedArrowOver.ofD ((shiftFunctorCompIsoId _ (-d) d (by omega)).inv.app M), ?_⟩
  unfold DerivedArrowOver.IsCartesianOfDegree
  rw [DerivedArrowOver.ofD_hom]
  exact IsIso.comp_isIso

theorem isCartesianOfDegree_of_inverse₂ {N M : D Λ X} {s : DerivedArrowOver (𝟙 X) 0 N M} {s' : DerivedArrowOver (𝟙 X) 0 M N} (h₁ : s'.comp s (𝟙 X) 0 = DerivedArrowOver.id M)
    (h₂ : s.comp s' (𝟙 X) 0 = DerivedArrowOver.id N) : s.IsCartesianOfDegree := by
  apply DerivedArrowOver.isCartesianOfDegree_of_bij
  intro m k hk J
  obtain rfl : m = k := by omega
  refine Function.bijective_iff_has_inverse.2 ⟨fun β => β.comp s' (𝟙 X) m, fun α => ?_, fun β => ?_⟩
  · simp only
    rw [asM, h₂]; simp
  · simp only
    rw [asM, h₁]; simp

namespace T
variable (T : TD₀ Λ)

theorem isCartesianOfDegree_sw (K K' : D Λ X) : (T.sw K K').IsCartesianOfDegree := isCartesianOfDegree_of_inverse₂ (T.tensorSwapTensorSwap K' K) (T.tensorSwapTensorSwap K K')

theorem isCartesianOfDegree_lun (B : D Λ X) : (T.lun B).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.comp (T.unitor_isCartesian B) (isCartesianOfDegree_sw T _ _) (by simp) (by simp)

theorem ilun_comp_lun_eq_id (B : D Λ X) : (T.leftUnitorInv₂ B).comp (T.lun B) (𝟙 X) 0 = DerivedArrowOver.id _ := by
  have h : ∃ i : DerivedArrowOver (𝟙 X) 0 (T.ten (done Λ X) B) B, i.comp (T.lun B) (𝟙 X) 0 = DerivedArrowOver.id _ :=
    (bijective_comp_of_isCartesianOfDegree (isCartesianOfDegree_lun T B) 0 0 (by simp) _).2 (DerivedArrowOver.id _)
  unfold TD₀.leftUnitorInv₂
  rw [dif_pos h]
  exact h.choose_spec

theorem lun_comp_ilun_eq_id (B : D Λ X) : (T.lun B).comp (T.leftUnitorInv₂ B) (𝟙 X) 0 = DerivedArrowOver.id _ := by
  apply (bijective_comp_of_isCartesianOfDegree (isCartesianOfDegree_lun T B) 0 0 (by simp) _).1
  simp only
  rw [asM, ilun_comp_lun_eq_id]; simp

theorem isCartesianOfDegree_ilun (B : D Λ X) : (T.leftUnitorInv₂ B).IsCartesianOfDegree := isCartesianOfDegree_of_inverse₂ (lun_comp_ilun_eq_id T B) (ilun_comp_lun_eq_id T B)

theorem leftUnitorArrow_naturality {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (a : DerivedArrowOver f 0 K L) :
    a.comp (T.lun L) f 0 = (T.lun K).comp (T.tn (DerivedArrowOver.u f) a) f 0 := by
  unfold TD₀.lun
  rw [asM (T.un K), T.tensorSwapNaturality a (DerivedArrowOver.u f), ← asF (T.un K), T.unitMapNaturality a, asM a]

theorem ilun_naturality {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (a : DerivedArrowOver f 0 K L) :
    (T.leftUnitorInv₂ K).comp a f 0 = (T.tn (DerivedArrowOver.u f) a).comp (T.leftUnitorInv₂ L) f 0 := by
  have h : ((T.leftUnitorInv₂ K).comp a f 0).comp (T.lun L) f 0 = T.tn (DerivedArrowOver.u f) a := by
    rw [asF, leftUnitorArrow_naturality, ← asM (T.leftUnitorInv₂ K), ilun_comp_lun_eq_id]; simp
  rw [← h, asM _ (T.lun L), lun_comp_ilun_eq_id]; simp

theorem tn_comp_left_id {n m k : ℤ} {K L M : D Λ X} (K' : D Λ X) (a : DerivedArrowOver (𝟙 X) n K L) (c : DerivedArrowOver (𝟙 X) m L M) (hk : n + m = k) :
    (T.tn a (DerivedArrowOver.id K')).comp (T.tn c (DerivedArrowOver.id K')) (𝟙 X) k = T.tn (a.comp c (𝟙 X) k) (DerivedArrowOver.id K') := by
  rw [← T.tensorArrow_comp (by simp) hk]; simp

theorem tn_id_comp_right {K' L' M' : D Λ X} (K : D Λ X) (b : DerivedArrowOver (𝟙 X) 0 K' L') (d : DerivedArrowOver (𝟙 X) 0 L' M') :
    (T.tn (DerivedArrowOver.id K) b).comp (T.tn (DerivedArrowOver.id K) d) (𝟙 X) 0 = T.tn (DerivedArrowOver.id K) (b.comp d (𝟙 X) 0) := by
  rw [← T.tensorArrow_comp (by simp) (by simp)]; simp

theorem tn_id_comp_id_tn {n : ℤ} {K L K' L' : D Λ X} (a : DerivedArrowOver (𝟙 X) n K L) (b : DerivedArrowOver (𝟙 X) 0 K' L') :
    (T.tn a (DerivedArrowOver.id K')).comp (T.tn (DerivedArrowOver.id L) b) (𝟙 X) n = T.tn a b := by
  rw [← T.tensorArrow_comp (by simp) (by simp)]; simp

theorem id_tn_comp_tn_id {n : ℤ} {K L K' L' : D Λ X} (a : DerivedArrowOver (𝟙 X) n K L) (b : DerivedArrowOver (𝟙 X) 0 K' L') :
    (T.tn (DerivedArrowOver.id K) b).comp (T.tn a (DerivedArrowOver.id L')) (𝟙 X) n = T.tn a b := by
  rw [← T.tensorArrow_comp (by simp) (by simp)]; simp

theorem cm {n : ℤ} {ω K L K' L' : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten K K')) (a : DerivedArrowOver (𝟙 X) n K L) (b : DerivedArrowOver (𝟙 X) 0 K' L') :
    (π.comp (T.tn a (DerivedArrowOver.id K')) (𝟙 X) n).comp (T.tn (DerivedArrowOver.id L) b) (𝟙 X) n =
      (π.comp (T.tn (DerivedArrowOver.id K) b) (𝟙 X) 0).comp (T.tn a (DerivedArrowOver.id L')) (𝟙 X) n := by
  rw [asL π, tn_id_comp_id_tn, asM π, id_tn_comp_tn_id]

def rt (E : D Λ X) {d : ℤ} {B₁ B₂ : D Λ X} (c : DerivedArrowOver (𝟙 X) d B₁ B₂) : DerivedArrowOver (𝟙 X) d (T.ten E B₁) (T.ten E B₂) :=
  (T.sw E B₁).comp ((T.tn c (DerivedArrowOver.id E)).comp (T.sw B₂ E) (𝟙 X) d) (𝟙 X) d

theorem isCartesianOfDegree_rt (E : D Λ X) {d : ℤ} {B₁ B₂ : D Λ X} {c : DerivedArrowOver (𝟙 X) d B₁ B₂} (h : c.IsCartesianOfDegree) : (rt T E c).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.comp (isCartesianOfDegree_sw T _ _) (DerivedArrowOver.IsCartesianOfDegree.comp (T.tensor_isCartesian _ _ h (DerivedArrowOver.id_isCartesianOfDegree _)) (isCartesianOfDegree_sw T _ _) _ _) _ _

theorem rt_comp_tn_id (E : D Λ X) {d : ℤ} {B₁ B₂ B₃ : D Λ X} (c : DerivedArrowOver (𝟙 X) d B₁ B₂) (f : DerivedArrowOver (𝟙 X) 0 B₂ B₃) :
    (rt T E c).comp (T.tn (DerivedArrowOver.id E) f) (𝟙 X) d = rt T E (c.comp f (𝟙 X) d) := by
  unfold rt
  rw [asL (T.sw _ _), asL (T.tn c _), T.tensorSwapNaturality f (DerivedArrowOver.id E), ← asL (T.tn c _), tn_comp_left_id]

theorem whiskerLeftArrow_comp (E : D Λ X) {d : ℤ} {B₁ B₂ B₃ : D Λ X} (c : DerivedArrowOver (𝟙 X) 0 B₁ B₂) (s : DerivedArrowOver (𝟙 X) d B₂ B₃) :
    rt T E (c.comp s (𝟙 X) d) = (T.tn (DerivedArrowOver.id E) c).comp (rt T E s) (𝟙 X) d := by
  unfold rt
  rw [← tn_comp_left_id, asL (T.tn c _), ← asM (T.sw _ _), T.tensorSwapNaturality (DerivedArrowOver.id E) c, asM (T.tn _ c)]

theorem whiskerLeftArrow_exchange {E₁ E₂ : D Λ X} {d : ℤ} {B₁ B₂ : D Λ X} (c : DerivedArrowOver (𝟙 X) 0 E₁ E₂) (b : DerivedArrowOver (𝟙 X) d B₁ B₂) :
    (T.tn c (DerivedArrowOver.id B₁)).comp (rt T E₂ b) (𝟙 X) d = (rt T E₁ b).comp (T.tn c (DerivedArrowOver.id B₂)) (𝟙 X) d := by
  have a1 := (T.tensorSwapNaturality c (DerivedArrowOver.id B₁)).symm
  have a2 : (T.tn (DerivedArrowOver.id B₁) c).comp (T.tn b (DerivedArrowOver.id E₂)) (𝟙 X) d = (T.tn b (DerivedArrowOver.id E₁)).comp (T.tn (DerivedArrowOver.id B₂) c) (𝟙 X) d := by
    rw [id_tn_comp_tn_id, tn_id_comp_id_tn]
  have a3 := (T.tensorSwapNaturality (DerivedArrowOver.id B₂) c).symm
  unfold rt
  rw [← asM (T.tn c _) (T.sw E₂ B₁), a1, asM (T.sw E₁ B₁), ← asL (T.tn (DerivedArrowOver.id _) c) (T.tn b _) (T.sw _ _), a2,
    asL (T.tn b _), a3, asL (T.sw _ _), asL (T.tn b _)]
end T
end DualityArrowLemmas
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualityArrowLemmas
namespace T
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂} (T : TD₀ Λ)

theorem toHom_def {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (m : ℤ) (x : EtaleHypercohomology E m) :
    T.toHom π m x = (π.comp (T.tn x (DerivedArrowOver.id B)) (𝟙 X) m).comp (T.leftUnitorInv₂ B) (𝟙 X) m := rfl

theorem u_id : DerivedArrowOver.u (𝟙 X) = DerivedArrowOver.id (done Λ X) := DerivedArrowOver.cst_id _

theorem flip_flip {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) : T.flip (T.flip π) = π := by
  unfold TD₀.flip
  rw [asM, T.tensorSwapTensorSwap]; simp

theorem adj_ex {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a : DerivedArrowOver (𝟙 X) 0 B₂ B₁) (h : T.IsDual π₁) : ∃! a', T.Adj π₁ π₂ a a' := by
  obtain ⟨a', ha⟩ := (h E₂ 0).2 (π₂.comp (T.tn (DerivedArrowOver.id E₂) a) (𝟙 X) 0)
  exact ⟨a', ha, fun y hy => (h E₂ 0).1 (Eq.trans hy ha.symm)⟩

theorem adj_flip {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a : DerivedArrowOver (𝟙 X) 0 B₂ B₁) (a' : DerivedArrowOver (𝟙 X) 0 E₁ E₂) : T.Adj π₁ π₂ a a' ↔ T.Adj (T.flip π₂) (T.flip π₁) a' a := by
  unfold TD₀.Adj TD₀.flip
  rw [asM π₂, T.tensorSwapNaturality (DerivedArrowOver.id E₂) a, ← asM π₂, asM π₁, T.tensorSwapNaturality a' (DerivedArrowOver.id B₁), ← asM π₁]
  constructor
  · intro h; rw [h]
  · intro h
    exact (bijective_comp_of_isCartesianOfDegree (isCartesianOfDegree_sw T _ _) 0 0 (by simp) ω).1 h.symm

theorem adj_id {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) : T.Adj π π (DerivedArrowOver.id _) (DerivedArrowOver.id _) := rfl

theorem adj_comp {ω E₁ B₁ E₂ B₂ E₃ B₃ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (π₃ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₃ B₃)) (a a' b b') (h₁ : T.Adj π₁ π₂ a a') (h₂ : T.Adj π₂ π₃ b b') :
    T.Adj π₁ π₃ (b.comp a (𝟙 X) 0) (a'.comp b' (𝟙 X) 0) := by
  unfold TD₀.Adj at *
  rw [← tn_comp_left_id, ← asM π₁, h₁, ← tn_id_comp_right, ← asM π₃, ← h₂, cm]

theorem adj_key {ω E₁ B₁ E₂ B₂ : D Λ X} {π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)} {π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂)}
    {a : DerivedArrowOver (𝟙 X) 0 B₂ B₁} {a' : DerivedArrowOver (𝟙 X) 0 E₁ E₂} (h : T.Adj π₁ π₂ a a') {n : ℤ} {M : D Λ X} (c : DerivedArrowOver (𝟙 X) n E₂ M) :
    (π₂.comp (T.tn c (DerivedArrowOver.id B₂)) (𝟙 X) n).comp (T.tn (DerivedArrowOver.id M) a) (𝟙 X) n =
      π₁.comp (T.tn (a'.comp c (𝟙 X) n) (DerivedArrowOver.id B₁)) (𝟙 X) n := by
  have h' : π₁.comp (T.tn a' (DerivedArrowOver.id B₁)) (𝟙 X) 0 = π₂.comp (T.tn (DerivedArrowOver.id E₂) a) (𝟙 X) 0 := h
  rw [cm, ← h', asM π₁, tn_comp_left_id]

theorem isCartesianOfDegree_tn_id_left (M : D Λ X) {K L : D Λ X} {a : DerivedArrowOver (𝟙 X) 0 K L} (ha : a.IsCartesianOfDegree) : (T.tn (DerivedArrowOver.id M) a).IsCartesianOfDegree :=
  T.tensor_isCartesian _ _ (DerivedArrowOver.id_isCartesianOfDegree M) ha

theorem adj_iff {ω E₁ B₁ E₂ B₂ : D Λ X} {π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)} {π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂)}
    {a a'} (h : T.Adj π₁ π₂ a a') (ha : a.IsCartesianOfDegree) (ha' : a'.IsCartesianOfDegree) : T.IsDual π₂ ↔ T.IsDual π₁ := by
  have key : ∀ (M : D Λ X) (n : ℤ), _ ↔ _ := fun M n => bij_iff (fun c : DerivedArrowOver (𝟙 X) n E₂ M => π₂.comp (T.tn c (DerivedArrowOver.id B₂)) (𝟙 X) n)
    (fun c : DerivedArrowOver (𝟙 X) n E₁ M => π₁.comp (T.tn c (DerivedArrowOver.id B₁)) (𝟙 X) n) (fun c => a'.comp c (𝟙 X) n)
    (fun ψ => ψ.comp (T.tn (DerivedArrowOver.id M) a) (𝟙 X) n) (precomp_cartesian_bijective ha' n n (by simp) M) (bijective_comp_of_isCartesianOfDegree (isCartesianOfDegree_tn_id_left T M ha) n n (by simp) ω)
    (fun c => adj_key T h c)
  exact ⟨fun hd M n => (key M n).1 (hd M n), fun hd M n => (key M n).2 (hd M n)⟩

theorem adjoint_isCartesian {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a a') (h : T.Adj π₁ π₂ a a') (ha : a.IsCartesianOfDegree) (h₁ : T.IsDual π₁) : T.IsDual π₂ ↔ a'.IsCartesianOfDegree := by
  refine ⟨fun h₂ => ?_, fun hc => (adj_iff T h ha hc).2 h₁⟩
  rw [← DerivedArrowOver.isPush_iff_isCartesianOfDegree]
  intro m k hk M
  obtain rfl : m = k := by omega
  have c : (fun c : DerivedArrowOver (𝟙 X) m E₁ M => π₁.comp (T.tn c (DerivedArrowOver.id B₁)) (𝟙 X) m) ∘ (fun c => a'.comp c (𝟙 X) m) =
      (fun ψ => ψ.comp (T.tn (DerivedArrowOver.id M) a) (𝟙 X) m) ∘ (fun c : DerivedArrowOver (𝟙 X) m E₂ M => π₂.comp (T.tn c (DerivedArrowOver.id B₂)) (𝟙 X) m) :=
    funext fun c => (adj_key T h c).symm
  exact (Function.Bijective.of_comp_iff' (h₁ M m) _).1 (c ▸ (bijective_comp_of_isCartesianOfDegree (isCartesianOfDegree_tn_id_left T M ha) m m (by simp) ω).comp (h₂ M m))

theorem isDual_unitor {ω : D Λ X} : T.IsDual (T.un ω) := by
  intro M n
  have : (fun a : DerivedArrowOver (𝟙 X) n ω M => (T.un ω).comp (T.tn a (DerivedArrowOver.id (done Λ X))) (𝟙 X) n) = fun a => a.comp (T.un M) (𝟙 X) n := by
    funext a
    have h := T.unitMapNaturality a
    rwa [u_id] at h
  rw [this]
  exact bijective_comp_of_isCartesianOfDegree (T.unitor_isCartesian M) n n (by simp) ω

theorem id_zero {K : D Λ X} : DerivedArrowOver.id K = 0 ↔ IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    have h2 : DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl (𝟙 K)) = DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl (0 : K ⟶ K)) := by
      rw [ShiftedHom.mk₀_zero, Tri.ofD_zero']; exact h
    exact TriAb.mk₀_inj ((DerivedArrowOver.ofD_bijective K K 0).1 h2)
  · intro h
    unfold DerivedArrowOver.id DerivedArrowOver.ofD₀
    rw [h, ShiftedHom.mk₀_zero, Tri.ofD_zero']

theorem dual_zero {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (hd : T.IsDual π) (hB : IsZero B) : IsZero E := by
  have hi : DerivedArrowOver.id B = 0 := id_zero.2 hB
  refine id_zero.1 ((hd E 0).1 ?_)
  simp only [hi, map_zero, DerivedArrowOver.comp_zero]

theorem toHom_bij {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (m : ℤ) (h : T.IsDual π) :
    Function.Bijective (T.toHom π m) :=
  (bijective_comp_of_isCartesianOfDegree (isCartesianOfDegree_ilun T B) m m (by simp) ω).comp (h (done Λ X) m)

theorem toHom_adj {ω E₁ B₁ E₂ B₂ : D Λ X} (π₁ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω (T.ten E₂ B₂))
    (a a') (h : T.Adj π₁ π₂ a a') (m : ℤ) (x : EtaleHypercohomology E₂ m) :
    T.toHom π₁ m (a'.act x m) = (T.toHom π₂ m x).comp a (𝟙 X) m := by
  rw [DerivedArrowOver.act_id_map a' x (by simp), toHom_def, toHom_def, ← adj_key T h x, asM (π₂.comp _ _ _), asM (π₂.comp _ _ _),
    ilun_naturality, u_id]

theorem toHom_pairingOver {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B'))
    (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)) (w e b) (h : T.PairingLiesOver π' π w e b) (m : ℤ) (x : EtaleHypercohomology E m) :
    (T.toHom (X := X) π' m (DerivedArrowOver.act (f := g) e x m)).comp b g m = w.comp (T.toHom π m x) g m := by
  have h' : π'.comp (T.tn e b) g 0 = w.comp π g 0 := h
  have hy := DerivedArrowOver.act_comp_u e x (k := m) (by simp)
  have k1 : (π'.comp (T.tn (DerivedArrowOver.act (f := g) e x m) (DerivedArrowOver.id B')) (𝟙 X) m).comp (T.tn (DerivedArrowOver.u g) b) g m =
      w.comp (π.comp (T.tn x (DerivedArrowOver.id B)) (𝟙 Y) m) g m := by
    rw [asL π', ← T.tensorArrow_comp (f := 𝟙 X) (g := g) (fg := g) (by simp) (by simp), hy, DerivedArrowOver.id_comp,
      show b = b.comp (DerivedArrowOver.id B) g 0 by simp, T.tensorArrow_comp (f := g) (g := 𝟙 Y) (fg := g) (by simp) (by simp), ← asF π', h', asM w]
  rw [toHom_def, toHom_def, asM (π'.comp _ _ _), ilun_naturality, ← asG, k1, ← asL w]

theorem toHom_van {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (i m k : ℤ) (h : m + i = k) (x : EtaleHypercohomology B i) (z : EtaleHypercohomology E m)
    (hx : T.toHom (T.flip π) i x = 0) : (T.toHom π m z).act x k = 0 := by
  obtain ⟨N, s, hs⟩ := exists_isCartesianOfDegree (done Λ X) i
  obtain ⟨x0, rfl⟩ := (bijective_comp_of_isCartesianOfDegree hs 0 i (by simp) B).2 x
  have k1 : π.comp (T.tn (DerivedArrowOver.id E) x0) (𝟙 X) 0 = 0 := by
    have h1 : (T.flip π).comp (T.tn (x0.comp s (𝟙 X) i) (DerivedArrowOver.id E)) (𝟙 X) i =
        (π.comp (T.tn (DerivedArrowOver.id E) x0) (𝟙 X) 0).comp ((T.sw E N).comp (T.tn s (DerivedArrowOver.id E)) (𝟙 X) i) (𝟙 X) i := by
      unfold TD₀.flip
      rw [← tn_comp_left_id, ← asM (π.comp _ _ _), asM π, T.tensorSwapNaturality (DerivedArrowOver.id E) x0, ← asM π, asM (π.comp _ _ _)]
    rw [toHom_def, h1, asL (π.comp _ _ _)] at hx
    have hc := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.IsCartesianOfDegree.comp (isCartesianOfDegree_sw T E N) (T.tensor_isCartesian s (DerivedArrowOver.id E) hs (DerivedArrowOver.id_isCartesianOfDegree E)) (fg := 𝟙 X) (k := i)
      (by simp) (by simp)) (isCartesianOfDegree_ilun T E) (fg := 𝟙 X) (k := i) (by simp) (by simp)
    apply (bijective_comp_of_isCartesianOfDegree hc 0 i (by simp) ω).1
    simpa using hx
  have k2 : ((π.comp (T.tn z (DerivedArrowOver.id B)) (𝟙 X) m).comp (T.leftUnitorInv₂ B) (𝟙 X) m).comp x0 (𝟙 X) m =
      ((π.comp (T.tn (DerivedArrowOver.id E) x0) (𝟙 X) 0).comp (T.tn z (DerivedArrowOver.id N)) (𝟙 X) m).comp (T.leftUnitorInv₂ N) (𝟙 X) m := by
    rw [asM (π.comp _ _ _), ilun_naturality, u_id, ← asM (π.comp _ _ _), cm]
  rw [DerivedArrowOver.act_id_map _ _ h, toHom_def, ← asM _ x0 s, k2, k1]
  simp

theorem existsUnique_pairingOver {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B))
    (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) : ∃! π', T.PairingLiesOver π' π w e b := by
  have hc := bijective_comp_of_isCartesianOfDegree (T.tensor_isCartesian e b he hb) 0 0 (by simp) ω'
  obtain ⟨π', h⟩ := hc.2 (w.comp π g 0)
  exact ⟨π', h, fun y hy => hc.1 (Eq.trans hy h.symm)⟩

theorem over_flip {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B'))
    (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)) (w : DerivedArrowOver g 0 ω' ω) (e b) : T.PairingLiesOver π' π w e b ↔ T.PairingLiesOver (T.flip π') (T.flip π) w b e := by
  unfold TD₀.PairingLiesOver TD₀.flip
  rw [asM π', T.tensorSwapNaturality e b, ← asF π', ← asM w]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg (fun y => y.comp (T.sw B E) g 0) h
    simpa only [asM, T.tensorSwapTensorSwap, DerivedArrowOver.comp_id] using this

theorem pairingOver_comp {f : W ⟶ X} {g : X ⟶ Y} {fg : W ⟶ Y} (h : f ≫ g = fg) {ω'' E'' B'' : D Λ W} {ω' E' B' : D Λ X}
    {ω E B : D Λ Y} (π'' : DerivedArrowOver (𝟙 W) 0 ω'' (T.ten E'' B'')) (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B))
    (w' : DerivedArrowOver f 0 ω'' ω') (e' b') (w : DerivedArrowOver g 0 ω' ω) (e b) (h₁ : T.PairingLiesOver π'' π' w' e' b') (h₂ : T.PairingLiesOver π' π w e b) :
    T.PairingLiesOver π'' π (w'.comp w fg 0) (e'.comp e fg 0) (b'.comp b fg 0) := by
  have h₁' : π''.comp (T.tn e' b') f 0 = w'.comp π' f 0 := h₁
  have h₂' : π'.comp (T.tn e b) g 0 = w.comp π g 0 := h₂
  have a1 := DerivedArrowOver.comp_assoc π'' (T.tn e' b') (T.tn e b) (ef := f) (fg := fg) (efg := fg) (a := 0) (b := 0) (c := 0)
    (by simp) h h (by simp) (by simp) (by simp)
  have a2 := DerivedArrowOver.comp_assoc w' π' (T.tn e b) (ef := f) (fg := g) (efg := fg) (a := 0) (b := 0) (c := 0)
    (by simp) (by simp) h (by simp) (by simp) (by simp)
  have a3 := DerivedArrowOver.comp_assoc w' w π (ef := fg) (fg := g) (efg := fg) (a := 0) (b := 0) (c := 0)
    h (by simp) (by simp) (by simp) (by simp) (by simp)
  unfold TD₀.PairingLiesOver
  rw [T.tensorArrow_comp h (by simp) e' b' e b, ← a1, h₁', a2, h₂', ← a3]

theorem over_adj {g : X ⟶ Y} {ω' E₁' B₁' E₂' B₂' : D Λ X} {ω E₁ B₁ E₂ B₂ : D Λ Y}
    (π₁' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E₁' B₁')) (π₂' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E₂' B₂')) (π₁ : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E₁ B₁))
    (π₂ : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E₂ B₂)) (w : DerivedArrowOver g 0 ω' ω) (e₁ b₁ e₂ b₂) (a a' c c') (h₁ : T.PairingLiesOver π₁' π₁ w e₁ b₁)
    (h₂ : T.PairingLiesOver π₂' π₂ w e₂ b₂) (he : e₂.IsCartesianOfDegree) (hb : b₁.IsCartesianOfDegree) (h : T.Adj π₁ π₂ a a')
    (hc : c.comp b₁ g 0 = b₂.comp a g 0) (hc' : c'.comp e₂ g 0 = e₁.comp a' g 0) : T.Adj π₁' π₂' c c' := by
  have h₁' : π₁'.comp (T.tn e₁ b₁) g 0 = w.comp π₁ g 0 := h₁
  have h₂' : π₂'.comp (T.tn e₂ b₂) g 0 = w.comp π₂ g 0 := h₂
  have h' : π₁.comp (T.tn a' (DerivedArrowOver.id B₁)) (𝟙 Y) 0 = π₂.comp (T.tn (DerivedArrowOver.id E₂) a) (𝟙 Y) 0 := h
  have t1 : (T.tn c' (DerivedArrowOver.id B₁')).comp (T.tn e₂ b₁) g 0 = (T.tn e₁ b₁).comp (T.tn a' (DerivedArrowOver.id B₁)) g 0 := by
    rw [← T.tensorArrow_comp (f := 𝟙 X) (g := g) (fg := g) (by simp) (by simp), ← T.tensorArrow_comp (f := g) (g := 𝟙 Y) (fg := g) (by simp) (by simp),
      hc', DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have t2 : (T.tn (DerivedArrowOver.id E₂') c).comp (T.tn e₂ b₁) g 0 = (T.tn e₂ b₂).comp (T.tn (DerivedArrowOver.id E₂) a) g 0 := by
    rw [← T.tensorArrow_comp (f := 𝟙 X) (g := g) (fg := g) (by simp) (by simp), ← T.tensorArrow_comp (f := g) (g := 𝟙 Y) (fg := g) (by simp) (by simp),
      hc, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  apply (bijective_comp_of_isCartesianOfDegree (T.tensor_isCartesian e₂ b₁ he hb) 0 0 (by simp) ω').1
  beta_reduce
  rw [asM π₁', asM π₂', t1, t2, ← asF π₁', ← asF π₂', h₁', h₂', asM w, asM w, h']

end T
end DualityArrowLemmas
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualityArrowLemmas
namespace T
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} (T : TD₀ Λ)

theorem isDual_of_bijective_degree_zero {ω E B : D Λ X} {π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)}
    (h : ∀ N : D Λ X, Function.Bijective fun c : DerivedArrowOver (𝟙 X) 0 E N => π.comp (T.tn c (DerivedArrowOver.id B)) (𝟙 X) 0) : T.IsDual π := by
  intro M m
  obtain ⟨N, s, hs⟩ := exists_isCartesianOfDegree M m
  refine (bij_iff (fun c : DerivedArrowOver (𝟙 X) 0 E N => π.comp (T.tn c (DerivedArrowOver.id B)) (𝟙 X) 0) _
    (fun c : DerivedArrowOver (𝟙 X) 0 E N => c.comp s (𝟙 X) m) (fun ψ => ψ.comp (T.tn s (DerivedArrowOver.id B)) (𝟙 X) m) (bijective_comp_of_isCartesianOfDegree hs 0 m (by simp) E)
    (bijective_comp_of_isCartesianOfDegree (T.tensor_isCartesian _ _ hs (DerivedArrowOver.id_isCartesianOfDegree B)) 0 m (by simp) ω) (fun c => ?_)).1 (h N)
  rw [asM π, tn_comp_left_id]

theorem isDual_flip_iff {ω E B : D Λ X} {π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)} : T.IsDual (T.flip π) ↔
    ∀ M : D Λ X, Function.Bijective fun c : DerivedArrowOver (𝟙 X) 0 B M => π.comp (T.tn (DerivedArrowOver.id E) c) (𝟙 X) 0 := by
  have key : ∀ M : D Λ X, _ ↔ _ := fun M => bij_iff (fun c : DerivedArrowOver (𝟙 X) 0 B M => π.comp (T.tn (DerivedArrowOver.id E) c) (𝟙 X) 0)
    (fun c : DerivedArrowOver (𝟙 X) 0 B M => (T.flip π).comp (T.tn c (DerivedArrowOver.id E)) (𝟙 X) 0) (fun c => c) (fun ψ => ψ.comp (T.sw E M) (𝟙 X) 0)
    Function.bijective_id (bijective_comp_of_isCartesianOfDegree (isCartesianOfDegree_sw T _ _) 0 0 (by simp) ω) (fun c => by
      unfold TD₀.flip
      rw [asM π (T.sw E B), T.tensorSwapNaturality (DerivedArrowOver.id E) c, asM π])
  exact ⟨fun h M => (key M).2 (h M 0), fun h => isDual_of_bijective_degree_zero T fun N => (key N).1 (h N)⟩

def pr {ω E B E' B' : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) {n d : ℤ} (b' : DerivedArrowOver (𝟙 X) d B B') (e : DerivedArrowOver (𝟙 X) n E E')
    (hd : d + n = 0) : DerivedArrowOver (𝟙 X) 0 ω (T.ten E' B') :=
  (π.comp (rt T E b') (𝟙 X) d).comp (T.tn e (DerivedArrowOver.id B')) (𝟙 X) 0

theorem shA {ω E B E' B' : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) {n d : ℤ} (b' : DerivedArrowOver (𝟙 X) d B B') (e : DerivedArrowOver (𝟙 X) n E E')
    (e' : DerivedArrowOver (𝟙 X) d E' E) (hd : d + n = 0) (hb' : b'.IsCartesianOfDegree) (he : e.comp e' (𝟙 X) 0 = DerivedArrowOver.id E) (he' : e'.IsCartesianOfDegree)
    {m k : ℤ} (hk : n + m = k) {N M : D Λ X} (s : DerivedArrowOver (𝟙 X) k N M) (hs : s.IsCartesianOfDegree) :
    Function.Bijective (fun c : DerivedArrowOver (𝟙 X) 0 E N => π.comp (T.tn c (DerivedArrowOver.id B)) (𝟙 X) 0) ↔
      Function.Bijective (fun a : DerivedArrowOver (𝟙 X) m E' M => (pr T π b' e hd).comp (T.tn a (DerivedArrowOver.id B')) (𝟙 X) m) := by
  have hm : d + k = m := by omega
  have hΘ := DerivedArrowOver.IsCartesianOfDegree.comp (isCartesianOfDegree_rt T N hb') (T.tensor_isCartesian s (DerivedArrowOver.id B') hs (DerivedArrowOver.id_isCartesianOfDegree B')) (fg := 𝟙 X) (k := m) (by simp) hm
  refine bij_iff _ _ (fun c : DerivedArrowOver (𝟙 X) 0 E N => e'.comp (c.comp s (𝟙 X) k) (𝟙 X) m)
    (fun ψ => ψ.comp ((rt T N b').comp (T.tn s (DerivedArrowOver.id B')) (𝟙 X) m) (𝟙 X) m)
    ((precomp_cartesian_bijective he' k m hm M).comp (bijective_comp_of_isCartesianOfDegree hs 0 k (by simp) E)) (bijective_comp_of_isCartesianOfDegree hΘ 0 m (by simp) ω) (fun c => ?_)
  have e1 : e.comp (e'.comp (c.comp s (𝟙 X) k) (𝟙 X) m) (𝟙 X) k = c.comp s (𝟙 X) k := by
    rw [← asB e e' (c.comp s (𝟙 X) k) 0 m k (by omega) hm (by omega), he, DerivedArrowOver.id_comp]
  unfold pr
  rw [asB (π.comp _ _ _) (T.tn e _) _ 0 k m (by omega) (by omega) (by omega), tn_comp_left_id T _ _ _ (by omega), e1, ← tn_comp_left_id, ← asM (π.comp _ _ _),
    asL π, ← whiskerLeftArrow_exchange, ← asM π, asB (π.comp _ _ _) (rt T N b') _ d m m (by omega) hm hm]

theorem shB {ω E B E' B' : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) {n d : ℤ} (b : DerivedArrowOver (𝟙 X) n B' B) (b' : DerivedArrowOver (𝟙 X) d B B')
    (e : DerivedArrowOver (𝟙 X) n E E') (hd : d + n = 0) (hb : b.IsCartesianOfDegree) (hb' : b'.comp b (𝟙 X) 0 = DerivedArrowOver.id B) (he : e.IsCartesianOfDegree)
    {N M : D Λ X} (s : DerivedArrowOver (𝟙 X) d N M) (hs : s.IsCartesianOfDegree) :
    Function.Bijective (fun c : DerivedArrowOver (𝟙 X) 0 B N => π.comp (T.tn (DerivedArrowOver.id E) c) (𝟙 X) 0) ↔
      Function.Bijective (fun c : DerivedArrowOver (𝟙 X) 0 B' M => (pr T π b' e hd).comp (T.tn (DerivedArrowOver.id E') c) (𝟙 X) 0) := by
  have hn : n + d = 0 := by omega
  have hΨ := DerivedArrowOver.IsCartesianOfDegree.comp (isCartesianOfDegree_rt T E hs) (T.tensor_isCartesian e (DerivedArrowOver.id M) he (DerivedArrowOver.id_isCartesianOfDegree M)) (fg := 𝟙 X) (k := 0) (by simp) hd
  refine bij_iff _ _ (fun c : DerivedArrowOver (𝟙 X) 0 B N => b.comp (c.comp s (𝟙 X) d) (𝟙 X) 0)
    (fun ψ => ψ.comp ((rt T E s).comp (T.tn e (DerivedArrowOver.id M)) (𝟙 X) 0) (𝟙 X) 0)
    ((precomp_cartesian_bijective hb d 0 hn M).comp (bijective_comp_of_isCartesianOfDegree hs 0 d (by simp) B)) (bijective_comp_of_isCartesianOfDegree hΨ 0 0 (by simp) ω) (fun c => ?_)
  have e1 : b'.comp (b.comp (c.comp s (𝟙 X) d) (𝟙 X) 0) (𝟙 X) d = c.comp s (𝟙 X) d := by
    rw [← asB b' b (c.comp s (𝟙 X) d) 0 0 d (by omega) hn (by omega), hb', DerivedArrowOver.id_comp]
  unfold pr
  rw [asL (π.comp _ _ _) (T.tn e _), tn_id_comp_id_tn, ← id_tn_comp_tn_id T e (b.comp (c.comp s (𝟙 X) d) (𝟙 X) 0), ← asM (π.comp _ _ _), asL π (rt T E b'), rt_comp_tn_id, e1, whiskerLeftArrow_comp, ← asM π,
    asB (π.comp _ _ _) (rt T E s) _ d 0 0 (by omega) hd hd]

theorem dual_shift {ω E B E' B' : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) {n : ℤ} (b : DerivedArrowOver (𝟙 X) n B' B)
    (e : DerivedArrowOver (𝟙 X) n E E') (hb : b.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) : ∃ π' : DerivedArrowOver (𝟙 X) 0 ω (T.ten E' B'),
    (T.IsDual π ↔ T.IsDual π') ∧ (T.IsDual (T.flip π) ↔ T.IsDual (T.flip π')) := by
  obtain ⟨b', hb1, -, hbc⟩ := exists_inv hb (d' := -n) (by simp)
  obtain ⟨e', -, he1, hec⟩ := exists_inv he (d' := -n) (by simp)
  have hd : -n + n = 0 := by simp
  refine ⟨pr T π b' e hd, ⟨fun h M m => ?_, fun h => isDual_of_bijective_degree_zero T fun N => ?_⟩, ?_⟩
  · obtain ⟨N, s, hs⟩ := exists_isCartesianOfDegree M (n + m)
    exact (shA T π b' e e' hd hbc he1 hec rfl s hs).1 (h N 0)
  · exact (shA T π b' e e' hd hbc he1 hec (m := -n) (k := 0) (by simp) (DerivedArrowOver.id N) (DerivedArrowOver.id_isCartesianOfDegree N)).2 (h N (-n))
  · rw [isDual_flip_iff, isDual_flip_iff]
    refine ⟨fun h M => ?_, fun h N => ?_⟩
    · obtain ⟨N, s, hs⟩ := exists_isCartesianOfDegree M (-n)
      exact (shB T π b b' e hd hb hb1 he s hs).1 (h N)
    · obtain ⟨M, s₀, hs₀⟩ := exists_isCartesianOfDegree N n
      obtain ⟨s, -, -, hs⟩ := exists_inv hs₀ (d' := -n) (by simp)
      exact (shB T π b b' e hd hb hb1 he s hs).2 (h M)

theorem ge (T : DerivedTensorData Λ) {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (a b : ℤ) (hd : T.IsDual π) (hω : ω.IsGE a)
    (hB : B.IsLE b) : E.IsGE (a - b) := by
  obtain ⟨K₁, K₃, R, h₁, h₃, -, -⟩ := exists_trunc E (a - b - 1)
  have hz : R.a = 0 := by
    have hle := T.le K₁ B (a - b - 1) b h₁ hB
    apply (hd K₁ 0).1
    beta_reduce
    rw [map_zero, LinearMap.zero_apply, DerivedArrowOver.comp_zero]
    exact DerivedArrowOver.eq_zero_of_le _ a (a - b - 1 + b) (by omega)
  have hK : IsZero K₁ := by
    obtain ⟨y, hy⟩ := R.ex₁ (f := 𝟙 X) (-1) 0 (by omega) K₁ (DerivedArrowOver.id K₁) (by rw [hz]; simp)
    have y0 : y = 0 := by
      have : K₃.IsGE (a - b) := by simpa using h₃
      exact DerivedArrowOver.eq_zero_of_le y (a - b) (a - b - 1) (by omega)
    rw [y0] at hy
    exact id_zero.1 (by simpa using hy.symm)
  obtain ⟨s, -, -, hs⟩ := exists_inv (R.isCartesianOfDegree_b_iff.2 hK) (d' := 0) (by simp)
  have : K₃.IsGE (a - b) := by simpa using h₃
  exact IsCartesianOfDegree.isGE hs (a - b) (a - b) (by simp)

end T
end DualityArrowLemmas
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
theorem fm1 {Λ} [CommRing Λ] (T : DerivedTensorData Λ) : DualityFormalProperties T where
  flip_flip := DualityArrowLemmas.T.flip_flip T.toTD₀
  adj_ex := DualityArrowLemmas.T.adj_ex T.toTD₀
  adj_flip := DualityArrowLemmas.T.adj_flip T.toTD₀
  adj_id := DualityArrowLemmas.T.adj_id T.toTD₀
  adj_comp := DualityArrowLemmas.T.adj_comp T.toTD₀
  adjoint_isCartesian := DualityArrowLemmas.T.adjoint_isCartesian T.toTD₀
  adjoint_isCartesian_symm _ _ _ _ h ha ha' h₂ := (DualityArrowLemmas.T.adj_iff T.toTD₀ h ha ha').1 h₂
  isDualUnitMap _ := DualityArrowLemmas.T.isDual_unitor T.toTD₀
  dual_zero := DualityArrowLemmas.T.dual_zero T.toTD₀
  dual_shift := DualityArrowLemmas.T.dual_shift T.toTD₀
  ge := DualityArrowLemmas.T.ge T
  toHom_bij := DualityArrowLemmas.T.toHom_bij T.toTD₀
  toHom_adj := DualityArrowLemmas.T.toHom_adj T.toTD₀
  toHomOver := DualityArrowLemmas.T.toHom_pairingOver T.toTD₀
  toHom_van := DualityArrowLemmas.T.toHom_van T.toTD₀
  overExists := DualityArrowLemmas.T.existsUnique_pairingOver T.toTD₀
  over_flip := DualityArrowLemmas.T.over_flip T.toTD₀
  overComp₂ := DualityArrowLemmas.T.pairingOver_comp T.toTD₀
  over_adj := DualityArrowLemmas.T.over_adj T.toTD₀
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualityAlongPushforward
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem isZero_of_id {K : D Λ X} (h : DerivedArrowOver.id K = 0) : IsZero K := by
  have h1 : (DerivedArrowOver.ofD₀ (0 : K ⟶ K)).IsCartesianOfDegree := by
    rw [ofD₀_zero4h, ← h]; exact DerivedArrowOver.id_isCartesianOfDegree K
  have h2 : IsIso (0 : K ⟶ K) := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).1 h1
  rw [IsZero.iff_id_eq_zero]
  have := IsIso.hom_inv_id (0 : K ⟶ K)
  rw [← this, zero_comp]

theorem id_eq_zero {K : D Λ X} (h : IsZero K) : DerivedArrowOver.id K = 0 := by
  unfold DerivedArrowOver.id
  rw [(IsZero.iff_id_eq_zero K).1 h, ofD₀_zero4h]

theorem subsingleton_arrow_of_isZero_pullback {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (h : IsZero ((derivedEtalePullback Λ f).obj L)) : Subsingleton (DerivedArrowOver f n K L) :=
  ⟨fun a b => h.eq_of_src (f := (a : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧)) b⟩

theorem subsingleton_arrow_of_isZero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (h : IsZero K) : Subsingleton (DerivedArrowOver f n K L) :=
  ⟨fun a b => ((shiftFunctor _ n).map_isZero h).eq_of_tgt (f := (a : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧)) b⟩

theorem isZero_of_isCartesianOfDegree₂ {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree)
    (h : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  apply isZero_of_id
  haveI := subsingleton_arrow_of_isZero_pullback (K := K) (n := n) h
  exact (hφ.bij (𝟙 X) f (Category.id_comp f) 0 n (by omega) K).1 (Subsingleton.elim _ _)

theorem isZero_dpb_of_isCartesianOfDegree₃ {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree)
    (h : IsZero K) : IsZero ((derivedEtalePullback Λ f).obj L) := by
  haveI : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) := hφ
  exact ((shiftFunctor _ n).map_isZero h).of_iso (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧))

theorem isZero_derivedEtalePullback_comp {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {K : D Λ Z}
    (hK : IsZero ((derivedEtalePullback Λ g).obj K)) : IsZero ((derivedEtalePullback Λ fg).obj K) :=
  ((derivedEtalePullback Λ f).map_isZero hK).of_iso ((derivedPullbackCompIso Λ f g fg h).app K).symm

theorem isZero_pullback_comp_of_iterated {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {K : D Λ Z}
    (hK : IsZero ((derivedEtalePullback Λ f).obj ((derivedEtalePullback Λ g).obj K))) : IsZero ((derivedEtalePullback Λ fg).obj K) :=
  hK.of_iso ((derivedPullbackCompIso Λ f g fg h).app K).symm

theorem isZero_of_derivedEtalePullback_id {K : D Λ X} (h : IsZero ((derivedEtalePullback Λ (𝟙 X)).obj K)) : IsZero K :=
  h.of_iso ((derivedPullbackIdIso Λ X).app K).symm

theorem isZero_of_isCartesianOfDegree_id {n : ℤ} {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) n K L} (hφ : φ.IsCartesianOfDegree) (h : IsZero K) : IsZero L :=
  isZero_of_derivedEtalePullback_id (isZero_dpb_of_isCartesianOfDegree₃ hφ h)

theorem isZero_of_le {K : D Λ X} (h : ∀ n : ℤ, K.IsLE n) : IsZero K := by
  haveI : K.IsGE 1 := by
    rw [DerivedCategory.isGE_iff]
    intro i _
    haveI := h (i - 1)
    exact DerivedCategory.isZero_of_isLE K (i - 1) i (by omega)
  haveI := h 0
  exact DerivedCategory.TStructure.t.isZero K 0 1

theorem push_isGE {ν : X ⟶ Y} [IsIntegralHom ν] {K : D Λ X} {L : D Λ Y} {p : DerivedArrowOver ν 0 K L} (hp : p.IsPush) (a : ℤ) (hK : K.IsGE a) :
    L.IsGE a := by
  obtain ⟨L', p', hp', hge, -⟩ := exists_push_integral ν K
  obtain ⟨ψ, hψ⟩ := (hp 0 0 rfl L').2 p'
  dsimp only at hψ
  have hc : ψ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp (Category.comp_id ν) (by omega) (hψ ▸ hp') hp)
  haveI := hge a hK
  exact IsCartesianOfDegree.isGE hc a a (by omega)

theorem push_isLE {ν : X ⟶ Y} [IsIntegralHom ν] {K : D Λ X} {L : D Λ Y} {p : DerivedArrowOver ν 0 K L} (hp : p.IsPush) (a : ℤ) (hK : K.IsLE a) :
    L.IsLE a := by
  obtain ⟨L', p', hp', -, hle⟩ := exists_push_integral ν K
  obtain ⟨ψ, hψ⟩ := (hp 0 0 rfl L').2 p'
  dsimp only at hψ
  have hc : ψ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp (Category.comp_id ν) (by omega) (hψ ▸ hp') hp)
  haveI := hle a hK
  exact IsCartesianOfDegree.isLE hc a a (by omega)

def Cv (Λ : Type) [CommRing Λ] {X Y : SmallScheme₂} (ν : X ⟶ Y) : Prop :=
  ∀ ⦃C : D Λ X⦄ ⦃Q : D Λ Y⦄ (p : DerivedArrowOver ν 0 C Q), Bdd C → p.IsPush → IsZero Q → IsZero C

theorem isZero_of_conservative_push {ν : X ⟶ Y} [IsIntegralHom ν] (H : Cv Λ ν) {C : D Λ X} {Q : D Λ Y} (p : DerivedArrowOver ν 0 C Q) (hp : p.IsPush)
    (hQ : IsZero Q) : IsZero C := by
  apply isZero_of_le
  intro n
  obtain ⟨K₁, K₃, T, h1, h3, -, -⟩ := exists_trunc C n
  obtain ⟨L₁, φ₁, p₁, -, le₁⟩ := exists_push_integral ν K₁
  obtain ⟨ψ, hψ⟩ := (hp 0 0 rfl L₁).2 (T.a.comp φ₁ ν 0)
  dsimp only at hψ
  obtain ⟨L₃, T', hT'⟩ := Tri.exists_cone ψ
  obtain ⟨φ₃, A⟩ := T.complete₃ T' φ₁ p (by rw [hT']; exact hψ.symm)
  have p₃ := A.push₃ p₁ hp
  haveI ge₃ := push_isGE p₃ (n + 1) h3
  haveI le₁' := le₁ n h1
  have hc : T'.c.IsCartesianOfDegree := T'.isCartesianOfDegree_c_iff.2 hQ
  haveI : L₁.IsGE (n + 2) := IsCartesianOfDegree.isGE hc (n + 1) (n + 2) (by omega)
  have z₁ : IsZero L₁ := DerivedCategory.TStructure.t.isZero L₁ n (n + 2) (by omega)
  have z₃ : IsZero L₃ := isZero_of_isCartesianOfDegree_id hc z₁
  have z : IsZero K₃ := H φ₃ ⟨n + 1, h3⟩ p₃ z₃
  have ha : T.a.IsCartesianOfDegree := T.isCartesianOfDegree_a_iff.2 z
  exact IsCartesianOfDegree.isLE ha n n (by omega)

theorem isCartesianOfDegree_of_isPush_of_comm {ν : X ⟶ Y} [IsIntegralHom ν] (H : Cv Λ ν) {K₁ K₂ : D Λ X} {L₁ L₂ : D Λ Y} (a : DerivedArrowOver (𝟙 X) 0 K₂ K₁)
    (e₁ : DerivedArrowOver ν 0 K₁ L₁) (e₂ : DerivedArrowOver ν 0 K₂ L₂) (d : DerivedArrowOver (𝟙 Y) 0 L₂ L₁) (p₁ : e₁.IsPush) (p₂ : e₂.IsPush) (hd : d.IsCartesianOfDegree)
    (h : a.comp e₁ ν 0 = e₂.comp d ν 0) : a.IsCartesianOfDegree := by
  obtain ⟨K₃, T, rfl⟩ := Tri.exists_cone a
  obtain ⟨L₃, T', rfl⟩ := Tri.exists_cone d
  obtain ⟨φ₃, A⟩ := T.complete₃ T' e₁ e₂ h
  exact T.isCartesianOfDegree_a_iff.2 (isZero_of_conservative_push H φ₃ (A.push₃ p₁ p₂) (T'.isCartesianOfDegree_a_iff.1 hd))

theorem conservative_of_fibre {ν : X ⟶ Y} [IsIntegralHom ν] (hf : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y)
    (z : Sp Ω ⟶ pullback ν y), z ≫ pullback.snd ν y = 𝟙 _ → ∀ K' : D Λ (pullback ν y), (∀ n, Subsingleton (EtaleHypercohomology K' n)) →
    IsZero ((derivedEtalePullback Λ z).obj K')) : Cv Λ ν := by
  intro C Q p hC hp hQ
  refine isZero_of_small C fun x _ => ?_
  have sq := IsPullback.of_hasPullback ν (x.x ≫ ν)
  obtain ⟨φ', hBC⟩ := exists_isBC sq p (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp' : φ'.IsPush := baseChangeAlong_integral ν _ φ' p _ _ hBC hC hp
  have z' : IsZero ((derivedEtalePullback Λ (x.x ≫ ν)).obj Q) := (derivedEtalePullback Λ (x.x ≫ ν)).map_isZero hQ
  have hl : x.x ≫ ν = 𝟙 _ ≫ (x.x ≫ ν) := (Category.id_comp _).symm
  have z1 : pullback.lift x.x (𝟙 _) hl ≫ pullback.snd ν (x.x ≫ ν) = 𝟙 _ := pullback.lift_snd _ _ _
  have z2 : pullback.lift x.x (𝟙 _) hl ≫ pullback.fst ν (x.x ≫ ν) = x.x := pullback.lift_fst _ _ _
  have hz := hf x.Ω (x.x ≫ ν) (pullback.lift x.x (𝟙 _) hl) z1 _ (fun n => by
    haveI := subsingleton_arrow_of_isZero (f := 𝟙 _) (n := n) (L := done Λ (Sp x.Ω)) z'
    exact (hp'.acyc n n (by omega)).2.subsingleton)
  exact isZero_pullback_comp_of_iterated z2 hz

theorem conservative_of_isFinite (ν : X ⟶ Y) [IsFinite ν] : Cv Λ ν := by
  refine conservative_of_fibre fun Ω _ _ y z hz K' h => ?_
  rw [isZero_iff_hypercohomology]
  intro n
  obtain ⟨hfin, hb⟩ := HH_finite_scheme_bijective_points (pullback.snd ν y) K' n
  haveI := h n
  classical
  refine ⟨fun s t => ?_⟩
  let w : {x : Sp Ω ⟶ pullback ν y // x ≫ pullback.snd ν y = 𝟙 _} := ⟨z, hz⟩
  obtain ⟨c, hc⟩ := hb.2 (Pi.single w s)
  obtain ⟨c', hc'⟩ := hb.2 (Pi.single w t)
  have e := Subsingleton.elim c c'
  subst e
  have := hc.symm.trans hc'
  simpa using congrFun this w

theorem conservative_of_universal_homeomorphism (g : X ⟶ Y) [IsIntegralHom g] [UniversallyInjective g] [Surjective g] : Cv Λ g := by
  refine conservative_of_fibre fun Ω _ _ y z hz K' h => ?_
  haveI i0 : IsIntegralHom (z ≫ pullback.snd g y) := hz ▸ inferInstance
  haveI i1 : IsIntegralHom z := IsIntegralHom.of_comp z (pullback.snd g y)
  haveI i2 : Mono z := mono_of_mono_fac hz
  haveI i4 : UniversallyInjective (pullback.snd g y) :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) (IsPullback.of_hasPullback g y) inferInstance
  haveI i3 : Surjective z := ⟨fun w => ⟨pullback.snd g y w, (pullback.snd g y).injective (by
    rw [← Scheme.Hom.comp_apply, hz]; rfl)⟩⟩
  rw [isZero_iff_hypercohomology]
  intro n
  have pz : (DerivedArrowOver.cartesianArrow z K').IsPush := (DerivedArrowOver.cart_isCartesianOfDegree z K').isPush_of_homeo
  haveI := h n
  exact (pz.acyc n n (by omega)).2.subsingleton

end DualityAlongPushforward
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualityAlongPushforward
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem tensor_comp_key (T : TD₀ Λ) {g : X ⟶ Y} {n : ℤ} {E' B' M' : D Λ X} {E B M : D Λ Y} (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B)
    (a : DerivedArrowOver (𝟙 Y) n E M) (a' : DerivedArrowOver (𝟙 X) n E' M') (c : DerivedArrowOver g 0 M' M) (h : a'.comp c g n = e.comp a g n) :
    (T.tn a' (DerivedArrowOver.id B')).comp (T.tn c b) g n = (T.tn e b).comp (T.tn a (DerivedArrowOver.id B)) g n := by
  rw [← T.tensorArrow_comp (Category.id_comp g) (add_zero n), ← T.tensorArrow_comp (Category.comp_id g) (zero_add n), h, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]

theorem rel (T : TD₀ Λ) {g : X ⟶ Y} {n : ℤ} {ω' E' B' M' : D Λ X} {E B M : D Λ Y} (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B'))
    (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B) (a : DerivedArrowOver (𝟙 Y) n E M) (a' : DerivedArrowOver (𝟙 X) n E' M') (c : DerivedArrowOver g 0 M' M)
    (h : a'.comp c g n = e.comp a g n) :
    (π'.comp (T.tn a' (DerivedArrowOver.id B')) (𝟙 X) n).comp (T.tn c b) g n = (π'.comp (T.tn e b) g 0).comp (T.tn a (DerivedArrowOver.id B)) g n := by
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp g) (Category.id_comp g) (zero_add n) (add_zero n) (add_zero n),
    DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp g) (Category.comp_id g) (Category.comp_id g) (add_zero 0) (zero_add n) (zero_add n),
    tensor_comp_key T e b a a' c h]

theorem transfer (T : TD₀ Λ) {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y} {π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')}
    {π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)} {w : DerivedArrowOver g 0 ω' ω} {e : DerivedArrowOver g 0 E' E} {b : DerivedArrowOver g 0 B' B} (ov : T.PairingLiesOver π' π w e b)
    {M' : D Λ X} {M : D Λ Y} (c : DerivedArrowOver g 0 M' M) (n : ℤ)
    (h1 : Function.Bijective fun a : DerivedArrowOver (𝟙 Y) n E M => e.comp a g n)
    (h2 : Function.Bijective fun y : DerivedArrowOver (𝟙 Y) n ω (T.ten M B) => w.comp y g n)
    (h3 : Function.Bijective fun a : DerivedArrowOver (𝟙 X) n E' M' => a.comp c g n)
    (h4 : Function.Bijective fun v : DerivedArrowOver (𝟙 X) n ω' (T.ten M' B') => v.comp (T.tn c b) g n) :
    Function.Bijective (fun a : DerivedArrowOver (𝟙 X) n E' M' => π'.comp (T.tn a (DerivedArrowOver.id B')) (𝟙 X) n) ↔
      Function.Bijective (fun a : DerivedArrowOver (𝟙 Y) n E M => π.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 Y) n) := by
  let σ := (Equiv.ofBijective _ h3).symm ∘ (fun a : DerivedArrowOver (𝟙 Y) n E M => e.comp a g n)
  have hσ : Function.Bijective σ := (Equiv.bijective _).comp h1
  have hs : ∀ a, (σ a).comp c g n = e.comp a g n := fun a => Equiv.ofBijective_apply_symm_apply _ h3 _
  have key : (fun v : DerivedArrowOver (𝟙 X) n ω' (T.ten M' B') => v.comp (T.tn c b) g n) ∘
      (fun a : DerivedArrowOver (𝟙 X) n E' M' => π'.comp (T.tn a (DerivedArrowOver.id B')) (𝟙 X) n) ∘ σ =
      (fun y : DerivedArrowOver (𝟙 Y) n ω (T.ten M B) => w.comp y g n) ∘
      (fun a : DerivedArrowOver (𝟙 Y) n E M => π.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 Y) n) := by
    funext a
    simp only [Function.comp]
    have ov' : π'.comp (T.tn e b) g 0 = w.comp π g 0 := ov
    have r := rel T π' e b a (σ a) c (hs a)
    rw [r, ov', DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id g) (Category.comp_id (𝟙 Y)) (Category.comp_id g) (add_zero 0)
      (zero_add n) (zero_add n)]
  constructor
  · intro h
    have := h4.comp (h.comp hσ)
    rw [key] at this
    exact (h2.of_comp_iff' _).1 this
  · intro h
    have := h2.comp h
    rw [← key] at this
    exact (Function.Bijective.of_comp_iff _ hσ).1 ((h4.of_comp_iff' _).1 this)

theorem tensor_vanishesOn (T : TD₀ Λ) (K K' : D Λ X) (S : Set X) (h : VanOn K S ∨ VanOn K' S) : VanOn (T.ten K K') S := by
  intro x hx
  have hc := T.tensor_isCartesian (DerivedArrowOver.cartesianArrow x.x K) (DerivedArrowOver.cartesianArrow x.x K') (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine isZero_dpb_of_isCartesianOfDegree₃ hc (isZero_of_id ?_)
  rw [← T.tensorArrow_id]
  rcases h with h | h
  · rw [id_eq_zero (h x hx)]; simp
  · rw [id_eq_zero (h x hx)]; simp

theorem exists_dual_extensionByZero (T : DerivedTensorData Λ) (j : X ⟶ Y) [IsOpenImmersion j] {ω' E' B' : D Λ X} {ω E B : D Λ Y}
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (w : DerivedArrowOver j 0 ω' ω) (e : DerivedArrowOver j 0 E' E) (b : DerivedArrowOver j 0 B' B) (hw : w.IsCartesianOfDegree)
    (he : e.IsPush) (hb : b.IsExt0) (hd : T.IsDual π') : ∃ π, T.PairingLiesOver π' π w e b ∧ T.IsDual π := by
  have hv : ∀ M : D Λ Y, VanOn (T.ten M B) (Set.range j)ᶜ := fun M => tensor_vanishesOn _ _ _ _ (Or.inr hb.2)
  obtain ⟨π, hπ⟩ := (key_bij_3g j _ (hv E) w hw 0).2 (π'.comp (T.tn e b) j 0)
  have ov : T.PairingLiesOver π' π w e b := hπ.symm
  refine ⟨π, ov, fun M n => ?_⟩
  have hc := DerivedArrowOver.cart_isCartesianOfDegree j M
  exact (transfer T.toTD₀ ov (DerivedArrowOver.cartesianArrow j M) n (he n n (zero_add n) M) (key_bij_3g j _ (hv M) w hw n)
    (hc.bij (𝟙 X) j (Category.id_comp j) n n (add_zero n) _)
    ((T.tensor_isCartesian _ _ hc hb.1).bij (𝟙 X) j (Category.id_comp j) n n (add_zero n) _)).1 (hd _ n)

theorem isZero_iterated_pullback_of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ Z} (hK : IsZero ((derivedEtalePullback Λ (f ≫ g)).obj K)) :
    IsZero ((derivedEtalePullback Λ f).obj ((derivedEtalePullback Λ g).obj K)) :=
  hK.of_iso ((derivedPullbackCompIso Λ f g _ rfl).app K)

theorem map_pt (y : GPt X) (g : X ⟶ Y) : (y.map g).pt = g y.pt :=
  Scheme.Hom.comp_apply y.x g _

theorem van (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (S : Set X) (hS : IsOpen S)
    (hd : T.IsDual π) (hB : VanOn B S) : VanOn E S := by
  intro x hx
  let U : X.Opens := ⟨S, hS⟩
  obtain ⟨π', ov, -⟩ := h1.overExists π (DerivedArrowOver.cartesianArrow U.ι ω) (DerivedArrowOver.cartesianArrow U.ι E) (DerivedArrowOver.cartesianArrow U.ι B) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hd' := T.et U.ι π' π _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) ov hd
  have zB : IsZero ((derivedEtalePullback Λ U.ι).obj B) := isZero_of_small _ fun y _ => by
    refine isZero_iterated_pullback_of_comp (hB (y.map U.ι) ?_)
    rw [map_pt]
    have : U.ι y.pt ∈ Set.range U.ι := Set.mem_range_self _
    rwa [Scheme.Opens.range_ι] at this
  have zE := h1.dual_zero π' hd' zB
  have hr : Set.range x.x ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint x.Ω), Scheme.Opens.range_ι]
    exact hx
  exact isZero_derivedEtalePullback_comp (IsOpenImmersion.lift_fac U.ι x.x hr) zE

theorem homeo (T : DerivedTensorData Λ) (g : X ⟶ Y) [IsIntegralHom g] [UniversallyInjective g] [Surjective g] : T.PullbackPreservesDuals g := by
  intro ω' E' B' ω E B π' π w e b hw he hb ov _ _ hd M' n
  obtain ⟨M, p, hp, -, -⟩ := exists_push_integral g M'
  obtain ⟨d, hd'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g M).bij (𝟙 X) g (Category.id_comp g) 0 0 rfl M').2 p
  have hdc : d.IsCartesianOfDegree := isCartesianOfDegree_of_isPush_of_comm (conservative_of_universal_homeomorphism g) d (DerivedArrowOver.cartesianArrow g M) p (DerivedArrowOver.id M) (DerivedArrowOver.cart_isCartesianOfDegree g M).isPush_of_homeo hp
    (DerivedArrowOver.id_isCartesianOfDegree M) (by rw [DerivedArrowOver.comp_id]; exact hd')
  have hc : p.IsCartesianOfDegree := hd' ▸ hdc.comp (DerivedArrowOver.cart_isCartesianOfDegree g M) (Category.id_comp g) (add_zero 0)
  exact (transfer T.toTD₀ ov p n (he.isPush_of_homeo n n (zero_add n) M)
    (hw.isPush_of_homeo n n (zero_add n) _) (hc.bij (𝟙 X) g (Category.id_comp g) n n (add_zero n) _)
    ((T.tensor_isCartesian _ _ hc hb).bij (𝟙 X) g (Category.id_comp g) n n (add_zero n) _)).2 (hd M n)

theorem dp_comp (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (f : X ⟶ Y) (g : Y ⟶ Z) (hg : ∀ K : D Λ Z, IsConstructibleComplex K → IsConstructibleComplex ((derivedEtalePullback Λ g).obj K))
    (df : T.PullbackPreservesDuals f) (dg : T.PullbackPreservesDuals g) : T.PullbackPreservesDuals (f ≫ g) := by
  intro ω'' E'' B'' ω E B π'' π w e b hw he hb ov hω hB hd
  have c : ∀ A : D Λ Z, (DerivedArrowOver.cartesianArrow g A).IsCartesianOfDegree := fun A => DerivedArrowOver.cart_isCartesianOfDegree g A
  obtain ⟨π₁, ov₁, -⟩ := h1.overExists π (DerivedArrowOver.cartesianArrow g ω) (DerivedArrowOver.cartesianArrow g E) (DerivedArrowOver.cartesianArrow g B) (c _) (c _)
  have d₁ := dg π₁ π _ _ _ (c _) (c _) (c _) ov₁ hω hB hd
  have fac : ∀ {A : D Λ X} {A₀ : D Λ Z} (a : DerivedArrowOver (f ≫ g) 0 A A₀), a.IsCartesianOfDegree →
      ∃ a₂ : DerivedArrowOver f 0 A ((derivedEtalePullback Λ g).obj A₀), a₂.IsCartesianOfDegree ∧ a₂.comp (DerivedArrowOver.cartesianArrow g A₀) (f ≫ g) 0 = a := fun {A A₀} a ha => by
    obtain ⟨a₂, h⟩ := ((c A₀).bij f (f ≫ g) rfl 0 0 rfl A).2 a
    dsimp only at h
    exact ⟨a₂, DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0) (h ▸ ha) (c _), h⟩
  obtain ⟨w₂, hw₂, rfl⟩ := fac w hw
  obtain ⟨e₂, he₂, rfl⟩ := fac e he
  obtain ⟨b₂, hb₂, rfl⟩ := fac b hb
  have ov₂ : T.PairingLiesOver π'' π₁ w₂ e₂ b₂ := by
    have hcart := T.tensor_isCartesian (DerivedArrowOver.cartesianArrow g E) (DerivedArrowOver.cartesianArrow g B) (c _) (c _)
    apply (hcart.bij f (f ≫ g) rfl 0 0 rfl _).1
    dsimp only
    have ov' : π''.comp (T.tn (e₂.comp (DerivedArrowOver.cartesianArrow g E) (f ≫ g) 0) (b₂.comp (DerivedArrowOver.cartesianArrow g B) (f ≫ g) 0)) (f ≫ g) 0 =
      (w₂.comp (DerivedArrowOver.cartesianArrow g ω) (f ≫ g) 0).comp π (f ≫ g) 0 := ov
    have ov₁' : π₁.comp (T.tn (DerivedArrowOver.cartesianArrow g E) (DerivedArrowOver.cartesianArrow g B)) g 0 = (DerivedArrowOver.cartesianArrow g ω).comp π g 0 := ov₁
    rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp f) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0),
      ← T.tensorArrow_comp rfl (add_zero 0), ov',
      DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id f) (Category.id_comp g) rfl (add_zero 0) (add_zero 0) (add_zero 0), ov₁',
      DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id g) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
  exact df π'' π₁ w₂ e₂ b₂ hw₂ he₂ hb₂ ov₂ (DerivedArrowOver.IsCartesianOfDegree.bdd (c _) hω) (hg B hB) d₁

theorem isZero_dpb_third_of_isCartesianOfDegree {S : SmallScheme₂} (h : S ⟶ X) {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃)
    (H : ((DerivedArrowOver.cartesianArrow h K₂).comp R.a h 0).IsCartesianOfDegree) : IsZero ((derivedEtalePullback Λ h).obj K₃) := by
  obtain ⟨R', A⟩ := Tri.exists_pull R h (DerivedArrowOver.cartesianArrow h K₁) (DerivedArrowOver.cartesianArrow h K₂) (DerivedArrowOver.cartesianArrow h K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have e : R'.a.comp (DerivedArrowOver.cartesianArrow h K₁) h 0 = (DerivedArrowOver.cartesianArrow h K₂).comp R.a h 0 := A.a
  exact R'.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp h) (add_zero 0) (e ▸ H) (DerivedArrowOver.cart_isCartesianOfDegree _ _))

theorem loc (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (hω : Bdd ω)
    (H : ∀ x : X, ∃ (V : SmallScheme₂) (g : V ⟶ X) (_ : Etale g) (ω' E' B' : D Λ V) (π' : DerivedArrowOver (𝟙 V) 0 ω' (T.ten E' B'))
      (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B),
      x ∈ Set.range g ∧ w.IsCartesianOfDegree ∧ e.IsCartesianOfDegree ∧ b.IsCartesianOfDegree ∧ T.PairingLiesOver π' π w e b ∧ T.IsDual π') : T.IsDual π := by
  obtain ⟨E₀, π₀, d₀⟩ := T.ex ω B hω
  obtain ⟨a', ha', -⟩ := h1.adj_ex π₀ π (DerivedArrowOver.id B) d₀
  refine (h1.adjoint_isCartesian π₀ π _ a' ha' (DerivedArrowOver.id_isCartesianOfDegree B) d₀).2 ?_
  obtain ⟨K₃, R, rfl⟩ := Tri.exists_cone a'
  refine R.isCartesianOfDegree_a_iff.2 (isZero_of_small _ fun x _ => ?_)
  obtain ⟨V, g, hg, ω', E', B', π', w, e, b, ⟨v, hv⟩, hw, he, hb, ov, hd⟩ := H x.pt
  obtain ⟨y, hy, -⟩ := exists_small v
  obtain ⟨π₀', ov₀, -⟩ := h1.overExists π₀ w (DerivedArrowOver.cartesianArrow g E₀) b (DerivedArrowOver.cart_isCartesianOfDegree _ _) hb
  have d₀' := T.et g π₀' π₀ w _ b hw (DerivedArrowOver.cart_isCartesianOfDegree _ _) hb ov₀ d₀
  obtain ⟨c', hc'⟩ := (he.bij (𝟙 V) g (Category.id_comp g) 0 0 rfl _).2 ((DerivedArrowOver.cartesianArrow g E₀).comp R.a g 0)
  have adj := h1.over_adj π₀' π' π₀ π w (DerivedArrowOver.cartesianArrow g E₀) b e b (DerivedArrowOver.id B) R.a (DerivedArrowOver.id B') c' ov₀ ov he hb ha'
    (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) hc'
  have hc : c'.IsCartesianOfDegree := (h1.adjoint_isCartesian π₀' π' _ c' adj (DerivedArrowOver.id_isCartesianOfDegree B') d₀').1 hd
  have cart' : ((DerivedArrowOver.cartesianArrow g E₀).comp R.a g 0).IsCartesianOfDegree := hc' ▸ hc.comp he (Category.id_comp g) (add_zero 0)
  have zg := isZero_dpb_third_of_isCartesianOfDegree g R cart'
  refine isZero_of_pt_eq _ (y.map g) x ?_ (isZero_derivedEtalePullback_comp rfl zg)
  rw [map_pt, hy, hv]

end DualityAlongPushforward
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualityAlongPushforward
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem dn_ex (T : TD₀ Λ) {ν : X ⟶ Y} {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P)
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (hφ : φ.IsPush) : ∃ π, T.IsDirectImagePairing φ τ π' π e b := by
  obtain ⟨u, hu⟩ := (hφ 0 0 rfl _).2 (π'.comp (T.tn e b) ν 0)
  exact ⟨τ.comp u (𝟙 Y) 0, u, hu, rfl⟩

theorem dn_flip (T : TD₀ Λ) {ν : X ⟶ Y} {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P)
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (h : T.IsDirectImagePairing φ τ π' π e b) :
    T.IsDirectImagePairing φ τ (T.flip π') (T.flip π) b e := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨u.comp (T.sw E B) (𝟙 Y) 0, ?_, ?_⟩
  · unfold TD₀.flip
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id ν) (Category.comp_id _) (Category.comp_id ν) (add_zero 0) (add_zero 0) (add_zero 0),
      hu, DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp ν) (Category.comp_id ν) (Category.comp_id ν) (add_zero 0) (add_zero 0) (add_zero 0),
      ← T.tensorSwapNaturality, ← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp ν) (Category.id_comp ν) (add_zero 0) (add_zero 0) (add_zero 0)]
  · unfold TD₀.flip
    rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0)]

theorem dn_fwd (T : DerivedTensorData Λ) {ν : X ⟶ Y} [IsFinite ν] {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P) (τ : DerivedArrowOver (𝟙 Y) 0 ω P)
    (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (hU : IsUp φ τ) (he : e.IsPush) (hb : b.IsPush)
    (hD : T.IsDirectImagePairing φ τ π' π e b) (hd : T.IsDual π') : T.IsDual π := by
  obtain ⟨u, hu, rfl⟩ := hD
  intro M n
  have hc := DerivedArrowOver.cart_isCartesianOfDegree ν M
  have p := T.fin ν (DerivedArrowOver.cartesianArrow ν M) b hc hb
  have h3 := hc.bij (𝟙 X) ν (Category.id_comp ν) n n (add_zero n) E'
  let σ := (Equiv.ofBijective _ h3).symm ∘ (fun a : DerivedArrowOver (𝟙 Y) n E M => e.comp a ν n)
  have hσ : Function.Bijective σ := (Equiv.bijective _).comp (he n n (zero_add n) M)
  have hs : ∀ a, (σ a).comp (DerivedArrowOver.cartesianArrow ν M) ν n = e.comp a ν n := fun a => Equiv.ofBijective_apply_symm_apply _ h3 _
  have hrel : ∀ a : DerivedArrowOver (𝟙 Y) n E M, ∃ u' : DerivedArrowOver (𝟙 Y) n P (T.ten M B),
      φ.comp u' ν n = (π'.comp (T.tn (σ a) (DerivedArrowOver.id B')) (𝟙 X) n).comp (T.tn (DerivedArrowOver.cartesianArrow ν M) b) ν n ∧
      (τ.comp u (𝟙 Y) 0).comp (T.tn a (DerivedArrowOver.id B)) (𝟙 Y) n = τ.comp u' (𝟙 Y) n := fun a =>
    ⟨u.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 Y) n, by
      rw [rel T.toTD₀ π' e b a (σ a) _ (hs a), ← hu,
        DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id ν) (Category.comp_id _) (Category.comp_id ν) (add_zero 0) (zero_add n) (zero_add n)],
      DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (zero_add n) (zero_add n)⟩
  constructor
  · intro a₁ a₂ h
    obtain ⟨u₁, p₁, q₁⟩ := hrel a₁
    obtain ⟨u₂, p₂, q₂⟩ := hrel a₂
    have h' : (τ.comp u (𝟙 Y) 0).comp (T.tn a₁ (DerivedArrowOver.id B)) (𝟙 Y) n = (τ.comp u (𝟙 Y) 0).comp (T.tn a₂ (DerivedArrowOver.id B)) (𝟙 Y) n := h
    have e' := (hU.2 _ p n ((τ.comp u (𝟙 Y) 0).comp (T.tn a₁ (DerivedArrowOver.id B)) (𝟙 Y) n)).unique ⟨u₁, p₁, q₁⟩ ⟨u₂, p₂, h'.trans q₂⟩
    exact hσ.1 ((hd _ n).1 e')
  · intro y
    obtain ⟨v, ⟨u', p', q'⟩, -⟩ := hU.2 _ p n y
    obtain ⟨a', rfl⟩ := (hd _ n).2 v
    obtain ⟨a, rfl⟩ := hσ.2 a'
    obtain ⟨u₁, p₁, q₁⟩ := hrel a
    refine ⟨a, ?_⟩
    have e' : u₁ = u' := (hU.1 n n (zero_add n) _).1 (p₁.trans p'.symm)
    show (τ.comp u (𝟙 Y) 0).comp (T.tn a (DerivedArrowOver.id B)) (𝟙 Y) n = y
    rw [q₁, e', ← q']

theorem isDual_of_isDual_pushforward (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {ν : X ⟶ Y} [IsFinite ν] {ω' E' B' : D Λ X} {P ω E B : D Λ Y} (φ : DerivedArrowOver ν 0 ω' P)
    (τ : DerivedArrowOver (𝟙 Y) 0 ω P) (π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')) (π) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (hU : IsUp φ τ)
    (hω : Bdd ω') (he : e.IsPush) (hb : b.IsPush) (hD : T.IsDirectImagePairing φ τ π' π e b) (hd : T.IsDual π) : T.IsDual π' := by
  obtain ⟨E₂, π₂, d₂⟩ := T.ex ω' B' hω
  obtain ⟨a', ha', -⟩ := h1.adj_ex π₂ π' (DerivedArrowOver.id B') d₂
  refine (h1.adjoint_isCartesian π₂ π' _ a' ha' (DerivedArrowOver.id_isCartesianOfDegree B') d₂).2 ?_
  obtain ⟨Q, e₂, pe₂, -, -⟩ := exists_push_integral ν E₂
  obtain ⟨π₃, hD₃⟩ := dn_ex T.toTD₀ φ τ π₂ e₂ b hU.1
  have d₃ := dn_fwd T φ τ π₂ π₃ e₂ b hU pe₂ hb hD₃ d₂
  obtain ⟨d, hdd⟩ := (pe₂ 0 0 rfl E).2 (a'.comp e ν 0)
  dsimp only at hdd
  obtain ⟨u₃, hu₃, rfl⟩ := hD₃
  obtain ⟨u, hu, rfl⟩ := hD
  have ha'' : π₂.comp (T.tn a' (DerivedArrowOver.id B')) (𝟙 X) 0 = π'.comp (T.tn (DerivedArrowOver.id E') (DerivedArrowOver.id B')) (𝟙 X) 0 := ha'
  have adj : T.Adj (τ.comp u₃ (𝟙 Y) 0) (τ.comp u (𝟙 Y) 0) (DerivedArrowOver.id B) d := by
    unfold TD₀.Adj
    rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0)]
    congr 1
    apply (hU.1 0 0 rfl _).1
    dsimp only
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id ν) (Category.comp_id _) (Category.comp_id ν) (add_zero 0) (add_zero 0) (add_zero 0),
      hu₃, ← rel T.toTD₀ π₂ e₂ b d a' e hdd.symm, ha'', T.tensorArrow_id, DerivedArrowOver.comp_id, T.tensorArrow_id, DerivedArrowOver.comp_id, hu]
  have hdc : d.IsCartesianOfDegree := (h1.adjoint_isCartesian _ _ _ d adj (DerivedArrowOver.id_isCartesianOfDegree B) d₃).1 hd
  exact isCartesianOfDegree_of_isPush_of_comm (conservative_of_isFinite ν) a' e e₂ d he pe₂ hdc hdd.symm

end DualityAlongPushforward

theorem fm2 {Λ : Type} [CommRing Λ] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) : DualityFunctoriality T where
  tensor_vanishesOn := DualityAlongPushforward.tensor_vanishesOn T.toTD₀
  ext0 := fun j _ => DualityAlongPushforward.exists_dual_extensionByZero T j
  van := fun π S hS hd hB => DualityAlongPushforward.van T h1 π S hS hd hB
  homeo := fun g _ _ _ => DualityAlongPushforward.homeo T g
  dp_comp := fun f g hg df dg => DualityAlongPushforward.dp_comp T h1 f g hg df dg
  loc := fun π hω H => DualityAlongPushforward.loc T h1 π hω H

theorem fm3 {Λ : Type} [CommRing Λ] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) : DescendedPairingCalculus T where
  dn_ex := fun φ τ π' e b hφ => DualityAlongPushforward.dn_ex T.toTD₀ φ τ π' e b hφ
  dn_flip := fun φ τ π' π e b h => DualityAlongPushforward.dn_flip T.toTD₀ φ τ π' π e b h
  dn_dual := fun φ τ π' π e b hU hω he hb hD =>
    ⟨DualityAlongPushforward.dn_fwd T φ τ π' π e b hU he hb hD, DualityAlongPushforward.isDual_of_isDual_pushforward T h1 φ τ π' π e b hU hω he hb hD⟩

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace EtaleDuality
namespace ConstructibleOfFiniteCohomology
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem hs_left {K₁ K K₃ : D Λ X} (R : Tri K₁ K K₃) (i : ℤ) (h₁ : IsZero (hs K₃ (i - 1))) (h₂ : IsZero (hs K₃ i)) :
    Nonempty (hs K₁ i ≅ hs K i) := by
  obtain ⟨a, b, c, hd, -, -, -⟩ := R.dist
  let F := DerivedCategory.homologyFunctor (Sh Λ X) 0
  have m : Mono ((F.shift i).map a) :=
    (F.homologySequence_mono_shift_map_mor₁_iff (Triangle.mk a b c) hd (i - 1) i (by omega)).2 (h₁.eq_of_src _ _)
  have e : Epi ((F.shift i).map a) :=
    (F.homologySequence_epi_shift_map_mor₁_iff (Triangle.mk a b c) hd i).2 (h₂.eq_of_tgt _ _)
  have : IsIso ((F.shift i).map a) := isIso_of_mono_of_epi _
  exact ⟨@asIso _ _ _ _ ((F.shift i).map a) this⟩

theorem hs_right {K₁ K K₃ : D Λ X} (R : Tri K₁ K K₃) (i : ℤ) (h₁ : IsZero (hs K₁ i)) (h₂ : IsZero (hs K₁ (i + 1))) :
    Nonempty (hs K i ≅ hs K₃ i) := by
  obtain ⟨a, b, c, hd, -, -, -⟩ := R.dist
  let F := DerivedCategory.homologyFunctor (Sh Λ X) 0
  have m : Mono ((F.shift i).map b) :=
    (F.homologySequence_mono_shift_map_mor₂_iff (Triangle.mk a b c) hd i).2 (h₁.eq_of_src _ _)
  have e : Epi ((F.shift i).map b) :=
    (F.homologySequence_epi_shift_map_mor₂_iff (Triangle.mk a b c) hd i (i + 1) rfl).2 (h₂.eq_of_tgt _ _)
  have : IsIso ((F.shift i).map b) := isIso_of_mono_of_epi _
  exact ⟨@asIso _ _ _ _ ((F.shift i).map b) this⟩

theorem sub_of_ge {K : D Λ X} (a n : ℤ) [K.IsGE a] (h : n < a) : Subsingleton (EtaleHypercohomology K n) := by
  have : (done Λ X).IsLE 0 := inferInstanceAs (((singleTerm₂ Λ X).obj _).IsLE 0)
  exact ⟨fun u v => (DerivedArrowOver.eq_zero_of_le u a 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le v a 0 (by omega)).symm⟩

theorem isZero_of_ge_le {K : D Λ X} (a b : ℤ) [K.IsGE a] [K.IsLE b] (h : b < a) : IsZero K :=
  have : K.IsGE (b + 1) := DerivedCategory.TStructure.t.isGE_of_ge K (b + 1) a (by omega)
  DerivedCategory.TStructure.t.isZero K b (b + 1)

theorem van_trunc {A L L' : D Λ X} (R : Tri A L L') (n : ℤ) [A.IsLE n] [L'.IsGE (n + 1)] {S : Set X} (h : VanOn L S) :
    VanOn A S ∧ VanOn L' S := by
  have key : ∀ x : GPt X, x.pt ∈ S → IsZero ((derivedEtalePullback Λ x.x).obj A) ∧ IsZero ((derivedEtalePullback Λ x.x).obj L') := by
    intro x hx
    obtain ⟨R', -⟩ := Tri.exists_pull R x.x (DerivedArrowOver.cartesianArrow x.x A) (DerivedArrowOver.cartesianArrow x.x L) (DerivedArrowOver.cartesianArrow x.x L') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hc : R'.c.IsCartesianOfDegree := R'.isCartesianOfDegree_c_iff.2 (h x hx)
    have : ((derivedEtalePullback Λ x.x).obj A).IsGE (n + 1 + 1) := IsCartesianOfDegree.isGE hc (n + 1) (n + 1 + 1) rfl
    have z : IsZero ((derivedEtalePullback Λ x.x).obj A) := isZero_of_ge_le (n + 1 + 1) n (by omega)
    exact ⟨z, DualityAlongPushforward.isZero_of_isCartesianOfDegree_id hc z⟩
  exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩

theorem vanOn_of_isCartesianOfDegree {A : D Λ X} {G : D Λ X} {n : ℤ} {φ : DerivedArrowOver (𝟙 X) n A G} (hφ : φ.IsCartesianOfDegree) {S : Set X} (h : VanOn A S) :
    VanOn G S := by
  intro x hx
  exact DualityAlongPushforward.isZero_dpb_of_isCartesianOfDegree₃ (f := x.x) (n := n) (K := (derivedEtalePullback Λ x.x).obj A)
    (φ := (DerivedArrowOver.cartesianArrow x.x A).comp φ x.x n) (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ _ _) (h x hx)

end ConstructibleOfFiniteCohomology

section sky
open ConstructibleOfFiniteCohomology
variable {Λ : Type} [Field Λ] {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} [IsQuasiCompactSeparated X]

theorem ConstructibleOfFiniteCohomology.subsingleton_cohomology_of_vanOn_nonclosed_points (hS : ClosedPointSupportedSheaves Λ) (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (d : ℕ) : ∀ (L : D Λ X) (a b : ℤ), b + 1 - a ≤ d →
    L.IsGE a → L.IsLE b → VanOn L {x | ¬ IsClosed ({x} : Set X)} → ∀ n : ℤ, b < n → Subsingleton (EtaleHypercohomology L n) := by
  induction d with
  | zero =>
    intro L a b hd _ _ _ n _
    exact DualityAlongPushforward.subsingleton_arrow_of_isZero (isZero_of_ge_le a b (by push_cast at hd; omega))
  | succ d ih =>
    intro L a b hd hge hle hv n hn
    by_cases hab : b < a
    · exact DualityAlongPushforward.subsingleton_arrow_of_isZero (isZero_of_ge_le a b hab)
    obtain ⟨A, L', R, hA, hL', hAge, hL'le⟩ := exists_trunc L a
    have := hAge a hge
    have := hL'le b hle
    obtain ⟨vA, vL'⟩ := van_trunc R a hv
    obtain ⟨F, φ, hφ⟩ := exists_single_isCartesianOfDegree A a
    have vF := vanOn_of_isCartesianOfDegree hφ vA
    have s1 : Subsingleton (EtaleHypercohomology (K := (singleTerm₂ Λ X).obj F) (n - a)) := (hS κ f F vF).1 (n - a) (by omega)
    have s2 : Subsingleton (EtaleHypercohomology A n) := (DualityArrowLemmas.precomp_cartesian_bijective hφ (n - a) n (by omega) _).2.subsingleton
    have s3 : Subsingleton (EtaleHypercohomology L' n) := ih L' (a + 1) b (by push_cast at hd; omega) hL' ‹_› vL' n hn
    refine ⟨fun u v => ?_⟩
    have e : ∀ u : EtaleHypercohomology L n, u = 0 := fun u => by
      obtain ⟨y, rfl⟩ := R.ex₂ n _ u (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
    rw [e u, e v]

theorem isZero_cohomologySheaf_of_skyscraper (hS : ClosedPointSupportedSheaves Λ) (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (K : D Λ X) (hK : Bdd K)
    (hv : VanOn K {x | ¬ IsClosed ({x} : Set X)}) (m : ℤ) (h : Subsingleton (EtaleHypercohomology K m)) : IsZero (hs K m) := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨K₁, K₃, R, h₁, h₃, h₁g, -⟩ := exists_trunc K (m - 1)
  have := h₁g a ha
  obtain ⟨v₁, v₃⟩ := van_trunc R (m - 1) hv
  have h₃' : K₃.IsGE m := by simpa using h₃
  obtain ⟨C, K₄, R', c₁, c₄, cg, -⟩ := exists_trunc K₃ m
  have := cg m h₃'
  obtain ⟨vC, -⟩ := van_trunc R' m v₃
  have s₁ : Subsingleton (EtaleHypercohomology K₁ (m + 1)) :=
    ConstructibleOfFiniteCohomology.subsingleton_cohomology_of_vanOn_nonclosed_points hS f (m + 1 - a).toNat K₁ a (m - 1) (by omega) ‹K₁.IsGE a› h₁ v₁ (m + 1) (by omega)
  have e₃ : ∀ u : EtaleHypercohomology K₃ m, u = 0 := fun u => by
    obtain ⟨y, rfl⟩ := R.ex₃ m (m + 1) (by omega) _ u (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
  have s₄ : Subsingleton (EtaleHypercohomology K₄ (m - 1)) := sub_of_ge (m + 1) (m - 1) (by omega)
  have eC : ∀ u : EtaleHypercohomology C m, u = 0 := fun u => by
    have := e₃ (R'.a.comp u (𝟙 X) m)
    obtain ⟨y, rfl⟩ := R'.ex₁ (m - 1) m (by omega) _ u this
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
  have sC : Subsingleton (EtaleHypercohomology C m) := ⟨fun u v => by rw [eC u, eC v]⟩
  obtain ⟨F, φ, hφ⟩ := exists_single_isCartesianOfDegree C m
  have vF := vanOn_of_isCartesianOfDegree hφ vC
  have s0 : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) 0) := (DualityArrowLemmas.precomp_cartesian_bijective hφ 0 m (by omega) _).1.subsingleton
  have zF := (hS κ f F vF).2.2 s0
  have zC : IsZero C := DualityAlongPushforward.isZero_of_isCartesianOfDegree₂ hφ ((derivedEtalePullback Λ (𝟙 X)).map_isZero ((singleTerm₂ Λ X).map_isZero zF))
  have z₄ : IsZero (hs K₄ m) := DerivedCategory.isZero_of_isGE K₄ (m + 1) m (by omega)
  have z₃ : IsZero (hs K₃ m) := by
    obtain ⟨e⟩ := hs_right R' m ((DerivedCategory.homologyFunctor _ m).map_isZero zC)
      (DerivedCategory.isZero_of_isLE C m (m + 1) (by omega))
    exact z₄.of_iso e
  obtain ⟨e⟩ := hs_right R m (DerivedCategory.isZero_of_isLE K₁ (m - 1) m (by omega))
    (DerivedCategory.isZero_of_isLE K₁ (m - 1) (m + 1) (by omega))
  exact z₃.of_iso e

theorem isZero_of_skyscraper_acyclic (hS : ClosedPointSupportedSheaves Λ) (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (K : D Λ X) (hK : Bdd K)
    (hv : VanOn K {x | ¬ IsClosed ({x} : Set X)}) (h : ∀ n, Subsingleton (EtaleHypercohomology K n)) : IsZero K :=
  DualityAlongPushforward.isZero_of_le fun n => (DerivedCategory.isLE_iff K n).2 fun i _ => isZero_cohomologySheaf_of_skyscraper hS f K hK hv i (h i)

end sky
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ConstructibleOfFiniteCohomology
section gen
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem fin_of_ex {A B C : Type*} [AddGroup B] [Finite A] [Finite C] (ψ : A → B) (φ : B → C)
    (h : ∀ x x', φ x = φ x' → ∃ y, x = ψ y + x') : Finite B := by
  classical
  let s : C → B := fun z => if hz : ∃ x, φ x = z then hz.choose else 0
  refine Finite.of_surjective (fun p : A × C => ψ p.1 + s p.2) fun x => ?_
  have hz : ∃ u, φ u = φ x := ⟨x, rfl⟩
  have hs' : φ (s (φ x)) = φ x := by simp only [s, dif_pos hz]; exact hz.choose_spec
  obtain ⟨y, hy⟩ := h x (s (φ x)) hs'.symm
  exact ⟨(y, φ x), hy.symm⟩

theorem fin₃ {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃) (n : ℤ) [Finite (EtaleHypercohomology K₂ n)] [Finite (EtaleHypercohomology K₁ (n + 1))] : Finite (EtaleHypercohomology K₃ n) := by
  refine fin_of_ex (fun y : EtaleHypercohomology K₂ n => R.b.comp y (𝟙 X) n) (fun x : EtaleHypercohomology K₃ n => R.c.comp x (𝟙 X) (n + 1)) fun x x' h => ?_
  have e : R.c.comp (x - x') (𝟙 X) (n + 1) = 0 := by
    have := DerivedArrowOver.comp_add (φ := R.c) (ψ := x - x') (ψ' := x') (fg := 𝟙 X) (k := n + 1) (by simp) (by omega)
    rw [sub_add_cancel] at this
    simpa [h] using this
  obtain ⟨y, hy⟩ := R.ex₃ n (n + 1) (by omega) _ _ e
  exact ⟨y, by simp only [hy, sub_add_cancel]⟩

theorem fin₁ {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃) (n k : ℤ) (hk : 1 + n = k) [Finite (EtaleHypercohomology K₂ k)] [Finite (EtaleHypercohomology K₃ n)] :
    Finite (EtaleHypercohomology K₁ k) := by
  refine fin_of_ex (fun y : EtaleHypercohomology K₃ n => R.c.comp y (𝟙 X) k) (fun x : EtaleHypercohomology K₁ k => R.a.comp x (𝟙 X) k) fun x x' h => ?_
  have e : R.a.comp (x - x') (𝟙 X) k = 0 := by
    have := DerivedArrowOver.comp_add (φ := R.a) (ψ := x - x') (ψ' := x') (fg := 𝟙 X) (k := k) (by simp) (by omega)
    rw [sub_add_cancel] at this
    simpa [h] using this
  obtain ⟨y, hy⟩ := R.ex₁ n k hk _ _ e
  exact ⟨y, by simp only [hy, sub_add_cancel]⟩

theorem van_cov {ι : Type} (P : ι → SmallScheme₂) (g : ∀ i, P i ⟶ X) (cov : ∀ x : X, ¬ IsClosed {x} → ∃ i, x ∈ Set.range (g i))
    (L : D Λ X) (h : ∀ i, IsZero ((derivedEtalePullback Λ (g i)).obj L)) : VanOn L {x | ¬ IsClosed ({x} : Set X)} := by
  intro x hx
  obtain ⟨i, y, hy⟩ := cov _ hx
  obtain ⟨z, hz⟩ := exists_small y
  refine isZero_of_pt_eq _ (z.map (g i)) x ?_ (DualityAlongPushforward.isZero_derivedEtalePullback_comp rfl (h i))
  have : (z.map (g i)).pt = g i z.pt := Scheme.Hom.comp_apply z.x (g i) _
  rw [this, hz.1, hy]

end gen
section main
variable {Λ : Type} [Field Λ] {X : SmallScheme₂}

theorem cons_zero (hCD : ConstructibleComplexCalculus Λ) {F : Sh Λ X} (h : IsZero F) : Cons F :=
  (hCD.singleTerm₂ F).1 (hCD.zero _ ((singleTerm₂ Λ X).map_isZero h))

theorem cons_iso (hB : StBasic Λ) {F G : Sh Λ X} (e : F ≅ G) (h : Cons F) : Cons G := hB.1 e.hom h

theorem isConstructibleComplex_of_triangle_isLE (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) {E K₁ K₃ : D Λ X} (R : Tri K₁ E K₃) (n a : ℤ) [K₁.IsLE n] [K₃.IsGE (n + 1)]
    [K₁.IsGE a] (h : ∀ i, i ≤ n → Cons (hs E i)) : IsConstructibleComplex K₁ := by
  refine ⟨⟨a, n, ‹_›, ‹_›⟩, fun i => ?_⟩
  by_cases hi : i ≤ n
  · obtain ⟨e⟩ := hs_left R i (DerivedCategory.isZero_of_isGE K₃ (n + 1) _ (by omega))
      (DerivedCategory.isZero_of_isGE K₃ (n + 1) _ (by omega))
    exact cons_iso hB e.symm (h i hi)
  · exact cons_zero hCD (DerivedCategory.isZero_of_isLE K₁ n i (by omega))

theorem cons_of_fin (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) (hC : StCover Λ) (hS : ClosedPointSupportedSheaves Λ) {κ : Type} [Field κ] [IsAlgClosed κ] [IsQuasiCompactSeparated X]
    (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (fin : ∀ K : D Λ X, IsConstructibleComplex K → ∀ n, Finite (EtaleHypercohomology K n)) {ι : Type} [Finite ι]
    (P : ι → SmallScheme₂) (g : ∀ i, P i ⟶ X) (cov : ∀ x : X, ¬ IsClosed {x} → ∃ i, x ∈ Set.range (g i)) (F : Sh Λ X)
    (hF : ∀ i, Cons ((pb Λ (g i)).obj F)) (h0 : Finite (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) 0)) : Cons F := by
  obtain ⟨G, m, cG, mono, hiso⟩ := hC F ι P g hF
  let S : ShortComplex (Sh Λ X) := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
  have hS' : S.ShortExact := { exact := ShortComplex.exact_cokernel m, mono_f := mono, epi_g := inferInstanceAs (Epi (cokernel.π m)) }
  have zi : ∀ i, IsZero ((derivedEtalePullback Λ (g i)).obj ((singleTerm₂ Λ X).obj (cokernel m))) := fun i => by
    have e : (pb Λ (g i)).map (cokernel.π m) = 0 := by
      have := hiso i
      rw [← cancel_epi ((pb Λ (g i)).map m), ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
    have : Epi ((pb Λ (g i)).map (cokernel.π m)) := inferInstance
    have z := IsZero.of_epi_eq_zero _ e
    exact DualityAlongPushforward.isZero_dpb_of_isCartesianOfDegree₃ (φ := DerivedArrowOver.ofSh (𝟙 _)) ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) ((singleTerm₂ Λ (P i)).map_isZero z)
  have vQ := van_cov P g cov _ zi
  have f1 : Finite (EtaleHypercohomology ((singleTerm₂ Λ X).obj G) (0 + 1)) := fin _ ((hCD.singleTerm₂ G).2 cG) _
  have f2 : Finite (EtaleHypercohomology ((singleTerm₂ Λ X).obj (cokernel m)) 0) := fin₃ (Tri.ofSES hS') 0
  exact hB.2.1 S hS'.exact cG ((hS κ f _ vQ).2.1 f2) hS'.epi_g

theorem dual_pull (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (hCD : ConstructibleComplexCalculus Λ) {X : SmallScheme₂} {ω : D Λ X} (G : Glob T X ω) {E B : D Λ X}
    (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (hd : T.IsDual π) (hB : IsConstructibleComplex B) (i : G.ι) : IsConstructibleComplex ((derivedEtalePullback Λ (G.g i)).obj E) := by
  obtain ⟨π', hπ', -⟩ := h1.overExists π (DerivedArrowOver.cartesianArrow (G.g i) ω) (DerivedArrowOver.cartesianArrow (G.g i) E) (DerivedArrowOver.cartesianArrow (G.g i) B) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have d' := G.dp i π' π _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hπ' G.bdd hB hd
  have := G.qc i
  exact (G.auxiliaryComponent₄ i π' d' (hCD.cart (G.g i) (DerivedArrowOver.cartesianArrow (G.g i) B) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hB)).1

theorem fin_hom {X : SmallScheme₂} [Finite Λ] {ω : D Λ X} {e : ℤ} {t : EtaleHypercohomology ω e →ₗ[Λ] Λ} (hp : PerfOn Set.univ t) {B : D Λ X} (a b : ℤ)
    [B.IsGE a] [B.IsLE b] (i m : ℤ) (h : m + i = e) [Finite (EtaleHypercohomology B i)] : Finite (DerivedArrowOver (𝟙 X) m ω B) :=
  have : Finite (Module.Dual Λ (EtaleHypercohomology B i)) := Finite.of_injective (fun v : Module.Dual Λ (EtaleHypercohomology B i) => (v : EtaleHypercohomology B i → Λ)) DFunLike.coe_injective
  Finite.of_injective _ (hp B a b (fun _ hx => absurd (Set.mem_univ _) hx) i m h).1

theorem sub_hom {X : SmallScheme₂} {ω : D Λ X} {e : ℤ} {t : EtaleHypercohomology ω e →ₗ[Λ] Λ} (hp : PerfOn Set.univ t) {B : D Λ X} (a b : ℤ)
    [B.IsGE a] [B.IsLE b] (i m : ℤ) (h : m + i = e) [Subsingleton (EtaleHypercohomology B i)] : Subsingleton (DerivedArrowOver (𝟙 X) m ω B) :=
  have : Subsingleton (Module.Dual Λ (EtaleHypercohomology B i)) := ⟨fun u v => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  (hp B a b (fun _ hx => absurd (Set.mem_univ _) hx) i m h).1.subsingleton

theorem step (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) (hC : StCover Λ) (hS : ClosedPointSupportedSheaves Λ) {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} [IsQuasiCompactSeparated X]
    (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (fin : ∀ K : D Λ X, IsConstructibleComplex K → ∀ n, Finite (EtaleHypercohomology K n)) {ι : Type} [Finite ι]
    (P : ι → SmallScheme₂) (g : ∀ i, P i ⟶ X) (qc : ∀ i, QuasiCompact (g i)) (cov : ∀ x : X, ¬ IsClosed {x} → ∃ i, x ∈ Set.range (g i))
    {E : D Λ X} (a : ℤ) [E.IsGE a] (hE : ∀ i, IsConstructibleComplex ((derivedEtalePullback Λ (g i)).obj E)) (hf : ∀ m, Finite (EtaleHypercohomology E m)) (m : ℤ)
    (h : ∀ n, n < m → Cons (hs E n)) : Cons (hs E m) := by
  obtain ⟨K₁, K₃, R, h₁, h₃, h₁g, -⟩ := exists_trunc E (m - 1)
  have := h₁g a ‹_›
  have cK : IsConstructibleComplex K₁ := isConstructibleComplex_of_triangle_isLE hCD hB R (m - 1) a fun i hi => h i (by omega)
  have h₃' : K₃.IsGE m := by simpa using h₃
  obtain ⟨C, K₄, R', c₁, c₄, cg, -⟩ := exists_trunc K₃ m
  have := cg m h₃'
  have := hf m
  have := fin K₁ cK (m + 1)
  have f₃ : Finite (EtaleHypercohomology K₃ m) := fin₃ R m
  have s₄ : Subsingleton (EtaleHypercohomology K₄ (m - 1)) := sub_of_ge (m + 1) (m - 1) (by omega)
  have fC : Finite (EtaleHypercohomology C m) := fin₁ R' (m - 1) m (by omega)
  obtain ⟨F, φ, hφ⟩ := exists_single_isCartesianOfDegree C m
  have f₀ : Finite (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) 0) := Finite.of_injective _ (DualityArrowLemmas.precomp_cartesian_bijective hφ 0 m (by omega) _).1
  have pF : ∀ i, Cons ((pb Λ (g i)).obj F) := fun i => by
    have := qc i
    obtain ⟨R₁, -⟩ := Tri.exists_pull R (g i) (DerivedArrowOver.cartesianArrow (g i) K₁) (DerivedArrowOver.cartesianArrow (g i) E) (DerivedArrowOver.cartesianArrow (g i) K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    obtain ⟨R₂, -⟩ := Tri.exists_pull R' (g i) (DerivedArrowOver.cartesianArrow (g i) C) (DerivedArrowOver.cartesianArrow (g i) K₃) (DerivedArrowOver.cartesianArrow (g i) K₄) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have d₃ := ((hCD.trunc (m - 1) R₁ inferInstance inferInstance).1 (hE i)).2
    have dC := ((hCD.trunc m R₂ inferInstance inferInstance).1 d₃).1
    have cφ : ((DerivedArrowOver.cartesianArrow (g i) C).comp φ (g i) m).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ _ _
    have co : (DerivedArrowOver.ofSh (𝟙 _) : DerivedArrowOver (g i) 0 ((singleTerm₂ Λ (P i)).obj ((pb Λ (g i)).obj F)) ((singleTerm₂ Λ X).obj F)).IsCartesianOfDegree :=
      (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
    obtain ⟨ψ, hψ⟩ := (co.bij (𝟙 _) (g i) (Category.id_comp _) m m (by omega) ((derivedEtalePullback Λ (g i)).obj C)).2
      ((DerivedArrowOver.cartesianArrow (g i) C).comp φ (g i) m)
    have cψ : ψ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := g i) (k := m) (Category.id_comp _) (by omega) (by simpa only [hψ] using cφ) co
    exact (hCD.singleTerm₂ _).1 ((hCD.iso ψ cψ).1 dC)
  have cF := cons_of_fin hCD hB hC hS f fin P g cov F pF f₀
  have cC : IsConstructibleComplex C := (hCD.iso φ hφ).2 ((hCD.singleTerm₂ F).2 cF)
  obtain ⟨e₁⟩ := hs_left R' m (DerivedCategory.isZero_of_isGE K₄ (m + 1) _ (by omega))
    (DerivedCategory.isZero_of_isGE K₄ (m + 1) _ (by omega))
  obtain ⟨e₂⟩ := hs_right R m (DerivedCategory.isZero_of_isLE K₁ (m - 1) _ (by omega))
    (DerivedCategory.isZero_of_isLE K₁ (m - 1) _ (by omega))
  exact cons_iso hB (e₁ ≪≫ e₂.symm) (cC.2 m)

end main
end ConstructibleOfFiniteCohomology
open ConstructibleOfFiniteCohomology in
theorem stGlob4 {Λ} [Field Λ] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (hCD : ConstructibleComplexCalculus Λ) (hB : StBasic Λ) (hC : StCover Λ) (hS : ClosedPointSupportedSheaves Λ)
    (hN : ConstructibleIffNoetherian Λ) (hN' : NoetherianObjectLocal Λ) : StGlob4 T := by
  intro hΛ X ω G E B π hd hcB
  let _ := G.fld
  have := G.cl
  have := G.qs
  have := G.lft
  have := G.fι
  have hE := dual_pull T h1 hCD G π hd hcB
  have cB := hcB
  obtain ⟨⟨a₀, b₀, ha, hb⟩, -⟩ := hcB
  obtain ⟨w₀, hw⟩ := G.bdd
  have hEg : E.IsGE (w₀ - b₀) := h1.ge π _ _ hd hw hb
  have hEf : ∀ m, Finite (EtaleHypercohomology E m) := fun m => by
    have := G.fin B cB (G.e - m)
    have := fin_hom (B := B) G.perf a₀ b₀ (G.e - m) m (by omega)
    exact Finite.of_injective _ (h1.toHom_bij π m hd).1
  have hEz : ∀ m, G.e - a₀ < m → Subsingleton (EtaleHypercohomology E m) := fun m hm => by
    have : Subsingleton (EtaleHypercohomology B (G.e - m)) := sub_of_ge a₀ _ (by omega)
    have := sub_hom (B := B) G.perf a₀ b₀ (G.e - m) m (by omega)
    exact (h1.toHom_bij π m hd).1.subsingleton
  have hst := step hCD hB hC hS G.f G.fin G.P G.g G.qc G.cov (w₀ - b₀) hE hEf
  have hall : ∀ d : ℕ, ∀ n, n < w₀ - b₀ + d → Cons (hs E n) := by
    intro d
    induction d with
    | zero => exact fun n hn => cons_zero hCD (DerivedCategory.isZero_of_isGE E (w₀ - b₀) n (by simpa using hn))
    | succ d ih =>
      intro n hn
      by_cases h : n < w₀ - b₀ + d
      · exact ih n h
      · exact hst n fun k hk => ih k (by push_cast at hn; omega)
  have hall' : ∀ n, Cons (hs E n) := fun n => hall (n + 1 - (w₀ - b₀)).toNat n (by omega)
  have hb' : ∀ i, ∃ b, ((derivedEtalePullback Λ (G.g i)).obj E).IsLE b := fun i => by
    obtain ⟨⟨_, b, -, h⟩, -⟩ := hE i
    exact ⟨b, h⟩
  choose bi hbi using hb'
  obtain ⟨c, hc⟩ := Finite.exists_le bi
  obtain ⟨K₁, K, R, h₁, h₃, h₁g, -⟩ := exists_trunc E c
  have := h₁g _ hEg
  have cK : IsConstructibleComplex K₁ := isConstructibleComplex_of_triangle_isLE hCD hB R c (w₀ - b₀) fun i _ => hall' i
  have vK : VanOn K {x | ¬ IsClosed ({x} : Set X)} := van_cov G.P G.g G.cov K fun i => by
    obtain ⟨R₁, -⟩ := Tri.exists_pull R (G.g i) (DerivedArrowOver.cartesianArrow (G.g i) K₁) (DerivedArrowOver.cartesianArrow (G.g i) E) (DerivedArrowOver.cartesianArrow (G.g i) K) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have := hbi i
    have : ((derivedEtalePullback Λ (G.g i)).obj E).IsLE c := DerivedCategory.TStructure.t.isLE_of_le _ (bi i) c (hc i)
    have : ((derivedEtalePullback Λ (G.g i)).obj K).IsLE c := (DerivedCategory.isLE_iff _ c).2 fun j hj => by
      obtain ⟨e⟩ := hs_right R₁ j (DerivedCategory.isZero_of_isLE _ c _ (by omega)) (DerivedCategory.isZero_of_isLE _ c _ (by omega))
      exact (DerivedCategory.isZero_of_isLE _ c _ hj).of_iso e.symm
    exact isZero_of_ge_le (c + 1) c (by omega)
  have hK₁ : ∀ n, G.d + c < n → Subsingleton (EtaleHypercohomology K₁ n) := fun n hn =>
    subsingleton_HH_of_sheaf_vanishing G.d G.cd K₁ ⟨_, ‹_›⟩ c n hn
  let M := max (G.e - a₀) (max (G.d + c) c)
  have hKz : ∀ m, M < m → IsZero (hs K m) := fun m hm => by
    have hm₁ : G.e - a₀ < m := lt_of_le_of_lt (le_max_left _ _) hm
    have hm₂ : G.d + c < m := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
    have := hEz m hm₁
    have := hK₁ (m + 1) (by omega)
    refine isZero_cohomologySheaf_of_skyscraper hS G.f K ⟨_, h₃⟩ vK m ⟨fun u v => ?_⟩
    have e : ∀ u : EtaleHypercohomology K m, u = 0 := fun u => by
      obtain ⟨y, rfl⟩ := R.ex₃ m (m + 1) (by omega) _ u (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
    rw [e u, e v]
  have le_preimage_slice_box : E.IsLE M := (DerivedCategory.isLE_iff _ M).2 fun i hi => by
    have hi' : c < i := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hi
    obtain ⟨e⟩ := hs_right R i (DerivedCategory.isZero_of_isLE K₁ c _ hi') (DerivedCategory.isZero_of_isLE K₁ c _ (by omega))
    exact (hKz i hi).of_iso e
  exact ⟨⟨_, _, hEg, le_preimage_slice_box⟩, hall'⟩
end EtaleDuality
end
end
