import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.DirectedUnion
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
structure ClosedPair (X : SmallScheme₂) where
  T : Set X
  T' : Set X
  cT : IsClosed T
  cT' : IsClosed T'
def ClosedPair.univ (X : SmallScheme₂) : ClosedPair X := ⟨Set.univ, ∅, isClosed_univ, isClosed_empty⟩
def ClosedPair.cl {X : SmallScheme₂} (T : Set X) (h : IsClosed T) : ClosedPair X := ⟨T, ∅, h, isClosed_empty⟩
def ClosedPair.pre (g : Y ⟶ X) (s : ClosedPair X) : ClosedPair Y :=
  ⟨g.base ⁻¹' s.T, g.base ⁻¹' s.T', s.cT.preimage g.base.hom.continuous, s.cT'.preimage g.base.hom.continuous⟩
def ClosedPair.ClosedPairMapsTo (s' : ClosedPair Y) (g : Y ⟶ X) (s : ClosedPair X) : Prop := s'.T ⊆ g.base ⁻¹' s.T ∧ s'.T' ⊆ g.base ⁻¹' s.T'
structure Loc (s : ClosedPair X) (K : D Λ X) where
  P : D Λ X
  ρ : DerivedArrowOver (𝟙 X) 0 P K
  hρ : IsRes s.T ρ
  J : D Λ X
  ι : DerivedArrowOver (𝟙 X) 0 P J
  hι : IsSub s.T' ι
theorem Loc.nonempty (s : ClosedPair X) (K : D Λ X) : Nonempty (Loc (Λ := Λ) s K) := by
  obtain ⟨_, P, R, -, hR, -⟩ := exists_res_tri s.cT K
  obtain ⟨J, _, R', hR', -, -⟩ := exists_res_tri s.cT' P
  exact ⟨⟨P, R.b, hR, J, R'.a, hR'⟩⟩
def lc (s : ClosedPair X) (K : D Λ X) : Loc (Λ := Λ) s K := Classical.choice (Loc.nonempty s K)
def LocalisedObject (s : ClosedPair X) (K : D Λ X) : D Λ X := (lc (Λ := Λ) s K).J
abbrev LocalisedConstant (Λ : Type) [CommRing Λ] (s : ClosedPair X) : D Λ X := LocalisedObject s (done Λ X)
def IsLo {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (ψ : DerivedArrowOver g m (LocalisedObject s' K') (LocalisedObject s K)) : Prop :=
  ∃ ψ₁ : DerivedArrowOver g m (lc s' K').P (lc s K).P, ψ₁.comp (lc s K).ρ g m = (lc s' K').ρ.comp φ g m ∧
    (lc s' K').ι.comp ψ g m = ψ₁.comp (lc s K).ι g m
theorem exists_isLo {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K' K) : ∃! ψ : DerivedArrowOver g m (LocalisedObject s' K') (LocalisedObject s K), IsLo φ ψ := by
  obtain ⟨ψ₁, h₁, u₁⟩ := IsRes.lift (φ := φ) (lc s' K').hρ (lc s K).hρ s'.cT h.1
  obtain ⟨ψ, h₂, u₂⟩ := IsSub.lift (φ := ψ₁) (lc s' K').hι (lc s K).hι s'.cT' h.2
  refine ⟨ψ, ⟨ψ₁, h₁, h₂⟩, fun ψ' ⟨ψ₁', h₁', h₂'⟩ => ?_⟩
  have := u₁ ψ₁' h₁'; subst this
  exact u₂ ψ' h₂'
def lo {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (h : s'.ClosedPairMapsTo g s)
    (φ : DerivedArrowOver g m K' K) : DerivedArrowOver g m (LocalisedObject s' K') (LocalisedObject s K) := Classical.choose (exists_isLo h φ)
theorem lo_spec {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (h : s'.ClosedPairMapsTo g s)
    (φ : DerivedArrowOver g m K' K) : IsLo φ (lo h φ) := (Classical.choose_spec (exists_isLo h φ)).1
abbrev LocallyClosedCohomology (Λ : Type) [CommRing Λ] (s : ClosedPair X) (n : ℤ) : Type 1 := EtaleHypercohomology (LocalisedConstant Λ s) n
def localisedCohomologyPullback {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s) (n : ℤ) : LocallyClosedCohomology Λ s n →ₗ[Λ] LocallyClosedCohomology Λ s' n :=
  (lo h (DerivedArrowOver.u g)).actLinearMap n n
structure CorrespondenceWithTrace {κ : Type} [Field κ] (Λ : Type) [CommRing Λ] (f : X ⟶ Sp κ) where
  C : SmallScheme₂
  c₁ : C ⟶ X
  c₂ : C ⟶ X
  ov : c₁ ≫ f = c₂ ≫ f
  [qs : IsQuasiCompactSeparated C]
  [pr : IsProper c₂]
  pbc : UniversalPushforwardBaseChange Λ c₂
  P : D Λ X
  φ : DerivedArrowOver c₂ 0 (done Λ C) P
  hφ : φ.IsPush
  τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P
attribute [instance] CorrespondenceWithTrace.qs CorrespondenceWithTrace.pr
variable {κ : Type} [Field κ] {f : X ⟶ Sp κ}
def CorrespondenceWithTrace.Adm (c : CorrespondenceWithTrace Λ f) (s₂ s₁ : ClosedPair X) : Prop := (ClosedPair.pre c.c₂ s₂).ClosedPairMapsTo c.c₁ s₁
def CorrespondenceWithTrace.IsCorrespondenceImage (c : CorrespondenceWithTrace Λ f) {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (n : ℤ) (y : LocallyClosedCohomology Λ s₁ n) (z : LocallyClosedCohomology Λ s₂ n) : Prop :=
  ∃ w : EtaleHypercohomology (LocalisedObject s₂ c.P) n, (lo (s' := ClosedPair.pre c.c₂ s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ c.φ).act w n = localisedCohomologyPullback h n y ∧
    (lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ c.τ).act w n = z
def RationalPointOver₂ (f : X ⟶ Sp κ) : Type := {x : Sp κ ⟶ X // x ≫ f = 𝟙 _}
def RationalPointOver₂.pt {f : X ⟶ Sp κ} (x : RationalPointOver₂ f) : X := x.1 (closedPoint κ)
def CorrespondenceWithTrace.Rel (c : CorrespondenceWithTrace Λ f) (x' x : RationalPointOver₂ f) : Prop := ∃ z : Sp κ ⟶ c.C, z ≫ c.c₁ = x'.1 ∧ z ≫ c.c₂ = x.1
def evL (s : ClosedPair X) (x : RationalPointOver₂ f) (y : LocallyClosedCohomology Λ s 0) : LocallyClosedCohomology Λ (ClosedPair.univ (Sp κ)) 0 := by
  classical
  exact if h : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo x.1 s then localisedCohomologyPullback h 0 y else 0
def ClosedPair.pt (x : RationalPointOver₂ f) (h : IsClosed {x.pt}) : ClosedPair X := ClosedPair.cl {x.pt} h
def CorrespondenceWithTrace.IsCorrespondenceWeight (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (μ : RationalPointOver₂ f →₀ Λ) : Prop :=
  (∀ x', μ x' ≠ 0 → c.Rel x' x) ∧ ∀ (hx : IsClosed {x.pt}) (S : Set X) (hS : IsClosed S)
    (h : c.Adm (ClosedPair.pt x hx) (ClosedPair.cl S hS)) (y : LocallyClosedCohomology Λ (ClosedPair.cl S hS) 0) (z : LocallyClosedCohomology Λ (ClosedPair.pt x hx) 0), c.IsCorrespondenceImage h 0 y z →
    evL _ x z = μ.sum fun x' m => m • evL _ x' y
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ]
def LocalisedArrowFunctoriality : Prop :=
  (∀ {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X) (hg : g ≫ g' = gg)
    (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {m m' : ℤ} {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K),
    (lo h φ).comp (lo h' ψ) gg (m + m') = lo h'' (Λ := Λ) (φ.comp ψ gg (m + m'))) ∧
  (∀ {X : SmallScheme₂} (s : ClosedPair X) (K : D Λ X), lo (Λ := Λ) (g := 𝟙 X) (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.id K) = DerivedArrowOver.id _) ∧
  (∀ {X Y : SmallScheme₂} {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (a b : Λ) (φ ψ : DerivedArrowOver g m K' K),
    lo h (a • φ + b • ψ) = a • lo h φ + b • lo h ψ) ∧
  (∀ {X Y : SmallScheme₂} {g : Y ⟶ X} (s : ClosedPair X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K), φ.IsCartesianOfDegree →
    (lo (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ).IsCartesianOfDegree) ∧
  (∀ {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {g : Y ⟶ X} (s : ClosedPair X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K), UniversalPushforwardBaseChange Λ g → Bdd K' → φ.IsPush →
    (lo (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ).IsPush) ∧
  (∀ {X : SmallScheme₂} (s₁ s₂ s₃ : ClosedPair X) (h₁ : s₂.ClosedPairMapsTo (𝟙 X) s₁) (h₂ : s₃.ClosedPairMapsTo (𝟙 X) s₂) (n : ℤ), s₁.T = s₂.T → s₂.T' = s₃.T' →
    s₃.T = s₁.T' → ∀ y : LocallyClosedCohomology Λ s₂ n, localisedCohomologyPullback h₂ n y = 0 ↔ ∃ x, localisedCohomologyPullback h₁ n x = y) ∧
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X Y : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] {g : Y ⟶ X}
    [IsIntegralHom g] {s' : ClosedPair Y} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s),
    (∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∉ s.T' → ∃! y : Sp κ ⟶ Y, y ≫ g = x.1 ∧ y (closedPoint κ) ∈ s'.T ∧
      y (closedPoint κ) ∉ s'.T') →
    (∀ y : Sp κ ⟶ Y, y ≫ g ≫ f = 𝟙 _ → y (closedPoint κ) ∈ s'.T → y (closedPoint κ) ∉ s'.T' →
      (y ≫ g) (closedPoint κ) ∈ s.T ∧ (y ≫ g) (closedPoint κ) ∉ s.T') →
    (lo h (Λ := Λ) (DerivedArrowOver.u g)).Acyc
variable {Λ}
def OpFun (Λ : Type) [CommRing Λ] : Prop := ∀ {X : SmallScheme₂} [IsQuasiCompactSeparated X] {κ : Type} [Field κ] {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f)
  {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (n : ℤ) (y : LocallyClosedCohomology Λ s₁ n), ∃! z, c.IsCorrespondenceImage h n y z
class Good {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) : Prop where
  qs : IsQuasiCompactSeparated X
  lft : LocallyOfFiniteType f
  sep : IsSeparated f
def CCComp (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c c' : CorrespondenceWithTrace Λ f), ∃ c'' : CorrespondenceWithTrace Λ f, (∀ a b, c''.Rel a b ↔ ∃ m, c.Rel a m ∧ c'.Rel m b) ∧
    (∀ s₃ s₂ s₁ (h : c.Adm s₂ s₁) (h' : c'.Adm s₃ s₂), ∃ h'' : c''.Adm s₃ s₁,
      ∀ n y z, c''.IsCorrespondenceImage h'' n y z ↔ ∃ z₁, c.IsCorrespondenceImage h n y z₁ ∧ c'.IsCorrespondenceImage h' n z₁ z) ∧
    ∀ b (μ' : RationalPointOver₂ f →₀ Λ) (μ : RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ), c'.IsCorrespondenceWeight b μ' → (∀ m, c'.Rel m b → c.IsCorrespondenceWeight m (μ m)) →
      c''.IsCorrespondenceWeight b (μ'.sum fun m a => a • μ m)
def CorrespondenceWithTrace.Img {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) : Prop :=
  IsClosedImmersion (pullback.lift c.c₁ c.c₂ c.ov : c.C ⟶ pullback f f)
def CorrespondenceLinearCombination (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c c' : CorrespondenceWithTrace Λ f) (a a' : Λ), ∃ c'' : CorrespondenceWithTrace Λ f, c''.Img ∧ (∀ x' x, c''.Rel x' x ↔ c.Rel x' x ∨ c'.Rel x' x) ∧
    (∀ s₂ s₁ (h : c.Adm s₂ s₁) (h' : c'.Adm s₂ s₁), ∃ h'' : c''.Adm s₂ s₁,
      ∀ n y z z', c.IsCorrespondenceImage h n y z → c'.IsCorrespondenceImage h' n y z' → c''.IsCorrespondenceImage h'' n y (a • z + a' • z')) ∧
    ∀ x μ μ', c.IsCorrespondenceWeight x μ → c'.IsCorrespondenceWeight x μ' → c''.IsCorrespondenceWeight x (a • μ + a' • μ')
def CCGraph (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (F : X ⟶ X) (hF : F ≫ f = f), ∃ c : CorrespondenceWithTrace Λ f, (∀ x' x : RationalPointOver₂ f, c.Rel x' x ↔ x'.1 = x.1 ≫ F) ∧
    (∀ s₂ s₁ (h : s₂.ClosedPairMapsTo F s₁), ∃ h' : c.Adm s₂ s₁, ∀ n y, c.IsCorrespondenceImage h' n y (localisedCohomologyPullback h n y)) ∧
    ∀ x : RationalPointOver₂ f, c.IsCorrespondenceWeight x (Finsupp.single ⟨x.1 ≫ F, by rw [Category.assoc, hF, x.2]⟩ 1)
def CCVan1 (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c : CorrespondenceWithTrace Λ f) (s₂ s₁ : ClosedPair X) (h : c.Adm s₂ s₁),
  (∀ x : RationalPointOver₂ f, x.pt ∈ s₂.T → x.pt ∉ s₂.T' → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  ∀ n y z, c.IsCorrespondenceImage h n y z → z = 0
def CCVan2 (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X Xb : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (fb : Xb ⟶ Sp κ) (j : X ⟶ Xb) [IsOpenImmersion j], IsProj fb → j ≫ fb = f → ∀ (n : ℕ) [SmoothOfRelativeDimension n f]
  (c : CorrespondenceWithTrace Λ f) (Y B : Set X), c.Img → IsClosed Y → IsClosed B → B ⊆ Y → (∃ m, m + 1 ≤ n ∧ TrLe f Y m) →
  (∃ m, m + 2 ≤ n ∧ TrLe f B m) → (∀ x : RationalPointOver₂ f, x.pt ∉ Y → c.IsCorrespondenceWeight x 0) →
  (∀ x : RationalPointOver₂ f, x.pt ∉ B → {x' | c.Rel x' x}.Finite) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → ∃ T : Set X, IsClosed T ∧ TrLe f T 1 ∧ ∀ x', c.Rel x' x → x'.pt ∈ T) →
  ∀ s₂ s₁ (h : c.Adm s₂ s₁) n y z, c.IsCorrespondenceImage h n y z → z = 0
def ClosedPair.co {X : SmallScheme₂} (E : Set X) (hE : IsClosed E) : ClosedPair X := ⟨Set.univ, E, isClosed_univ, hE⟩
def ProjectiveLineFrobenius (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] (Q : P1 (Sp κ)) (N : ℕ) (Fr : Q.P ⟶ Q.P),
  IsFrobeniusOnProjectiveLine Q N Fr → 0 < N → ∀ (E : Set Q.P) (hE : IsClosed E), E.Finite → (∀ x ∈ E, Fr.base x = x) →
  ∀ (h : (ClosedPair.co E hE).ClosedPairMapsTo Fr (ClosedPair.co E hE)) (n : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.co E hE) n),
    (n = 0 ∨ n = 1 → localisedCohomologyPullback h n y = y) ∧ (n = 2 → localisedCohomologyPullback h n y = (N : Λ) • y) ∧ (n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 → y = 0)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
def IsGlobalClass {X : SmallScheme₂} {n : ℤ} (y : EtaleHypercohomology (done Λ X) n) (z : LocallyClosedCohomology Λ (ClosedPair.univ X) n) : Prop :=
  (lc (Λ := Λ) (ClosedPair.univ X) (done Λ X)).ι.act z n = (lc (Λ := Λ) (ClosedPair.univ X) (done Λ X)).ρ.act y n
def GenLink (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ)
  (A : SmoothAmbientOverTrait O K n) (c : GenericallyEtaleCorrespondence A), IsUnit (l : O) → ∃ cs : CorrespondenceWithTrace Λ A.fs, (∀ x' x : A.Pts, cs.Rel x' x ↔ c.Rel x' x) ∧
    IsProper cs.c₁ ∧ (∃ h : cs.Adm (ClosedPair.univ _) (ClosedPair.univ _), ∀ (b : ℤ) (T : Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b)),
      IsHecke Λ c.d₁ c.d₂ b T → ∀ y : EtaleHypercohomology (done Λ A.X) b, ∃ y' : EtaleHypercohomology (done Λ A.X) b, puL Λ A.g b y' = T (puL Λ A.g b y) ∧
        ∀ z z', IsGlobalClass (puL Λ A.i b y) z → IsGlobalClass (puL Λ A.i b y') z' → cs.IsCorrespondenceImage h b z z') ∧
    ∀ (p : A.Lifts) (μ : A.Pts →₀ Λ), {x' | c.Rel x' p.red}.Finite →
      (∀ x', μ x' = (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ ∃ r : A.Lifts, r.1 = y ≫ c.c₁ ∧ r.red = x'} : Λ)) →
      cs.IsCorrespondenceWeight p.red μ
def L5c (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f],
  (l : κ) ≠ 0 → ∀ (N : ℕ) (c : CorrespondenceWithTrace Λ f) (F Φ : X ⟶ X) (S : X ≅ X), c.Img → IsProper c.c₁ → F ≫ f = f → S.hom ≫ f = f →
  Φ = F ≫ F ≫ S.inv → ∀ (hΦf : Φ ≫ f = f) (SS B T' : Set X) (hS : IsClosed SS) (hB : IsClosed B) (hT : IsClosed T'), SS ⊆ B →
  (∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → (x.1 ≫ Φ) (closedPoint κ) ∈ B) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ T' ↔ (x.1 ≫ Φ) (closedPoint κ) ∈ T') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → (y.pt ∈ T' ↔ x'.pt ∈ T')) →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → y.pt ∈ B) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ B → y.pt ∉ SS → ∃! x' : RationalPointOver₂ f, x'.pt ∈ SS ∧ c.Rel y x') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → c.Rel ⟨y.1 ≫ Φ, by rw [Category.assoc, hΦf, y.2]⟩ x') →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → (∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS) ∨
    ∃ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q N Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G ∧
      (∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) ∧
      (∀ y : RationalPointOver₂ f, c.Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z', z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : RationalPointOver₂ f) (z z' : Sp κ ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z') ∧
      ∀ (y : RationalPointOver₂ f) (z : Sp κ ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b) →
  ∀ (h : (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)).ClosedPairMapsTo Φ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT))) (n : ℤ)
    (y : LocallyClosedCohomology Λ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) n),
    ((localisedCohomologyPullback (Λ := Λ) h n - LinearMap.id) ^ 3 * (localisedCohomologyPullback (Λ := Λ) h n - (N : Λ) • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) n)) y = 0
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def OpNat (Λ : Type) [CommRing Λ] : Prop := ∀ {X : SmallScheme₂} {κ : Type} [Field κ] {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f)
  (s₂ s₁ s₂' s₁' : ClosedPair X) (h : c.Adm s₂ s₁) (h' : c.Adm s₂' s₁') (r₁ : s₁'.ClosedPairMapsTo (𝟙 X) s₁) (r₂ : s₂'.ClosedPairMapsTo (𝟙 X) s₂) (n : ℤ)
  (y : LocallyClosedCohomology Λ s₁ n) (z : LocallyClosedCohomology Λ s₂ n), c.IsCorrespondenceImage h n y z → c.IsCorrespondenceImage h' n (localisedCohomologyPullback r₁ n y) (localisedCohomologyPullback r₂ n z)
def JacobsonStableOfStableOnPoints : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X C : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
  (c₁ c₂ : C ⟶ X) [LocallyOfFiniteType (c₂ ≫ f)] (T : Set X), IsClosed T →
  (∀ z : Sp κ ⟶ C, z ≫ c₂ ≫ f = 𝟙 _ → (z ≫ c₂).base (closedPoint κ) ∈ T → (z ≫ c₁).base (closedPoint κ) ∈ T) →
  c₂.base ⁻¹' T ⊆ c₁.base ⁻¹' T
def LocalisedCohomologyClosedSubscheme (Λ : Type) [CommRing Λ] : Prop := ∀ {X : SmallScheme₂} (T : Set X) (hT : IsClosed T), ∃ (Y₀ : SmallScheme₂) (i : Y₀ ⟶ X),
  IsClosedImmersion i ∧ Set.range i.base = T ∧ ∀ n : ℤ, ∃ e : LocallyClosedCohomology Λ (ClosedPair.cl T hT) n ≃ₗ[Λ] EtaleHypercohomology (done Λ Y₀) n,
    ∀ (r : (ClosedPair.cl T hT).ClosedPairMapsTo (𝟙 X) (ClosedPair.univ X)) (y : EtaleHypercohomology (done Λ X) n) (z : LocallyClosedCohomology Λ (ClosedPair.univ X) n), IsGlobalClass y z →
      e (localisedCohomologyPullback r n z) = puL Λ i n y
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LocalizationCartesian
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
theorem lo_eq {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (h : s'.ClosedPairMapsTo g s)
    (φ : DerivedArrowOver g m K' K) {ψ : DerivedArrowOver g m (LocalisedObject s' K') (LocalisedObject s K)} (hψ : IsLo φ ψ) : lo h φ = ψ :=
  (exists_isLo h φ).unique (lo_spec h φ) hψ
theorem lo_comp {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X) (hg : g ≫ g' = gg)
    (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {m m' : ℤ} {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K) :
    (lo h φ).comp (lo h' ψ) gg (m + m') = lo h'' (φ.comp ψ gg (m + m')) := by
  obtain ⟨a, ha1, ha2⟩ := lo_spec h φ
  obtain ⟨b, hb1, hb2⟩ := lo_spec h' ψ
  refine (lo_eq h'' _ ⟨a.comp b gg (m + m'), ?_, ?_⟩).symm
  · rw [DerivedArrowOver.comp_assoc a b _ hg (Category.comp_id g') (by simp) rfl (add_zero m') (add_zero _), hb1,
      ← DerivedArrowOver.comp_assoc a _ ψ (Category.comp_id g) (Category.id_comp g') hg (add_zero m) (zero_add m') rfl, ha1,
      DerivedArrowOver.comp_assoc _ φ ψ (Category.id_comp g) hg hg (zero_add m) rfl rfl]
  · refine (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp g) hg hg (zero_add m) rfl rfl).symm.trans ?_
    rw [ha2]
    refine (DerivedArrowOver.comp_assoc a _ _ (Category.comp_id g) (Category.id_comp g') hg (add_zero m) (zero_add m') rfl).trans ?_
    erw [hb2]
    exact (DerivedArrowOver.comp_assoc a b _ hg (Category.comp_id g') (by simp) rfl (add_zero m') (add_zero _)).symm
theorem lo_id (s : ClosedPair X) (K : D Λ X) :
    lo (Λ := Λ) (g := 𝟙 X) (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.id K) = DerivedArrowOver.id _ :=
  lo_eq _ _ ⟨DerivedArrowOver.id _, by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id], by rw [DerivedArrowOver.id_comp]; exact DerivedArrowOver.comp_id _⟩
theorem comp_lin {g : Y ⟶ X} {m : ℤ} {A B : D Λ Y} {C : D Λ X} (ι : DerivedArrowOver (𝟙 Y) 0 A B) (x y : DerivedArrowOver g m B C)
    (u v : DerivedArrowOver g m A C) (a b : Λ) (hu : ι.comp x g m = u) (hv : ι.comp y g m = v) :
    ι.comp (a • x + b • y) g m = a • u + b • v := by simp [hu, hv]
theorem lo_lin {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (a b : Λ)
    (φ ψ : DerivedArrowOver g m K' K) : lo h (a • φ + b • ψ) = a • lo h φ + b • lo h ψ := by
  obtain ⟨u, hu1, hu2⟩ := lo_spec h φ
  obtain ⟨v, hv1, hv2⟩ := lo_spec h ψ
  exact lo_eq h _ ⟨a • u + b • v, by simp [hu1, hv1], (comp_lin _ _ _ _ _ a b hu2 hv2).trans (by simp only [DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp]; rfl)⟩
theorem lo_isCartesianOfDegree {g : Y ⟶ X} (s : ClosedPair X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (hφ : φ.IsCartesianOfDegree) :
    (lo (Λ := Λ) (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ).IsCartesianOfDegree := by
  obtain ⟨a, ha1, ha2⟩ := lo_spec (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ
  have hc : a.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree φ (lc (ClosedPair.pre g s) K').hρ (lc s K).hρ hφ ha1
  exact IsSub.lift_isCartesianOfDegree a (lc (ClosedPair.pre g s) K').hι (lc s K).hι hc ha2
end LocalizationCartesian
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LocalizedActionUnit
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
theorem u_id' (X : SmallScheme₂) : DerivedArrowOver.u (Λ := Λ) (𝟙 X) = DerivedArrowOver.id _ := by rw [DerivedArrowOver.u, DerivedArrowOver.cst_id]
theorem u_comp' (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z} (h : f ≫ g = fg) :
    (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.u g) fg 0 h = DerivedArrowOver.u fg := DerivedArrowOver.cst_comp _ h
theorem lo_act (A : LocalisedArrowFunctoriality Λ) {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X)
    (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {K'' : D Λ Z} {K' : D Λ Y}
    {K : D Λ X} (φ : DerivedArrowOver g 0 K'' K') (ψ : DerivedArrowOver g' 0 K' K) (n : ℤ) (c : EtaleHypercohomology (LocalisedObject s K) n) :
    (lo h φ).act ((lo h' ψ).act c n) n = (lo h'' (φ.comp ψ gg 0 hg)).act c n := by
  rw [DerivedArrowOver.act_act _ _ _ hg (zero_add n) (zero_add n) (add_zero 0)]
  exact congrArg (fun a => DerivedArrowOver.act a c n) (A.1 gg hg h h' h'' φ ψ)
end LocalizedActionUnit
open LocalizedActionUnit in
theorem opNat {Λ : Type} [CommRing Λ] (A : LocalisedArrowFunctoriality Λ) : OpNat Λ := by
  intro X κ _ f c s₂ s₁ s₂' s₁' h h' r₁ r₂ n y z ⟨w, hw1, hw2⟩
  have hT := r₂.1
  have hT' := r₂.2
  have e1 : (ClosedPair.pre c.c₂ s₂').ClosedPairMapsTo c.c₂ s₂ := ⟨fun x hx => hT hx, fun x hx => hT' hx⟩
  have e2 : (ClosedPair.pre c.c₂ s₂').ClosedPairMapsTo (𝟙 c.C) (ClosedPair.pre c.c₂ s₂) := ⟨fun x hx => hT hx, fun x hx => hT' hx⟩
  have h3 : (ClosedPair.pre c.c₂ s₂').ClosedPairMapsTo c.c₁ s₁ := ⟨fun x hx => r₁.1 (h'.1 hx), fun x hx => r₁.2 (h'.2 hx)⟩
  have L1 : (ClosedPair.pre c.c₂ s₂).ClosedPairMapsTo c.c₂ s₂ := ⟨subset_rfl, subset_rfl⟩
  have L2 : (ClosedPair.pre c.c₂ s₂').ClosedPairMapsTo c.c₂ s₂' := ⟨subset_rfl, subset_rfl⟩
  have L3 : s₂'.ClosedPairMapsTo (𝟙 X) s₂' := ⟨subset_rfl, subset_rfl⟩
  have L4 : s₂.ClosedPairMapsTo (𝟙 X) s₂ := ⟨subset_rfl, subset_rfl⟩
  refine ⟨(lo r₂ (DerivedArrowOver.id c.P)).act w n, ?_, ?_⟩
  · have b1 := lo_act A c.c₂ (Category.comp_id _) L2 r₂ e1 c.φ (DerivedArrowOver.id _) n w
    have b2 := lo_act A c.c₂ (Category.id_comp _) e2 L1 e1 (DerivedArrowOver.id _) c.φ n w
    have b3 := lo_act A c.c₁ (Category.id_comp _) e2 h h3 (DerivedArrowOver.id _) (DerivedArrowOver.u c.c₁) n y
    have b4 := lo_act A c.c₁ (Category.comp_id _) h' r₁ h3 (DerivedArrowOver.u c.c₁) (DerivedArrowOver.u (𝟙 X)) n y
    rw [DerivedArrowOver.comp_id] at b1
    rw [DerivedArrowOver.id_comp] at b2 b3
    rw [u_comp'] at b4
    have hw1' : (lo L1 c.φ).act w n = (lo h (DerivedArrowOver.u c.c₁)).act y n := hw1
    rw [hw1'] at b2
    exact b1.trans (b2.symm.trans (b3.trans b4.symm))
  · have b1 := lo_act A (𝟙 X) (Category.id_comp _) L3 r₂ r₂ c.τ (DerivedArrowOver.id _) n w
    have b2 := lo_act A (𝟙 X) (Category.id_comp _) r₂ L4 r₂ (DerivedArrowOver.u (𝟙 X)) c.τ n w
    rw [DerivedArrowOver.comp_id] at b1
    rw [u_id', DerivedArrowOver.id_comp] at b2
    have hw2' : (lo L4 c.τ).act w n = z := hw2
    rw [hw2'] at b2
    refine b1.trans (b2.symm.trans ?_)
    show _ = (lo r₂ (DerivedArrowOver.u (𝟙 X))).act z n
    rw [u_id']
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def LoPush (Λ : Type) [CommRing Λ] : Prop :=
  ∀ {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {g : Y ⟶ X} (s : ClosedPair X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K), UniversalPushforwardBaseChange Λ g →
    Bdd K' → φ.IsPush → (lo (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ).IsPush
namespace PushforwardActionBijective₂
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem act_bij {f : X ⟶ Y} {A : D Λ X} {B : D Λ Y} {φ : DerivedArrowOver f 0 A B} (hφ : φ.IsPush) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology B n => φ.act c n := by
  have hb := hφ.bij (𝟙 Y) f (Category.comp_id f) n n (zero_add n) (done Λ Y)
  refine ⟨fun c c' e => hb.1 ?_, fun w => ?_⟩
  · simp only at e ⊢
    rw [← DerivedArrowOver.act_comp_u, ← DerivedArrowOver.act_comp_u, e]
  · obtain ⟨c, hc⟩ := hb.2 (w.comp (DerivedArrowOver.u f) f n)
    refine ⟨c, DerivedArrowOver.act_inj f ?_⟩
    simp only at hc ⊢
    rw [DerivedArrowOver.act_comp_u, hc]
end PushforwardActionBijective₂
open PushforwardActionBijective₂ in
theorem opFun_of {Λ : Type} [CommRing Λ] (hP : LoPush Λ) : OpFun Λ := by
  intro X _ κ _ f c s₂ s₁ h n y
  have hp := hP s₂ c.φ c.pbc (bounded_single₂ _) c.hφ
  obtain ⟨w, hw⟩ := (act_bij hp n).2 (localisedCohomologyPullback h n y)
  refine ⟨_, ⟨w, hw, rfl⟩, fun z ⟨w', hw', hz⟩ => ?_⟩
  rw [← hz, (act_bij hp n).1 (hw'.trans hw.symm)]
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
theorem jacStb : JacobsonStableOfStableOnPoints := by
  intro κ _ _ X C f _ c₁ c₂ _ T hT h x hx
  by_contra hn
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (c₂ ≫ f)
  have hc₁ : IsClosed (c₁.base ⁻¹' T) := hT.preimage c₁.base.hom.continuous
  have hc₂ : IsClosed (c₂.base ⁻¹' T) := hT.preimage c₂.base.hom.continuous
  obtain ⟨v, ⟨hv2, hv1⟩, hvc⟩ := nonempty_inter_closedPoints (Z := c₂.base ⁻¹' T ∩ (c₁.base ⁻¹' T)ᶜ) ⟨x, hx, hn⟩
    (hc₂.isLocallyClosed.inter hc₁.isOpen_compl.isLocallyClosed)
  let t := pointOfClosedPoint (c₂ ≫ f) v hvc
  have ht : t ≫ c₂ ≫ f = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have h2 : t (closedPoint κ) = v := pointOfClosedPoint_apply _ _ _ _
  refine hv1 ?_
  have h3 : c₁ (t (closedPoint κ)) ∈ T := h t ht (show c₂ (t (closedPoint κ)) ∈ T by rw [h2]; exact hv2)
  rwa [h2] at h3
namespace CartesianClosedSubset
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem isCartesianOfDegree_sub {K J : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 K J} (h : IsSub ∅ ι) : ι.IsCartesianOfDegree :=
  DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => h.2 x (by simp)
theorem exists_closed (T : Set X) (hT : IsClosed T) : ∃ (Y₀ : SmallScheme₂) (i : Y₀ ⟶ X), IsClosedImmersion i ∧ Set.range i = T := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨T, hT⟩ : TopologicalSpace.Closeds X)
  refine ⟨I.subscheme, I.subschemeι, inferInstance, ?_⟩
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp [I, Scheme.IdealSheafData.vanishingIdeal]
end CartesianClosedSubset
open CartesianClosedSubset PushforwardActionBijective₂ in
theorem localCohomologyOfClosedSubscheme_holds {Λ : Type} [CommRing Λ] : LocalisedCohomologyClosedSubscheme Λ := by
  intro X T hT
  obtain ⟨Y₀, i, hi, hr⟩ := exists_closed T hT
  refine ⟨Y₀, i, hi, hr, fun n => ?_⟩
  let s := ClosedPair.cl T hT
  have hρ : IsRes (Set.range i) (lc (Λ := Λ) s (done Λ X)).ρ := hr ▸ (lc (Λ := Λ) s (done Λ X)).hρ
  obtain ⟨φ, hp, -, hw⟩ := hρ.exists_push i (χ := DerivedArrowOver.u i) (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hc : (lc (Λ := Λ) s (done Λ X)).ι.IsCartesianOfDegree := isCartesianOfDegree_sub (lc (Λ := Λ) s (done Λ X)).hι
  have b1 := act_bij hc.isPush n
  have b2 := act_bij hp n
  refine ⟨LinearEquiv.ofBijective (φ.actLinearMap n n ∘ₗ (lc (Λ := Λ) s (done Λ X)).ι.actLinearMap n n) (b2.comp b1), fun r y z hz => ?_⟩
  obtain ⟨ψ₁, h₁, h₂⟩ := lo_spec r (DerivedArrowOver.u (Λ := Λ) (𝟙 X))
  show φ.act ((lc (Λ := Λ) s (done Λ X)).ι.act ((lo r (DerivedArrowOver.u (𝟙 X))).act z n) n) n = (DerivedArrowOver.u i).act y n
  rw [LocalizedActionUnit.u_id', DerivedArrowOver.comp_id] at h₁
  have a1 := DerivedArrowOver.act_act (lc (Λ := Λ) s (done Λ X)).ι (lo r (DerivedArrowOver.u (𝟙 X))) z (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0)
  have a2 := DerivedArrowOver.act_act ψ₁ (lc (Λ := Λ) (ClosedPair.univ X) (done Λ X)).ι z (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0)
  have a3 := DerivedArrowOver.act_act ψ₁ (lc (Λ := Λ) (ClosedPair.univ X) (done Λ X)).ρ y (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0)
  have a4 := DerivedArrowOver.act_act φ (lc (Λ := Λ) s (done Λ X)).ρ y (Category.comp_id i) (zero_add n) (zero_add n) (add_zero 0)
  have c1 := congrArg (fun a : DerivedArrowOver (𝟙 X) 0 (lc (Λ := Λ) (ClosedPair.cl T hT) (done Λ X)).P (LocalisedObject (ClosedPair.univ X) (done Λ X)) => a.act z n) h₂
  have c2 := congrArg (fun c : EtaleHypercohomology (lc (Λ := Λ) (ClosedPair.univ X) (done Λ X)).P n => ψ₁.act c n) (show (lc (Λ := Λ) (ClosedPair.univ X) (done Λ X)).ι.act z n = (lc (Λ := Λ) (ClosedPair.univ X) (done Λ X)).ρ.act y n from hz)
  have c3 := congrArg (fun a : DerivedArrowOver (𝟙 X) 0 (lc (Λ := Λ) (ClosedPair.cl T hT) (done Λ X)).P (done Λ X) => a.act y n) h₁
  have c4 := congrArg (fun a : DerivedArrowOver i 0 (done Λ Y₀) (done Λ X) => a.act y n) hw
  have c5 : (lc (Λ := Λ) s (done Λ X)).ι.act ((lo r (DerivedArrowOver.u (𝟙 X))).act z n) n = (lc (Λ := Λ) s (done Λ X)).ρ.act y n :=
    a1.trans (c1.trans (a2.symm.trans (c2.trans (a3.trans c3))))
  exact (congrArg (fun c : EtaleHypercohomology (lc (Λ := Λ) s (done Λ X)).P n => φ.act c n) c5).trans (a4.trans c4)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LocalizationExactTriple
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem isCartesianOfDegree_cart_comp_of_pullback {P J J' : D Λ X} (x : GPt X) (ι : DerivedArrowOver (𝟙 X) 0 P J) (hι : ((DerivedArrowOver.cartesianArrow x.x P).comp ι x.x 0).IsCartesianOfDegree)
    (v : DerivedArrowOver (𝟙 X) 0 J J') (hv : (((DerivedArrowOver.cartesianArrow x.x P).comp ι x.x 0).comp v x.x 0).IsCartesianOfDegree) :
    ((DerivedArrowOver.cartesianArrow x.x J).comp v x.x 0).IsCartesianOfDegree := by
  obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x J).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.x P).comp ι x.x 0)
  simp only at ha
  have hac : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha ▸ hι) (DerivedArrowOver.cart_isCartesianOfDegree x.x J)
  apply res_of_comp_left hac
  rw [← DerivedArrowOver.comp_assoc a (DerivedArrowOver.cartesianArrow x.x J) v (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0), ha]
  exact hv
theorem cl3 {W : SmallScheme₂} (e : W ⟶ X) {A : D Λ W} {B C E : D Λ X} (α : DerivedArrowOver e 0 A B) (β : DerivedArrowOver (𝟙 X) 0 B C)
    (γ : DerivedArrowOver (𝟙 X) 0 C E) (H : (α.comp (β.comp γ (𝟙 X) 0) e 0).IsCartesianOfDegree) : ((α.comp β e 0).comp γ e 0).IsCartesianOfDegree := by
  rwa [DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
    (add_zero 0)]
theorem mid {s' s : ClosedPair X} (h : s'.ClosedPairMapsTo (𝟙 X) s) (K : D Λ X) (x : GPt X) (hs' : x.pt ∈ s'.T) (hs : x.pt ∈ s.T)
    (n' : x.pt ∉ s'.T') (n : x.pt ∉ s.T') : ((DerivedArrowOver.cartesianArrow x.x (LocalisedObject s' K)).comp (lo h (DerivedArrowOver.id K)) x.x 0).IsCartesianOfDegree := by
  obtain ⟨w, hw1, hw2⟩ := lo_spec h (DerivedArrowOver.id K)
  have c1 := (lc s K).hρ.2 x hs
  have c2 := (lc s' K).hρ.2 x hs'
  have hw : ((DerivedArrowOver.cartesianArrow x.x _).comp w x.x 0).IsCartesianOfDegree := by
    rw [res_comp_iff c1, DerivedArrowOver.comp_assoc _ w _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0), hw1, DerivedArrowOver.comp_id]
    exact c2
  have h3 := (res_comp_iff ((lc s K).hι.2 x n) _).1 hw
  rw [DerivedArrowOver.comp_assoc _ w _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0), ← hw2] at h3
  exact isCartesianOfDegree_cart_comp_of_pullback x _ ((lc s' K).hι.2 x n') _ (cl3 _ _ _ _ h3)
theorem sub_lo {s₁ s₂ : ClosedPair X} (h : s₂.ClosedPairMapsTo (𝟙 X) s₁) (hT : s₁.T = s₂.T) (K : D Λ X) :
    IsSub s₁.T' (lo h (DerivedArrowOver.id K)) := by
  have h1 : s₂.T ⊆ s₁.T := by simpa using h.1
  have h2 : s₂.T' ⊆ s₁.T' := by simpa using h.2
  refine ⟨(lc s₁ K).hι.1, fun x hx => ?_⟩
  have hx' : x.pt ∉ s₂.T' := fun hh => hx (h2 hh)
  by_cases hT2 : x.pt ∈ s₂.T
  · exact mid h K x hT2 (h1 hT2) hx' hx
  · have z2 : IsZero ((derivedEtalePullback Λ x.x).obj (lc s₂ K).P) := (lc s₂ K).hρ.1 x hT2
    have z1 : IsZero ((derivedEtalePullback Λ x.x).obj (lc s₁ K).P) := (lc s₁ K).hρ.1 x (by rw [hT]; exact hT2)
    exact res_isCartesianOfDegree_of_isZero _ (cpt_isZero_of_isCartesianOfDegree ((lc s₂ K).hι.2 x hx') z2)
      (cpt_isZero_of_isCartesianOfDegree ((lc s₁ K).hι.2 x hx) z1)
theorem res_lo {s₂ s₃ : ClosedPair X} (h : s₃.ClosedPairMapsTo (𝟙 X) s₂) (hT' : s₂.T' = s₃.T') (K : D Λ X) :
    IsRes s₃.T (lo h (DerivedArrowOver.id K)) := by
  have h1 : s₃.T ⊆ s₂.T := by simpa using h.1
  have v3 : VanOn (LocalisedObject s₃ K) s₃.Tᶜ := fun x hx => by
    by_cases hx' : x.pt ∈ s₃.T'
    · exact (lc s₃ K).hι.1 x hx'
    · exact cpt_isZero_of_isCartesianOfDegree ((lc s₃ K).hι.2 x hx') ((lc s₃ K).hρ.1 x hx)
  refine ⟨v3, fun x hx => ?_⟩
  by_cases hx' : x.pt ∈ s₃.T'
  · exact res_isCartesianOfDegree_of_isZero _ ((lc s₃ K).hι.1 x hx') ((lc s₂ K).hι.1 x (by rw [hT']; exact hx'))
  · exact mid h K x hx (h1 hx) hx' (by rw [hT']; exact hx')
theorem localisedCohomologyPullback_eq_comp {s' s : ClosedPair X} (h : s'.ClosedPairMapsTo (𝟙 X) s) (n : ℤ) (c : LocallyClosedCohomology Λ s n) :
    localisedCohomologyPullback h n c = (lo h (DerivedArrowOver.id (done Λ X))).comp c (𝟙 X) n := by
  have hu : DerivedArrowOver.u (Λ := Λ) (𝟙 X) = DerivedArrowOver.id (done Λ X) := DerivedArrowOver.cst_id _
  show (lo h (DerivedArrowOver.u (𝟙 X))).act c n = _
  rw [hu, DerivedArrowOver.act_id_map]
theorem exact3 (s₁ s₂ s₃ : ClosedPair X) (h₁ : s₂.ClosedPairMapsTo (𝟙 X) s₁) (h₂ : s₃.ClosedPairMapsTo (𝟙 X) s₂) (n : ℤ) (e1 : s₁.T = s₂.T)
    (e2 : s₂.T' = s₃.T') (e3 : s₃.T = s₁.T') (y : LocallyClosedCohomology Λ s₂ n) : localisedCohomologyPullback h₂ n y = 0 ↔ ∃ x, localisedCohomologyPullback h₁ n x = y := by
  have A := sub_lo h₁ e1 (done Λ X)
  rw [← e3] at A
  have B := res_lo h₂ e2 (done Λ X)
  simp only [localisedCohomologyPullback_eq_comp]
  constructor
  · intro hy
    obtain ⟨K₁, R, hR⟩ := Tri.exists_fiber (lo h₂ (DerivedArrowOver.id (done Λ X)))
    have hs : IsSub s₃.T R.a := R.isSub_iff_isRes.2 (hR ▸ B)
    obtain ⟨y₀, hy₀⟩ := R.ex₂ n (done Λ X) y (by rw [hR]; exact hy)
    obtain ⟨ψ, hψ, -⟩ := IsSub.lift (m := 0) (DerivedArrowOver.id _) A hs s₃.cT (by simp)
    refine ⟨ψ.comp y₀ (𝟙 X) n, ?_⟩
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (zero_add n) (zero_add n), hψ, DerivedArrowOver.id_comp, hy₀]
  · rintro ⟨x, rfl⟩
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (zero_add n) (zero_add n)]
    rw [DerivedArrowOver.eq_zero_of_van ((lo h₂ (DerivedArrowOver.id (done Λ X))).comp (lo h₁ (DerivedArrowOver.id (done Λ X))) (𝟙 X) 0) s₃.cT B.1 A.1
      (by simp), DerivedArrowOver.zero_comp]
end LocalizationExactTriple
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LocalisedPullbackComposition
variable {Λ : Type} [CommRing Λ]
theorem id_act' {X : SmallScheme₂} {K : D Λ X} {n : ℤ} (c : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act c n = c := by
  rw [DerivedArrowOver.act_id_map]; exact DerivedArrowOver.id_comp c
theorem localisedCohomologyPullback_comp (hL : LocalisedArrowFunctoriality Λ) {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X}
    (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo (g ≫ g') s) (n : ℤ) (y : LocallyClosedCohomology Λ s n) :
    localisedCohomologyPullback h n (localisedCohomologyPullback h' n y) = localisedCohomologyPullback h'' n y := by
  have key : (lo h (DerivedArrowOver.u (Λ := Λ) g)).comp (lo h' (DerivedArrowOver.u g')) (g ≫ g') 0 = lo h'' (DerivedArrowOver.u (g ≫ g')) :=
    (hL.1 (g ≫ g') rfl h h' h'' (DerivedArrowOver.u g) (DerivedArrowOver.u g')).trans (congrArg (lo h'') (u_comp_u₂ g g'))
  show (lo h (DerivedArrowOver.u g)).act ((lo h' (DerivedArrowOver.u g')).act y n) n = (lo h'' (DerivedArrowOver.u (g ≫ g'))).act y n
  rw [DerivedArrowOver.act_act _ _ _ rfl (by omega) (by omega) (by omega : (0:ℤ) + 0 = 0), key]
theorem pt_eq {κ : Type} [Field κ] (p : Sp κ) : p = closedPoint κ := Subsingleton.elim _ _
end LocalisedPullbackComposition
variable {Λ : Type} [CommRing Λ]
open LocalisedPullbackComposition in
theorem ccGraph (hL : LocalisedArrowFunctoriality Λ) : CCGraph Λ := by
  intro κ _ _ X f hg F hF
  have := hg.qs
  let c : CorrespondenceWithTrace Λ f := ⟨X, F, 𝟙 X, by rw [hF, Category.id_comp], universalPushforwardBaseChange_integral _,
    done Λ X, DerivedArrowOver.id _, cpt_id_isPush _, DerivedArrowOver.id _⟩
  have hlo : ∀ s : ClosedPair X, lo (Λ := Λ) (g := 𝟙 X) (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩
      (DerivedArrowOver.id (done Λ X)) = DerivedArrowOver.id _ := fun s => hL.2.1 s _
  have hop : ∀ s₂ s₁ (h : c.Adm s₂ s₁) n y z, c.IsCorrespondenceImage h n y z ↔ z = localisedCohomologyPullback h n y := by
    intro s₂ s₁ h n y z
    change (∃ w, (lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.id (done Λ X))).act w n = _ ∧
      (lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.id (done Λ X))).act w n = z) ↔ _
    simp only [hlo, id_act']
    constructor
    · rintro ⟨w, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  refine ⟨c, fun x' x => ⟨?_, ?_⟩, fun s₂ s₁ h => ⟨h, fun n y => (hop _ _ _ _ _ _).2 rfl⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, h1, h2⟩
    have : z = x.1 := (Category.comp_id z).symm.trans h2
    subst this; exact h1.symm
  · intro e; exact ⟨x.1, e.symm, Category.comp_id _⟩
  · intro x' hx'
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.mem_support_iff.2 hx'))
    exact ⟨x.1, rfl, Category.comp_id _⟩
  · intro hx S hS h y z hz
    rw [hop] at hz
    subst hz
    have hsum := Finsupp.sum_single_index (h := fun (x' : RationalPointOver₂ f) (m : Λ) => m • evL (ClosedPair.cl S hS) x' y)
      (a := (⟨x.1 ≫ F, by rw [Category.assoc, hF, x.2]⟩ : RationalPointOver₂ f)) (b := (1 : Λ)) (zero_smul _ _)
    refine Eq.trans ?_ hsum.symm
    rw [one_smul]
    have hS' : F.base x.pt ∈ S := h.1 (Set.mem_singleton _)
    have h1 : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo x.1 (ClosedPair.pt x hx) :=
      ⟨fun p _ => by rw [pt_eq p]; rfl, fun p hp => absurd hp (Set.notMem_empty p)⟩
    have h2 : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo (x.1 ≫ F) (ClosedPair.cl S hS) :=
      ⟨fun p _ => by rw [pt_eq p]; exact hS', fun p hp => absurd hp (Set.notMem_empty p)⟩
    unfold evL
    rw [dif_pos h1, dif_pos h2]
    exact localisedCohomologyPullback_comp hL h1 (h : (ClosedPair.pt x hx).ClosedPairMapsTo F (ClosedPair.cl S hS)) h2 0 y
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LocalizedActionBijective
variable {Λ : Type} [CommRing Λ]
theorem localisedCohomologyPullback_trans (hL : LocalisedArrowFunctoriality Λ) {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X}
    (gg : Z ⟶ X) (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) (n : ℤ)
    (y : LocallyClosedCohomology Λ s n) : localisedCohomologyPullback h n (localisedCohomologyPullback h' n y) = localisedCohomologyPullback h'' n y := by
  subst hg; exact LocalisedPullbackComposition.localisedCohomologyPullback_comp hL h h' h'' n y
theorem lo_act (hL : LocalisedArrowFunctoriality Λ) {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X}
    (gg : Z ⟶ X) (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s)
    {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g 0 K'' K') (ψ : DerivedArrowOver g' 0 K' K) (n : ℤ) (w : EtaleHypercohomology (LocalisedObject s K) n) :
    (lo h φ).act ((lo h' ψ).act w n) n = (lo h'' (φ.comp ψ gg 0)).act w n := by
  rw [DerivedArrowOver.act_act _ _ _ hg (by omega) (by omega) (by omega : (0:ℤ) + 0 = 0)]
  exact congrArg (fun t => DerivedArrowOver.act t w n) (hL.1 gg hg h h' h'' φ ψ)
theorem lo_bij (hL : LocalisedArrowFunctoriality Λ) {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {g : Y ⟶ X} (s : ClosedPair X) {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g 0 K' K) (hp : UniversalPushforwardBaseChange Λ g) (hb : Bdd K') (hφ : φ.IsPush) (n : ℤ) :
    Function.Bijective fun w : EtaleHypercohomology (LocalisedObject s K) n => (lo (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ).act w n :=
  (hL.2.2.2.2.1 s φ hp hb hφ).acyc n n (by omega)
variable {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem op_res (hL : LocalisedArrowFunctoriality Λ) (c : CorrespondenceWithTrace Λ f) {s₂ s₂' s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (h₂ : c.Adm s₂' s₁)
    (e : s₂'.ClosedPairMapsTo (𝟙 X) s₂) {n : ℤ} {y : LocallyClosedCohomology Λ s₁ n} {z₁ : LocallyClosedCohomology Λ s₂ n} (hz : c.IsCorrespondenceImage h n y z₁) :
    c.IsCorrespondenceImage h₂ n y (localisedCohomologyPullback e n z₁) := by
  obtain ⟨w, h1, h2⟩ := hz
  have hA : (ClosedPair.pre c.c₂ s₂').ClosedPairMapsTo c.c₂ s₂ := ⟨fun p hp => e.1 hp, fun p hp => e.2 hp⟩
  have e' : (ClosedPair.pre c.c₂ s₂').ClosedPairMapsTo (𝟙 c.C) (ClosedPair.pre c.c₂ s₂) := ⟨fun p hp => e.1 hp, fun p hp => e.2 hp⟩
  refine ⟨(lo e (DerivedArrowOver.id c.P)).act w n, ?_, ?_⟩
  · have a1 := lo_act hL c.c₂ (Category.comp_id _) ⟨subset_rfl, subset_rfl⟩ e hA c.φ (DerivedArrowOver.id c.P) n w
    rw [DerivedArrowOver.comp_id] at a1
    have a2 := lo_act hL c.c₂ (Category.id_comp _) e' ⟨subset_rfl, subset_rfl⟩ hA (DerivedArrowOver.u (𝟙 c.C)) c.φ n w
    have ec : (DerivedArrowOver.u (Λ := Λ) (𝟙 c.C)).comp c.φ c.c₂ 0 = c.φ := by rw [u_id₂, DerivedArrowOver.id_comp]
    rw [ec] at a2
    refine a1.trans (a2.symm.trans ((congrArg (fun t => (lo e' (DerivedArrowOver.u (Λ := Λ) (𝟙 c.C))).act t n) h1).trans ?_))
    exact localisedCohomologyPullback_trans hL c.c₁ (Category.id_comp _) e' h h₂ n y
  · have a1 := lo_act hL (𝟙 X) (Category.comp_id _) ⟨subset_rfl, subset_rfl⟩ e e c.τ (DerivedArrowOver.id c.P) n w
    rw [DerivedArrowOver.comp_id] at a1
    have a2 := lo_act hL (𝟙 X) (Category.id_comp _) e ⟨subset_rfl, subset_rfl⟩ e (DerivedArrowOver.u (𝟙 X)) c.τ n w
    have ec : (DerivedArrowOver.u (Λ := Λ) (𝟙 X)).comp c.τ (𝟙 X) 0 = c.τ := by rw [u_id₂, DerivedArrowOver.id_comp]
    rw [ec] at a2
    exact a1.trans (a2.symm.trans (congrArg (fun t => (lo e (DerivedArrowOver.u (Λ := Λ) (𝟙 X))).act t n) h2))
end LocalizedActionBijective
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceCompForward
open LocalizedActionBijective
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem comp_fwd (hL : LocalisedArrowFunctoriality Λ) [IsQuasiCompactSeparated X] (c c' : CorrespondenceWithTrace Λ f) {C'' : SmallScheme₂} (p₁ : C'' ⟶ c.C) (p₂ : C'' ⟶ c'.C)
    (hp : p₂ ≫ c'.c₁ = p₁ ≫ c.c₂) {Q : D Λ c'.C} (β : DerivedArrowOver c'.c₁ 0 Q c.P) (φb : DerivedArrowOver p₂ 0 (done Λ C'') Q)
    (hφb : φb.comp β (p₁ ≫ c.c₂) 0 hp = (DerivedArrowOver.u p₁).comp c.φ (p₁ ≫ c.c₂) 0)
    (τb : DerivedArrowOver (𝟙 c'.C) 0 (done Λ c'.C) Q) (hτb : τb.comp β c'.c₁ 0 = (DerivedArrowOver.u c'.c₁).comp c.τ c'.c₁ 0)
    {P'' : D Λ X} (ψ' : DerivedArrowOver c'.c₂ 0 Q P'') (hψ' : ψ'.IsPush) (hbQ : Bdd Q) (ρ : DerivedArrowOver (𝟙 X) 0 c'.P P'')
    (hρ : c'.φ.comp ρ c'.c₂ 0 = τb.comp ψ' c'.c₂ 0)
    {s₃ s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (h' : c'.Adm s₃ s₂) (h'' : (ClosedPair.pre (p₂ ≫ c'.c₂) s₃).ClosedPairMapsTo (p₁ ≫ c.c₁) s₁)
    {n : ℤ} {y : LocallyClosedCohomology Λ s₁ n} {z₁ : LocallyClosedCohomology Λ s₂ n} {z : LocallyClosedCohomology Λ s₃ n} (H : c.IsCorrespondenceImage h n y z₁) (H' : c'.IsCorrespondenceImage h' n z₁ z) :
    ∃ w'' : EtaleHypercohomology (LocalisedObject s₃ P'') n, (lo (s' := ClosedPair.pre (p₂ ≫ c'.c₂) s₃) (s := s₃) ⟨subset_rfl, subset_rfl⟩
      (φb.comp ψ' (p₂ ≫ c'.c₂) 0)).act w'' n = localisedCohomologyPullback h'' n y ∧
      (lo (s' := s₃) (s := s₃) ⟨subset_rfl, subset_rfl⟩ (c'.τ.comp ρ (𝟙 X) 0)).act w'' n = z := by
  obtain ⟨w, hw1, hw2⟩ := H
  obtain ⟨w', hw1', hw2'⟩ := H'
  obtain ⟨w'', hw''⟩ := (lo_bij hL s₃ ψ' c'.pbc hbQ hψ' n).2 ((lo h' β).act w n)
  have hA : (ClosedPair.pre (p₂ ≫ c'.c₂) s₃).ClosedPairMapsTo p₂ (ClosedPair.pre c'.c₂ s₃) := ⟨fun x hx => hx, fun x hx => hx⟩
  have e₁ : ∀ x, c.c₂.base (p₁.base x) = c'.c₁.base (p₂.base x) := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp]
  have hB : (ClosedPair.pre (p₂ ≫ c'.c₂) s₃).ClosedPairMapsTo (p₁ ≫ c.c₂) s₂ :=
    ⟨fun x hx => by show (p₁ ≫ c.c₂).base x ∈ s₂.T; rw [Scheme.Hom.comp_apply, e₁]; exact h'.1 (hA.1 hx),
     fun x hx => by show (p₁ ≫ c.c₂).base x ∈ s₂.T'; rw [Scheme.Hom.comp_apply, e₁]; exact h'.2 (hA.2 hx)⟩
  have hC : (ClosedPair.pre (p₂ ≫ c'.c₂) s₃).ClosedPairMapsTo p₁ (ClosedPair.pre c.c₂ s₂) := hB
  refine ⟨w'', ?_, ?_⟩
  · refine (lo_act hL _ rfl hA ⟨subset_rfl, subset_rfl⟩ _ φb ψ' n w'').symm.trans ?_
    refine (congrArg (fun t => (lo hA φb).act t n) hw'').trans ?_
    refine (lo_act hL _ hp hA h' hB φb β n w).trans ?_
    refine (congrArg (fun t => (lo hB t).act w n) hφb).trans ?_
    refine (lo_act hL _ rfl hC ⟨subset_rfl, subset_rfl⟩ hB _ _ n w).symm.trans ?_
    refine (congrArg (fun t => (lo hC (DerivedArrowOver.u (Λ := Λ) p₁)).act t n) hw1).trans ?_
    exact localisedCohomologyPullback_trans hL (p₁ ≫ c.c₁) rfl hC h h'' n y
  · have hr : (lo (s' := s₃) (s := s₃) ⟨subset_rfl, subset_rfl⟩ ρ).act w'' n = w' := by
      apply (lo_bij hL s₃ c'.φ c'.pbc (bounded_single₂ _) c'.hφ n).1
      refine (lo_act hL c'.c₂ (Category.comp_id _) ⟨subset_rfl, subset_rfl⟩ ⟨subset_rfl, subset_rfl⟩
        ⟨subset_rfl, subset_rfl⟩ c'.φ ρ n w'').trans ?_
      refine (congrArg (fun t => (lo (s' := ClosedPair.pre c'.c₂ s₃) (s := s₃) ⟨subset_rfl, subset_rfl⟩ t).act w'' n) hρ).trans ?_
      refine (lo_act hL c'.c₂ (Category.id_comp _) ⟨subset_rfl, subset_rfl⟩ ⟨subset_rfl, subset_rfl⟩
        ⟨subset_rfl, subset_rfl⟩ τb ψ' n w'').symm.trans ?_
      refine (congrArg (fun t => (lo (s' := ClosedPair.pre c'.c₂ s₃) (s := ClosedPair.pre c'.c₂ s₃) ⟨subset_rfl, subset_rfl⟩ τb).act t n)
        hw'').trans ?_
      refine (lo_act hL c'.c₁ (Category.id_comp _) ⟨subset_rfl, subset_rfl⟩ h' h' τb β n w).trans ?_
      refine (congrArg (fun t => (lo h' t).act w n) hτb).trans ?_
      refine (lo_act hL c'.c₁ (Category.comp_id _) h' ⟨subset_rfl, subset_rfl⟩ h' _ _ n w).symm.trans ?_
      exact (congrArg (fun t => (lo h' (DerivedArrowOver.u (Λ := Λ) c'.c₁)).act t n) hw2).trans hw1'.symm
    refine (lo_act hL (𝟙 X) (Category.comp_id _) ⟨subset_rfl, subset_rfl⟩ ⟨subset_rfl, subset_rfl⟩
      ⟨subset_rfl, subset_rfl⟩ c'.τ ρ n w'').symm.trans ?_
    exact (congrArg (fun t => (lo (s' := s₃) (s := s₃) ⟨subset_rfl, subset_rfl⟩ c'.τ).act t n) hr).trans hw2'
end CorrespondenceCompForward
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceComposition
open LocalizedActionBijective CorrespondenceCompForward
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem exists_comp (hL : LocalisedArrowFunctoriality Λ) (hO : OpFun Λ) [IsQuasiCompactSeparated X] (c c' : CorrespondenceWithTrace Λ f) : ∃ c'' : CorrespondenceWithTrace Λ f,
    (∀ a b, c''.Rel a b ↔ ∃ m, c.Rel a m ∧ c'.Rel m b) ∧
    (∀ s₃ s₂ s₁ (h : c.Adm s₂ s₁) (h' : c'.Adm s₃ s₂), ∃ h'' : c''.Adm s₃ s₁,
      ∀ n y z, c''.IsCorrespondenceImage h'' n y z ↔ ∃ z₁, c.IsCorrespondenceImage h n y z₁ ∧ c'.IsCorrespondenceImage h' n z₁ z) ∧
    ∀ p r, c.c₂.base p = c'.c₁.base r → ∃ q, c''.c₁.base q = c.c₁.base p ∧ c''.c₂.base q = c'.c₂.base r := by
  let p₁ := pullback.fst c.c₂ c'.c₁
  let p₂ := pullback.snd c.c₂ c'.c₁
  have hp : p₂ ≫ c'.c₁ = p₁ ≫ c.c₂ := pullback.condition.symm
  have sq : IsPullback p₁ p₂ c.c₂ c'.c₁ := IsPullback.of_hasPullback _ _
  have : IsQuasiCompactSeparated (pullback c.c₂ c'.c₁) := IsQuasiCompactSeparated.of_hom p₂
  have hβ : (DerivedArrowOver.cartesianArrow (Λ := Λ) c'.c₁ c.P).IsCartesianOfDegree := DerivedArrowOver.cart_isCartesianOfDegree _ _
  obtain ⟨φb, hφb⟩ := (hβ.bij p₂ (p₁ ≫ c.c₂) hp 0 0 rfl (done Λ _)).2 ((DerivedArrowOver.u p₁).comp c.φ (p₁ ≫ c.c₂) 0)
  have hbP : Bdd c.P := c.hφ.bdd (bounded_single₂ _)
  have hpb : φb.IsPush :=
    c.pbc.baseChangeAlong_of_properBaseChange c'.c₁ φb c.φ (DerivedArrowOver.u p₁) _ ⟨sq, DerivedArrowOver.cst_isCartesianOfDegree _, hβ, hφb⟩ (bounded_single₂ _) c.hφ
  obtain ⟨τb, hτb⟩ := (hβ.bij (𝟙 c'.C) c'.c₁ (Category.id_comp _) 0 0 rfl (done Λ c'.C)).2
    ((DerivedArrowOver.u c'.c₁).comp c.τ c'.c₁ 0)
  have hbQ : Bdd ((derivedEtalePullback Λ c'.c₁).obj c.P) := hβ.bdd hbP
  obtain ⟨P'', ψ', hψ', -⟩ := exists_push_n c'.c₂ _ hbQ 0
  obtain ⟨ρ, hρ⟩ := (c'.hφ.bij (𝟙 X) c'.c₂ (Category.comp_id _) 0 0 rfl P'').2 (τb.comp ψ' c'.c₂ 0)
  have ov : (p₁ ≫ c.c₁) ≫ f = (p₂ ≫ c'.c₂) ≫ f := by
    rw [Category.assoc, Category.assoc, c.ov, ← c'.ov, ← Category.assoc, ← Category.assoc, hp]
  let c'' : CorrespondenceWithTrace Λ f := ⟨pullback c.c₂ c'.c₁, p₁ ≫ c.c₁, p₂ ≫ c'.c₂, ov, UniversalPushforwardBaseChange.comp (c.pbc.bc sq) c'.pbc, P'',
    φb.comp ψ' (p₂ ≫ c'.c₂) 0, hpb.comp hψ' rfl rfl, c'.τ.comp ρ (𝟙 X) 0⟩
  have e₁ : ∀ x, c.c₂.base (p₁.base x) = c'.c₁.base (p₂.base x) := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp]
  refine ⟨c'', fun a b => ⟨?_, ?_⟩, fun s₃ s₂ s₁ h h' => ?_, fun p r hpr => ?_⟩
  · rintro ⟨z, h1, h2⟩
    have ha : (z ≫ p₁ ≫ c.c₁) ≫ f = 𝟙 _ := by rw [show z ≫ p₁ ≫ c.c₁ = a.1 from h1]; exact a.2
    refine ⟨⟨z ≫ p₁ ≫ c.c₂, by simpa [c.ov] using ha⟩, ⟨z ≫ p₁, by simpa using h1, by simp⟩,
      ⟨z ≫ p₂, by rw [Category.assoc, hp], by simpa using h2⟩⟩
  · rintro ⟨m, ⟨z₁, a1, a2⟩, ⟨z₂, b1, b2⟩⟩
    exact ⟨pullback.lift z₁ z₂ (a2.trans b1.symm), by
      show pullback.lift z₁ z₂ _ ≫ p₁ ≫ c.c₁ = a.1; rw [pullback.lift_fst_assoc, a1], by
      show pullback.lift z₁ z₂ _ ≫ p₂ ≫ c'.c₂ = b.1; rw [pullback.lift_snd_assoc, b2]⟩
  · have h'' : c''.Adm s₃ s₁ :=
      ⟨fun x hx => h.1 (show c.c₂.base (p₁.base x) ∈ s₂.T by rw [e₁]; exact h'.1 hx),
       fun x hx => h.2 (show c.c₂.base (p₁.base x) ∈ s₂.T' by rw [e₁]; exact h'.2 hx)⟩
    have F := fun {n y z₁ z} (H1 : c.IsCorrespondenceImage h n y z₁) (H2 : c'.IsCorrespondenceImage h' n z₁ z) =>
      comp_fwd hL c c' p₁ p₂ hp _ φb hφb τb hτb ψ' hψ' hbQ ρ hρ h h' h'' H1 H2
    refine ⟨h'', fun n y z => ⟨fun H => ?_, fun ⟨z₁, H1, H2⟩ => F H1 H2⟩⟩
    obtain ⟨z₁, H1, -⟩ := hO c h n y
    obtain ⟨z', H2, -⟩ := hO c' h' n z₁
    obtain ⟨z0, -, u⟩ := hO c'' h'' n y
    rw [u z H, ← u z' (F H1 H2)]
    exact ⟨z₁, H1, H2⟩
  · obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback p r hpr
    refine ⟨q, ?_, ?_⟩
    · show (p₁ ≫ c.c₁).base q = _; rw [Scheme.Hom.comp_apply]; exact congrArg _ hq1
    · show (p₂ ≫ c'.c₂).base q = _; rw [Scheme.Hom.comp_apply]; exact congrArg _ hq2
end CorrespondenceComposition
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceWeightComposition₂
open LocalisedPullbackComposition LocalizedActionBijective
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem isClosed_singleton_rationalPoint₂ (x : RationalPointOver₂ f) : IsClosed {x.pt} := by
  have := isClosedImmersion_of_comp_eq_id f x.1 x.2
  have e : {x.pt} = Set.range x.1.base := by
    ext p; constructor
    · rintro rfl; exact ⟨closedPoint κ, rfl⟩
    · rintro ⟨q, rfl⟩; rw [pt_eq q]; rfl
  rw [e]; exact x.1.isClosedEmbedding.isClosed_range
theorem exists_fib [IsSeparated f] (c' : CorrespondenceWithTrace Λ f) (b : RationalPointOver₂ f) : ∃ S₂ : Set X, IsClosed S₂ ∧
    (∀ r, c'.c₂.base r = b.pt → c'.c₁.base r ∈ S₂) ∧ (∀ x ∈ S₂, ∃ r, c'.c₂.base r = b.pt ∧ c'.c₁.base r = x) := by
  let g := pullback.fst c'.c₂ b.1 ≫ c'.c₁
  have eg : g ≫ f = pullback.snd c'.c₂ b.1 := by
    simp only [g, Category.assoc, c'.ov]
    rw [pullback.condition_assoc, b.2, Category.comp_id]
  have : IsProper (g ≫ f) := by rw [eg]; infer_instance
  have : IsProper g := IsProper.of_comp g f
  refine ⟨Set.range g.base, g.isClosedMap.isClosed_range, fun r hr => ?_, ?_⟩
  · obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c'.c₂) (g := b.1) r (closedPoint κ) hr
    exact ⟨t, by show (pullback.fst c'.c₂ b.1 ≫ c'.c₁).base t = _; rw [Scheme.Hom.comp_apply, ht]⟩
  · rintro x ⟨t, rfl⟩
    refine ⟨(pullback.fst c'.c₂ b.1).base t, ?_, by show _ = (pullback.fst c'.c₂ b.1 ≫ c'.c₁).base t; rw [Scheme.Hom.comp_apply]⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, pt_eq ((pullback.snd c'.c₂ b.1).base t)]
    rfl
theorem wt_comp (hL : LocalisedArrowFunctoriality Λ) [IsSeparated f] (c c' c'' : CorrespondenceWithTrace Λ f)
    (hR : ∀ a b, c''.Rel a b ↔ ∃ m, c.Rel a m ∧ c'.Rel m b)
    (hOp : ∀ s₃ s₂ s₁ (h : c.Adm s₂ s₁) (h' : c'.Adm s₃ s₂), ∃ h'' : c''.Adm s₃ s₁,
      ∀ n y z, c''.IsCorrespondenceImage h'' n y z ↔ ∃ z₁, c.IsCorrespondenceImage h n y z₁ ∧ c'.IsCorrespondenceImage h' n z₁ z)
    (hLift : ∀ p r, c.c₂.base p = c'.c₁.base r → ∃ q, c''.c₁.base q = c.c₁.base p ∧ c''.c₂.base q = c'.c₂.base r)
    (b : RationalPointOver₂ f) (μ' : RationalPointOver₂ f →₀ Λ) (μ : RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) (hb : c'.IsCorrespondenceWeight b μ') (hm : ∀ m, c'.Rel m b → c.IsCorrespondenceWeight m (μ m)) :
    c''.IsCorrespondenceWeight b (μ'.sum fun m a => a • μ m) := by
  refine ⟨fun x' hx' => ?_, fun hx S hS h y z hz => ?_⟩
  · rw [Finsupp.sum_apply] at hx'
    obtain ⟨m, hm1, hm2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    have r1 : c'.Rel m b := hb.1 m (Finsupp.mem_support_iff.1 hm1)
    have r2 : μ m x' ≠ 0 := fun e => hm2 (by simp [e])
    exact (hR x' b).2 ⟨m, (hm m r1).1 x' r2, r1⟩
  obtain ⟨S₂, hS₂, hS₂a, hS₂b⟩ := exists_fib c' b
  have h₁ : c.Adm (ClosedPair.cl S₂ hS₂) (ClosedPair.cl S hS) := by
    refine ⟨fun p hp => ?_, fun p hp => absurd hp (Set.notMem_empty _)⟩
    obtain ⟨r, hr1, hr2⟩ := hS₂b _ hp
    obtain ⟨q, hq1, hq2⟩ := hLift p r hr2.symm
    have := h.1 (show c''.c₂.base q ∈ ({b.pt} : Set X) by rw [hq2, hr1]; rfl)
    show c.c₁.base p ∈ S
    rw [← hq1]; exact this
  have h₂ : c'.Adm (ClosedPair.pt b hx) (ClosedPair.cl S₂ hS₂) :=
    ⟨fun r hr => hS₂a r hr, fun p hp => absurd hp (Set.notMem_empty _)⟩
  obtain ⟨h'', hiff⟩ := hOp _ _ _ h₁ h₂
  obtain ⟨z₁, H1, H2⟩ := (hiff 0 y z).1 hz
  rw [hb.2 hx S₂ hS₂ h₂ z₁ z H2]
  have key : ∀ m ∈ μ'.support, evL (ClosedPair.cl S₂ hS₂) m z₁ =
      Finsupp.linearCombination Λ (fun x' => evL (ClosedPair.cl S hS) x' y) (μ m) := by
    intro m hm0
    have r1 : c'.Rel m b := hb.1 m (Finsupp.mem_support_iff.1 hm0)
    obtain ⟨z', a1, a2⟩ := r1
    have hmS : m.pt ∈ S₂ := by
      have := hS₂a (z'.base (closedPoint κ)) (congrArg (fun t : Sp κ ⟶ X => t.base (closedPoint κ)) a2)
      show m.1.base (closedPoint κ) ∈ S₂
      rw [← a1]; exact this
    have hmx := isClosed_singleton_rationalPoint₂ m
    have em : (ClosedPair.pt m hmx).ClosedPairMapsTo (𝟙 X) (ClosedPair.cl S₂ hS₂) :=
      ⟨fun p hp => by rw [Set.mem_singleton_iff.1 hp]; exact hmS, fun p hp => absurd hp (Set.notMem_empty _)⟩
    have hAm : c.Adm (ClosedPair.pt m hmx) (ClosedPair.cl S hS) :=
      ⟨fun p hp => h₁.1 (em.1 hp), fun p hp => absurd hp (Set.notMem_empty _)⟩
    have := (hm m ⟨z', a1, a2⟩).2 hmx S hS hAm y _ (op_res hL c h₁ hAm em H1)
    rw [Finsupp.linearCombination_apply, ← this]
    have u1 : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo m.1 (ClosedPair.pt m hmx) :=
      ⟨fun p _ => by rw [pt_eq p]; rfl, fun p hp => absurd hp (Set.notMem_empty p)⟩
    have u2 : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo m.1 (ClosedPair.cl S₂ hS₂) :=
      ⟨fun p _ => by rw [pt_eq p]; exact hmS, fun p hp => absurd hp (Set.notMem_empty p)⟩
    unfold evL
    rw [dif_pos u1, dif_pos u2]
    exact (localisedCohomologyPullback_trans hL m.1 (Category.comp_id _) u1 em u2 0 z₁).symm
  rw [← Finsupp.linearCombination_apply (R := Λ) (v := fun x' => evL (ClosedPair.cl S hS) x' y), map_finsuppSum]
  refine Finsupp.sum_congr fun m hm0 => ?_
  rw [key m hm0, map_smul]
end CorrespondenceWeightComposition₂
variable {Λ : Type} [CommRing Λ]
theorem ccComp (hL : LocalisedArrowFunctoriality Λ) (hO : OpFun Λ) : CCComp Λ := by
  intro κ _ _ X f hg c c'
  have := hg.qs
  have := hg.sep
  obtain ⟨c'', hR, hOp, hLift⟩ := CorrespondenceComposition.exists_comp hL hO c c'
  exact ⟨c'', hR, hOp, fun b μ' μ hb hm => CorrespondenceWeightComposition₂.wt_comp hL c c' c'' hR hOp hLift b μ' μ hb hm⟩
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceImage
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem exists_img [IsSeparated f] [LocallyOfFiniteType f] (c c' : CorrespondenceWithTrace Λ f) :
    ∃ (Z : SmallScheme₂) (ι : Z ⟶ pullback f f) (_ : IsClosedImmersion ι) (_ : IsProper (ι ≫ pullback.snd f f))
      (π₁ : c.C ⟶ Z) (π₂ : c'.C ⟶ Z), π₁ ≫ ι = pullback.lift c.c₁ c.c₂ c.ov ∧
      π₂ ≫ ι = pullback.lift c'.c₁ c'.c₂ c'.ov ∧ ∀ z, (∃ p, π₁.base p = z) ∨ (∃ p, π₂.base p = z) := by
  let g : c.C ⨿ c'.C ⟶ pullback f f := coprod.desc (pullback.lift c.c₁ c.c₂ c.ov) (pullback.lift c'.c₁ c'.c₂ c'.ov)
  have hg2 : g ≫ pullback.snd f f = coprod.map c.c₂ c'.c₂ ≫ coprod.desc (𝟙 X) (𝟙 X) := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, pullback.lift_snd, ← Category.assoc, coprod.inl_map,
        Category.assoc, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, coprod.inr_desc, pullback.lift_snd, ← Category.assoc, coprod.inr_map,
        Category.assoc, coprod.inr_desc, Category.comp_id]
  have : UniversallyClosed (coprod.map c.c₂ c'.c₂) :=
    IsZariskiLocalAtTarget.coprodMap (P := @UniversallyClosed) c.c₂ c'.c₂ inferInstance inferInstance
  have : UniversallyClosed (g ≫ pullback.snd f f) := by rw [hg2]; infer_instance
  have : UniversallyClosed g := UniversallyClosed.of_comp_of_isSeparated g (pullback.snd f f)
  have : Surjective g.toImage := ⟨by
    have h1 := g.toImage.isClosedMap.isClosed_range
    have h2 := g.toImage.denseRange
    exact Set.range_eq_univ.mp (h1.closure_eq.symm.trans h2.closure_range)⟩
  have : UniversallyClosed (g.toImage ≫ g.imageι ≫ pullback.snd f f) := by
    rw [← Category.assoc, g.toImage_imageι]; infer_instance
  have : UniversallyClosed (g.imageι ≫ pullback.snd f f) := UniversallyClosed.of_comp_surjective g.toImage _
  refine ⟨g.image, g.imageι, inferInstance, ⟨⟩, coprod.inl ≫ g.toImage, coprod.inr ≫ g.toImage,
    by rw [Category.assoc, g.toImage_imageι, coprod.inl_desc],
    by rw [Category.assoc, g.toImage_imageι, coprod.inr_desc], fun z => ?_⟩
  obtain ⟨u, rfl⟩ := g.toImage.surjective z
  have hu : u ∈ (⊤ : Set (c.C ⨿ c'.C : SmallScheme₂)) := trivial
  rw [← (isCompl_range_inl_inr c.C c'.C).sup_eq_top] at hu
  rcases hu with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨p, rfl⟩
end CorrespondenceImage
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceSumOperator
open LocalizedActionBijective
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem side (hL : LocalisedArrowFunctoriality Λ) [IsQuasiCompactSeparated X] (c : CorrespondenceWithTrace Λ f) {Z : SmallScheme₂} (d₁ d₂ : Z ⟶ X) (π : c.C ⟶ Z)
    (e₁ : π ≫ d₁ = c.c₁) (e₂ : π ≫ d₂ = c.c₂) {P'' : D Λ X} (φ'' : DerivedArrowOver d₂ 0 (done Λ Z) P'')
    (σ : DerivedArrowOver (𝟙 X) 0 c.P P'') (hσ : c.φ.comp σ c.c₂ 0 = (DerivedArrowOver.u π).comp φ'' c.c₂ 0 e₂)
    {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (h'' : (ClosedPair.pre d₂ s₂).ClosedPairMapsTo d₁ s₁) {n : ℤ} {y : LocallyClosedCohomology Λ s₁ n} {z : LocallyClosedCohomology Λ s₂ n}
    (H : c.IsCorrespondenceImage h n y z) (w'' : EtaleHypercohomology (LocalisedObject s₂ P'') n)
    (hw : (lo (s' := ClosedPair.pre d₂ s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ φ'').act w'' n = localisedCohomologyPullback h'' n y) :
    (lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ (c.τ.comp σ (𝟙 X) 0)).act w'' n = z := by
  obtain ⟨w, hw1, hw2⟩ := H
  have hA : (ClosedPair.pre c.c₂ s₂).ClosedPairMapsTo π (ClosedPair.pre d₂ s₂) :=
    ⟨fun x hx => by show (π ≫ d₂).base x ∈ s₂.T; rw [e₂]; exact hx,
     fun x hx => by show (π ≫ d₂).base x ∈ s₂.T'; rw [e₂]; exact hx⟩
  have hr : (lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ σ).act w'' n = w := by
    apply (lo_bij hL s₂ c.φ c.pbc (bounded_single₂ _) c.hφ n).1
    refine (lo_act hL c.c₂ (Category.comp_id _) ⟨subset_rfl, subset_rfl⟩ ⟨subset_rfl, subset_rfl⟩
      ⟨subset_rfl, subset_rfl⟩ c.φ σ n w'').trans ?_
    refine (congrArg (fun t => (lo (s' := ClosedPair.pre c.c₂ s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ t).act w'' n) hσ).trans ?_
    refine (lo_act hL c.c₂ e₂ hA ⟨subset_rfl, subset_rfl⟩ ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.u π) φ'' n w'').symm.trans ?_
    refine (congrArg (fun t => (lo hA (DerivedArrowOver.u (Λ := Λ) π)).act t n) hw).trans ?_
    exact (localisedCohomologyPullback_trans hL c.c₁ e₁ hA h'' h n y).trans hw1.symm
  refine (lo_act hL (𝟙 X) (Category.comp_id _) ⟨subset_rfl, subset_rfl⟩ ⟨subset_rfl, subset_rfl⟩
    ⟨subset_rfl, subset_rfl⟩ c.τ σ n w'').symm.trans ?_
  exact (congrArg (fun t => (lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ c.τ).act t n) hr).trans hw2
theorem sum_op (hL : LocalisedArrowFunctoriality Λ) [IsQuasiCompactSeparated X] (c c' : CorrespondenceWithTrace Λ f) {Z : SmallScheme₂} [IsQuasiCompactSeparated Z] (d₁ d₂ : Z ⟶ X) (π₁ : c.C ⟶ Z)
    (π₂ : c'.C ⟶ Z) (e₁ : π₁ ≫ d₁ = c.c₁) (e₂ : π₁ ≫ d₂ = c.c₂) (e₁' : π₂ ≫ d₁ = c'.c₁)
    (e₂' : π₂ ≫ d₂ = c'.c₂) (hp : UniversalPushforwardBaseChange Λ d₂) {P'' : D Λ X} (φ'' : DerivedArrowOver d₂ 0 (done Λ Z) P'') (hφ : φ''.IsPush)
    (σ₁ : DerivedArrowOver (𝟙 X) 0 c.P P'') (hσ₁ : c.φ.comp σ₁ c.c₂ 0 = (DerivedArrowOver.u π₁).comp φ'' c.c₂ 0 e₂)
    (σ₂ : DerivedArrowOver (𝟙 X) 0 c'.P P'') (hσ₂ : c'.φ.comp σ₂ c'.c₂ 0 = (DerivedArrowOver.u π₂).comp φ'' c'.c₂ 0 e₂') (a a' : Λ)
    {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (h' : c'.Adm s₂ s₁) (h'' : (ClosedPair.pre d₂ s₂).ClosedPairMapsTo d₁ s₁) {n : ℤ}
    {y : LocallyClosedCohomology Λ s₁ n} {z z' : LocallyClosedCohomology Λ s₂ n} (H : c.IsCorrespondenceImage h n y z) (H' : c'.IsCorrespondenceImage h' n y z') :
    ∃ w'' : EtaleHypercohomology (LocalisedObject s₂ P'') n, (lo (s' := ClosedPair.pre d₂ s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ φ'').act w'' n =
      localisedCohomologyPullback h'' n y ∧ (lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩
        (a • c.τ.comp σ₁ (𝟙 X) 0 + a' • c'.τ.comp σ₂ (𝟙 X) 0)).act w'' n = a • z + a' • z' := by
  obtain ⟨w'', hw⟩ := (lo_bij hL s₂ φ'' hp (bounded_single₂ _) hφ n).2 (localisedCohomologyPullback h'' n y)
  refine ⟨w'', hw, ?_⟩
  have e := hL.2.2.1 (⟨subset_rfl, subset_rfl⟩ : s₂.ClosedPairMapsTo (𝟙 X) s₂) a a' (c.τ.comp σ₁ (𝟙 X) 0) (c'.τ.comp σ₂ (𝟙 X) 0)
  refine (congrArg (fun t => DerivedArrowOver.act t w'' n) e).trans ?_
  rw [DerivedArrowOver.add_act, DerivedArrowOver.smul_act, DerivedArrowOver.smul_act, side hL c d₁ d₂ π₁ e₁ e₂ φ'' σ₁ hσ₁ h h'' H w'' hw,
    side hL c' d₁ d₂ π₂ e₁' e₂' φ'' σ₂ hσ₂ h' h'' H' w'' hw]
end CorrespondenceSumOperator
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceSumExistence
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem exists_sum (hL : LocalisedArrowFunctoriality Λ) [IsQuasiCompactSeparated X] [IsSeparated f] [LocallyOfFiniteType f]
    (hPI : ∀ (Z : SmallScheme₂) (i : Z ⟶ pullback f f) [IsClosedImmersion i], IsProper (i ≫ pullback.snd f f) →
      UniversalPushforwardBaseChange Λ (i ≫ pullback.snd f f)) (c c' : CorrespondenceWithTrace Λ f) (a a' : Λ) :
    ∃ (c'' : CorrespondenceWithTrace Λ f) (π₁ : c.C ⟶ c''.C) (π₂ : c'.C ⟶ c''.C), c''.Img ∧ π₁ ≫ c''.c₁ = c.c₁ ∧
      π₁ ≫ c''.c₂ = c.c₂ ∧ π₂ ≫ c''.c₁ = c'.c₁ ∧ π₂ ≫ c''.c₂ = c'.c₂ ∧
      (∀ z, (∃ p, π₁.base p = z) ∨ (∃ p, π₂.base p = z)) ∧ LocallyOfFiniteType (c''.c₂ ≫ f) ∧
      ∀ s₂ s₁ (h : c.Adm s₂ s₁) (h' : c'.Adm s₂ s₁) (h'' : c''.Adm s₂ s₁) n y z z',
        c.IsCorrespondenceImage h n y z → c'.IsCorrespondenceImage h' n y z' → c''.IsCorrespondenceImage h'' n y (a • z + a' • z') := by
  obtain ⟨Z, ι, hι, hpr, π₁, π₂, e1, e2, hsurj⟩ := CorrespondenceImage.exists_img c c'
  have : IsQuasiCompactSeparated Z := IsQuasiCompactSeparated.of_hom (ι ≫ pullback.snd f f)
  obtain ⟨P'', φ'', hφ'', -⟩ := exists_push_n (ι ≫ pullback.snd f f) (done Λ Z) (bounded_single₂ _) 0
  have e₁ : π₁ ≫ ι ≫ pullback.fst f f = c.c₁ := by rw [← Category.assoc, e1, pullback.lift_fst]
  have e₂ : π₁ ≫ ι ≫ pullback.snd f f = c.c₂ := by rw [← Category.assoc, e1, pullback.lift_snd]
  have e₁' : π₂ ≫ ι ≫ pullback.fst f f = c'.c₁ := by rw [← Category.assoc, e2, pullback.lift_fst]
  have e₂' : π₂ ≫ ι ≫ pullback.snd f f = c'.c₂ := by rw [← Category.assoc, e2, pullback.lift_snd]
  obtain ⟨σ₁, hσ₁⟩ := (c.hφ.bij (𝟙 X) c.c₂ (Category.comp_id _) 0 0 rfl P'').2 ((DerivedArrowOver.u π₁).comp φ'' c.c₂ 0 e₂)
  obtain ⟨σ₂, hσ₂⟩ := (c'.hφ.bij (𝟙 X) c'.c₂ (Category.comp_id _) 0 0 rfl P'').2
    ((DerivedArrowOver.u π₂).comp φ'' c'.c₂ 0 e₂')
  have ov : (ι ≫ pullback.fst f f) ≫ f = (ι ≫ pullback.snd f f) ≫ f := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  let c'' : CorrespondenceWithTrace Λ f := ⟨Z, ι ≫ pullback.fst f f, ι ≫ pullback.snd f f, ov, hPI Z ι hpr, P'', φ'', hφ'',
    a • c.τ.comp σ₁ (𝟙 X) 0 + a' • c'.τ.comp σ₂ (𝟙 X) 0⟩
  have hl : pullback.lift (ι ≫ pullback.fst f f) (ι ≫ pullback.snd f f) ov = ι :=
    pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  refine ⟨c'', π₁, π₂, ?_, e₁, e₂, e₁', e₂', hsurj, inferInstanceAs (LocallyOfFiniteType ((ι ≫ pullback.snd f f) ≫ f)),
    fun s₂ s₁ h h' h'' n y z z' H H' => ?_⟩
  · show IsClosedImmersion (pullback.lift (ι ≫ pullback.fst f f) (ι ≫ pullback.snd f f) ov)
    rw [hl]; exact hι
  · exact CorrespondenceSumOperator.sum_op hL c c' _ _ π₁ π₂ e₁ e₂ e₁' e₂' (hPI Z ι hpr) φ'' hφ'' σ₁ hσ₁ σ₂ hσ₂ a a' h h' h'' H H'
end CorrespondenceSumExistence
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def CorrespondenceSumOfBaseChange (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f],
  (∀ (Z : SmallScheme₂) (i : Z ⟶ pullback f f) [IsClosedImmersion i], IsProper (i ≫ pullback.snd f f) →
    UniversalPushforwardBaseChange Λ (i ≫ pullback.snd f f)) →
  ∀ (c c' : CorrespondenceWithTrace Λ f) (a a' : Λ), ∃ c'' : CorrespondenceWithTrace Λ f, c''.Img ∧ (∀ x' x, c''.Rel x' x ↔ c.Rel x' x ∨ c'.Rel x' x) ∧
    (∀ s₂ s₁ (h : c.Adm s₂ s₁) (h' : c'.Adm s₂ s₁), ∃ h'' : c''.Adm s₂ s₁,
      ∀ n y z z', c.IsCorrespondenceImage h n y z → c'.IsCorrespondenceImage h' n y z' → c''.IsCorrespondenceImage h'' n y (a • z + a' • z')) ∧
    ∀ x μ μ', c.IsCorrespondenceWeight x μ → c'.IsCorrespondenceWeight x μ' → c''.IsCorrespondenceWeight x (a • μ + a' • μ')
namespace AdmissibleCorrespondenceCover
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem exists_point_lift_of_base_eq [IsAlgClosed κ] {C Z : SmallScheme₂} [CompactSpace C] (π : C ⟶ Z) (e : Z ⟶ Sp κ) [LocallyOfFiniteType e]
    [LocallyOfFiniteType (π ≫ e)] (z : Sp κ ⟶ Z) (hz : z ≫ e = 𝟙 _) (p : C)
    (hp : π.base p = z.base (closedPoint κ)) : ∃ w : Sp κ ⟶ C, w ≫ π = z := by
  have hzc : IsClosed {z.base (closedPoint κ)} := CorrespondenceWeightComposition₂.isClosed_singleton_rationalPoint₂ (f := e) ⟨z, hz⟩
  obtain ⟨q, hq, hqc⟩ := (hzc.preimage π.continuous).exists_closed_singleton ⟨p, hp⟩
  refine ⟨pointOfClosedPoint (π ≫ e) q hqc, ?_⟩
  apply ext_of_apply_closedPoint_eq e (by rw [Category.assoc, pointOfClosedPoint_comp]) hz
  exact (congrArg π.base (pointOfClosedPoint_apply (π ≫ e) q hqc _)).trans hq
theorem adm_of_pi (c c₀ : CorrespondenceWithTrace Λ f) (π : c₀.C ⟶ c.C) (e₁ : π ≫ c.c₁ = c₀.c₁) (e₂ : π ≫ c.c₂ = c₀.c₂)
    {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) : c₀.Adm s₂ s₁ :=
  ⟨fun p hp => by
    have := h.1 (show π.base p ∈ (ClosedPair.pre c.c₂ s₂).T by show (π ≫ c.c₂).base p ∈ s₂.T; rw [e₂]; exact hp)
    show c₀.c₁.base p ∈ s₁.T; rw [← e₁]; exact this,
   fun p hp => by
    have := h.2 (show π.base p ∈ (ClosedPair.pre c.c₂ s₂).T' by show (π ≫ c.c₂).base p ∈ s₂.T'; rw [e₂]; exact hp)
    show c₀.c₁.base p ∈ s₁.T'; rw [← e₁]; exact this⟩
theorem adm_of_cover (c c₀ : CorrespondenceWithTrace Λ f) (π : c₀.C ⟶ c.C) (e₁ : π ≫ c.c₁ = c₀.c₁) (e₂ : π ≫ c.c₂ = c₀.c₂)
    {s₂ s₁ : ClosedPair X} (h₀ : c₀.Adm s₂ s₁) (p : c₀.C) :
    (c.c₂.base (π.base p) ∈ s₂.T → c.c₁.base (π.base p) ∈ s₁.T) ∧
    (c.c₂.base (π.base p) ∈ s₂.T' → c.c₁.base (π.base p) ∈ s₁.T') :=
  ⟨fun hq => by
    have := h₀.1 (show c₀.c₂.base p ∈ s₂.T by rw [← e₂]; exact hq)
    show (π ≫ c.c₁).base p ∈ s₁.T; rw [e₁]; exact this,
   fun hq => by
    have := h₀.2 (show c₀.c₂.base p ∈ s₂.T' by rw [← e₂]; exact hq)
    show (π ≫ c.c₁).base p ∈ s₁.T'; rw [e₁]; exact this⟩
end AdmissibleCorrespondenceCover
variable {Λ : Type} [CommRing Λ]
open AdmissibleCorrespondenceCover in
theorem ccSum' (hL : LocalisedArrowFunctoriality Λ) (hO : OpFun Λ) : CorrespondenceSumOfBaseChange Λ := by
  intro κ _ _ X f hg hPI c c' a a'
  have := hg.qs
  have := hg.sep
  have := hg.lft
  obtain ⟨c'', π₁, π₂, hImg, e₁, e₂, e₁', e₂', hsurj, hlft, hop⟩ := CorrespondenceSumExistence.exists_sum hL hPI c c' a a'
  have adm : ∀ s₂ s₁, c.Adm s₂ s₁ → c'.Adm s₂ s₁ → c''.Adm s₂ s₁ := by
    intro s₂ s₁ h h'
    constructor <;> intro q hq <;> rcases hsurj q with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (adm_of_cover c'' c π₁ e₁ e₂ h p).1 hq
    · exact (adm_of_cover c'' c' π₂ e₁' e₂' h' p).1 hq
    · exact (adm_of_cover c'' c π₁ e₁ e₂ h p).2 hq
    · exact (adm_of_cover c'' c' π₂ e₁' e₂' h' p).2 hq
  have rel : ∀ x' x, c''.Rel x' x ↔ c.Rel x' x ∨ c'.Rel x' x := by
    intro x' x
    constructor
    · rintro ⟨z, h1, h2⟩
      have hz : z ≫ c''.c₂ ≫ f = 𝟙 _ := by rw [← Category.assoc, h2]; exact x.2
      rcases hsurj (z.base (closedPoint κ)) with ⟨p, hp⟩ | ⟨p, hp⟩
      · have : LocallyOfFiniteType (π₁ ≫ c''.c₂ ≫ f) := by rw [← Category.assoc, e₂]; infer_instance
        obtain ⟨w, hw⟩ := exists_point_lift_of_base_eq π₁ (c''.c₂ ≫ f) z hz p hp
        exact Or.inl ⟨w, by rw [← e₁, ← Category.assoc, hw, h1], by rw [← e₂, ← Category.assoc, hw, h2]⟩
      · have : LocallyOfFiniteType (π₂ ≫ c''.c₂ ≫ f) := by rw [← Category.assoc, e₂']; infer_instance
        obtain ⟨w, hw⟩ := exists_point_lift_of_base_eq π₂ (c''.c₂ ≫ f) z hz p hp
        exact Or.inr ⟨w, by rw [← e₁', ← Category.assoc, hw, h1], by rw [← e₂', ← Category.assoc, hw, h2]⟩
    · rintro (⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
      · exact ⟨z ≫ π₁, by rw [Category.assoc, e₁, h1], by rw [Category.assoc, e₂, h2]⟩
      · exact ⟨z ≫ π₂, by rw [Category.assoc, e₁', h1], by rw [Category.assoc, e₂', h2]⟩
  refine ⟨c'', hImg, rel, fun s₂ s₁ h h' => ⟨adm s₂ s₁ h h', fun n y z z' H H' => hop s₂ s₁ h h' _ n y z z' H H'⟩,
    fun x μ μ' hμ hμ' => ⟨fun x' hx' => ?_, fun hx S hS h y z hz => ?_⟩⟩
  · by_contra hr
    have r1 : μ x' = 0 := by by_contra hne; exact hr ((rel x' x).2 (Or.inl (hμ.1 x' hne)))
    have r2 : μ' x' = 0 := by by_contra hne; exact hr ((rel x' x).2 (Or.inr (hμ'.1 x' hne)))
    exact hx' (by simp [r1, r2])
  have hA := adm_of_pi c'' c π₁ e₁ e₂ h
  have hA' := adm_of_pi c'' c' π₂ e₁' e₂' h
  obtain ⟨z₁, H1, -⟩ := hO c hA 0 y
  obtain ⟨z₂, H2, -⟩ := hO c' hA' 0 y
  obtain ⟨z0, -, u⟩ := hO c'' h 0 y
  rw [u z hz, ← u _ (hop _ _ hA hA' h 0 y z₁ z₂ H1 H2)]
  have lin : evL (ClosedPair.pt x hx) x (a • z₁ + a' • z₂) = a • evL _ x z₁ + a' • evL _ x z₂ := by
    unfold evL; split_ifs <;> simp
  rw [lin, hμ.2 hx S hS hA y z₁ H1, hμ'.2 hx S hS hA' y z₂ H2]
  have key : ∀ l : RationalPointOver₂ f →₀ Λ, (l.sum fun x' m => m • evL (ClosedPair.cl S hS) x' y) =
      Finsupp.linearCombination Λ (fun x' => evL (ClosedPair.cl S hS) x' y) l :=
    fun l => (Finsupp.linearCombination_apply Λ l).symm
  rw [key, key, key, map_add, map_smul, map_smul]
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LocalisedPushforwardBounded
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] {g : Y ⟶ X}
theorem bdd_res {T : Set Y} {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (h : IsRes T ρ) (hK : Bdd K) : Bdd P := by
  obtain ⟨a, ha⟩ := hK
  exact ⟨a, h.isGE a⟩
theorem bdd_sub {T : Set Y} {K J : D Λ Y} {ι : DerivedArrowOver (𝟙 Y) 0 K J} (h : IsSub T ι) (hK : Bdd K) : Bdd J := by
  obtain ⟨a, ha⟩ := hK
  exact ⟨a, h.isGE a⟩
theorem push_res (hg : UniversalPushforwardBaseChange Λ g) {T : Set X} (hT : IsClosed T) {K' P' : D Λ Y} {K P : D Λ X}
    {ρ' : DerivedArrowOver (𝟙 Y) 0 P' K'} {ρ : DerivedArrowOver (𝟙 X) 0 P K} (hρ' : IsRes (g.base ⁻¹' T) ρ') (hρ : IsRes T ρ) {φ : DerivedArrowOver g 0 K' K}
    (hφ : φ.IsPush) (hB : Bdd K') {ψ : DerivedArrowOver g 0 P' P} (w : ψ.comp ρ g 0 = ρ'.comp φ g 0) : ψ.IsPush := by
  obtain ⟨J₀, R, hR⟩ := Tri.exists_fiber ρ'
  have hs : IsSub (g.base ⁻¹' T) R.a := R.isSub_iff_isRes.2 (hR ▸ hρ')
  have bJ := bdd_sub hs hB
  obtain ⟨L₁, L₃, T', φ₁, φ₃, A, p1, p3⟩ := push_tri R bJ hB hφ
  have v1 : VanOn L₁ T := vanOn_push_of_properBaseChange hg bJ p1 hs.1 fun z h => h
  have v3 : VanOn L₃ Tᶜ := vanOn_push_of_properBaseChange hg (bdd_res hρ' hB) p3 hρ'.1 fun z h => h
  have hr : IsRes T T'.b := T'.isSub_iff_isRes.1 ⟨v1, fun x hx => (res_tri_a T' x.x).2 (v3 x hx)⟩
  obtain ⟨e, he, -⟩ := IsRes.lift (m := 0) (DerivedArrowOver.id K) hr hρ hT fun _ h => h
  have hec : e.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.id K) hr hρ (DerivedArrowOver.id_isCartesianOfDegree K) he
  obtain ⟨ψ₀, -, u⟩ := IsRes.lift (m := 0) φ hρ' hρ (hT.preimage g.base.hom.continuous) subset_rfl
  have : ψ = φ₃.comp e g 0 := by
    rw [u ψ w, u (φ₃.comp e g 0) ?_]
    show (φ₃.comp e g 0).comp ρ g 0 = ρ'.comp φ g 0
    rw [DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0), he, DerivedArrowOver.comp_id, ← A.b, hR]
  rw [this]
  exact p3.comp hec.isPush (Category.comp_id _) (add_zero 0)
theorem push_sub (hg : UniversalPushforwardBaseChange Λ g) {T : Set X} (hT : IsClosed T) {P' J' : D Λ Y} {P J : D Λ X}
    {ι' : DerivedArrowOver (𝟙 Y) 0 P' J'} {ι : DerivedArrowOver (𝟙 X) 0 P J} (hι' : IsSub (g.base ⁻¹' T) ι') (hι : IsSub T ι) {ψ : DerivedArrowOver g 0 P' P}
    (hψ : ψ.IsPush) (hB : Bdd P') {Ψ : DerivedArrowOver g 0 J' J} (w : ι'.comp Ψ g 0 = ψ.comp ι g 0) : Ψ.IsPush := by
  obtain ⟨Q', R, hR⟩ := Tri.exists_cone ι'
  have hr : IsRes (g.base ⁻¹' T) R.b := R.isSub_iff_isRes.1 (hR ▸ hι')
  have bJ := bdd_sub hι' hB
  obtain ⟨M₁, M₃, T', φ₁, φ₃, A, p1, p3⟩ := push_tri R bJ hB hψ
  have v1 : VanOn M₁ T := vanOn_push_of_properBaseChange hg bJ p1 hι'.1 fun z h => h
  have v3 : VanOn M₃ Tᶜ := vanOn_push_of_properBaseChange hg (bdd_res hr hB) p3 hr.1 fun z h => h
  have hs : IsSub T T'.a := ⟨v1, fun x hx => (res_tri_a T' x.x).2 (v3 x hx)⟩
  obtain ⟨e, he, -⟩ := IsSub.lift (m := 0) (DerivedArrowOver.id P) hι hs hT fun _ h => h
  have hec : e.IsCartesianOfDegree := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.id P) hι hs (DerivedArrowOver.id_isCartesianOfDegree P) he
  obtain ⟨Ψ₀, -, u⟩ := IsSub.lift (m := 0) ψ hι' hs (hT.preimage g.base.hom.continuous) subset_rfl
  have : Ψ.comp e g 0 = φ₁ := by
    rw [u φ₁ (hR ▸ A.a), u (Ψ.comp e g 0) ?_]
    show ι'.comp (Ψ.comp e g 0) g 0 = ψ.comp T'.a g 0
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (zero_add 0)
      (add_zero 0) (add_zero 0), w, DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0), he, DerivedArrowOver.id_comp]
  exact isPush_of_isPush_comp_cartesian Ψ e hec (add_zero 0) (this ▸ p1)
end LocalisedPushforwardBounded
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LocalisedArrowComposition
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
open LocalizationCartesian LocalisedPushforwardBounded
theorem lo_comp' {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X) (hg : g ≫ g' = gg)
    (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {m m' k : ℤ} {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K) (hk : m + m' = k) :
    (lo h φ).comp (lo h' ψ) gg k = lo h'' (φ.comp ψ gg k) := by
  obtain ⟨a, ha1, ha2⟩ := lo_spec h φ
  obtain ⟨b, hb1, hb2⟩ := lo_spec h' ψ
  refine (lo_eq h'' _ ⟨a.comp b gg k, ?_, ?_⟩).symm
  · rw [DerivedArrowOver.comp_assoc a b _ hg (Category.comp_id g') (by simp) hk (add_zero m') (add_zero _), hb1,
      ← DerivedArrowOver.comp_assoc a _ ψ (Category.comp_id g) (Category.id_comp g') hg (add_zero m) (zero_add m') hk, ha1,
      DerivedArrowOver.comp_assoc _ φ ψ (Category.id_comp g) hg hg (zero_add m) hk (by omega)]
  · refine (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp g) hg hg (zero_add m) hk (by omega)).symm.trans ?_
    rw [ha2]
    refine (DerivedArrowOver.comp_assoc a _ _ (Category.comp_id g) (Category.id_comp g') hg (add_zero m) (zero_add m') hk).trans ?_
    erw [hb2]
    exact (DerivedArrowOver.comp_assoc a b _ hg (Category.comp_id g') (by simp) hk (add_zero m') (add_zero _)).symm
theorem lo_id_of_isCartesianOfDegree (s : ClosedPair X) {m : ℤ} {L K : D Λ X} (d : DerivedArrowOver (𝟙 X) m L K) (hd : d.IsCartesianOfDegree) :
    (lo (s' := s) (s := s) (⟨fun _ h => h, fun _ h => h⟩ : s.ClosedPairMapsTo (𝟙 X) s) d).IsCartesianOfDegree := by
  obtain ⟨a, ha1, ha2⟩ := lo_spec (s' := s) (s := s) (⟨fun _ h => h, fun _ h => h⟩ : s.ClosedPairMapsTo (𝟙 X) s) d
  have hc : a.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree d (lc s L).hρ (lc s K).hρ hd ha1
  exact IsSub.lift_isCartesianOfDegree a (lc s L).hι (lc s K).hι hc ha2
theorem push0 [IsQuasiCompactSeparated X] {g : Y ⟶ X} (s : ClosedPair X) {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g 0 K' K) (hg : UniversalPushforwardBaseChange Λ g)
    (hB : Bdd K') (hφ : φ.IsPush) : (lo (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ).IsPush := by
  obtain ⟨ψ, h1, h2⟩ := lo_spec (s' := ClosedPair.pre g s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ
  have hψ := push_res hg s.cT (lc (ClosedPair.pre g s) K').hρ (lc s K).hρ hφ hB h1
  exact push_sub hg s.cT' (lc (ClosedPair.pre g s) K').hι (lc s K).hι hψ (bdd_res (lc _ K').hρ hB) h2
end LocalisedArrowComposition
open LocalisedArrowComposition in
theorem loPush (Λ : Type) [CommRing Λ] : LoPush Λ := by
  intro X Y _ _ g s m K' K φ hg hB hφ
  obtain ⟨L₀, e, he⟩ := exists_isCartesianOfDegree_shift K (-m)
  obtain ⟨d, hd, -, -⟩ := he.exists_inv m (by omega)
  obtain ⟨φ₀, hφ₀⟩ := (hd.bij g g (Category.comp_id g) 0 m (zero_add m) K').2 φ
  simp only at hφ₀
  have p0 : φ₀.IsPush := isPush_of_isPush_comp_cartesian φ₀ d hd (zero_add m) (hφ₀ ▸ hφ)
  have := lo_comp' g (Category.comp_id g) (⟨subset_rfl, subset_rfl⟩ : (ClosedPair.pre g s).ClosedPairMapsTo g s)
    (⟨fun _ h => h, fun _ h => h⟩ : s.ClosedPairMapsTo (𝟙 X) s) ⟨subset_rfl, subset_rfl⟩ φ₀ d (zero_add m)
  rw [← hφ₀, ← this]
  exact (push0 s φ₀ hg hB p0).comp (lo_id_of_isCartesianOfDegree s d hd).isPush (Category.comp_id g) (zero_add m)
theorem opFun (Λ : Type) [CommRing Λ] : OpFun Λ := opFun_of (loPush Λ)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace ProjectiveLineDegreeOneGluing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
open LocalizationCartesian LocalizationExactTriple LocalisedArrowComposition
theorem u_comp_u {Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.u g) fg 0 = DerivedArrowOver.u fg := by
  apply DerivedArrowOver.eq_of_ce_eq
  rw [DerivedArrowOver.comp_ce _ _ h (add_zero 0), DerivedArrowOver.ce_u_comp_eq f g h]
theorem localisedCohomologyPullback_pullback {s'' s' s : ClosedPair X} {g g' gg : X ⟶ X} (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s)
    (h'' : s''.ClosedPairMapsTo gg s) (n : ℤ) (c : LocallyClosedCohomology Λ s n) : localisedCohomologyPullback h n (localisedCohomologyPullback h' n c) = localisedCohomologyPullback h'' n c := by
  show (lo h (DerivedArrowOver.u g)).act ((lo h' (DerivedArrowOver.u g')).act c n) n = (lo h'' (DerivedArrowOver.u gg)).act c n
  rw [DerivedArrowOver.act_act _ _ _ hg (zero_add n) (zero_add n) (add_zero 0), lo_comp' gg hg h h' h'' _ _ (add_zero 0),
    u_comp_u g g' gg hg]
theorem le_co {E : Set X} (hE : IsClosed E) : (ClosedPair.univ X).ClosedPairMapsTo (𝟙 X) (ClosedPair.co E hE) :=
  ⟨fun _ _ => trivial, fun _ h => h.elim⟩
theorem le_cl {E : Set X} (hE : IsClosed E) : (ClosedPair.cl E hE).ClosedPairMapsTo (𝟙 X) (ClosedPair.univ X) :=
  ⟨fun _ _ => trivial, fun _ h => h.elim⟩
theorem localisedCohomologyPullback_id_eq_act {s' s : ClosedPair X} (h : s'.ClosedPairMapsTo (𝟙 X) s) (n : ℤ) (c : LocallyClosedCohomology Λ s n) :
    localisedCohomologyPullback h n c = (lo h (DerivedArrowOver.id (done Λ X))).act c n := by
  have hu : DerivedArrowOver.u (Λ := Λ) (𝟙 X) = DerivedArrowOver.id (done Λ X) := DerivedArrowOver.cst_id _
  show (lo h (DerivedArrowOver.u (𝟙 X))).act c n = _
  rw [hu]
theorem tri_data {E : Set X} (hE : IsClosed E) :
    ∃ (K₁ : D Λ X) (R : Tri K₁ (LocalisedConstant Λ (ClosedPair.univ X)) (LocalisedConstant Λ (ClosedPair.cl E hE))) (ψ : DerivedArrowOver (𝟙 X) 0 (LocalisedConstant Λ (ClosedPair.co E hE)) K₁),
      R.b = lo (le_cl hE) (DerivedArrowOver.id (done Λ X)) ∧ IsSub E R.a ∧ ψ.IsCartesianOfDegree ∧
      (lo (le_co hE) (DerivedArrowOver.id (done Λ X))).comp ψ (𝟙 X) 0 = R.a := by
  obtain ⟨K₁, R, hR⟩ := Tri.exists_fiber (lo (le_cl hE) (DerivedArrowOver.id (done Λ X)))
  have hs : IsSub E R.a := R.isSub_iff_isRes.2 (hR ▸ res_lo (le_cl hE) rfl (done Λ X))
  have A : IsSub E (lo (le_co hE) (DerivedArrowOver.id (done Λ X))) := sub_lo (le_co hE) rfl (done Λ X)
  obtain ⟨ψ, hψ, -⟩ := IsSub.lift (m := 0) (DerivedArrowOver.id (LocalisedConstant Λ (ClosedPair.univ X))) A hs hE (by simp)
  refine ⟨K₁, R, ψ, hR, hs, IsSub.lift_isCartesianOfDegree _ (by simpa using A) hs (DerivedArrowOver.id_isCartesianOfDegree _) hψ, ?_⟩
  rw [hψ, DerivedArrowOver.id_comp]
section chase
variable {g : X ⟶ X} {E : Set X} {hE : IsClosed E} {K₁ : D Λ X}
  {R : Tri K₁ (LocalisedConstant Λ (ClosedPair.univ X)) (LocalisedConstant Λ (ClosedPair.cl E hE))} {ψ : DerivedArrowOver (𝟙 X) 0 (LocalisedConstant Λ (ClosedPair.co E hE)) K₁}
theorem inj_of (hψ : ψ.IsCartesianOfDegree) (hι : (lo (le_co hE) (DerivedArrowOver.id (done Λ X))).comp ψ (𝟙 X) 0 = R.a) (n : ℤ)
    (e3 : ∀ z : LocallyClosedCohomology Λ (ClosedPair.cl E hE) (n - 1), z = 0) (y : LocallyClosedCohomology Λ (ClosedPair.co E hE) n) (hy : localisedCohomologyPullback (le_co hE) n y = 0) :
    y = 0 := by
  obtain ⟨x, hx⟩ := (bijective_act_of_isCartesianOfDegree hψ n).2 y
  subst hx
  have hx : R.a.act x n = 0 := by
    rw [← hι, ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0), ← localisedCohomologyPullback_id_eq_act]
    exact hy
  obtain ⟨z, hz⟩ := (R.hypercohomology_exact_first (n - 1) n (by omega) x).1 hx
  rw [← hz, e3 z, EtaleCohomologyTheory.act_zero]
  exact EtaleCohomologyTheory.act_zero _ _
theorem fr_co (h : (ClosedPair.co E hE).ClosedPairMapsTo g (ClosedPair.co E hE)) (hU : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.univ X)) (n : ℤ)
    (y : LocallyClosedCohomology Λ (ClosedPair.co E hE) n) : localisedCohomologyPullback (le_co hE) n (localisedCohomologyPullback h n y) = localisedCohomologyPullback hU n (localisedCohomologyPullback (le_co hE) n y) := by
  have h'' : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.co E hE) := ⟨fun _ _ => trivial, fun _ h => h.elim⟩
  rw [localisedCohomologyPullback_pullback (Category.id_comp g) _ _ h'', localisedCohomologyPullback_pullback (Category.comp_id g) _ _ h'']
theorem sq_b (hU : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.univ X)) (hC : (ClosedPair.cl E hE).ClosedPairMapsTo g (ClosedPair.cl E hE)) :
    (lo (le_cl hE) (DerivedArrowOver.id (done Λ X))).comp (lo hU (DerivedArrowOver.u g)) g 0 =
      (lo hC (DerivedArrowOver.u g)).comp (lo (le_cl hE) (DerivedArrowOver.id (done Λ X))) g 0 := by
  have h₃ : (ClosedPair.cl E hE).ClosedPairMapsTo g (ClosedPair.univ X) := ⟨fun _ _ => trivial, fun _ h => h.elim⟩
  rw [lo_comp' g (Category.id_comp g) _ _ h₃ _ _ (add_zero 0), lo_comp' g (Category.comp_id g) _ _ h₃ _ _ (add_zero 0),
    DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
theorem sq_a (h : (ClosedPair.co E hE).ClosedPairMapsTo g (ClosedPair.co E hE)) (hU : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.univ X)) :
    (lo (le_co hE) (DerivedArrowOver.id (done Λ X))).comp (lo h (DerivedArrowOver.u g)) g 0 =
      (lo hU (DerivedArrowOver.u g)).comp (lo (le_co hE) (DerivedArrowOver.id (done Λ X))) g 0 := by
  have h₄ : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.co E hE) := ⟨fun _ _ => trivial, fun _ h => h.elim⟩
  rw [lo_comp' g (Category.id_comp g) _ _ h₄ _ _ (add_zero 0), lo_comp' g (Category.comp_id g) _ _ h₄ _ _ (add_zero 0),
    DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
theorem deg1 (hg : E ⊆ g.base ⁻¹' E) (h : (ClosedPair.co E hE).ClosedPairMapsTo g (ClosedPair.co E hE)) (hU : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.univ X))
    (hC : (ClosedPair.cl E hE).ClosedPairMapsTo g (ClosedPair.cl E hE)) (hR : R.b = lo (le_cl hE) (DerivedArrowOver.id (done Λ X))) (hs : IsSub E R.a)
    (hψ : ψ.IsCartesianOfDegree) (hι : (lo (le_co hE) (DerivedArrowOver.id (done Λ X))).comp ψ (𝟙 X) 0 = R.a)
    (e2 : ∀ z : LocallyClosedCohomology Λ (ClosedPair.univ X) 1, z = 0) (f3 : ∀ z : LocallyClosedCohomology Λ (ClosedPair.cl E hE) 0, localisedCohomologyPullback hC 0 z = z)
    (y : LocallyClosedCohomology Λ (ClosedPair.co E hE) 1) : localisedCohomologyPullback h 1 y = y := by
  obtain ⟨φ₁, A⟩ := R.complete₁ R (lo hU (DerivedArrowOver.u g)) (lo hC (DerivedArrowOver.u g)) (by rw [hR]; exact sq_b hU hC)
  have A' : IsSub E (lo (le_co hE) (DerivedArrowOver.id (done Λ X))) := sub_lo (le_co hE) rfl (done Λ X)
  obtain ⟨χ, -, hχ⟩ := IsSub.lift (m := 0) (lo hU (DerivedArrowOver.u g)) A' hs hE hg
  have p1 : (lo (le_co hE) (DerivedArrowOver.id (done Λ X))).comp ((lo h (DerivedArrowOver.u g)).comp ψ g 0) g 0 =
      (lo hU (DerivedArrowOver.u g)).comp R.a g 0 := by
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp g) (Category.comp_id g) (Category.comp_id g) (add_zero 0)
      (add_zero 0) (add_zero 0), sq_a h hU, DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id g) (Category.comp_id _)
      (Category.comp_id g) (add_zero 0) (add_zero 0) (add_zero 0), hι]
  have p2 : (lo (le_co hE) (DerivedArrowOver.id (done Λ X))).comp (ψ.comp φ₁ g 0) g 0 = (lo hU (DerivedArrowOver.u g)).comp R.a g 0 := by
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp g) (Category.id_comp g) (add_zero 0)
      (add_zero 0) (add_zero 0), hι]
    exact A.a
  have e₁ : (lo h (DerivedArrowOver.u g)).comp ψ g 0 = ψ.comp φ₁ g 0 := (hχ _ p1).trans (hχ _ p2).symm
  obtain ⟨x, hx⟩ := (bijective_act_of_isCartesianOfDegree hψ 1).2 y
  subst hx
  have hx : R.a.act x 1 = 0 := by
    rw [← hι, ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add 1) (zero_add 1) (add_zero 0), ← localisedCohomologyPullback_id_eq_act]
    exact e2 _
  obtain ⟨z, hz⟩ := (R.hypercohomology_exact_first 0 1 (by norm_num) x).1 hx
  have hφx : φ₁.act x 1 = x := by
    rw [← hz, DerivedArrowOver.act_act _ _ _ (Category.comp_id g) (add_zero 1) (zero_add 1) (zero_add 1), ← A.c,
      ← DerivedArrowOver.act_act _ _ _ (Category.id_comp g) (add_zero 0) (add_zero 1) (add_zero 1)]
    exact congrArg (fun w => R.c.act w 1) (f3 z)
  show (lo h (DerivedArrowOver.u g)).act (ψ.act x 1) 1 = ψ.act x 1
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id g) (zero_add 1) (zero_add 1) (add_zero 0), e₁,
    ← DerivedArrowOver.act_act _ _ _ (Category.id_comp g) (zero_add 1) (zero_add 1) (add_zero 0), hφx]
end chase
theorem glue {g : X ⟶ X} {E : Set X} (hE : IsClosed E) (hg : E ⊆ g.base ⁻¹' E)
    (h : (ClosedPair.co E hE).ClosedPairMapsTo g (ClosedPair.co E hE)) (hU : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.univ X)) (hC : (ClosedPair.cl E hE).ClosedPairMapsTo g (ClosedPair.cl E hE))
    (e3 : ∀ n (z : LocallyClosedCohomology Λ (ClosedPair.cl E hE) n), n ≠ 0 → z = 0) (f3 : ∀ z : LocallyClosedCohomology Λ (ClosedPair.cl E hE) 0, localisedCohomologyPullback hC 0 z = z)
    (e2 : ∀ n (z : LocallyClosedCohomology Λ (ClosedPair.univ X) n), n ≠ 0 → n ≠ 2 → z = 0) (f2 : ∀ z : LocallyClosedCohomology Λ (ClosedPair.univ X) 0, localisedCohomologyPullback hU 0 z = z)
    (c : Λ) (t2 : ∀ z : LocallyClosedCohomology Λ (ClosedPair.univ X) 2, localisedCohomologyPullback hU 2 z = c • z) (n : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.co E hE) n) :
    (n = 0 ∨ n = 1 → localisedCohomologyPullback h n y = y) ∧ (n = 2 → localisedCohomologyPullback h n y = c • y) ∧ (n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 → y = 0) := by
  obtain ⟨K₁, R, ψ, hR, hs, hψ, hι⟩ := tri_data (Λ := Λ) hE
  have inj : ∀ m, m - 1 ≠ 0 → ∀ y : LocallyClosedCohomology Λ (ClosedPair.co E hE) m, localisedCohomologyPullback (le_co hE) m y = 0 → y = 0 :=
    fun m hm y hy => inj_of hψ hι m (fun z => e3 _ z hm) y hy
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · rcases hn with rfl | rfl
    · refine sub_eq_zero.1 (inj 0 (by norm_num) _ ?_)
      rw [map_sub, fr_co h hU, f2, sub_self]
    · exact deg1 hg h hU hC hR hs hψ hι (fun z => e2 1 z (by norm_num) (by norm_num)) f3 y
  · subst hn
    refine sub_eq_zero.1 (inj 2 (by norm_num) _ ?_)
    rw [map_sub, map_smul, fr_co h hU, t2, sub_self]
  · exact inj n (by omega) y (e2 n _ hn.1 hn.2.2)
end ProjectiveLineDegreeOneGluing
def ProjectiveLineFrobeniusCoef (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (Q : P1 (Sp κ)) (N : ℕ) (Fr : Q.P ⟶ Q.P), IsFrobeniusOnProjectiveLine Q N Fr → 0 < N → ∀ (E : Set Q.P) (hE : IsClosed E),
  E.Finite → (∀ x ∈ E, Fr.base x = x) → ∀ (h : (ClosedPair.co E hE).ClosedPairMapsTo Fr (ClosedPair.co E hE)) (n : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.co E hE) n),
    (n = 0 ∨ n = 1 → localisedCohomologyPullback h n y = y) ∧ (n = 2 → localisedCohomologyPullback h n y = (N : Λ) • y) ∧ (n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 → y = 0)
def ProjectiveLinePowerMapCohomology (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (Q : P1 (Sp κ)) (N : ℕ) (Fr : Q.P ⟶ Q.P), IsFrobeniusOnProjectiveLine Q N Fr → 0 < N →
  ∀ (h : (ClosedPair.univ Q.P).ClosedPairMapsTo Fr (ClosedPair.univ Q.P)) (n : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.univ Q.P) n),
    (n = 0 → localisedCohomologyPullback h n y = y) ∧ (n = 2 → localisedCohomologyPullback h n y = (N : Λ) • y) ∧ (n ≠ 0 ∧ n ≠ 2 → y = 0)
def FiniteFixedPointsCohomology (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P), Fr ≫ Q.p = Q.p → ∀ (E : Set Q.P) (hE : IsClosed E), E.Finite →
  (∀ x ∈ E, Fr.base x = x) → ∀ (h : (ClosedPair.cl E hE).ClosedPairMapsTo Fr (ClosedPair.cl E hE)) (n : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.cl E hE) n),
    (n = 0 → localisedCohomologyPullback h n y = y) ∧ (n ≠ 0 → y = 0)
theorem projectiveLineFrobenius'_of {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hC : ProjectiveLinePowerMapCohomology Λ l k) (hP : FiniteFixedPointsCohomology Λ l k) :
    ProjectiveLineFrobeniusCoef Λ l k := by
  intro κ _ _ hl Q N Fr hF hN E hE hfin hfix h n y
  have hg : E ⊆ Fr.base ⁻¹' E := fun x hx => by
    show Fr.base x ∈ E
    rw [hfix x hx]
    exact hx
  have hU : (ClosedPair.univ Q.P).ClosedPairMapsTo Fr (ClosedPair.univ Q.P) := ⟨fun _ _ => trivial, fun _ h => h.elim⟩
  have hCl : (ClosedPair.cl E hE).ClosedPairMapsTo Fr (ClosedPair.cl E hE) := ⟨hg, fun _ h => h.elim⟩
  have P := hP hl Q Fr hF.1 E hE hfin hfix hCl
  have C := hC hl Q N Fr hF hN hU
  exact ProjectiveLineDegreeOneGluing.glue hE hg h hU hCl (fun n z hn => (P n z).2 hn) (fun z => (P 0 z).1 rfl)
    (fun n z h0 h2 => (C n z).2.2 ⟨h0, h2⟩) (fun z => (C 0 z).1 rfl) _ (fun z => (C 2 z).2.1 rfl) n y
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def LoFin (Λ : Type) [CommRing Λ] : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X Y : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] {g : Y ⟶ X}
    [IsIntegralHom g] {s' : ClosedPair Y} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s),
    (∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∉ s.T' → ∃! y : Sp κ ⟶ Y, y ≫ g = x.1 ∧ y (closedPoint κ) ∈ s'.T ∧
      y (closedPoint κ) ∉ s'.T') →
    (∀ y : Sp κ ⟶ Y, y ≫ g ≫ f = 𝟙 _ → y (closedPoint κ) ∈ s'.T → y (closedPoint κ) ∉ s'.T' →
      (y ≫ g) (closedPoint κ) ∈ s.T ∧ (y ≫ g) (closedPoint κ) ∉ s.T') →
    (lo h (Λ := Λ) (DerivedArrowOver.u g)).Acyc
theorem localisedArrowFunctoriality_of {Λ : Type} [CommRing Λ] (h7 : LoFin Λ) : LocalisedArrowFunctoriality Λ :=
  ⟨LocalizationCartesian.lo_comp, LocalizationCartesian.lo_id, LocalizationCartesian.lo_lin, LocalizationCartesian.lo_isCartesianOfDegree, loPush Λ, LocalizationExactTriple.exact3, h7⟩
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def PtInt (Λ : Type) [CommRing Λ] : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X Y : SmallScheme₂} {g : Y ⟶ X} [IsIntegralHom g] {K' : D Λ Y} {L : D Λ X}
    (Φ : DerivedArrowOver g 0 K' L), Φ.IsPush → Bdd K' → ∀ x : Sp κ ⟶ X,
    ((∀ y : Sp κ ⟶ Y, y ≫ g = x → IsZero ((derivedEtalePullback Λ y).obj K')) → IsZero ((derivedEtalePullback Λ x).obj L)) ∧
    ∀ (y₀ : Sp κ ⟶ Y) (e : y₀ ≫ g = x), (∀ y : Sp κ ⟶ Y, y ≫ g = x → y ≠ y₀ → IsZero ((derivedEtalePullback Λ y).obj K')) →
      ((DerivedArrowOver.cartesianArrow y₀ K').comp Φ x 0 e).IsCartesianOfDegree
namespace LocalisedStalkCartesian
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem vanOn_localisedObject (s : ClosedPair X) (K : D Λ X) : VanOn (LocalisedObject s K) {p | p ∈ s.T → p ∈ s.T'} := fun x hx => by
  by_cases h' : x.pt ∈ s.T'
  · exact (lc s K).hι.1 x h'
  · have h'' : x.pt ∉ s.T := fun hh => h' (hx hh)
    exact cpt_isZero_of_isCartesianOfDegree ((lc s K).hι.2 x h') ((lc s K).hρ.1 x h'')
theorem isCartesianOfDegree_cart_comp_of_comp_eq {g : Y ⟶ X} {P J : D Λ Y} {J' : D Λ X} (x : GPt Y) (ι : DerivedArrowOver (𝟙 Y) 0 P J)
    (hι : ((DerivedArrowOver.cartesianArrow x.x P).comp ι x.x 0).IsCartesianOfDegree) (v : DerivedArrowOver g 0 J J') (e : Sp x.Ω ⟶ X) (he : x.x ≫ g = e)
    (hv : (((DerivedArrowOver.cartesianArrow x.x P).comp ι x.x 0).comp v e 0).IsCartesianOfDegree) : ((DerivedArrowOver.cartesianArrow x.x J).comp v e 0).IsCartesianOfDegree := by
  subst he
  obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x J).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.x P).comp ι x.x 0)
  simp only at ha
  have hac : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha ▸ hι) (DerivedArrowOver.cart_isCartesianOfDegree x.x J)
  apply res_of_comp_left hac
  rw [← DerivedArrowOver.comp_assoc a (DerivedArrowOver.cartesianArrow x.x J) v (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), ha]
  exact hv
theorem isCartesianOfDegree_comp_assoc {W : SmallScheme₂} {g : Y ⟶ X} (e : W ⟶ Y) {A : D Λ W} {B C : D Λ Y} {E : D Λ X} (α : DerivedArrowOver e 0 A B)
    (β : DerivedArrowOver (𝟙 Y) 0 B C) (γ : DerivedArrowOver g 0 C E) (H : (α.comp (β.comp γ g 0) (e ≫ g) 0).IsCartesianOfDegree) :
    ((α.comp β e 0).comp γ (e ≫ g) 0).IsCartesianOfDegree := by
  rwa [DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) rfl (add_zero 0) (zero_add 0) (zero_add 0)]
theorem mid_g {s' : ClosedPair Y} {s : ClosedPair X} {g : Y ⟶ X} (h : s'.ClosedPairMapsTo g s) (x : GPt Y) (a : x.pt ∈ s'.T) (b : x.pt ∉ s'.T')
    (c : (x.map g).pt ∈ s.T) (d : (x.map g).pt ∉ s.T') (e : Sp x.Ω ⟶ X) (he : x.x ≫ g = e) :
    ((DerivedArrowOver.cartesianArrow x.x (LocalisedObject s' (done Λ Y))).comp (lo h (Λ := Λ) (DerivedArrowOver.u g)) e 0 he).IsCartesianOfDegree := by
  subst he
  obtain ⟨w, hw1, hw2⟩ := lo_spec h (Λ := Λ) (DerivedArrowOver.u g)
  have c1 : ((DerivedArrowOver.cartesianArrow (x.x ≫ g) (lc s (done Λ X)).P).comp (lc s (done Λ X)).ρ (x.x ≫ g) 0).IsCartesianOfDegree :=
    (lc s _).hρ.2 (x.map g) c
  have hw : ((DerivedArrowOver.cartesianArrow x.x (lc s' (done Λ Y)).P).comp w (x.x ≫ g) 0).IsCartesianOfDegree := by
    rw [res_comp_iff c1, DerivedArrowOver.comp_assoc _ w _ rfl (Category.comp_id g) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0), hw1, ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id x.x) (Category.id_comp g) rfl (add_zero 0)
      (zero_add 0) (zero_add 0)]
    exact DerivedArrowOver.IsCartesianOfDegree.comp ((lc s' _).hρ.2 x a) (DerivedArrowOver.cst_isCartesianOfDegree _) _ _
  have h3 : (((DerivedArrowOver.cartesianArrow x.x (lc s' (done Λ Y)).P).comp w (x.x ≫ g) 0).comp (lc s (done Λ X)).ι (x.x ≫ g) 0).IsCartesianOfDegree :=
    (res_comp_iff ((lc s (done Λ X)).hι.2 (x.map g) d) _).1 hw
  rw [DerivedArrowOver.comp_assoc _ w _ rfl (Category.comp_id g) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    ← hw2] at h3
  exact isCartesianOfDegree_cart_comp_of_comp_eq x _ ((lc s' _).hι.2 x b) _ _ rfl (isCartesianOfDegree_comp_assoc _ _ _ _ h3)
theorem key {g : Y ⟶ X} {W : SmallScheme₂} {J' : D Λ Y} {L J : D Λ X} (y : W ⟶ Y) (x' : W ⟶ X) (e : y ≫ g = x')
    (Φ : DerivedArrowOver g 0 J' L) (β : DerivedArrowOver (𝟙 X) 0 L J) (C : ((DerivedArrowOver.cartesianArrow y J').comp Φ x' 0 e).IsCartesianOfDegree)
    (D : ((DerivedArrowOver.cartesianArrow y J').comp (Φ.comp β g 0) (x' ≫ 𝟙 X) 0 (by rw [← e]; simp)).IsCartesianOfDegree) :
    ((DerivedArrowOver.cartesianArrow x' L).comp β (x' ≫ 𝟙 X) 0).IsCartesianOfDegree := by
  subst e
  obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (y ≫ g) L).bij (𝟙 W) (y ≫ g) (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow y J').comp Φ (y ≫ g) 0)
  simp only at hγ
  have γc : γ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hγ ▸ C) (DerivedArrowOver.cart_isCartesianOfDegree _ L)
  apply res_of_comp_left γc
  rw [← DerivedArrowOver.comp_assoc γ _ β (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), hγ,
    DerivedArrowOver.comp_assoc _ Φ β rfl (Category.comp_id g) rfl (add_zero 0) (add_zero 0) (add_zero 0)]
  exact D
def geomPointOfPoint {κ : Type} [Field κ] [IsAlgClosed κ] (y : Sp κ ⟶ Y) : GPt Y := { Ω := κ, x := y }
end LocalisedStalkCartesian
open LocalisedStalkCartesian in
theorem loFin_of {Λ : Type} [CommRing Λ] (hP : PtInt Λ) : LoFin Λ := by
  intro κ _ _ X Y f _ g _ s' s h H1 H2
  obtain ⟨L, Φ, hΦ, -, -⟩ := exists_push_integral (Λ := Λ) g (LocalisedObject s' (done Λ Y))
  have bJ : Bdd (LocalisedObject s' (done Λ Y)) := LocalisedPushforwardBounded.bdd_sub (lc s' _).hι (LocalisedPushforwardBounded.bdd_res (lc s' _).hρ (bounded_single₂ _))
  obtain ⟨β, hβ⟩ := (hΦ.bij (𝟙 X) g (Category.comp_id g) 0 0 (add_zero 0) (LocalisedObject s (done Λ X))).2 (lo h (DerivedArrowOver.u g))
  simp only at hβ
  have hc : β.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_closed f β fun x hx => ?_
    by_cases hr : x (closedPoint κ) ∈ s.T ∧ x (closedPoint κ) ∉ s.T'
    · obtain ⟨y₀, ⟨e0, a0, b0⟩, u0⟩ := H1 ⟨x, hx⟩ hr.1 hr.2
      have zy : ∀ y : Sp κ ⟶ Y, y ≫ g = x → y ≠ y₀ → IsZero ((derivedEtalePullback Λ y).obj (LocalisedObject s' (done Λ Y))) :=
        fun y ey ne => vanOn_localisedObject s' _ (geomPointOfPoint y) fun ha => by_contra fun hb => ne (u0 y ⟨ey, ha, hb⟩)
      have C := (hP Φ hΦ bJ x).2 y₀ e0 zy
      have c1 : (y₀ ≫ g) (closedPoint κ) ∈ s.T := by rw [e0]; exact hr.1
      have c2 : (y₀ ≫ g) (closedPoint κ) ∉ s.T' := by rw [e0]; exact hr.2
      have D := mid_g (Λ := Λ) h (geomPointOfPoint y₀) a0 b0 c1 c2 (x ≫ 𝟙 X) (by exact e0.trans (Category.comp_id x).symm)
      rw [← hβ] at D
      exact key y₀ x e0 Φ β C D
    · have pe : (x ≫ 𝟙 X) (closedPoint κ) = x (closedPoint κ) := by rw [Category.comp_id x]
      have zJ : IsZero ((derivedEtalePullback Λ (x ≫ 𝟙 X)).obj (LocalisedObject s (done Λ X))) := vanOn_localisedObject s _ (geomPointOfPoint (x ≫ 𝟙 X)) fun ha =>
        by_contra fun hb => hr ⟨by rw [← pe]; exact ha, by rw [← pe]; exact hb⟩
      have zL : IsZero ((derivedEtalePullback Λ x).obj L) := (hP Φ hΦ bJ x).1 fun y ey => vanOn_localisedObject s' _ (geomPointOfPoint y) fun ha =>
        by_contra fun hb => hr (by
          have := H2 y (by rw [← Category.assoc, ey, hx]) ha hb
          rwa [ey] at this)
      exact res_isCartesianOfDegree_of_isZero _ zL zJ
  rw [← hβ]
  exact DerivedArrowOver.Acyc.comp hΦ.acyc hc.isPush.acyc (Category.comp_id g) (add_zero 0)
theorem localisedArrowFunctoriality_of_pt {Λ : Type} [CommRing Λ] (hP : PtInt Λ) : LocalisedArrowFunctoriality Λ := localisedArrowFunctoriality_of (loFin_of hP)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def ImgOf (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X Xb : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (fb : Xb ⟶ Sp κ) (j : X ⟶ Xb) [IsOpenImmersion j], IsProj fb → j ≫ fb = f → (l : κ) ≠ 0 →
  ∀ c : CorrespondenceWithTrace Λ f, IsProper c.c₁ → ∃ c' : CorrespondenceWithTrace Λ f, c'.Img ∧ IsProper c'.c₁ ∧ ∀ x' x, c'.Rel x' x ↔ c.Rel x' x
end MiddleDegreeVanishing
end
end
