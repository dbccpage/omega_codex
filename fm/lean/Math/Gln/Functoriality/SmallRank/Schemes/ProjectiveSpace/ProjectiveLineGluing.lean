import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.LinearFormCoefficients
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace MiddleDegreeVanishing.ProjectiveLineGluing

def cover {S : SmallScheme₂} (Q : P1 S) : Q.P.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => cond b Q.A' Q.A) (fun b => match b with | true => Q.j' | false => Q.j)
    (fun x => (Q.cov x).elim (fun ⟨y, h⟩ => ⟨false, y, h⟩) fun ⟨y, h⟩ => ⟨true, y, h⟩)
    (fun b => match b with | true => Q.op' | false => Q.op)

theorem glue {S Y : SmallScheme₂} (Q : P1 S) (f : Q.A ⟶ Y) (f' : Q.A' ⟶ Y)
    (h : ∀ (T : SmallScheme₂) (a : T ⟶ Q.A) (a' : T ⟶ Q.A'), a ≫ Q.j = a' ≫ Q.j' → a ≫ f = a' ≫ f') :
    ∃ μ : Q.P ⟶ Y, Q.j ≫ μ = f ∧ Q.j' ≫ μ = f' := by
  have hc : ∀ x y, pullback.fst ((cover Q).f x) ((cover Q).f y) ≫ (match x with | true => f' | false => f : (cover Q).X x ⟶ Y) =
      pullback.snd _ _ ≫ (match y with | true => f' | false => f : (cover Q).X y ⟶ Y) := by
    rintro (_ | _) (_ | _)
    · exact congrArg (· ≫ f) ((cancel_mono Q.j).mp pullback.condition)
    · exact h _ _ _ pullback.condition
    · exact (h _ _ _ pullback.condition.symm).symm
    · exact congrArg (· ≫ f') ((cancel_mono Q.j').mp pullback.condition)
  exact ⟨(cover Q).glueMorphisms _ hc, (cover Q).ι_glueMorphisms _ hc false, (cover Q).ι_glueMorphisms _ hc true⟩

theorem hom_ext {S Y : SmallScheme₂} (Q : P1 S) {f g : Q.P ⟶ Y} (h : Q.j ≫ f = Q.j ≫ g) (h' : Q.j' ≫ f = Q.j' ≫ g) : f = g :=
  (cover Q).hom_ext _ _ fun b => match b with | true => h' | false => h

end MiddleDegreeVanishing.ProjectiveLineGluing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory NumberField IsLocalRing Polynomial
open scoped Matrix
noncomputable section
namespace MiddleDegreeVanishing
structure SmoothAmbientOverTrait (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ) where
  X : SmallScheme₂
  f : X ⟶ Sp O
  [sm : SmoothOfRelativeDimension n f]
  [qs : IsQuasiCompactSeparated X]
  Xb : SmallScheme₂
  fb : Xb ⟶ Sp O
  proj : IsProj fb
  j : X ⟶ Xb
  [op : IsOpenImmersion j]
  jf : j ≫ fb = f
  Xe : SmallScheme₂
  g : Xe ⟶ X
  fe : Xe ⟶ Sp K
  sqe : IsPullback g fe f (specMapOfRingHom₂ (algebraMap O K))
  Xs : SmallScheme₂
  i : Xs ⟶ X
  fs : Xs ⟶ Sp (ResidueField O)
  sqs : IsPullback i fs f (specMapOfRingHom₂ (residue O))
attribute [instance] SmoothAmbientOverTrait.sm SmoothAmbientOverTrait.qs SmoothAmbientOverTrait.op
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ}
namespace SmoothAmbientOverTrait
variable (A : SmoothAmbientOverTrait O K n)
def Pts : Type := {x : Sp (ResidueField O) ⟶ A.Xs // x ≫ A.fs = 𝟙 _}
def Lifts : Type := {y : Sp O ⟶ A.X // y ≫ A.f = 𝟙 _}
variable {A}
def Pts.pt (x : A.Pts) : A.Xs := x.1 (closedPoint _)
def Pts.map (x : A.Pts) (a : A.Xs ⟶ A.Xs) (h : a ≫ A.fs = A.fs) : A.Pts := ⟨x.1 ≫ a, by rw [Category.assoc, h, x.2]⟩
def Lifts.red (y : A.Lifts) : A.Pts :=
  ⟨A.sqs.lift (specMapOfRingHom₂ (residue O) ≫ y.1) (𝟙 _) (by rw [Category.assoc, y.2]; simp), A.sqs.lift_snd _ _ _⟩
end SmoothAmbientOverTrait
structure GenericallyEtaleCorrespondence (A : SmoothAmbientOverTrait O K n) where
  C : SmallScheme₂
  c₁ : C ⟶ A.X
  c₂ : C ⟶ A.X
  ov : c₁ ≫ A.f = c₂ ≫ A.f
  [fin : IsFinite (pullback.lift c₁ c₂ ov)]
  [pr₁ : IsProper c₁]
  [pr₂ : IsProper c₂]
  Ce : SmallScheme₂
  gC : Ce ⟶ C
  d₁ : Ce ⟶ A.Xe
  d₂ : Ce ⟶ A.Xe
  sq₂ : IsPullback gC d₂ c₂ A.g
  w₁ : d₁ ≫ A.g = gC ≫ c₁
  [fin₂ : IsFinite d₂]
  [et₂ : Etale d₂]
attribute [instance] GenericallyEtaleCorrespondence.fin GenericallyEtaleCorrespondence.pr₁ GenericallyEtaleCorrespondence.pr₂ GenericallyEtaleCorrespondence.fin₂ GenericallyEtaleCorrespondence.et₂
def GenericallyEtaleCorrespondence.Rel {A : SmoothAmbientOverTrait O K n} (c : GenericallyEtaleCorrespondence A) (x' x : A.Pts) : Prop :=
  ∃ z : Sp (ResidueField O) ⟶ c.C, z ≫ c.c₁ = x'.1 ≫ A.i ∧ z ≫ c.c₂ = x.1 ≫ A.i
def IsHecke (Λ : Type) [CommRing Λ] {C X : SmallScheme₂} (d₁ d₂ : C ⟶ X) (b : ℤ) (T : Module.End Λ (EtaleHypercohomology (done Λ X) b)) : Prop :=
  ∃ (P : D Λ X) (φ : DerivedArrowOver d₂ 0 (done Λ C) P) (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P),
    IsTr φ τ ∧ T = trL hφ τ b ∘ₗ puL Λ d₁ b
def IsFrobeniusOnProjectiveLine {S : SmallScheme₂} (Q : P1 S) (N : ℕ) (Fr : Q.P ⟶ Q.P) : Prop := Fr ≫ Q.p = Q.p ∧
  (∃ a : Q.A ⟶ Q.A, a ≫ Q.j = Q.j ≫ Fr ∧ fn a Q.t = Q.t ^ N) ∧
  ∃ a : Q.A' ⟶ Q.A', a ≫ Q.j' = Q.j' ≫ Fr ∧ fn a Q.t' = Q.t' ^ N
section
variable {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E)
abbrev LocalGL4 : Type := UnitarySimilitudeShimura.GLw w 4
abbrev KLf : Subgroup (LocalGL4 w) := UnitarySimilitudeShimura.KOs w 4
abbrev VLf : Type := Fin 4 → DefiniteUnitaryGroup.Ew E w
variable {w}
def SameInv (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (δ δ' : LocalGL4 w) : Prop :=
  UnitarySimilitudeShimura.lat w 4 δ ∩ W₁ = UnitarySimilitudeShimura.lat w 4 δ' ∩ W₁ ∧ W₂.mkQ '' UnitarySimilitudeShimura.lat w 4 δ = W₂.mkQ '' UnitarySimilitudeShimura.lat w 4 δ' ∧
    Valued.v δ.val.det = Valued.v δ'.val.det
def IsFLat (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (δ δ' : LocalGL4 w) : Prop :=
  ∀ y, y ∈ UnitarySimilitudeShimura.lat w 4 δ' ↔ ∃ a ∈ UnitarySimilitudeShimura.lat w 4 δ ∩ W, ∃ b ∈ UnitarySimilitudeShimura.lat w 4 δ, ∃ c : DefiniteUnitaryGroup.Ew E w, Valued.v c < 1 ∧ y = a + c • b
end
def Reach {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0 => fun x y => x = y
  | r + 1 => fun x y => ∃ z, Reach R r x z ∧ (R z y ∨ R y z ∨ z = y)
structure Geo (A : SmoothAmbientOverTrait O K n) {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) where
  P : Type 1
  act : P → LocalGL4 w → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act p (g * h) = act (act p g) h
  pt : P → A.Lifts
  pt_K : ∀ p, ∀ a ∈ KLf w, pt (act p a) = pt p
  red_surj : ∀ x : A.Pts, ∃ p, (pt p).red = x
  T : ℕ → GenericallyEtaleCorrespondence A
  cnt : ∀ j, 1 ≤ j → j ≤ 4 → ∀ p, ∃ e : {y : Sp O ⟶ (T j).C // y ≫ (T j).c₂ = (pt p).1} ≃
    {δ : LocalGL4 w ⧸ KLf w // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j}, ∀ y, y.1 ≫ (T j).c₁ = (pt (act p (e y).1.out)).1
  Y : Set A.Xs
  B : Set A.Xs
  SS : Set A.Xs
  clY : IsClosed Y
  clB : IsClosed B
  clS : IsClosed SS
  BY : B ⊆ Y
  SubsetIntermediate : SS ⊆ B
  dimY : ∃ m, m + 1 ≤ n ∧ TrLe A.fs Y m
  dimB : ∃ m, m + 2 ≤ n ∧ TrLe A.fs B m
  W₁ : P → Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)
  W₂ : P → Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)
  W₁_act : ∀ p δ, W₁ (act p δ) = (W₁ p).comap δ.val.mulVecLin
  W₂_act : ∀ p δ, W₂ (act p δ) = (W₂ p).comap δ.val.mulVecLin
  W_ord : ∀ p, (pt p).red.pt ∉ Y → W₁ p = W₂ p ∧ Module.finrank (DefiniteUnitaryGroup.Ew E w) (W₁ p) = 2
  W_non : ∀ p, (pt p).red.pt ∈ Y → W₁ p ≤ W₂ p ∧ Module.finrank (DefiniteUnitaryGroup.Ew E w) (W₁ p) ≤ 1 ∧
    3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) (W₂ p)
  red_eq : ∀ p δ δ', (pt p).red.pt ∉ B → SameInv (W₁ p) (W₂ p) δ δ' → (pt (act p δ)).red = (pt (act p δ')).red
  fin : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x : A.Pts, x.pt ∉ B → {x' | (T j).Rel x' x}.Finite
  F : A.Xs ⟶ A.Xs
  F_over : F ≫ A.fs = A.fs
  F_rel : ∀ x : A.Pts, (T 2).Rel (x.map F F_over) x
  F_ord : ∀ p δ, (pt p).red.pt ∉ Y → IsFLat (W₁ p) 1 δ → (pt (act p δ)).red = (pt p).red.map F F_over
  S : A.Xs ≅ A.Xs
  S_over₂ : S.hom ≫ A.fs = A.fs
  S_rel : ∀ x' x : A.Pts, (T 4).Rel x' x ↔ x' = x.map S.hom S_over₂
  frobeniusSqOnSupersingular : ∀ x : A.Pts, x.pt ∈ SS → x.1 ≫ F ≫ F = x.1 ≫ S.hom
  w_B : ∀ y x' : A.Pts, (T 1).Rel y x' → x'.pt ∈ SS → y.pt ∈ B
  w_uniq : ∀ y : A.Pts, y.pt ∈ B → y.pt ∉ SS → ∃! x' : A.Pts, x'.pt ∈ SS ∧ (T 1).Rel y x'
  w_phi : ∀ y y' x' : A.Pts, (T 1).Rel y x' → x'.pt ∈ SS → y'.1 = y.1 ≫ F ≫ F ≫ S.inv → (T 1).Rel y' x'
  supersingularFinite : ∀ (r : ℕ) (x : A.Pts),
    {x' : A.Pts | x'.pt ∈ SS ∧ Reach (fun a b => ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (T j).Rel a b) r x x'}.Finite
  fibre : ∀ x' : A.Pts, x'.pt ∈ SS → (∀ y : A.Pts, (T 1).Rel y x' → y.pt ∈ SS) ∨
    ∃ (Q : P1 (Sp (ResidueField O))) (Fr : Q.P ⟶ Q.P) (G : SmallScheme₂) (a : G ⟶ A.Xs) (b : G ⟶ Q.P) (h : a ≫ A.fs = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q (UnitarySimilitudeShimura.qw w ^ 2) Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G ∧
      (∀ t : Sp (ResidueField O) ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp (ResidueField O) ⟶ G, z ≫ b = t) ∧
      (∀ y : A.Pts, (T 1).Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp (ResidueField O) ⟶ G, z ≫ a ≫ A.fs = 𝟙 _ →
        ∃ z', z' ≫ a = z ≫ a ≫ F ≫ F ≫ S.inv ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : A.Pts) (z z' : Sp (ResidueField O) ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z') ∧
      ∀ (y : A.Pts) (z : Sp (ResidueField O) ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b
def Stab {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E] [NumberField E] {ι : Type} {w : ι → AutomorphyLiftingStatement.Pl E} (G : ∀ v, Geo A (w v)) : Prop :=
  ∀ v v' j, 1 ≤ j → j ≤ 4 → ∀ x' x : A.Pts, ((G v).T j).Rel x' x →
    (x'.pt ∈ (G v').Y ↔ x.pt ∈ (G v').Y) ∧ (x'.pt ∈ (G v').B ↔ x.pt ∈ (G v').B)
section poly
variable {R : Type} [CommRing R] (q : ℕ) (t : ℕ → R)
def satakeElementarySymmetric (j : ℕ) : R := (q : R) ^ (j * (j - 1) / 2) * t j
def hev (c : R) : R := c ^ 3 + (satakeElementarySymmetric q t 1 * satakeElementarySymmetric q t 3 - satakeElementarySymmetric q t 4) * c ^ 2 +
  (satakeElementarySymmetric q t 1 * satakeElementarySymmetric q t 3 - satakeElementarySymmetric q t 4) * satakeElementarySymmetric q t 4 * c + satakeElementarySymmetric q t 4 ^ 3
def hod (c : R) : R := -(satakeElementarySymmetric q t 2 * c ^ 2) - (satakeElementarySymmetric q t 1 ^ 2 * satakeElementarySymmetric q t 4 + satakeElementarySymmetric q t 3 ^ 2 - 2 * satakeElementarySymmetric q t 2 * satakeElementarySymmetric q t 4) * c -
  satakeElementarySymmetric q t 2 * satakeElementarySymmetric q t 4 ^ 2
def eres (c : R) : R := hev q t c ^ 2 - c * hod q t c ^ 2
def genericHeckeElement₃ : R := MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres 4 q) * eres q t ((q : R) ^ 2 * t 4) * eres q t ((q : R) ^ 4 * t 4)
end poly
def GenNe : Prop := ∀ (k : Type) [Field k] (q : ℕ) (t : ℕ → k) (α : Fin 4 → k), (q : k) ≠ 0 →
  UnitarySimilitudeShimura.hpoly 4 q t = ∏ i, (X - C (α i)) → (∀ i, α i ≠ 0) → (∀ i j, α i ≠ q * α j) →
  (∀ σ : Equiv.Perm (Fin 4), α (σ 0) * α (σ 1) ≠ (q : k) ^ 2 * (α (σ 2) * α (σ 3)) ∧
    α (σ 0) * α (σ 1) ≠ (q : k) ^ 4 * (α (σ 2) * α (σ 3))) → genericHeckeElement₃ q t ≠ 0
def GenericFibreCohomologyKilled (Λ : Type) [Field Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ)
  (A : SmoothAmbientOverTrait O K n) (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] (w : ι → AutomorphyLiftingStatement.Pl E) (G : ∀ v, Geo A (w v)),
  IsUnit (l : O) → Stab G → (∀ b : ℤ, Function.Injective (puL Λ A.i b)) →
  (∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ A.Xs) [IsClosedImmersion i], Set.range i = ⋃ v, (G v).Y →
    ∀ b : ℤ, b < n → Function.Injective (puL Λ i b)) →
  ∃ N : ℕ, ∀ b : ℤ, b < n → ∀ (R : Type) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b)) (t : ι → ℕ → R),
    (∀ v, t v 0 = 1) → (∀ v j, 1 ≤ j → j ≤ 4 → IsHecke Λ ((G v).T j).d₁ ((G v).T j).d₂ b (ρ (t v j))) →
    ρ ((∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v)) ^ N) = 0
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
def RationalPointOver {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) : Type := {x : Sp κ ⟶ X // x ≫ f = 𝟙 _}
def RationalPointOver.pt {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} (x : RationalPointOver f) : X := x.1 (closedPoint κ)
def PropCrit : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  (X X' Xb C : SmallScheme₂) (f : X ⟶ Sp O) (f' : X' ⟶ Sp O) (fb : Xb ⟶ Sp O) (j : X' ⟶ Xb) [IsOpenImmersion j] [IsProper fb]
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (c : C ⟶ X) (c' : C ⟶ X') (h : c' ≫ f' = c ≫ f),
  j ≫ fb = f' → IsFinite (pullback.lift c' c h) → Flat (c ≫ f) →
  (∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ X) (z : Sp L ⟶ C) (s : O →+* T), x ≫ f = specMapOfRingHom₂ s → Function.Injective s →
    z ≫ c = specMapOfRingHom₂ (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ X'),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ specMapOfRingHom₂ (algebraMap T' L') ≫ x' = specMapOfRingHom₂ χ ≫ z ≫ c') →
  IsProper c
def EtCount : Prop :=
  (∀ (C X : SmallScheme₂) (c : C ⟶ X) [IsLocallyNoetherian X] [LocallyOfFiniteType c],
    (∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (z z' : Sp T ⟶ C), z ≫ c = z' ≫ c → z = z') → Mono c) ∧
  ∀ (C X : SmallScheme₂) (c : C ⟶ X) [IsLocallyNoetherian X] [IsReduced X] [IsFinite c] (N : ℕ),
    (∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (I : Ideal T) (z z' : Sp T ⟶ C), I * I = ⊥ → z ≫ c = z' ≫ c →
      specMapOfRingHom₂ (Ideal.Quotient.mk I) ≫ z = specMapOfRingHom₂ (Ideal.Quotient.mk I) ≫ z' → z = z') →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X), Nat.card {z : Sp Ω ⟶ C // z ≫ c = x} = N) → Etale c
def QFin : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (V U : SmallScheme₂) (f : U ⟶ Sp κ) [LocallyOfFiniteType f]
  (a : V ⟶ U) [LocallyOfFiniteType a] (S : Set U) (Z : Set V) (m : ℕ), IsClosed Z → TrLe f S m → a '' Z ⊆ S →
  (∀ x : RationalPointOver (a ≫ f), x.pt ∈ Z → {y : RationalPointOver (a ≫ f) | y.pt ∈ Z ∧ y.1 ≫ a = x.1 ≫ a}.Finite) → TrLe (a ≫ f) Z m
def TrCalc : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ],
  (∀ (V U : SmallScheme₂) (f : U ⟶ Sp κ) (a : V ⟶ U) (Z : Set V) (m : ℕ), TrLe (a ≫ f) Z m → TrLe f (a '' Z) m) ∧
  (∀ (U : SmallScheme₂) (f : U ⟶ Sp κ) (S : Set U) (m : ℕ), (∀ x ∈ S, ∃ S', x ∈ S' ∧ TrLe f S' m) → TrLe f S m) ∧
  (∀ (U A : SmallScheme₂) (f : U ⟶ Sp κ) (p : A ⟶ U) (t : Γ(A, ⊤)) (S : Set U) (m : ℕ), IsAffineLineOver p t → TrLe f S m →
    TrLe (p ≫ f) (p ⁻¹' S) (m + 1)) ∧
  ∀ (V U : SmallScheme₂) (f : U ⟶ Sp κ) [LocallyOfFiniteType f] (a : V ⟶ U) [IsProper a] (Z : Set V) (S S' : Set U),
    IsClosed Z → IsClosed S → IsClosed S' → (∀ y : RationalPointOver f, y.pt ∈ S → y.pt ∉ S' → ∃ x : RationalPointOver (a ≫ f), x.pt ∈ Z ∧ x.1 ≫ a = y.1) →
    S \ S' ⊆ a '' Z
def LenDim : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (q : ℕ) [Fact q.Prime] [CharP κ q] (n c m : ℕ) (X : SmallScheme₂)
  (f : X ⟶ Sp κ) [SmoothOfRelativeDimension n f] [IsSeparated f] [QuasiCompact f] (F : X ⟶ X) [IsFinite F] (S : X ≅ X)
  (SS : Set X) (Sg : Set (RationalPointOver f)), F ≫ f = f → S.hom ≫ f = f → IsClosed SS → m + c = n →
  (∀ x : RationalPointOver f, x.pt ∈ SS → x.1 ≫ F ≫ F = x.1 ≫ S.hom) → Dense (RationalPointOver.pt '' Sg) →
  (∀ x' ∈ Sg, ∃ (T : Type) (_ : CommRing T) (_ : Algebra κ T) (_ : Module.Finite κ T) (x : Sp T ⟶ X),
    q ^ c ≤ Module.finrank κ T ∧ Mono x ∧ x ≫ F = specMapOfRingHom₂ (algebraMap κ T) ≫ x'.1) →
  (∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra κ T] (σ : T →+* T) (x₁ x₂ : Sp T ⟶ X), (∀ a, σ a = a ^ q) →
    x₁ ≫ f = specMapOfRingHom₂ (algebraMap κ T) → x₂ ≫ f = specMapOfRingHom₂ (algebraMap κ T) → x₁ ≫ F = x₂ ≫ F → specMapOfRingHom₂ σ ≫ x₁ = specMapOfRingHom₂ σ ≫ x₂) →
  TrLe f SS m
def SecLen : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (C : SmallScheme₂) (c : C ⟶ Sp O)
  [LocallyOfFiniteType c] (N : ℕ) (y : Fin N → (Sp O ⟶ C)) (z : Sp (ResidueField O) ⟶ C), 0 < N → Function.Injective y →
  (∀ i, y i ≫ c = 𝟙 _) → (∀ i, specMapOfRingHom₂ (residue O) ≫ y i = z) →
  ∃ (T : Type) (_ : CommRing T) (_ : IsLocalRing T) (_ : Algebra (ResidueField O) T) (_ : Module.Finite (ResidueField O) T)
    (t : Sp T ⟶ C) (π : T →ₐ[ResidueField O] ResidueField O), N ≤ Module.finrank (ResidueField O) T ∧ Mono t ∧
    t ≫ c = specMapOfRingHom₂ ((algebraMap (ResidueField O) T).comp (residue O)) ∧ specMapOfRingHom₂ π.toRingHom ≫ t = z
def LocEq {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) (B : Set X) (y : RationalPointOver f) (r : ℕ) : Prop :=
  ∃ (U : X.Opens) (e : Fin r → Γ(X, U)), y.pt ∈ U ∧ ∀ x : RationalPointOver f, x.pt ∈ U → (x.pt ∈ B ↔ ∀ i, x.pt ∉ X.basicOpen (e i))
def InfFib : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (n r m : ℕ) (X C : SmallScheme₂) (f : X ⟶ Sp κ)
  [SmoothOfRelativeDimension n f] [QuasiCompact f] (c₁ c₂ : C ⟶ X) [IsProper c₁] (B SS : Set X) (y : RationalPointOver f) (ω : RationalPointOver (c₁ ≫ f)),
  c₂ ≫ f = c₁ ≫ f → IsClosed B → IsClosed SS → y.pt ∈ B → y.pt ∉ SS → LocEq f B y r → TrLe f SS m → m + r < n →
  (∀ y' : RationalPointOver f, y'.pt ∈ B → y'.pt ∉ SS → ∃ ω' : RationalPointOver (c₁ ≫ f), ω'.1 ≫ c₁ = y'.1 ∧ c₂ ω'.pt ∈ SS) →
  ω.1 ≫ c₁ = y.1 → (∀ ω' : RationalPointOver (c₁ ≫ f), ω'.1 ≫ c₁ = y.1 → c₂ ω'.pt ∈ SS → ω' = ω) →
  {ω' : RationalPointOver (c₁ ≫ f) | ω'.1 ≫ c₂ = ω.1 ≫ c₂}.Infinite
def ClosedPointsClosure : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (X : SmallScheme₂) (f : X ⟶ Sp κ) [LocallyOfFiniteType f],
  (∀ (P : Set (RationalPointOver f)), (∀ y : RationalPointOver f, y ∉ P → ∃ U : X.Opens, y.pt ∈ U ∧ ∀ x : RationalPointOver f, x.pt ∈ U → x ∉ P) →
    ∀ x : RationalPointOver f, x.pt ∈ closure (RationalPointOver.pt '' P) ↔ x ∈ P) ∧
  (∀ S S' : Set X, IsClosed S → IsClosed S' → (∀ x : RationalPointOver f, x.pt ∈ S → x.pt ∈ S') → S ⊆ S') ∧
  (∀ S : Set X, IsClosed S → Dense Sᶜ → Dense (RationalPointOver.pt '' {x : RationalPointOver f | x.pt ∉ S})) ∧
  Function.Injective (RationalPointOver.pt : RationalPointOver f → X) ∧
  ∀ (n : ℕ) [SmoothOfRelativeDimension (n + 1) f] [QuasiCompact f] (Y : Set X), IsClosed Y →
    (∀ U : Set X, IsClopen U → U.Nonempty → ¬ U ⊆ Y) → Dense Yᶜ ∧ TrLe f Y n
def IsHomogeneousCoordinate {κ : Type} [Field κ] (Q : P1 (Sp κ)) (t : Sp κ ⟶ Q.P) (v : Fin 2 → κ) : Prop :=
  (∃ a : Sp κ ⟶ Q.A, a ≫ Q.j = t ∧ v 0 ≠ 0 ∧ (Scheme.ΓSpecIso (.of κ)).hom (fn a Q.t) * v 0 = v 1) ∨
  ∃ a : Sp κ ⟶ Q.A', a ≫ Q.j' = t ∧ v 1 ≠ 0 ∧ (Scheme.ΓSpecIso (.of κ)).hom (fn a Q.t') * v 1 = v 0
def LineCurve : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (p e : ℕ) [Fact p.Prime] [CharP κ p],
  ∃ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P), IsFrobeniusOnProjectiveLine Q (p ^ e) Fr ∧
    (∀ v : Fin 2 → κ, v ≠ 0 → ∃! t : RationalPointOver Q.p, IsHomogeneousCoordinate Q t.1 v) ∧ (∀ t : RationalPointOver Q.p, ∃ v, v ≠ 0 ∧ IsHomogeneousCoordinate Q t.1 v) ∧
    (∀ (t : RationalPointOver Q.p) v v', IsHomogeneousCoordinate Q t.1 v → v' ≠ 0 → (IsHomogeneousCoordinate Q t.1 v' ↔ ∃ c : κ, v' = c • v)) ∧
    (∀ (t : RationalPointOver Q.p) v, IsHomogeneousCoordinate Q t.1 v → IsHomogeneousCoordinate Q (t.1 ≫ Fr) fun i => v i ^ p ^ e) ∧
    ∀ (X G₀ : SmallScheme₂) (f : X ⟶ Sp κ) [LocallyOfFiniteType f] [IsSeparated f] (a₀ : G₀ ⟶ X) [IsProper (a₀ ≫ f)]
      (ln : RationalPointOver (a₀ ≫ f) → Fin 2 → κ), (∀ z, ln z ≠ 0) →
      (∀ z₀ : RationalPointOver (a₀ ≫ f), ∃ (T : Type) (_ : CommRing T) (_ : Algebra κ T) (u : Sp T ⟶ G₀) (_ : IsOpenImmersion u)
        (r : ℕ) (N : Matrix (Fin r) (Fin 2) T), z₀.pt ∈ Set.range u ∧ u ≫ a₀ ≫ f = specMapOfRingHom₂ (algebraMap κ T) ∧
        ∀ (σ : T →ₐ[κ] κ) (z : RationalPointOver (a₀ ≫ f)), z.1 = specMapOfRingHom₂ σ.toRingHom ≫ u → ∀ v : Fin 2 → κ,
          (N.map σ).mulVec v = 0 ↔ ∃ c : κ, v = c • ln z) →
      (∃ (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p), IsClosedImmersion (pullback.lift a b h) ∧
        IsReduced G ∧ ∀ (y : RationalPointOver f) (t : RationalPointOver Q.p), (∃ z : Sp κ ⟶ G, z ≫ a = y.1 ∧ z ≫ b = t.1) ↔
          ∃ z : RationalPointOver (a₀ ≫ f), z.1 ≫ a₀ = y.1 ∧ IsHomogeneousCoordinate Q t.1 (ln z)) ∧
      ({t : RationalPointOver Q.p | ∃ z, IsHomogeneousCoordinate Q t.1 (ln z)}.Infinite → ∀ t : RationalPointOver Q.p, ∃ z, IsHomogeneousCoordinate Q t.1 (ln z))
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open IsLocalRing Polynomial TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace SectionLengthAlgebra

theorem invMemOfIntegral {R P : Type} [CommRing R] [CommRing P] [Algebra R P] (A : Subalgebra R P) {b c : P}
    (hb : b ∈ A) (hbc : b * c = 1) (hc : IsIntegral R c) : c ∈ A := by
  obtain ⟨p, hp, he⟩ := hc
  set n := p.natDegree
  have hs : p.eval₂ (algebraMap R P) c = c ^ n + ∑ i ∈ Finset.range n, algebraMap R P (p.coeff i) * c ^ i := by
    conv_lhs => rw [hp.as_sum]
    simp [eval₂_finsetSum, n]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
    rw [this, eval₂_one] at he
    have : c = 0 := by simpa using congrArg (· * c) he
    rw [this]; exact A.zero_mem
  have key : ∀ i ∈ Finset.range n, c ^ i * b ^ (n - 1) = b ^ (n - 1 - i) := by
    intro i hi
    have hi' : i ≤ n - 1 := by simp at hi; omega
    rw [← Nat.sub_add_cancel hi', pow_add, Nat.add_sub_cancel, mul_comm (b ^ (n-1-i)), ← mul_assoc,
      ← mul_pow, mul_comm c, hbc, one_pow, one_mul]
  have hcn : c ^ n * b ^ (n - 1) = c := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ, mul_comm (c ^ k) c, mul_assoc, ← mul_pow, mul_comm c b, hbc,
      one_pow, mul_one]
  have : c = -∑ i ∈ Finset.range n, p.coeff i • b ^ (n - 1 - i) := by
    have h2 : (c ^ n + ∑ i ∈ Finset.range n, algebraMap R P (p.coeff i) * c ^ i) * b ^ (n - 1) = 0 := by
      rw [← hs, he, zero_mul]
    rw [add_mul, hcn, Finset.sum_mul] at h2
    rw [eq_neg_iff_add_eq_zero, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, key i hi, Algebra.smul_def]
  rw [this]
  exact A.neg_mem (A.sum_mem fun i _ => A.smul_mem (A.pow_mem hb _) _)

theorem rangeLocal {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B] {N : ℕ} (h0 : 0 < N)
    (φ : Fin N → (B →ₐ[O] O)) (hres : ∀ i y, residue O (φ i y) = residue O (φ ⟨0, h0⟩ y)) :
    IsLocalRing (AlgHom.pi φ).range := by
  set B' := (AlgHom.pi φ).range
  have : Nonempty (Fin N) := ⟨⟨0, h0⟩⟩
  have : Algebra.IsIntegral O (Fin N → O) := Algebra.IsIntegral.of_finite O _
  have hu : ∀ x : B', residue O ((x : Fin N → O) ⟨0, h0⟩) ≠ 0 → IsUnit x := by
    rintro ⟨x, y, rfl⟩ hx
    have hi : ∀ i, IsUnit (φ i y) := fun i => by
      rw [← residue_ne_zero_iff_isUnit, hres]; simpa using hx
    set u : Fin N → O := fun i => ((hi i).unit⁻¹ : Oˣ)
    have hxu : (AlgHom.pi φ y) * u = 1 := by
      funext i; simp [u]
    have hm : u ∈ B' := invMemOfIntegral B' ⟨y, rfl⟩ hxu (Algebra.IsIntegral.isIntegral u)
    exact IsUnit.of_mul_eq_one (⟨u, hm⟩ : B') (Subtype.ext hxu)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : residue O ((a : Fin N → O) ⟨0, h0⟩) = 0
  · right; apply hu; simp [h]
  · left; exact hu a h

theorem secLenAlg (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (B : Type) [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] {N : ℕ} (h0 : 0 < N) (φ : Fin N → (B →ₐ[O] O)) (hinj : Function.Injective φ)
    (hres : ∀ i y, residue O (φ i y) = residue O (φ ⟨0, h0⟩ y)) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsLocalRing T) (_ : Algebra (ResidueField O) T)
      (_ : Module.Finite (ResidueField O) T) (ψ : B →+* T) (π : T →ₐ[ResidueField O] ResidueField O),
      Function.Surjective ψ ∧ ψ.comp (algebraMap O B) = (algebraMap (ResidueField O) T).comp (residue O) ∧
      π.toRingHom.comp ψ = (residue O).comp (φ ⟨0, h0⟩ : B →+* O) ∧ N ≤ Module.finrank (ResidueField O) T := by
  set k := ResidueField O
  set B' := (AlgHom.pi φ).range
  have : Algebra.IsIntegral O (Fin N → O) := Algebra.IsIntegral.of_finite O _
  have : Algebra.FiniteType O B' := Algebra.FiniteType.of_surjective _ (AlgHom.pi φ).rangeRestrict_surjective
  have : Algebra.IsIntegral O B' := ⟨fun x => (isIntegral_algHom_iff B'.val Subtype.val_injective).1
    (Algebra.IsIntegral.isIntegral (x : Fin N → O))⟩
  have : Module.Finite O B' := Algebra.IsIntegral.finite
  have : IsLocalRing B' := rangeLocal h0 φ hres
  let i0 : Fin N := ⟨0, h0⟩
  let g : B' →ₐ[O] k := (Algebra.ofId O k).comp ((Pi.evalAlgHom O (fun _ => O) i0).comp B'.val)
  let pr : k ⊗[O] B' →ₐ[k] k := Algebra.TensorProduct.lift (Algebra.ofId k k) g fun _ _ => Commute.all _ _
  let incl : B' →ₐ[O] k ⊗[O] B' := Algebra.TensorProduct.includeRight
  have hincl : Function.Surjective incl := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul r b =>
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      refine ⟨a • b, ?_⟩
      simp only [incl, Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_smul]
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]; rfl
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
  have : Nontrivial (k ⊗[O] B') := pr.toRingHom.domain_nontrivial
  have : IsLocalRing (k ⊗[O] B') := IsLocalRing.of_surjective' incl.toRingHom hincl
  refine ⟨k ⊗[O] B', inferInstance, inferInstance, inferInstance, inferInstance,
    incl.toRingHom.comp (AlgHom.pi φ).rangeRestrict.toRingHom, pr, hincl.comp (AlgHom.pi φ).rangeRestrict_surjective,
    ?_, ?_, ?_⟩
  · ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact (incl.commutes a).trans (IsScalarTower.algebraMap_apply O k _ a)
  · ext y
    simp [pr, g, incl, i0]; rfl
  · set d := Module.finrank k (k ⊗[O] B')
    have : Module.Free k (k ⊗[O] B') := Module.Free.of_divisionRing k _
    let bs := Module.finBasis k (k ⊗[O] B')
    choose v hv using fun j => hincl (bs j)
    have hspan : Submodule.span O (Set.range v) = ⊤ :=
      IsLocalRing.span_eq_top_of_tmul_eq_basis v bs fun j => hv j
    let K := FractionRing O
    let χ : Fin N → (B' →* K) := fun i =>
      { toFun := fun x => algebraMap O K ((x : Fin N → O) i), map_one' := by simp, map_mul' := by simp }
    have hχ : Function.Injective χ := by
      intro i j h
      apply hinj; ext y
      have := DFunLike.congr_fun h ⟨AlgHom.pi φ y, y, rfl⟩
      exact IsFractionRing.injective O K (by simpa [χ] using this)
    have hli := (linearIndependent_monoidHom B' K).comp χ hχ
    let Ψ := (Matrix.of fun (j : Fin d) (i : Fin N) => χ i (v j)).mulVecLin
    have hΨ : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      let l : B' →ₗ[O] K :=
        { toFun := fun x => ∑ i, w i * χ i x
          map_add' := fun x y => by simp [χ, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a x => by simp [χ, Algebra.smul_def, Finset.mul_sum, mul_left_comm] }
      have hl : Submodule.span O (Set.range v) ≤ LinearMap.ker l := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        have := congr_fun hw j
        simp only [Ψ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simpa [l, mul_comm] using this
      rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hl
      exact funext (Fintype.linearIndependent_iff.1 hli w (funext fun x => by
        simpa [l] using LinearMap.congr_fun hl x))
    simpa using LinearMap.finrank_le_finrank_of_injective hΨ

end SectionLengthAlgebra

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory

theorem secLen : SecLen := by
  intro O _ _ _ C c _ N y z h0 hy hyc hyz
  have : IsLocalHom (CommRingCat.ofHom (residue O)).hom := inferInstanceAs (IsLocalHom (residue O))
  have hclo : ∀ i, y i (closedPoint (CommRingCat.of O)) = z (closedPoint (CommRingCat.of (ResidueField O))) :=
    fun i => by rw [← hyz i]; exact congrArg (y i) (Spec_closedPoint (f := CommRingCat.ofHom (residue O))).symm
  obtain ⟨U, hU, hpU⟩ : ∃ U : C.Opens, IsAffineOpen U ∧ z (closedPoint (CommRingCat.of (ResidueField O))) ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ
      (z (closedPoint (CommRingCat.of (ResidueField O))))) isOpen_univ
    exact ⟨U, hU, hpU⟩
  have hrange : ∀ i, Set.range (y i) ⊆ Set.range hU.fromSpec := by
    rintro i _ ⟨p, rfl⟩
    rw [hU.range_fromSpec]
    exact ((specializes_closedPoint p).map (y i).continuous).mem_open U.2 (hclo i ▸ hpU)
  let y' := fun i => IsOpenImmersion.lift hU.fromSpec (y i) (hrange i)
  let φr := fun i => Spec.preimage (y' i)
  let θ := Spec.preimage (hU.fromSpec ≫ c)
  letI : Algebra O Γ(C, U) := θ.hom.toAlgebra
  have : Algebra.FiniteType O Γ(C, U) := by
    have : LocallyOfFiniteType (Spec.map θ) := by rw [Spec.map_preimage]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have hsec : ∀ i, θ ≫ φr i = 𝟙 _ := fun i => Spec.map_injective (by
    simp [φr, θ, y', hyc i])
  let φ : Fin N → (Γ(C, U) →ₐ[O] O) := fun i =>
    { (φr i).hom with commutes' := fun a => (congrArg (fun f => CommRingCat.Hom.hom f a) (hsec i) :) }
  have hinj : Function.Injective φ := by
    intro i j h
    have h1 : φr i = φr j := CommRingCat.hom_ext (RingHom.ext fun b => DFunLike.congr_fun h b)
    have h2 : y' i = y' j := by rw [← Spec.map_preimage (y' i), ← Spec.map_preimage (y' j)]; exact congrArg _ h1
    apply hy
    rw [← IsOpenImmersion.lift_fac hU.fromSpec (y i) (hrange i), ← IsOpenImmersion.lift_fac hU.fromSpec (y j) (hrange j)]
    exact congrArg (· ≫ hU.fromSpec) h2
  have hres : ∀ i b, residue O (φ i b) = residue O (φ ⟨0, h0⟩ b) := by
    have h1 : ∀ i, specMapOfRingHom₂ (residue O) ≫ y' i = specMapOfRingHom₂ (residue O) ≫ y' ⟨0, h0⟩ := fun i => by
      rw [← cancel_mono hU.fromSpec]
      simp [y', hyz]
    intro i b
    have h2 : φr i ≫ CommRingCat.ofHom (residue O) = φr ⟨0, h0⟩ ≫ CommRingCat.ofHom (residue O) :=
      Spec.map_injective (by simp only [φr, Spec.map_comp, Spec.map_preimage]; exact h1 i)
    exact congrArg (fun f => CommRingCat.Hom.hom f b) h2
  obtain ⟨T, _, _, _, _, ψ, π, hsurj, halg, hπ, hN⟩ := SectionLengthAlgebra.secLenAlg O Γ(C, U) h0 φ hinj hres
  have : IsClosedImmersion (specMapOfRingHom₂ ψ) := IsClosedImmersion.spec_of_surjective _ hsurj
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, specMapOfRingHom₂ ψ ≫ hU.fromSpec, π, hN, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← Spec.map_preimage (hU.fromSpec ≫ c)]
    change Spec.map _ ≫ Spec.map θ = _
    rw [← Spec.map_comp]
    congr 1; ext a
    exact RingHom.congr_fun halg a
  · have key : specMapOfRingHom₂ π.toRingHom ≫ specMapOfRingHom₂ ψ = specMapOfRingHom₂ (residue O) ≫ y' ⟨0, h0⟩ := by
      rw [show y' ⟨0, h0⟩ = Spec.map (φr ⟨0, h0⟩) from (Spec.map_preimage _).symm]
      simp only [specMapOfRingHom₂, ← Spec.map_comp]
      congr 1; ext a; exact RingHom.congr_fun hπ a
    rw [← Category.assoc, key, Category.assoc, IsOpenImmersion.lift_fac, hyz]

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace FrobeniusFibreLength

theorem frobeniusLength {L T : Type} [Field L] [CommRing T] [IsLocalRing T] [Algebra L T] [Module.Finite L T]
    {q e : ℕ} (g : Fin e → T) (hg : maximalIdeal T = Ideal.span (Set.range g)) (hq : ∀ i, g i ^ q = 0)
    (hres : ∀ t : T, ∃ l : L, t - algebraMap L T l ∈ maximalIdeal T) : Module.finrank L T ≤ q ^ e := by
  set C := Algebra.adjoin L (Set.range g)
  let gC : Fin e → C := fun i => ⟨g i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have : Module.Finite C T := Module.Finite.of_restrictScalars_finite L C T
  have hI : Ideal.span (Set.range gC) ≤ Ideal.jacobson ⊥ := by
    refine le_trans ?_ (Ideal.radical_le_jacobson (I := ⊥))
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact ⟨q, Subtype.ext (by simpa [gC] using hq i)⟩
  have hN : (⊤ : Submodule C T) ≤ Submodule.span C {1} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hI fun t _ => ?_
    obtain ⟨l, hl⟩ := hres t
    rw [hg] at hl
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hl
    have h1 : algebraMap L T l ∈ Submodule.span C {(1 : T)} :=
      Submodule.mem_span_singleton.2 ⟨algebraMap L C l, by simp [Algebra.smul_def]⟩
    have h2 : t - algebraMap L T l ∈ Ideal.span (Set.range gC) • (⊤ : Submodule C T) := by
      rw [← hc]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [mul_comm]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self i)) trivial
    have := Submodule.add_mem_sup h1 h2
    simpa using this
  let mono : (Fin e → Fin q) → T := fun a => ∏ i, g i ^ (a i : ℕ)
  have hC : Subalgebra.toSubmodule C ≤ Submodule.span L (Set.range mono) := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    obtain ⟨a, rfl⟩ := (Submonoid.mem_closure_range_iff_of_fintype).1 hx
    by_cases h : ∀ i, a i < q
    · exact Submodule.subset_span ⟨fun i => ⟨a i, h i⟩, rfl⟩
    · simp only [not_forall, not_lt] at h
      obtain ⟨i, hi⟩ := h
      have : g i ^ a i = 0 := by rw [← Nat.sub_add_cancel hi, pow_add, hq, mul_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) this]
      exact Submodule.zero_mem _
  have htop : Submodule.span L (Set.range mono) = ⊤ := by
    rw [eq_top_iff]; intro t _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hN (Submodule.mem_top : t ∈ (⊤ : Submodule C T)))
    apply hC
    rw [← hc]; simp [Algebra.smul_def]
  calc Module.finrank L T = Module.finrank L (Submodule.span L (Set.range mono)) := by rw [htop, finrank_top]
    _ ≤ Fintype.card (Fin e → Fin q) := finrank_range_le_card mono
    _ = q ^ e := by simp

section Core
open TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Algebra R S] [Module.Finite R S]
  [Algebra S A] [IsLocalRing A] (Q : Ideal S) [Q.IsPrime] [IsLocalization.AtPrime A Q]
  [Algebra R B] [IsLocalRing B] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime B p]
  (φ : B →+* A) [IsLocalHom φ]

include p in
theorem fibreFraction (t : ResidueField B ⊗[R] S) :
    ∃ w : R, w ∉ p ∧ ∃ s : S, algebraMap R (ResidueField B ⊗[R] S) w * t = 1 ⊗ₜ s := by
  have hsm : ∀ (w : R) (s : S), algebraMap R (ResidueField B ⊗[R] S) w * (1 ⊗ₜ s) = 1 ⊗ₜ (w • s) := fun w s => by
    rw [← Algebra.smul_def, TensorProduct.tmul_smul]
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, fun h => (‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one p).2 h)), 0, by simp⟩
  | tmul k s0 =>
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective k
    obtain ⟨⟨r, w⟩, hw⟩ := IsLocalization.surj p.primeCompl b
    refine ⟨w, w.2, r • s0, ?_⟩
    rw [← Algebra.smul_def, TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    have h1 : (w : R) • residue B b = residue B (b * algebraMap R B w) := by
      rw [Algebra.smul_def, map_mul, mul_comm]; rfl
    rw [h1, hw, Algebra.smul_def, mul_one]; rfl
  | add x y hx hy =>
    obtain ⟨w1, h1, s1, e1⟩ := hx
    obtain ⟨w2, h2, s2, e2⟩ := hy
    refine ⟨w1 * w2, fun h => (‹p.IsPrime›.mem_or_mem h).elim h1 h2, w2 • s1 + w1 • s2, ?_⟩
    rw [TensorProduct.tmul_add, ← hsm, ← hsm, ← e1, ← e2, map_mul]
    ring

include Q p in
theorem coreLen {q c e : ℕ} (hq : 1 < q) (hQ : Q.comap (algebraMap R S) = p)
    (hφ : ∀ r, φ (algebraMap R B r) = algebraMap S A (algebraMap R S r))
    (hun : ∀ Q' : Ideal S, Q'.IsPrime → Q'.comap (algebraMap R S) = p → Q' = Q)
    (hsur : Function.Surjective (ResidueField.map φ))
    (hfr : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (ψ₁ ψ₂ : A →+* T),
      ψ₁.comp φ = ψ₂.comp φ → ∀ a, ψ₁ a ^ q = ψ₂ a ^ q)
    (hlen : q ^ c ≤ Module.finrank (ResidueField B) (ResidueField B ⊗[R] S))
    (a : Fin e → A) (ha : maximalIdeal A = Ideal.span (Set.range a)) : c ≤ e := by
  set K0 := ResidueField B
  set T := K0 ⊗[R] S
  have hpos : 0 < Module.finrank K0 T := lt_of_lt_of_le (by positivity) hlen
  have : Nontrivial T := Module.nontrivial_of_finrank_pos hpos
  let gS : S →+* T := (Algebra.TensorProduct.includeRight : S →ₐ[R] T).toRingHom
  let β : K0 →+* T := algebraMap K0 T
  have hgθ : ∀ r, gS (algebraMap R S r) = algebraMap R T r := fun r =>
    (Algebra.TensorProduct.includeRight : S →ₐ[R] T).commutes r
  have hβ : ∀ r, β (residue B (algebraMap R B r)) = algebraMap R T r := fun r =>
    (IsScalarTower.algebraMap_apply R K0 T r).symm
  have hmem : ∀ r, residue B (algebraMap R B r) = 0 ↔ r ∈ p := fun r => by
    rw [residue_eq_zero_iff]; exact IsLocalization.AtPrime.to_map_mem_maximal_iff B p r
  have hP : ∀ P : Ideal T, P.IsPrime → P.comap gS = Q := fun P hP => by
    refine hun _ (Ideal.comap_isPrime _ _) ?_
    ext r
    rw [Ideal.mem_comap, Ideal.mem_comap, hgθ, ← hβ, ← hmem]
    constructor
    · intro h
      by_contra h0
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_iff_ne_zero.2 h0).map β))
    · intro h; rw [h, map_zero]; exact P.zero_mem
  have hU : ∀ y : Q.primeCompl, IsUnit (gS y) := fun y => by
    by_contra h
    obtain ⟨P, hPm, hy⟩ := exists_max_ideal_of_mem_nonunits h
    have : (y : S) ∈ P.comap gS := hy
    rw [hP P hPm.isPrime] at this
    exact y.2 this
  let ψ : A →+* T := IsLocalization.lift (M := Q.primeCompl) hU
  have hψ : ∀ s, ψ (algebraMap S A s) = gS s := fun s => IsLocalization.lift_eq hU s
  have hC1 : ψ.comp φ = β.comp (residue B) := by
    refine IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun r => ?_)
    simp only [RingHom.comp_apply]
    rw [hφ, hψ, hgθ, hβ]
  have hsurj : Function.Surjective ψ := by
    intro t
    obtain ⟨w, hw, s, e1⟩ := fibreFraction p t
    have hwQ : algebraMap R S w ∉ Q := fun h => hw (hQ ▸ Ideal.mem_comap.2 h)
    obtain ⟨v', hv'⟩ := (IsLocalization.map_units A (⟨_, hwQ⟩ : Q.primeCompl)).exists_right_inv
    refine ⟨v' * algebraMap S A s, ?_⟩
    have h2 : ψ (algebraMap S A (algebraMap R S w)) = algebraMap R T w := by rw [hψ, hgθ]
    have h3 : ψ (algebraMap S A s) = algebraMap R T w * t := by rw [hψ, e1]; rfl
    have h4 := congrArg ψ hv'
    simp only at h4
    rw [map_mul, map_one, h2] at h4
    rw [map_mul, h3, ← mul_assoc, mul_comm (ψ v'), h4, one_mul]
  have : IsLocalRing T := IsLocalRing.of_surjective' ψ hsurj
  have : IsNoetherianRing T := IsNoetherianRing.of_finite K0 T
  have hmap : Ideal.map ψ (maximalIdeal A) = maximalIdeal T := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective ψ hsurj (maximalIdeal.isMaximal A) with h | h
    · exfalso
      have h1 : (1 : T) ∈ Ideal.map ψ (maximalIdeal A) := h ▸ Submodule.mem_top
      obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 h1
      have hu : IsUnit (1 - x) := by
        by_contra h2
        have h3 : 1 - x ∈ maximalIdeal A := h2
        exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h3 hx))
      have := hu.map ψ
      rw [map_sub, map_one, hx1, sub_self] at this
      exact not_isUnit_zero this
    · exact IsLocalRing.eq_maximalIdeal h
  have hf : Function.Injective (ResidueField.map φ) := (ResidueField.map φ).injective
  let ι := (RingEquiv.ofBijective _ ⟨hf, hsur⟩).symm
  let u : A →+* T := β.comp ((ι : ResidueField A →+* K0).comp (residue A))
  have hι : ∀ b, ι (residue A (φ b)) = residue B b := fun b => by
    rw [RingEquiv.symm_apply_eq]; exact (ResidueField.map_residue φ b).symm
  have hu : ψ.comp φ = u.comp φ := by
    rw [hC1]; ext b; simp [u, hι]
  have hz : ∀ i, ψ (a i) ^ q = 0 := fun i => by
    rw [hfr T ψ u hu]
    have h1 : a i ∈ maximalIdeal A := ha ▸ Ideal.subset_span (Set.mem_range_self i)
    have h2 : residue A (a i) = 0 := (residue_eq_zero_iff _).2 h1
    have h3 : u (a i) = 0 := by simp [u, h2]
    rw [h3]; exact zero_pow (by omega)
  have hg : maximalIdeal T = Ideal.span (Set.range (ψ ∘ a)) := by
    rw [← hmap, ha, Ideal.map_span, Set.range_comp]
  have hres : ∀ t : T, ∃ l : K0, t - algebraMap K0 T l ∈ maximalIdeal T := fun t => by
    obtain ⟨a0, rfl⟩ := hsurj t
    obtain ⟨l, hl⟩ := hsur (residue A a0)
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective l
    refine ⟨residue B b, ?_⟩
    have h1 : algebraMap K0 T (residue B b) = ψ (φ b) := (RingHom.congr_fun hC1 b).symm
    rw [h1, ← map_sub, ← hmap]
    refine Ideal.mem_map_of_mem _ ((residue_eq_zero_iff _).1 ?_)
    rw [map_sub, ← hl, ResidueField.map_residue, sub_self]
  have := frobeniusLength (L := K0) (ψ ∘ a) hg hz hres
  exact (Nat.pow_le_pow_iff_right hq).1 (hlen.trans this)

end Core

end FrobeniusFibreLength
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open IsLocalRing TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.FlatOfFibreCount

theorem unram {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] [Module.Finite A B]
    (H : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra A T] (I : Ideal T) (u v : B →ₐ[A] T),
      I * I = ⊥ → (∀ b, u b - v b ∈ I) → u = v) : Algebra.FormallyUnramified A B := by
  let J : Ideal (B ⊗[A] B) := KaehlerDifferential.ideal A B
  haveI : IsNoetherianRing (B ⊗[A] B) := IsNoetherianRing.of_finite A _
  let D := (B ⊗[A] B) ⧸ (J ^ 2)
  have hJ : ∀ b : B, (b ⊗ₜ[A] 1 - 1 ⊗ₜ[A] b : B ⊗[A] B) ∈ J := by
    intro b
    show _ ∈ RingHom.ker _
    simp [RingHom.mem_ker, Algebra.TensorProduct.lmul'_apply_tmul]
  have key : ∀ b : B, (1 ⊗ₜ[A] b - b ⊗ₜ[A] 1 : B ⊗[A] B) ∈ J ^ 2 := by
    intro b
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    by_contra hne
    let e : D := Ideal.Quotient.mk (J ^ 2) (1 ⊗ₜ[A] b - b ⊗ₜ[A] 1)
    let An : Ideal D := LinearMap.ker (LinearMap.toSpanSingleton D D e)
    have hAn : An ≠ ⊤ := fun h => hne (by
      have : (1 : D) ∈ An := h ▸ Submodule.mem_top
      have h2 : (1 : D) • e = 0 := this
      rwa [one_smul] at h2)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal An hAn
    let T := Localization.AtPrime m
    haveI : IsNoetherianRing D := inferInstance
    haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing m.primeCompl T inferInstance
    let q : (B ⊗[A] B) →ₐ[A] T := (IsScalarTower.toAlgHom A D T).comp (Ideal.Quotient.mkₐ A (J ^ 2))
    let u : B →ₐ[A] T := q.comp Algebra.TensorProduct.includeLeft
    let v : B →ₐ[A] T := q.comp Algebra.TensorProduct.includeRight
    have hq2 : J ^ 2 ≤ RingHom.ker q.toRingHom := by
      intro x hx
      have : Ideal.Quotient.mk (J ^ 2) x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
      show algebraMap D T (Ideal.Quotient.mk (J ^ 2) x) = 0
      rw [this, map_zero]
    have huv := H T (J.map q.toRingHom) u v
      (by rw [← Ideal.map_mul, ← pow_two]; exact (Ideal.map_eq_bot_iff_le_ker _).2 hq2)
      (fun b' => by
        have : u b' - v b' = q.toRingHom (b' ⊗ₜ[A] 1 - 1 ⊗ₜ[A] b') := by simp [u, v]
        rw [this]
        exact Ideal.mem_map_of_mem _ (hJ b'))
    have h0 : algebraMap D T e = 0 := by
      have : algebraMap D T e = v b - u b := by
        show q (1 ⊗ₜ[A] b - b ⊗ₜ[A] 1) = _
        simp [u, v]
      rw [this, huv, sub_self]
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl T e).1 h0
    exact s.2 (hle (by simpa [An, LinearMap.mem_ker] using hs))
  have h0 : ∀ b : B, KaehlerDifferential.D A B b = 0 := fun b =>
    (KaehlerDifferential.D_apply A B b).trans ((Ideal.toCotangent_eq_zero _ _).2 (key b))
  have htop : (⊤ : Submodule B (Ω[B⁄A])) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨b, rfl⟩
    exact h0 b
  exact ⟨(Submodule.subsingleton_iff B).1 (subsingleton_of_bot_eq_top htop.symm)⟩

theorem free_local {R M : Type} [CommRing R] [IsLocalRing R] [_root_.IsReduced R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (N : ℕ) (H : ∀ (K : Type) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] M) = N) :
    Module.Free R M := by
  let k := ResidueField R
  let b : Module.Basis (Fin N) k (k ⊗[R] M) := Module.finBasisOfFinrankEq k _ (H k)
  have hsur := TensorProduct.mk_surjective R M k IsLocalRing.residue_surjective
  let v : Fin N → M := fun i => (hsur (b i)).choose
  have hv : ∀ i, (1 : k) ⊗ₜ[R] v i = b i := fun i => (hsur (b i)).choose_spec
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  let φ : (Fin N → R) →ₗ[R] M := Fintype.linearCombination R v
  have hs : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    funext i
    have hn : a i ∈ nilradical R := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro q hq
      haveI : q.IsPrime := hq
      let K := q.ResidueField
      let w : Fin N → K ⊗[R] M := fun l => (1 : K) ⊗ₜ[R] v l
      have hw : ⊤ ≤ Submodule.span K (Set.range w) := by
        have := Submodule.baseChange_span K (Set.range v) (R := R)
        rw [hspan, Submodule.baseChange_top] at this
        rw [this, ← Set.range_comp]
        rfl
      have hli : LinearIndependent K w :=
        linearIndependent_of_top_le_span_of_card_eq_finrank hw (by simp [H K])
      have hz : ∑ l, (algebraMap R K (a l)) • w l = 0 := by
        have e : (1 : K) ⊗ₜ[R] (φ a) = 0 := by rw [ha, TensorProduct.tmul_zero]
        rw [Fintype.linearCombination_apply, TensorProduct.tmul_sum] at e
        refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) e
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      have := Fintype.linearIndependent_iff.1 hli _ hz i
      rwa [Ideal.algebraMap_residueField_eq_zero] at this
    exact (mem_nilradical.1 hn).eq_zero
  exact Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨hi, hs⟩)

theorem finrank_card {A B Ω : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    [Algebra.FormallyUnramified A B] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] :
    Module.finrank Ω (Ω ⊗[A] B) = Nat.card (B →ₐ[A] Ω) := by
  haveI : Algebra.FormallyEtale Ω (Ω ⊗[A] B) := Algebra.FormallyEtale.iff_formallyUnramified_of_field.2 inferInstance
  haveI : IsArtinianRing (Ω ⊗[A] B) := isArtinian_of_tower Ω inferInstance
  have hf : Finite (PrimeSpectrum (Ω ⊗[A] B)) := inferInstance
  have := Fintype.ofFinite (PrimeSpectrum (Ω ⊗[A] B))
  rw [(Algebra.FormallyEtale.equivPiOfIsSepClosed Ω (Ω ⊗[A] B)).toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_congr (AlgHom.liftEquiv A Ω B Ω),
    Nat.card_congr (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω (Ω ⊗[A] B)), Nat.card_eq_fintype_card]

theorem finrank_all {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    [Algebra.FormallyUnramified A B] (N : ℕ)
    (H : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω], Nat.card (B →ₐ[A] Ω) = N)
    (K : Type) [Field K] [Algebra A K] : Module.finrank K (K ⊗[A] B) = N := by
  let Ω := AlgebraicClosure K
  rw [← H Ω, ← finrank_card (Ω := Ω), ← (AlgebraTensorModule.cancelBaseChange A K Ω Ω B).finrank_eq]
  exact Module.finrank_baseChange.symm

theorem flat_of_count {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [_root_.IsReduced A] [Module.Finite A B]
    [Algebra.FormallyUnramified A B] (N : ℕ)
    (H : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω], Nat.card (B →ₐ[A] Ω) = N) : Module.Flat A B := by
  refine Module.flat_of_isLocalized_maximal A B (fun P _ => Localization.AtPrime P ⊗[A] B)
    (fun P _ => TensorProduct.mk A (Localization.AtPrime P) B 1) fun P _ => ?_
  let R := Localization.AtPrime P
  haveI : _root_.IsReduced R := isReduced_localizationPreserves P.primeCompl R inferInstance
  haveI : Module.Free R (R ⊗[A] B) := free_local N fun K _ _ => by
    letI : Algebra A K := ((algebraMap R K).comp (algebraMap A R)).toAlgebra
    haveI : IsScalarTower A R K := .of_algebraMap_eq' rfl
    rw [(AlgebraTensorModule.cancelBaseChange A R K K B).finrank_eq]
    exact finrank_all N H K
  exact Module.Flat.trans A R (R ⊗[A] B)

end MiddleDegreeVanishing.HeckeCorrespondence.FlatOfFibreCount
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.LocalMonoCriterion

theorem eq_zero_of_loc {A : Type} [CommRing A] (x : A)
    (h : ∀ (q : Ideal A) [q.IsPrime], algebraMap A (Localization.AtPrime q) x = 0) : x = 0 := by
  by_contra hne
  let An : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A A x)
  have hAn : An ≠ ⊤ := fun h => hne (by
    have h1 : (1 : A) ∈ An := h ▸ Submodule.mem_top
    have h2 : (1 : A) • x = 0 := h1
    rwa [one_smul] at h2)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal An hAn
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) x).1 (h m)
  exact s.2 (hle hs)

theorem mono_test {C X : SmallScheme₂} (c : C ⟶ X) [IsLocallyNoetherian X] [LocallyOfFiniteType c]
    (H : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (z z' : Sp T ⟶ C), z ≫ c = z' ≫ c → z = z') :
    Mono c := by
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : IsLocallyNoetherian (pullback c c) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst c c)
  have hst : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (w : Sp T ⟶ pullback c c),
      w ≫ pullback.fst c c = w ≫ pullback.snd c c := fun T _ _ _ w =>
    H T _ _ (by rw [Category.assoc, Category.assoc, pullback.condition])
  have hEq : pullback.fst c c = pullback.snd c c := by
    refine Scheme.hom_ext_of_forall _ _ fun p => ?_
    have hp : pullback.fst c c p = pullback.snd c c p := by
      obtain ⟨_, ⟨U0, hU0, rfl⟩, hpU0, -⟩ :=
        (pullback c c).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
      obtain ⟨q, hq⟩ : p ∈ Set.range hU0.fromSpec := by rw [hU0.range_fromSpec]; exact hpU0
      let T := Localization.AtPrime q.asIdeal
      haveI : IsNoetherianRing Γ(pullback c c, U0) := IsLocallyNoetherian.component_noetherian ⟨U0, hU0⟩
      haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing q.asIdeal.primeCompl T inferInstance
      have h1 := hst T (specMapOfRingHom₂ (algebraMap Γ(pullback c c, U0) T) ≫ hU0.fromSpec)
      have hcl : specMapOfRingHom₂ (algebraMap Γ(pullback c c, U0) T) (closedPoint T) = q :=
        PrimeSpectrum.ext Localization.AtPrime.under_maximalIdeal
      have h2 := congr($h1 (closedPoint T))
      simpa only [Scheme.Hom.comp_apply, hcl, hq] using h2
    obtain ⟨_, ⟨V, hV, rfl⟩, hpV, -⟩ :=
      C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (pullback.fst c c p)) isOpen_univ
    obtain ⟨_, ⟨U, hU, rfl⟩, hpU, hUV : U ≤ _⟩ := (pullback c c).isBasis_affineOpens.exists_subset_of_mem_open
      (And.intro hpV (by rw [SetLike.mem_coe] at hpV ⊢; simpa [← hp] using hpV))
      (pullback.fst c c ⁻¹ᵁ V ⊓ pullback.snd c c ⁻¹ᵁ V).isOpen
    refine ⟨U, hpU, ?_⟩
    have e₁ : U ≤ pullback.fst c c ⁻¹ᵁ V := hUV.trans inf_le_left
    have e₂ : U ≤ pullback.snd c c ⁻¹ᵁ V := hUV.trans inf_le_right
    have s₁ := IsAffineOpen.SpecMap_appLE_fromSpec (pullback.fst c c) hV hU e₁
    have s₂ := IsAffineOpen.SpecMap_appLE_fromSpec (pullback.snd c c) hV hU e₂
    have hring : (pullback.fst c c).appLE V U e₁ = (pullback.snd c c).appLE V U e₂ := by
      ext r
      rw [← sub_eq_zero]
      refine eq_zero_of_loc _ fun q _ => ?_
      let T := Localization.AtPrime q
      haveI : IsNoetherianRing Γ(pullback c c, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
      haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing q.primeCompl T inferInstance
      have h1 := hst T (specMapOfRingHom₂ (algebraMap Γ(pullback c c, U) T) ≫ hU.fromSpec)
      rw [Category.assoc, Category.assoc, ← s₁, ← s₂, ← Category.assoc, ← Category.assoc, cancel_mono,
        ← Spec.map_comp, ← Spec.map_comp] at h1
      have h2 := Spec.map_injective h1
      have h3 := congr($h2 r)
      rw [map_sub, sub_eq_zero]
      exact h3
    have hι : Scheme.Opens.ι U = hU.isoSpec.hom ≫ hU.fromSpec := by
      rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
    rw [hι, Category.assoc, Category.assoc, ← s₁, ← s₂, hring]
  refine ⟨fun {Z} a b hab => ?_⟩
  have h1 := pullback.lift_fst a b hab
  have h2 := pullback.lift_snd a b hab
  calc a = pullback.lift a b hab ≫ pullback.fst c c := h1.symm
    _ = pullback.lift a b hab ≫ pullback.snd c c := by rw [hEq]
    _ = b := h2

end MiddleDegreeVanishing.HeckeCorrespondence.LocalMonoCriterion
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.EtalePieces

variable {C X : SmallScheme₂} (c : C ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) {V : C.Opens} (hV : IsAffineOpen V)
  (e : V ≤ c ⁻¹ᵁ U)

def piece : Γ(X, U) →+* Γ(C, V) := (c.appLE U V e).hom

def pointOf {T : Type} [CommRing T] (u : Γ(C, V) →+* T) : Sp T ⟶ C := specMapOfRingHom₂ u ≫ hV.fromSpec

theorem pointOf_comp {T : Type} [CommRing T] (u : Γ(C, V) →+* T) :
    pointOf hV u ≫ c = specMapOfRingHom₂ (u.comp (piece c e)) ≫ hU.fromSpec := by
  have s := IsAffineOpen.SpecMap_appLE_fromSpec c hU hV e
  rw [pointOf, Category.assoc, ← s, ← Category.assoc]
  congr 1
  rw [← Spec.map_comp]
  rfl

theorem pointOf_inj {T : Type} [CommRing T] {u v : Γ(C, V) →+* T} (h : pointOf hV u = pointOf hV v) : u = v := by
  have h2 := Spec.map_injective ((cancel_mono hV.fromSpec).1 h)
  ext r
  exact congr($h2 r)

theorem pointOf_surj {T : Type} [CommRing T] (z : Sp T ⟶ C)
    (hz : Set.range z ⊆ V) : ∃ u : Γ(C, V) →+* T, pointOf hV u = z := by
  have hr : Set.range z ⊆ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hz
  let l : Sp T ⟶ Spec Γ(C, V) := IsOpenImmersion.lift hV.fromSpec z hr
  refine ⟨(Spec.preimage l).hom, ?_⟩
  have : specMapOfRingHom₂ (Spec.preimage l).hom = l := Spec.map_preimage l
  rw [pointOf, this]
  exact IsOpenImmersion.lift_fac _ _ _

theorem etale_piece {C X : SmallScheme₂} (c : C ⟶ X) [IsLocallyNoetherian X] [IsReduced X] [IsFinite c] (N : ℕ)
    (H1 : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (I : Ideal T) (z z' : Sp T ⟶ C), I * I = ⊥ →
      z ≫ c = z' ≫ c → specMapOfRingHom₂ (Ideal.Quotient.mk I) ≫ z = specMapOfRingHom₂ (Ideal.Quotient.mk I) ≫ z' → z = z')
    (H2 : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X), Nat.card {z : Sp Ω ⟶ C // z ≫ c = x} = N)
    {U : X.Opens} (hU : IsAffineOpen U) : (c.appLE U (c ⁻¹ᵁ U) le_rfl).hom.Etale := by
  have hV : IsAffineOpen (c ⁻¹ᵁ U) := hU.preimage c
  let ρ := piece c (V := c ⁻¹ᵁ U) (U := U) le_rfl
  letI : Algebra Γ(X, U) Γ(C, c ⁻¹ᵁ U) := ρ.toAlgebra
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : Module.Finite Γ(X, U) Γ(C, c ⁻¹ᵁ U) := by
    have h := IsFinite.finite_app c U hU
    rw [Scheme.Hom.app_eq_appLE] at h
    exact h
  have hc : ∀ (T : Type) [CommRing T] [Algebra Γ(X, U) T] (w : Γ(C, c ⁻¹ᵁ U) →ₐ[Γ(X, U)] T),
      (w : Γ(C, c ⁻¹ᵁ U) →+* T).comp ρ = algebraMap Γ(X, U) T := fun T _ _ w => w.comp_algebraMap
  haveI hun : Algebra.FormallyUnramified Γ(X, U) Γ(C, c ⁻¹ᵁ U) := FlatOfFibreCount.unram fun T _ _ _ _ I u v hI huv => by
    have e1 := pointOf_comp c hU hV le_rfl (u : Γ(C, c ⁻¹ᵁ U) →+* T)
    have e2 := pointOf_comp c hU hV le_rfl (v : Γ(C, c ⁻¹ᵁ U) →+* T)
    have hmod : (Ideal.Quotient.mk I).comp (u : Γ(C, c ⁻¹ᵁ U) →+* T) = (Ideal.Quotient.mk I).comp (v : Γ(C, c ⁻¹ᵁ U) →+* T) := by
      ext b
      exact Ideal.Quotient.eq.2 (huv b)
    have hpt := H1 T I (pointOf hV (u : Γ(C, c ⁻¹ᵁ U) →+* T)) (pointOf hV (v : Γ(C, c ⁻¹ᵁ U) →+* T)) hI
      (by rw [e1, e2]; exact congrArg (fun t => specMapOfRingHom₂ t ≫ hU.fromSpec) ((hc T u).trans (hc T v).symm))
      (by
        have := congrArg (fun t => specMapOfRingHom₂ t ≫ hV.fromSpec) hmod
        simpa only [pointOf, specMapOfRingHom₂, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using this)
    exact AlgHom.coe_ringHom_injective (pointOf_inj hV hpt)
  have hcount : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra Γ(X, U) Ω],
      Nat.card (Γ(C, c ⁻¹ᵁ U) →ₐ[Γ(X, U)] Ω) = N := fun Ω _ _ _ => by
    rw [← H2 Ω (specMapOfRingHom₂ (algebraMap Γ(X, U) Ω) ≫ hU.fromSpec)]
    refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨pointOf hV (u : Γ(C, c ⁻¹ᵁ U) →+* Ω), ?_⟩) ⟨?_, ?_⟩)
    · rw [pointOf_comp c hU hV le_rfl]
      exact congrArg (fun t => specMapOfRingHom₂ t ≫ hU.fromSpec) (hc Ω u)
    · intro u v h
      exact AlgHom.coe_ringHom_injective (pointOf_inj hV (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      have hr : Set.range z ⊆ (c ⁻¹ᵁ U : C.Opens) := by
        rintro _ ⟨w, rfl⟩
        show c (z w) ∈ U
        have h1 : c (z w) = (specMapOfRingHom₂ (algebraMap Γ(X, U) Ω) ≫ hU.fromSpec) w := by
          rw [← hz, Scheme.Hom.comp_apply]
        rw [h1, Scheme.Hom.comp_apply, ← SetLike.mem_coe, ← hU.range_fromSpec]
        exact ⟨_, rfl⟩
      obtain ⟨ψ, rfl⟩ := pointOf_surj hV z hr
      have hψ : ψ.comp ρ = algebraMap Γ(X, U) Ω := by
        have h1 := pointOf_comp c hU hV le_rfl ψ
        rw [hz] at h1
        have h2 := Spec.map_injective ((cancel_mono hU.fromSpec).1 h1)
        ext r
        exact congr($h2.symm r)
      exact ⟨{ toRingHom := ψ, commutes' := fun r => RingHom.congr_fun hψ r }, rfl⟩
  have hflat : Module.Flat Γ(X, U) Γ(C, c ⁻¹ᵁ U) := FlatOfFibreCount.flat_of_count N hcount
  have hfp : Algebra.FinitePresentation Γ(X, U) Γ(C, c ⁻¹ᵁ U) := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  rw [RingHom.Etale.iff_flat_and_formallyUnramified]
  exact ⟨hflat, hun, hfp⟩

end MiddleDegreeVanishing.HeckeCorrespondence.EtalePieces

namespace MiddleDegreeVanishing.HeckeCorrespondence

theorem etCount : EtCount := by
  refine ⟨fun C X c _ _ H => LocalMonoCriterion.mono_test c H, fun C X c _ _ _ N H1 H2 => ?_⟩
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale) (Q := RingHom.Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway RingHom.Etale.containsIdentities)).1]
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (c x)) isOpen_univ
  exact ⟨⟨U, hU⟩, ⟨c ⁻¹ᵁ U, hU.preimage c⟩, hxU, le_rfl, EtalePieces.etale_piece c N H1 H2 hU⟩

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.ValuativeSpecialization

theorem exists_dvr_realizing_specialization {C : Type} [CommRing C] [IsNoetherianRing C] {X : SmallScheme₂} (g : X ⟶ Sp C) [LocallyOfFiniteType g]
    (x : X) (t : Sp C) (hxt : g x ⤳ t) (hne : g x ≠ t) :
    ∃ (L : Type) (_ : Field L) (V : ValuationSubring L) (φC : C →+* V) (a : Sp L ⟶ X),
      IsDiscreteValuationRing V ∧ a ≫ g = specMapOfRingHom₂ (algebraMap V L) ≫ specMapOfRingHom₂ φC ∧
      g (a (closedPoint L)) = g x ∧ specMapOfRingHom₂ φC (closedPoint V) = t := by
  let q : Ideal C := (g x).asIdeal
  haveI : q.IsPrime := (g x).isPrime
  haveI := t.isPrime
  have hq : q ≤ t.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hxt
  let K₀ := FractionRing (C ⧸ q)
  let iK : C →+* K₀ := (algebraMap (C ⧸ q) K₀).comp (Ideal.Quotient.mk q)
  have hiK : RingHom.ker iK = q := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (C ⧸ q) K₀),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  let XK := pullback g (specMapOfRingHom₂ iK)
  haveI : JacobsonSpace XK := LocallyOfFiniteType.jacobsonSpace (pullback.snd g (specMapOfRingHom₂ iK))
  let pt : Sp K₀ := closedPoint K₀
  have hpt : g x = (specMapOfRingHom₂ iK) pt := by
    apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    show q = Ideal.comap iK (maximalIdeal K₀)
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField K₀), ← RingHom.ker_eq_comap_bot, hiK]
  obtain ⟨x', hx'1, -⟩ := Scheme.Pullback.exists_preimage_pullback x pt hpt
  obtain ⟨z', hz'cl, hz'c⟩ := nonempty_inter_closedPoints (Z := closure {x'}) ⟨x', subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  rw [mem_closedPoints_iff] at hz'c
  let L : Type := XK.residueField z'
  let ψ : CommRingCat.of K₀ ⟶ XK.residueField z' :=
    Spec.preimage (XK.fromSpecResidueField z' ≫ pullback.snd g (specMapOfRingHom₂ iK))
  have hψ : Spec.map ψ = XK.fromSpecResidueField z' ≫ pullback.snd g _ := Spec.map_preimage _
  haveI : IsClosedImmersion (XK.fromSpecResidueField z') := isClosed_singleton_iff_isClosedImmersion.mp hz'c
  have hfinψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hψ]
    exact (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr inferInstance
  obtain ⟨V, φC, hV, hcomm, hmax⟩ := UnitaryShimuraModels.Hf.exists_discreteValuationRing (L := L) q t.asIdeal hq (fun e => hne (PrimeSpectrum.ext e)) ψ.hom hfinψ
  have w : (XK.fromSpecResidueField z' ≫ pullback.fst g (specMapOfRingHom₂ iK)) ≫ g = specMapOfRingHom₂ (algebraMap V L) ≫ specMapOfRingHom₂ φC := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    exact hcomm
  refine ⟨L, inferInstance, V, φC, XK.fromSpecResidueField z' ≫ pullback.fst g (specMapOfRingHom₂ iK), hV, w, ?_, ?_⟩
  · rw [hpt, ← Scheme.Hom.comp_apply, Category.assoc, pullback.condition, ← Category.assoc, Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  · apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    exact hmax

theorem finite_of_closed {C U W : SmallScheme₂} (g : C ⟶ U) [IsFinite g] (i : U ⟶ W) [IsOpenImmersion i]
    (hc : IsClosed (Set.range (g ≫ i))) : IsFinite (g ≫ i) := by
  let V : W.Opens := ⟨(Set.range (g ≫ i))ᶜ, hc.isOpen_compl⟩
  let Ui : W.Opens := i.opensRange
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun b : Bool => cond b Ui V) ?_ ?_
  · rw [eq_top_iff]
    intro w _
    simp only [Opens.mem_iSup]
    by_cases hw : w ∈ Set.range (g ≫ i)
    · obtain ⟨y, rfl⟩ := hw
      exact ⟨true, ⟨g y, by simp⟩⟩
    · exact ⟨false, hw⟩
  · rintro (_ | _)
    · haveI : IsEmpty ((g ≫ i) ⁻¹ᵁ V).toScheme := ⟨fun y => y.2 ⟨y.1, rfl⟩⟩
      show IsFinite ((g ≫ i) ∣_ V)
      infer_instance
    · show IsFinite ((g ≫ i) ∣_ Ui)
      let e : Ui.toScheme ≅ U := IsOpenImmersion.isoOfRangeEq Ui.ι i (by simp [Ui])
      have he : e.hom ≫ i = Ui.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hB : IsPullback (𝟙 C) g (g ≫ i) i := by
        refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => by simp) (fun s => ?_) (fun s m h₁ _ => ?_)⟩⟩
        · rw [← cancel_mono i, Category.assoc]; exact s.condition
        · simpa using h₁
      have hA := isPullback_morphismRestrict (g ≫ i) Ui
      have hA' : IsPullback ((g ≫ i) ⁻¹ᵁ Ui).ι ((g ≫ i) ∣_ Ui) g e.hom := by
        refine IsPullback.of_right (h₁₂ := 𝟙 C) (h₂₂ := i) (v₁₃ := g ≫ i) ?_ ?_ hB
        · rw [Category.comp_id, he]; exact hA.flip
        · rw [← cancel_mono i, Category.assoc, Category.assoc, he, morphismRestrict_ι]
      exact MorphismProperty.of_isPullback (P := @IsFinite) hA' ‹_›
end MiddleDegreeVanishing.HeckeCorrespondence.ValuativeSpecialization
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace FrobeniusOnProjectiveLine
open EtaleCohomologyTheory.CoefficientVectorLinearForm
variable {κ : Type} [Field κ]

theorem fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]
  rfl

theorem fn_pow {X Y : SmallScheme₂} (a : X ⟶ Y) (t : Γ(Y, ⊤)) (N : ℕ) : fn a (t ^ N) = fn a t ^ N :=
  map_pow a.appTop.hom t N

theorem isHomogeneousCoordinate_iff {Q : P1 (Sp κ)} {t : Sp κ ⟶ Q.P} {v : Fin 2 → κ} : IsHomogeneousCoordinate Q t v ↔ IsProjectiveLineCoords Q t (v 0) (v 1) := by
  constructor
  · rintro (⟨a, h, h0, e⟩ | ⟨a, h, h0, e⟩)
    · exact .inl ⟨a, h.symm, isUnit_iff_ne_zero.2 h0, e⟩
    · exact .inr ⟨a, h.symm, isUnit_iff_ne_zero.2 h0, e⟩
  · rintro (⟨a, h, h0, e⟩ | ⟨a, h, h0, e⟩)
    · exact .inl ⟨a, h.symm, h0.ne_zero, e⟩
    · exact .inr ⟨a, h.symm, h0.ne_zero, e⟩

theorem ne_zero_unit {v : Fin 2 → κ} (hv : v ≠ 0) : IsUnit (v 0) ∨ IsUnit (v 1) := by
  by_contra h
  push Not at h
  refine hv (funext fun i => ?_)
  fin_cases i
  · simpa using h.1
  · simpa using h.2

theorem existsUnique_point_isHomogeneousCoordinate (Q : P1 (Sp κ)) (v : Fin 2 → κ) (hv : v ≠ 0) : ∃! t : RationalPointOver Q.p, IsHomogeneousCoordinate Q t.1 v := by
  obtain ⟨g, hg, e⟩ := exists_isProjectiveLineCoords_of_isUnit Q (𝟙 (Sp κ)) (ne_zero_unit hv)
  refine ⟨⟨g, e⟩, isHomogeneousCoordinate_iff.2 hg, fun t ht => Subtype.ext ?_⟩
  exact (isHomogeneousCoordinate_iff.1 ht).uniq hg (t.2.trans e.symm)

theorem exists_isHomogeneousCoordinate (Q : P1 (Sp κ)) (t : RationalPointOver Q.p) : ∃ v : Fin 2 → κ, v ≠ 0 ∧ IsHomogeneousCoordinate Q t.1 v := by
  obtain ⟨s, r, h⟩ := exists_isProjectiveLineCoords_of_field t.1
  refine ⟨![s, r], fun e => ?_, isHomogeneousCoordinate_iff.2 h⟩
  have e0 : s = 0 := congrFun e 0
  have e1 : r = 0 := congrFun e 1
  rcases h.unit with h | h
  · exact h.ne_zero e0
  · exact h.ne_zero e1

theorem isHomogeneousCoordinate_iff_smul (Q : P1 (Sp κ)) (t : Sp κ ⟶ Q.P) {v v' : Fin 2 → κ} (h : IsHomogeneousCoordinate Q t v) (hv' : v' ≠ 0) :
    IsHomogeneousCoordinate Q t v' ↔ ∃ c : κ, v' = c • v := by
  constructor
  · intro h'
    obtain ⟨u, -, e0, e1⟩ := (isHomogeneousCoordinate_iff.1 h).conv (isHomogeneousCoordinate_iff.1 h')
    refine ⟨u, funext fun i => ?_⟩
    fin_cases i
    · exact e0
    · exact e1
  · rintro ⟨c, rfl⟩
    have hc : IsUnit c := isUnit_iff_ne_zero.2 fun e => hv' (by simp [e])
    exact isHomogeneousCoordinate_iff.2 ((isHomogeneousCoordinate_iff.1 h).scale hc)

theorem exists_fr {S : SmallScheme₂} (Q : P1 S) (N : ℕ) : ∃ Fr : Q.P ⟶ Q.P, IsFrobeniusOnProjectiveLine Q N Fr := by
  obtain ⟨α, ⟨hα, hα'⟩, -⟩ := Q.a1 Q.A (Q.j ≫ Q.p) fun _ => Q.t ^ N
  obtain ⟨β, ⟨hβ, hβ'⟩, -⟩ := Q.a1' Q.A' (Q.j' ≫ Q.p) fun _ => Q.t' ^ N
  replace hα' : fn α Q.t = Q.t ^ N := hα' ()
  replace hβ' : fn β Q.t' = Q.t' ^ N := hβ' ()
  have key : ∀ (T : SmallScheme₂) (a : T ⟶ Q.A) (a' : T ⟶ Q.A'), a ≫ Q.j = a' ≫ Q.j' → a ≫ α ≫ Q.j = a' ≫ β ≫ Q.j' := by
    intro T a a' e
    have h1 := Q.inv T a a' e
    have fu : fn (a ≫ α) Q.t = fn a Q.t ^ N := by rw [fn_comp, hα', fn_pow]
    have fb : fn (a' ≫ β) Q.t' = fn a' Q.t' ^ N := by rw [fn_comp, hβ', fn_pow]
    have hun : fn (a ≫ α) Q.t * fn (a' ≫ β) Q.t' = 1 := by rw [fu, fb, ← mul_pow, h1, one_pow]
    have hr : Set.range ((a ≫ α) ≫ Q.j) ⊆ Set.range Q.j' := by
      rintro _ ⟨z, rfl⟩
      have : (a ≫ α) z ∈ Q.A.basicOpen Q.t := by
        show z ∈ (a ≫ α) ⁻¹ᵁ Q.A.basicOpen Q.t
        rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ (IsUnit.of_mul_eq_one _ hun)]
        trivial
      simpa using (Q.ov _).2 this
    let b := IsOpenImmersion.lift Q.j' ((a ≫ α) ≫ Q.j) hr
    have hb : b ≫ Q.j' = (a ≫ α) ≫ Q.j := IsOpenImmersion.lift_fac _ _ _
    have h2 := Q.inv T (a ≫ α) b hb.symm
    have h3 : fn b Q.t' = fn (a' ≫ β) Q.t' := by
      calc fn b Q.t' = (fn (a ≫ α) Q.t * fn (a' ≫ β) Q.t') * fn b Q.t' := by rw [hun, one_mul]
        _ = fn (a' ≫ β) Q.t' * (fn (a ≫ α) Q.t * fn b Q.t') := by ring
        _ = _ := by rw [h2, mul_one]
    have hp : b ≫ Q.j' ≫ Q.p = (a' ≫ β) ≫ Q.j' ≫ Q.p := by
      calc b ≫ Q.j' ≫ Q.p = a ≫ α ≫ Q.j ≫ Q.p := by rw [← Category.assoc, hb]; simp
        _ = (a ≫ Q.j) ≫ Q.p := by rw [hα, Category.assoc]
        _ = a' ≫ β ≫ Q.j' ≫ Q.p := by rw [e, hβ, Category.assoc]
        _ = _ := by simp
    have : b = a' ≫ β := (Q.a1' T (a' ≫ β ≫ Q.j' ≫ Q.p) fun _ => fn (a' ≫ β) Q.t').unique
      ⟨by simpa using hp, fun _ => h3⟩ ⟨by simp, fun _ => rfl⟩
    rw [← Category.assoc, ← hb, this, Category.assoc]
  obtain ⟨μ, h1, h2⟩ := ProjectiveLineGluing.glue Q (α ≫ Q.j) (β ≫ Q.j') fun T a a' e => by simpa using key T a a' e
  refine ⟨μ, ProjectiveLineGluing.hom_ext Q ?_ ?_, ⟨α, h1.symm, hα'⟩, β, h2.symm, hβ'⟩
  · rw [← Category.assoc, h1, Category.assoc, hα]
  · rw [← Category.assoc, h2, Category.assoc, hβ]

theorem isHomogeneousCoordinate_frobenius {Q : P1 (Sp κ)} {N : ℕ} {Fr : Q.P ⟶ Q.P} (hF : IsFrobeniusOnProjectiveLine Q N Fr) (t : Sp κ ⟶ Q.P) (v : Fin 2 → κ)
    (h : IsHomogeneousCoordinate Q t v) : IsHomogeneousCoordinate Q (t ≫ Fr) fun i => v i ^ N := by
  obtain ⟨-, ⟨a, ha, ha'⟩, b, hb, hb'⟩ := hF
  rcases h with ⟨c, rfl, h0, e⟩ | ⟨c, rfl, h0, e⟩
  · refine .inl ⟨c ≫ a, by simp [ha], pow_ne_zero _ h0, ?_⟩
    have : fn (c ≫ a) Q.t = fn c Q.t ^ N := by rw [fn_comp, ha', fn_pow]
    rw [this, map_pow, ← mul_pow, e]
  · refine .inr ⟨c ≫ b, by simp [hb], pow_ne_zero _ h0, ?_⟩
    have : fn (c ≫ b) Q.t' = fn c Q.t' ^ N := by rw [fn_comp, hb', fn_pow]
    rw [this, map_pow, ← mul_pow, e]

end FrobeniusOnProjectiveLine
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.PropernessCriterion

theorem exists_special {C W : SmallScheme₂} [NoetherianSpace C] (g : C ⟶ W) (z : W) (hz : z ∈ closure (Set.range g)) :
    ∃ y : C, g y ⤳ z := by
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := C)
  have hr : Set.range g = ⋃ S ∈ irreducibleComponents C, g '' S := by
    rw [← Set.image_univ, ← sUnion_irreducibleComponents, Set.sUnion_eq_biUnion, Set.image_iUnion₂]
  rw [hr, hfin.closure_biUnion] at hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨S, hS, hzS⟩ := hz
  have hirr : IsIrreducible S := hS.1
  have hcl : IsClosed S := isClosed_of_mem_irreducibleComponents S hS
  refine ⟨hirr.genericPoint, ?_⟩
  have hg := hirr.closure_genericPoint hcl
  rw [specializes_iff_mem_closure]
  have hsub : g '' S ⊆ closure {g hirr.genericPoint} := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : hirr.genericPoint ⤳ p := specializes_iff_mem_closure.2 (by rw [hg]; exact hp)
    exact specializes_iff_mem_closure.1 (h1.map g.continuous)
  exact closure_minimal hsub isClosed_closure hzS

theorem dom_generic (T L : Type) [CommRing T] [IsDomain T] [Field L] [Algebra T L] [IsFractionRing T L] :
    IsDominant (specMapOfRingHom₂ (algebraMap T L)) := by
  rw [isDominant_iff]
  show DenseRange (PrimeSpectrum.comap (algebraMap T L))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective T L)]
  exact bot_le

def DvrExtensionProperty {O : Type} [CommRing O] {X X' C : SmallScheme₂} (f : X ⟶ Sp O) (c : C ⟶ X) (c' : C ⟶ X') : Prop :=
  ∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ X) (z : Sp L ⟶ C) (s : O →+* T), x ≫ f = specMapOfRingHom₂ s → Function.Injective s →
    z ≫ c = specMapOfRingHom₂ (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ X'),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ specMapOfRingHom₂ (algebraMap T' L') ≫ x' = specMapOfRingHom₂ χ ≫ z ≫ c'

theorem fst_mem_range {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {X X' Xb C : SmallScheme₂} {f : X ⟶ Sp O} {fb : Xb ⟶ Sp O} {j : X' ⟶ Xb} [IsSeparated fb]
    (c : C ⟶ X) (c' : C ⟶ X') (h : (c' ≫ j) ≫ fb = c ≫ f)
    [LocallyOfFiniteType (pullback.lift (c' ≫ j) c h)] [IsLocallyNoetherian (pullback fb f)]
    (H : DvrExtensionProperty f c c') (y : C) (hy : ((c ≫ f) y).asIdeal = ⊥) (z : ↑(pullback fb f))
    (hz : pullback.lift (c' ≫ j) c h y ⤳ z) : (pullback.fst fb f) z ∈ Set.range j := by
  set gW := pullback.lift (c' ≫ j) c h with hgW
  have hfst : gW ≫ pullback.fst fb f = c' ≫ j := pullback.lift_fst _ _ _
  have hsnd : gW ≫ pullback.snd fb f = c := pullback.lift_snd _ _ _
  by_cases hyz : gW y = z
  · subst hyz
    exact ⟨c' y, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfst, Scheme.Hom.comp_apply]⟩
  obtain ⟨_, ⟨U0, hU, rfl⟩, hzU, -⟩ :=
    (pullback fb f).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let R : Type := Γ(pullback fb f, U0)
  haveI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U0, hU⟩
  let e : Sp R ⟶ pullback fb f := hU.fromSpec
  haveI : IsOpenImmersion e := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hre : Set.range e = U0 := hU.range_fromSpec
  obtain ⟨t, ht⟩ : z ∈ Set.range e := hre ▸ hzU
  obtain ⟨w, hw⟩ : gW y ∈ Set.range e := hre ▸ hz.mem_open U0.isOpen hzU
  obtain ⟨x0, hx1, hx2⟩ := Scheme.Pullback.exists_preimage_pullback y w hw.symm
  have hwt : w ⤳ t := (e.isOpenEmbedding.isInducing.specializes_iff).1 (by rw [hw, ht]; exact hz)
  have hne : pullback.snd gW e x0 ≠ t := by
    rw [hx2]
    rintro rfl
    exact hyz (hw.symm.trans ht)
  obtain ⟨L, _, V, φ, a, hV, ha, hgen, hcl⟩ := ValuativeSpecialization.exists_dvr_realizing_specialization (pullback.snd gW e) x0 t (hx2 ▸ hwt) hne
  let a' := a ≫ pullback.fst gW e
  let b := specMapOfRingHom₂ φ ≫ e
  have hab : a' ≫ gW = specMapOfRingHom₂ (algebraMap V L) ≫ b := by
    simp only [a', b, Category.assoc, pullback.condition]
    rw [reassoc_of% ha]
  let x := b ≫ pullback.snd fb f
  let sc : CommRingCat.of O ⟶ CommRingCat.of V := Spec.preimage (x ≫ f)
  let s : O →+* V := sc.hom
  have hs : x ≫ f = specMapOfRingHom₂ s := (Spec.map_preimage _).symm
  have hpt : gW (a' (closedPoint L)) = gW y := by
    rw [← hw, ← hx2, ← hgen]
    simp only [a', Scheme.Hom.comp_apply]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (pullback.snd gW e), pullback.condition]
  have hinj' : Function.Injective ((algebraMap V L).comp s) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have e1 : specMapOfRingHom₂ ((algebraMap V L).comp s) (closedPoint L) = (c ≫ f) y := by
      have : specMapOfRingHom₂ ((algebraMap V L).comp s) = specMapOfRingHom₂ (algebraMap V L) ≫ x ≫ f := by
        rw [hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have e0 : specMapOfRingHom₂ (algebraMap V L) ≫ x ≫ f = a' ≫ gW ≫ pullback.snd fb f ≫ f := by
        simp only [x, Category.assoc]
        rw [reassoc_of% hab]
      rw [this, e0, ← hsnd]
      simp only [Scheme.Hom.comp_apply, hpt]
    have e2 : Ideal.comap ((algebraMap V L).comp s) (maximalIdeal L) = ⊥ := by
      have := congrArg PrimeSpectrum.asIdeal e1
      rw [Spec.map_apply, hy] at this
      exact this
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField L), ← RingHom.ker_eq_comap_bot] at e2
    exact e2
  have hinj : Function.Injective s := Function.Injective.of_comp (f := algebraMap V L) hinj'
  haveI : CharZero L := charZero_of_injective_ringHom hinj'
  obtain ⟨T', L', _, _, _, _, _, _, φ', _, χ, x', hc, hx'⟩ := H V L x a' s hs hinj
    (by rw [← hsnd, ← Category.assoc, hab, Category.assoc])
  have hspm : specMapOfRingHom₂ (algebraMap T' L') ≫ specMapOfRingHom₂ φ' = specMapOfRingHom₂ χ ≫ specMapOfRingHom₂ (algebraMap V L) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hc]
  have h2 : specMapOfRingHom₂ (algebraMap V L) ≫ b ≫ pullback.fst fb f = a' ≫ c' ≫ j := by
    rw [← hfst, reassoc_of% hab]
  have hgen' : specMapOfRingHom₂ (algebraMap T' L') ≫ specMapOfRingHom₂ φ' ≫ b ≫ pullback.fst fb f = specMapOfRingHom₂ (algebraMap T' L') ≫ x' ≫ j := by
    rw [reassoc_of% hx', reassoc_of% hspm, h2]
  haveI := dom_generic T' L'
  have hO : (specMapOfRingHom₂ φ' ≫ b ≫ pullback.fst fb f) ≫ fb = (x' ≫ j) ≫ fb :=
    ext_of_isDominant (specMapOfRingHom₂ (algebraMap T' L')) (by simpa only [Category.assoc] using congrArg (· ≫ fb) hgen')
  have key : specMapOfRingHom₂ φ' ≫ b ≫ pullback.fst fb f = x' ≫ j := ext_of_isDominant_of_isSeparated fb hO _ hgen'
  have hcp : (specMapOfRingHom₂ φ') (closedPoint T') = closedPoint V := IsLocalRing.comap_closedPoint φ'
  refine ⟨x' (closedPoint T'), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← key]
  simp only [Scheme.Hom.comp_apply, b]
  rw [hcp, hcl, ht]

theorem propCrit_aux {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {X X' Xb C : SmallScheme₂} (f : X ⟶ Sp O) (fb : Xb ⟶ Sp O) (j : X' ⟶ Xb) [IsOpenImmersion j] [IsProper fb]
    [LocallyOfFiniteType f] [QuasiCompact f] (c : C ⟶ X) (c' : C ⟶ X') (h : c' ≫ j ≫ fb = c ≫ f)
    (hfin : IsFinite (pullback.lift c' c h)) (hflat : Flat (c ≫ f)) (H : DvrExtensionProperty f c c') : IsProper c := by
  haveI : IsLocallyNoetherian Xb := LocallyOfFiniteType.isLocallyNoetherian fb
  haveI : CompactSpace Xb := QuasiCompact.compactSpace_of_compactSpace fb
  haveI : IsNoetherian Xb := {}
  haveI : NoetherianSpace X' := j.isOpenEmbedding.isInducing.noetherianSpace
  haveI : QuasiCompact (j ≫ fb) := inferInstance
  let W := pullback fb f
  let U := pullback (j ≫ fb) f
  let g : C ⟶ U := pullback.lift c' c h
  let i : U ⟶ W := pullback.lift (pullback.fst (j ≫ fb) f ≫ j) (pullback.snd (j ≫ fb) f)
    (by rw [Category.assoc]; exact pullback.condition)
  have hi2 : i ≫ pullback.snd fb f = pullback.snd (j ≫ fb) f := pullback.lift_snd _ _ _
  have hi1 : i ≫ pullback.fst fb f = pullback.fst (j ≫ fb) f ≫ j := pullback.lift_fst _ _ _
  have hP : IsPullback i (pullback.fst (j ≫ fb) f) (pullback.fst fb f) j :=
    IsPullback.of_right (h₁₂ := pullback.snd fb f) (h₂₂ := fb) (v₁₃ := f)
      (by rw [hi2]; exact (IsPullback.of_hasPullback (j ≫ fb) f).flip) hi1 (IsPullback.of_hasPullback fb f).flip
  haveI : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP.flip ‹_›
  have h' : (c' ≫ j) ≫ fb = c ≫ f := by rw [Category.assoc, h]
  have hg1 : g ≫ pullback.fst (j ≫ fb) f = c' := pullback.lift_fst _ _ _
  have hg2 : g ≫ pullback.snd (j ≫ fb) f = c := pullback.lift_snd _ _ _
  have hgi : g ≫ i = pullback.lift (c' ≫ j) c h' := by
    apply pullback.hom_ext
    · rw [Category.assoc, hi1, reassoc_of% hg1, pullback.lift_fst]
    · rw [Category.assoc, hi2, hg2, pullback.lift_snd]
  haveI : LocallyOfFiniteType (g ≫ i) := inferInstance
  haveI : LocallyOfFiniteType (pullback.lift (c' ≫ j) c h') := hgi ▸ inferInstance
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd fb f ≫ f)
  have hc : c = (g ≫ i) ≫ pullback.snd fb f := by rw [Category.assoc, hi2, hg2]
  haveI : LocallyOfFiniteType (c ≫ f) := by rw [hc]; infer_instance
  haveI : QuasiCompact (g ≫ pullback.snd (j ≫ fb) f) := inferInstance
  haveI : QuasiCompact (c ≫ f) := by
    have hc' : c = g ≫ pullback.snd (j ≫ fb) f := (pullback.lift_snd _ _ _).symm
    rw [hc']
    infer_instance
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (c ≫ f)
  haveI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (c ≫ f)
  haveI : IsNoetherian C := {}
  have hcl : IsClosed (Set.range (g ≫ i)) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨y0, hy0⟩ := exists_special (g ≫ i) z hz
    obtain ⟨y, hyy, hgen⟩ := ((UnitaryShimuraModels.clos_holds O (FractionRing O)).2 C _ (c ≫ f) _ _
      (IsPullback.of_hasPullback (c ≫ f) (specMapOfRingHom₂ (algebraMap O (FractionRing O))))).2.1 y0
    have hyz : (g ≫ i) y ⤳ z := (hyy.map (g ≫ i).continuous).trans hy0
    obtain ⟨x', hx'⟩ := fst_mem_range c c' h' H y hgen z (hgi ▸ hyz)
    obtain ⟨u0, hu1, -⟩ := Scheme.Pullback.exists_preimage_pullback z x' hx'.symm
    have hiu : i (hP.isoPullback.inv u0) = z := by
      rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, hu1]
    have hs : g y ⤳ hP.isoPullback.inv u0 :=
      (i.isOpenEmbedding.isInducing.specializes_iff).1 (by rw [hiu, ← Scheme.Hom.comp_apply]; exact hyz)
    obtain ⟨y1, hy1⟩ := hs.mem_closed g.isClosedMap.isClosed_range ⟨y, rfl⟩
    exact ⟨y1, by rw [Scheme.Hom.comp_apply, hy1, hiu]⟩
  haveI := ValuativeSpecialization.finite_of_closed g i hcl
  rw [hc]
  infer_instance

end MiddleDegreeVanishing.HeckeCorrespondence.PropernessCriterion

namespace MiddleDegreeVanishing.HeckeCorrespondence

theorem propCrit : PropCrit := by
  intro O _ _ _ _ X X' Xb C f f' fb j _ _ _ _ _ c c' h hj hfin hflat H
  subst hj
  exact PropernessCriterion.propCrit_aux f fb j c c' h hfin hflat H

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
