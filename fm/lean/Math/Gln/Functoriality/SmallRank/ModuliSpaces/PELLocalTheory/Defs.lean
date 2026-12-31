import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
structure SplitPlaceIdempotents₂ (O : Type) [CommRing O] [StarRing O] (W : Type) [Fintype W] where
  l : ℕ
  prime : l.Prime
  c : W → W
  cc : ∀ w, c (c w) = w
  c_ne : ∀ w, c w ≠ w
  e : W → O
  e_sum : ∃ b, ∑ w, e w = 1 + (l : O) * b
  e_orth : ∀ w w', w ≠ w' → ∃ b, e w * e w' = (l : O) * b
  e_star : ∀ w, ∃ b, star (e w) = e (c w) + (l : O) * b
  split : ∀ w b, ∃ (n : ℤ) (b' : O), b * e w = n * e w + (l : O) * b'
  e_ne : ∀ w b, e w ≠ (l : O) * b
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
variable (O) in
structure AbelianSchemeWithAction₂ (R : Type) [CommRing R] (g : ℕ) : Type 1 where
  X : AbS R g
  i : O →+* End X
variable {R : Type} [CommRing R] {g : ℕ}
def IsLinearWithQuasiInverse {X Y : AbelianSchemeWithAction₂ O R g} (f : Hom X.X Y.X) : Prop := IsOrderLinearHom X.i Y.i f ∧ HasQuasiInverse f
structure IsPol (X : AbelianSchemeWithAction₂ O R g) (c : Cl.Pic X.X.A) (t : ℕ) : Prop where
  ros : ∀ (b : O) (T : SmallScheme₄) (s : T ⟶ Sp R) (x y : X.X.Pt s),
    Cl.bil c (orderActionOnPoints X.i b x) y = Cl.bil c x (orderActionOnPoints X.i (star b) y)
  ker : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T),
    (∀ (T' : SmallScheme₄) (ψ : T' ⟶ Sp T) (y : X.X.Pt (ψ ≫ spm (algebraMap R T))), Cl.bil c (Pt.res X.X ψ rfl x) y = 0) → t • x = 0
def Mult {X Y : AbS R g} (c : Cl.Pic X.A) (c' : Cl.Pic Y.A) (f : Hom X Y) (m : ℕ) : Prop :=
  ∀ (T : SmallScheme₄) (s : T ⟶ Sp R) (x y : X.Pt s), Cl.bil c' (Hom.app f s x) (Hom.app f s y) = m • Cl.bil c x y
def Adj {X Y : AbS R g} (c : Cl.Pic X.A) (c' : Cl.Pic Y.A) (h : Hom X Y) (h' : Hom Y X) : Prop :=
  ∀ (T : SmallScheme₄) (s : T ⟶ Sp R) (x : X.Pt s) (y : Y.Pt s), Cl.bil c' (Hom.app h s x) y = Cl.bil c x (Hom.app h' s y)
abbrev PointSubfunctor₂ (X : AbS R g) : Type 1 := ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop
def PointSubfunctor₂.le {X : AbS R g} (S S' : PointSubfunctor₂ X) : Prop := ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), S T x → S' T x
def PointSubfunctor₂.IsGrp {X : AbS R g} (S : PointSubfunctor₂ X) : Prop := ∀ (T : Type) [CommRing T] [Algebra R T],
  S T 0 ∧ ∀ x y : X.P T, S T x → S T y → S T (x - y)
def PointSubfunctor₂.ker {g' : ℕ} {X : AbS R g} {Y : AbS R g'} (S : PointSubfunctor₂ X) (h : Hom X Y) : PointSubfunctor₂ X :=
  fun T _ _ x => S T x ∧ Hom.app h _ x = 0
namespace SplitPlaceIdempotents₂
variable (L : SplitPlaceIdempotents₂ O W)
def IsUnitAtPlace₂ (w : W) (b : O) : Prop := ∀ b', b * L.e w ≠ (L.l : O) * b'
def IsPrimaryPoint₂ (X : AbelianSchemeWithAction₂ O R g) (w : W) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.X.Pt t) : Prop :=
  ∃ n : ℕ, L.l ^ n • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0
def KernelAtPlace₂ (w : W) {X : AbelianSchemeWithAction₂ O R g} {Y : AbS R g} (f : Hom X.X Y) : PointSubfunctor₂ X.X := fun _ _ _ x => Hom.app f _ x = 0 ∧ L.IsPrimaryPoint₂ X w x
def DividesAtPlace₂ (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) : Prop :=
  ∃ (b : O) (ρ : Hom Y₁.X Y₂.X), L.IsUnitAtPlace₂ w b ∧ Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁
def Eqv (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) : Prop := L.DividesAtPlace₂ w f₁ f₂ ∧ L.DividesAtPlace₂ w f₂ f₁
def HasDegreeAtPlace (w : W) {X : AbelianSchemeWithAction₂ O R g} {Y : AbS R g} (f : Hom X.X Y) (d : ℕ) : Prop := Ord X.X (L.KernelAtPlace₂ w f) (L.l ^ d)
abbrev mul (X : AbelianSchemeWithAction₂ O R g) (r : ℕ) : Hom X.X X.X := L.l ^ r • Hom.id X.X
structure AtW (w : W) (r : ℕ) {X Y : AbelianSchemeWithAction₂ O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (f : Hom X.X Y.X) : Prop where
  lin : IsOrderLinearHom X.i Y.i f
  qi : ∃ f' : Hom Y.X X.X, Hom.comp f' f = L.mul X (2 * r)
  mult : Mult c c' f (L.l ^ (2 * r))
  off : ∀ u, u ≠ w → u ≠ L.c w → L.Eqv u f (L.mul X r)
structure IsHeckeTypeIsogeny (w : W) (j : ℕ) {X Y : AbelianSchemeWithAction₂ O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (f : Hom X.X Y.X) : Prop
    extends L.AtW w 1 c c' f where
  dv : L.DividesAtPlace₂ w f (L.mul X 1)
  dg : L.HasDegreeAtPlace w f (4 - j)
  dgc : L.HasDegreeAtPlace (L.c w) f (4 + j)
structure FrobeniusTwist₂ (n : ℕ) (X X' : AbelianSchemeWithAction₂ O R g) where
  σ : R →+* R
  hσ : ∀ y, σ y = y ^ L.l ^ n
  gA : X'.X.A ⟶ X.X.A
  bc : IsBC σ X.X X'.X gA
  lin : ∀ b, Hom.m (End.h (X'.i b)) ≫ gA = gA ≫ Hom.m (End.h (X.i b))
  F : Hom X.X X'.X
  V : Hom X'.X X.X
  frob : IsFrob gA (L.l ^ n) F
  VF : Hom.comp V F = L.mul X n
def FrobeniusTwist₂.Map {L : SplitPlaceIdempotents₂ O W} {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction₂ O R g} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y') (f : Hom X.X Y.X)
    (f' : Hom X'.X Y'.X) : Prop := Hom.m f' ≫ τ'.gA = τ.gA ≫ Hom.m f
def HasHeightFourDimensionTwo (X : AbelianSchemeWithAction₂ O R g) : Prop := ∀ w, L.HasDegreeAtPlace w (L.mul X 1) 4 ∧ ∀ X' (τ : L.FrobeniusTwist₂ 1 X X'), L.HasDegreeAtPlace w τ.F 2
def IsFrobeniusType₂ (w : W) {X Y : AbelianSchemeWithAction₂ O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (f : Hom X.X Y.X) : Prop :=
  L.IsHeckeTypeIsogeny w 2 c c' f ∧ ∀ X' (τ : L.FrobeniusTwist₂ 1 X X'), L.Eqv w f τ.F
def IsPhi (w : W) {X Y : AbelianSchemeWithAction₂ O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (h : Hom X.X Y.X) : Prop :=
  L.AtW w 1 c c' h ∧ ∀ X' (τ : L.FrobeniusTwist₂ 2 X X'), L.Eqv w h τ.F
section field
variable {κ : Type} [Field κ]
def IsOrdinaryAt₂ (w : W) (X : AbelianSchemeWithAction₂ O κ g) : Prop := Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w (L.mul X 1) κ x} = L.l ^ 2
def Nil (w : W) (X : AbelianSchemeWithAction₂ O κ g) : Prop := ∃ n X', ∃ τ : L.FrobeniusTwist₂ n X X', L.DividesAtPlace₂ w (L.mul X' 1) τ.V
def Bas (w : W) (X : AbelianSchemeWithAction₂ O κ g) : Prop := L.Nil w X ∧ L.Nil (L.c w) X
def SSp (w : W) (X : AbelianSchemeWithAction₂ O κ g) : Prop := ∃ X', ∃ τ : L.FrobeniusTwist₂ 2 X X', L.DividesAtPlace₂ w (L.mul X 1) τ.F
def LieAtPlace (w : W) (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) : Submodule κ d.V :=
  ⨆ (D : d.V →ₗ[κ] d.V) (_ : Lie.IsDifferentialOf d d (End.h (X.i (L.e w))) D), LinearMap.range D
def TangentKernelAtPlace₂ (w : W) (X : AbelianSchemeWithAction₂ O κ g) (d : X.X.Lie) {Y : AbS κ g} (h : Hom X.X Y) : Submodule κ d.V :=
  L.LieAtPlace w X d ⊓ ⨅ (d' : Y.Lie) (D : d.V →ₗ[κ] d'.V) (_ : Lie.IsDifferentialOf d d' h D), LinearMap.ker D
def IsLine (w : W) {X Y : AbelianSchemeWithAction₂ O κ g} (d : X.X.Lie) (f : Hom X.X Y.X) (ℓ₀ : Submodule κ d.V) : Prop :=
  ∃ (b : O) (f₀ : Hom X.X Y.X), L.IsUnitAtPlace₂ (L.c w) b ∧ Hom.comp f (End.h (X.i b)) = L.l • f₀ ∧ ℓ₀ = L.TangentKernelAtPlace₂ (L.c w) X d f₀
end field
end SplitPlaceIdempotents₂
def IsoBy {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} (c₁ : Cl.Pic Y₁.X.A) (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) : Prop :=
  ∃ θ : Hom Y₁.X Y₂.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom Y₁.i Y₂.i θ ∧ Mult c₁ c₂ θ 1 ∧ Hom.comp θ f₁ = f₂
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def Kills {T : Type} [CommRing T] {g : ℕ} {X Y Z : AbS T g} (h : Hom X Y) (f : Hom X Z) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.P A), Hom.app h _ x = 0 → Hom.app f _ x = 0
def KillsKernelIsClosed : Prop := ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (g : ℕ) (X Y Z : AbS T g) (h : Hom X Y) (f : Hom X Z),
  (IsIsog h → ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Y' Z' : AbS A g) (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A)
    (gZ : Z'.A ⟶ Z.A) (h' : Hom X' Y') (f' : Hom X' Z'), IsBC σ X X' gX → IsBC σ Y Y' gY → IsBC σ Z Z' gZ →
    Hom.m h' ≫ gY = gX ≫ Hom.m h → Hom.m f' ≫ gZ = gX ≫ Hom.m f → (Kills h' f' ↔ J ≤ RingHom.ker σ)) ∧
  (∀ (L : X.A.Modules) (N : Z.A.Modules), Inv L → Inv N → Scheme.Modules.ClosedImmersionBySections L X.f →
    Scheme.Modules.ClosedImmersionBySections N Z.f → ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Z' : AbS A g) (gX : X'.A ⟶ X.A) (gZ : Z'.A ⟶ Z.A)
    (f' : Hom X' Z'), IsBC σ X X' gX → IsBC σ Z Z' gZ → Hom.m f' ≫ gZ = gX ≫ Hom.m f → (f' = 0 ↔ J ≤ RingHom.ker σ)) ∧
  ∀ x : X.Pt (𝟙 _), ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' : AbS A g) (gX : X'.A ⟶ X.A)
    (x' : X'.Pt (𝟙 _)), IsBC σ X X' gX → x'.1 ≫ gX = spm σ ≫ x.1 → (x' = 0 ↔ J ≤ RingHom.ker σ)
open MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k}
def pcl {i : MiddleDegreeVanishing.SG.Lev D} {T : Type} [CommRing T] (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) : Cl.Pic u.X.A := Cl.cl u.u.pol u.u.pol_isInvertible
abbrev ModuliHomProperty (i i' : MiddleDegreeVanishing.SG.Lev D) (R : Type) [CommRing R] : Type 1 :=
  ∀ (T : Type) [CommRing T] (_ : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T), Hom u.X u'.X → Prop
def IsBaseChangeUpToBundles {i : MiddleDegreeVanishing.SG.Lev D} {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T') (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T')
    (g : v.X.A ⟶ u.X.A) : Prop :=
  IsBC σ u.X v.X g ∧ (∀ b, Hom.m (End.h (v.ι b)) ≫ g = g ≫ Hom.m (End.h (u.ι b))) ∧
    LocallyIsomorphicOnBase v.X (pb g u.u.pol) v.u.pol ∧ (∀ j, (v.u.P j).1 ≫ g = spm σ ≫ (u.u.P j).1) ∧ ∀ s, (v.Q s).1 ≫ g = spm σ ≫ (u.Q s).1
def ModuliHomProperty.Closed {i i' : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R] (P : ModuliHomProperty i i' R) : Prop :=
  ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s : R →+* T) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T) (φ : Hom u.X u'.X),
  ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i A) (v' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' A) (g : v.X.A ⟶ u.X.A)
    (g' : v'.X.A ⟶ u'.X.A) (φ' : Hom v.X v'.X), IsBaseChangeUpToBundles σ u v g → IsBaseChangeUpToBundles σ u' v' g' → Hom.m φ' ≫ g' = g ≫ Hom.m φ →
    (P A (σ.comp s) v v' φ' ↔ J ≤ RingHom.ker σ)
structure HomTripleScheme {i i' : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R] (S : MiddleDegreeVanishing.SG.Mod i R) (S' : MiddleDegreeVanishing.SG.Mod i' R) (P : ModuliHomProperty i i' R) where
  H : SmallScheme₄
  a₂ : H ⟶ S.M
  a₁ : H ⟶ S'.M
  ov : a₁ ≫ S'.π = a₂ ≫ S.π
  fin : IsFinite (pullback.lift a₁ a₂ ov)
  pt : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' T} (φ : Hom u.X u'.X),
    P T s u u' φ → (Sp T ⟶ H)
  pt₂ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u u'} φ (h : P T s u u' φ), pt s φ h ≫ a₂ = S.pt s u
  pt₁ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u u'} φ (h : P T s u u' φ), pt s φ h ≫ a₁ = S'.pt s u'
  surj : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) (u u') (z : Sp T ⟶ H), z ≫ a₂ = S.pt s u → z ≫ a₁ = S'.pt s u' →
    ∃ φ h, pt s (u := u) (u' := u') φ h = z
  inj : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u u'} φ φ' (h : P T s u u' φ) (h' : P T s u u' φ'),
    pt s φ h = pt s φ' h' → φ = φ'
  bc : ∀ {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] (s : R →+* T) (σ : T →+* T') {u u' v v'} φ φ' (h : P T s u u' φ)
    (h' : P T' (σ.comp s) v v' φ') (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A), IsBaseChangeUpToBundles σ u v g → IsBaseChangeUpToBundles σ u' v' g' →
    Hom.m φ' ≫ g' = g ≫ Hom.m φ → pt (σ.comp s) φ' h' = spm σ ≫ pt s φ h
def HomRep : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : MiddleDegreeVanishing.SG.Dat k) (i i' : MiddleDegreeVanishing.SG.Lev D) (R : Type) [CommRing R]
  [IsNoetherianRing R] (S : MiddleDegreeVanishing.SG.Mod i R) (S' : MiddleDegreeVanishing.SG.Mod i' R) (m : ℕ) (P : ModuliHomProperty i i' R), 0 < m → i.t = i'.t →
  IsUnit (i.n : R) → IsUnit (i'.n : R) → IsUnit (i.t : R) → P.Closed →
  (∀ (T : Type) [CommRing T] s u u' φ, P T s u u' φ → Mult (pcl u) (pcl u') φ m) → Nonempty (HomTripleScheme S S' P)
def MultiplierConditionClosed₃ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : MiddleDegreeVanishing.SG.Dat k) (i i' : MiddleDegreeVanishing.SG.Lev D) (R : Type) [CommRing R]
  (m : ℕ), ModuliHomProperty.Closed (i := i) (i' := i') (R := R) fun _ _ _ u u' φ => Mult (pcl u) (pcl u') φ m
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.MultiplierConditionClosed
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {R : Type} [CommRing R] {g : ℕ}
def multCl {X Y : AbS R g} (c : Pic X.A) (c' : Pic Y.A) (f : Hom X Y) (m : ℕ) : Pic (pullback X.f X.f) :=
  bil c' (Hom.app f _ (p1 X)) (Hom.app f _ (p2 X)) - m • bil c (p1 X) (p2 X)
theorem pullback_multiplierClass₂ {X Y : AbS R g} (c : Pic X.A) (c' : Pic Y.A) (f : Hom X Y) (m : ℕ) {T : SmallScheme₄}
    {t : T ⟶ Sp R} (x y : X.Pt t) :
    pbc (pair x y) (multCl c c' f m) = bil c' (Hom.app f _ x) (Hom.app f _ y) - m • bil c x y := by
  rw [multCl, map_sub, map_nsmul, picPullback_bil_eq_bil_res _ (pair_over x y), picPullback_bil_eq_bil_res _ (pair_over x y), ← Hom.app_res,
    ← Hom.app_res, res_pair_p1, res_pair_p2]
theorem isBirigidified_multCl {X Y : AbS R g} (c : Pic X.A) (c' : Pic Y.A) (f : Hom X Y) (m : ℕ) :
    IsBirigidified (multCl c c' f m) := fun T t x => by simp [pullback_multiplierClass₂]
theorem mult_iff {S : Type} [CommRing S] {φ : R →+* S} {X Y : AbS R g} {X' Y' : AbS S g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC φ X X' gX) (hY : IsBC φ Y Y' gY) {c : Pic X.A} {c' : Pic Y.A} {d : Pic X'.A}
    {d' : Pic Y'.A} (hd : pbc gX c - d ∈ Loc X'.f) (hd' : pbc gY c' - d' ∈ Loc Y'.f) {f : Hom X Y}
    {f' : Hom X' Y'} (ef : Hom.m f' ≫ gY = gX ≫ Hom.m f) (m : ℕ) :
    Mult d d' f' m ↔ TrivOn (multCl c c' f m) φ := by
  rw [trivOn_iff hX, eq_zero_iff_pair]
  have k : ∀ {Z : AbS R g} {Z' : AbS S g} {gZ : Z'.A ⟶ Z.A} (hZ : IsBC φ Z Z' gZ) {e : Pic Z.A} {e' : Pic Z'.A},
      pbc gZ e - e' ∈ Loc Z'.f → ∀ (T : SmallScheme₄) (t : T ⟶ Sp S) (x y : Z'.Pt t),
      bil e' x y = bil e (push hZ t x) (push hZ t y) := by
    intro Z Z' gZ hZ e e' he T t x y
    rw [← bil_push, eq_comm, ← sub_eq_zero, ← bil_sub]; exact bil_of_mem_loc he x y
  have kf : ∀ (T : SmallScheme₄) (t : T ⟶ Sp S) (x : X'.Pt t), push hY t (Hom.app f' t x) = Hom.app f _ (push hX t x) :=
    fun T t x => Subtype.ext (by
      show (x.1 ≫ Hom.m f') ≫ gY = (x.1 ≫ gX) ≫ Hom.m f
      rw [Category.assoc, ef, Category.assoc])
  simp only [Mult, picPullback_comp, pair_g2, pullback_multiplierClass₂, sub_eq_zero, k hX hd, k hY hd', kf]
end MiddleDegreeVanishing.MultiplierConditionClosed
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Cl
theorem multiplierConditionClosed_holds₂ : MultiplierConditionClosed₃ := by
  intro k _ _ D i i' R _ m T _ _ s u u' φ
  obtain ⟨I, hI⟩ := exists_ideal (MultiplierConditionClosed.isBirigidified_multCl (pcl u) (pcl u') φ m)
  refine ⟨I, fun A _ σ v v' gv gv' φ' hv hv' hφ => ?_⟩
  rw [← hI A σ]
  exact MultiplierConditionClosed.mult_iff hv.1 hv'.1
    ((locIso_iff _ (invertible_pullback gv u.u.pol_isInvertible) v.u.pol_isInvertible).1 hv.2.2.1)
    ((locIso_iff _ (invertible_pullback gv' u'.u.pol_isInvertible) v'.u.pol_isInvertible).1 hv'.2.2.1) hφ m
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.IdealCutOutCondition
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Md
theorem ideal_eq {T : Type} [CommRing T] {I J : Ideal T}
    (h : ∀ (A : Type) [CommRing A] (σ : T →+* A), I ≤ RingHom.ker σ ↔ J ≤ RingHom.ker σ) : I = J := by
  have h1 := (h (T ⧸ J) (Ideal.Quotient.mk J)).2 (by rw [Ideal.mk_ker])
  have h2 := (h (T ⧸ I) (Ideal.Quotient.mk I)).1 (by rw [Ideal.mk_ker])
  rw [Ideal.mk_ker] at h1 h2
  exact le_antisymm h1 h2
theorem fr_eq {Z : SmallScheme₄} (U : Z.affineOpens) : fr U = U.2.fromSpec := IsAffineOpen.isoSpec_inv_ι _
theorem ex_chart {Z : SmallScheme₄} (I : Z.IdealSheafData) (U : Z.affineOpens) :
    ∃ f : Sp (Γ(Z, U) ⧸ I.ideal U) ⟶ I.subscheme, IsOpenImmersion f ∧
      (∀ q, I.subschemeι.base q ∈ U.1 → q ∈ Set.range f.base) ∧
      f ≫ I.subschemeι = spm (Ideal.Quotient.mk (I.ideal U)) ≫ fr U := by
  have hop : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
  refine ⟨I.subschemeCover.f U, hop, fun q hq => ?_, (I.subschemeCover_map_subschemeι U).trans ?_⟩
  · have e := I.opensRange_subschemeCover_map U
    have : q ∈ (I.subschemeCover.f U).opensRange := by rw [e]; exact hq
    exact this
  · rw [I.glueDataObjι_ι, fr_eq]
theorem lift_iff {Z : SmallScheme₄} (I : Z.IdealSheafData) (U : Z.affineOpens) {C : Type} [CommRing C] (ρ : AffineOpenSections U →+* C) :
    (∃ y : Sp C ⟶ I.subscheme, y ≫ I.subschemeι = spm ρ ≫ fr U) ↔ I.ideal U ≤ RingHom.ker ρ := by
  obtain ⟨f, hop, he, hc⟩ := ex_chart I U
  constructor
  · rintro ⟨y, hy⟩
    have hr : Set.range y.base ⊆ Set.range f.base := by
      rintro _ ⟨q, rfl⟩
      refine he _ ?_
      show (y ≫ I.subschemeι).base q ∈ U.1
      rw [hy, fr_eq, Scheme.Hom.comp_apply]
      have h := Set.mem_range_self (f := U.2.fromSpec.base) ((spm ρ).base q)
      rw [U.2.range_fromSpec] at h
      exact h
    obtain ⟨ρ', hρ'⟩ := exists_specMap_eq (IsOpenImmersion.lift f y hr)
    have h1 : spm ρ' ≫ f = y := by rw [hρ']; exact IsOpenImmersion.lift_fac _ _ _
    have h2 : spm ρ ≫ fr U = spm (ρ'.comp (Ideal.Quotient.mk (I.ideal U))) ≫ fr U := by
      rw [← hy, ← h1, Category.assoc, hc, specMap_ringHom_comp₂, Category.assoc]
    have h3 : ρ = ρ'.comp (Ideal.Quotient.mk (I.ideal U)) := eq_of_specMap_eq₄ ((cancel_mono (fr U)).1 h2)
    intro a ha
    have h4 : ρ a = ρ' (Ideal.Quotient.mk (I.ideal U) a) := by rw [h3]; rfl
    show ρ a = 0
    rw [h4, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · intro h
    refine ⟨spm (Ideal.Quotient.lift (I.ideal U) ρ fun a ha => h ha) ≫ f, ?_⟩
    rw [Category.assoc, hc, ← Category.assoc, ← specMap_ringHom_comp₂]
    congr 2
variable {Z : SmallScheme₄} [IsLocallyNoetherian Z] (Q : ∀ {T : Type} [CommRing T], (Sp T ⟶ Z) → Prop)
  (hQ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z), ∃ J : Ideal T,
    ∀ (A : Type) [CommRing A] (σ : T →+* A), Q (spm σ ≫ z) ↔ J ≤ RingHom.ker σ)
include hQ
def ptIdeal {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Ideal T := (hQ z).choose
theorem ptIdeal_le_ker_iff {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) (A : Type) [CommRing A] (σ : T →+* A) :
    Q (spm σ ≫ z) ↔ ptIdeal Q hQ z ≤ RingHom.ker σ := (hQ z).choose_spec A σ
theorem ptIdeal_comp {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] (ψ : T →+* T')
    (z : Sp T ⟶ Z) : ptIdeal Q hQ (spm ψ ≫ z) = (ptIdeal Q hQ z).map ψ := ideal_eq fun A _ σ => by
  rw [← ptIdeal_le_ker_iff Q hQ (spm ψ ≫ z) A σ, ← Category.assoc, ← specMap_ringHom_comp₂, ptIdeal_le_ker_iff Q hQ z A, Ideal.map_le_iff_le_comap,
    RingHom.comap_ker]
theorem q_iff {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Q z ↔ ptIdeal Q hQ z = ⊥ := by
  have := ptIdeal_le_ker_iff Q hQ z T (RingHom.id T)
  rw [specMap_ringHom_id₆, Category.id_comp] at this
  rw [this, (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id, le_bot_iff]
theorem cutOut : ∃ (H : SmallScheme₄) (ι : H ⟶ Z), IsClosedImmersion ι ∧ ∀ {T : Type} [CommRing T] [IsNoetherianRing T]
    (z : Sp T ⟶ Z), (∃ y, y ≫ ι = z) ↔ Q z := by
  haveI hN : ∀ U : Z.affineOpens, IsNoetherianRing (AffineOpenSections U) := fun U => IsLocallyNoetherian.component_noetherian U
  have hmap : ∀ (U D : Z.affineOpens) (ρ : AffineOpenSections U →+* AffineOpenSections D), fr D = spm ρ ≫ fr U →
      (ptIdeal Q hQ (fr U)).map ρ = ptIdeal Q hQ (fr D) := fun U D ρ e => by rw [e, ptIdeal_comp Q hQ ρ (fr U)]
  have he : ∀ (U : Z.affineOpens) (f : Γ(Z, U)), fr (Z.affineBasicOpen f) =
      spm (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom ≫ fr U := fun U f => by
    rw [fr_eq, fr_eq]
    exact (IsAffineOpen.map_fromSpec U.2 (Z.affineBasicOpen f).2 (homOfLE (Z.basicOpen_le f)).op).symm
  let I : Z.IdealSheafData := { ideal := fun U => ptIdeal Q hQ (T := AffineOpenSections U) (fr U),
                                map_ideal_basicOpen := fun U f => hmap U (Z.affineBasicOpen f) _ (he U f) }
  have hI : ∀ U : Z.affineOpens, (I.ideal U : Ideal (AffineOpenSections U)) = ptIdeal Q hQ (fr U) := fun _ => rfl
  refine ⟨I.subscheme, I.subschemeι, inferInstance, fun {T _ _} z => ?_⟩
  have hN' : IsLocallyNoetherian (Sp T) := inferInstance
  have ch : ∀ (p : Sp T) (c : Ch z p ⊤) (ρ : AffineOpenSections c.U →+* c.C), spm ρ = c.s →
      (ptIdeal Q hQ (fr c.U)).map ρ = (ptIdeal Q hQ z).map c.φ ∧ IsNoetherianRing c.C := fun p c ρ hρ => by
    haveI : IsNoetherianRing c.C := UnitaryShimuraModels.Hf.noeth_of (spm c.φ)
    refine ⟨?_, inferInstance⟩
    rw [← ptIdeal_comp, ← ptIdeal_comp, hρ, c.w]
  constructor
  · rintro ⟨y, rfl⟩
    rw [q_iff Q hQ]
    refine (Submodule.eq_bot_iff _).2 fun t ht => ?_
    have h0 := affineChart_hom_ext (y ≫ I.subschemeι) ⊤ (fun _ => trivial)
      (m := spm (Polynomial.eval₂RingHom (Int.castRingHom T) t))
      (m' := spm (Polynomial.eval₂RingHom (Int.castRingHom T) 0)) fun p c => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq c.s
      obtain ⟨e, -⟩ := ch p c ρ hρ
      have h1 : I.ideal c.U ≤ RingHom.ker ρ := (lift_iff I c.U ρ).1 ⟨spm c.φ ≫ y, by
        rw [Category.assoc, hρ, c.w]⟩
      have h2 : (ptIdeal Q hQ (y ≫ I.subschemeι)).map c.φ = ⊥ := by
        rw [← e, ← hI]; exact (Ideal.map_eq_bot_iff_le_ker _).2 h1
      have h3 : c.φ t = 0 := by
        have : c.φ t ∈ (ptIdeal Q hQ (y ≫ I.subschemeι)).map c.φ := Ideal.mem_map_of_mem _ ht
        rwa [h2] at this
      have h4 : c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) t) =
          c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) 0) :=
        Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [h3])
      rw [← specMap_ringHom_comp₂, ← specMap_ringHom_comp₂, h4]
    have h1 := congrArg (fun f : Polynomial ℤ →+* T => f Polynomial.X) (eq_of_specMap_eq₄ h0)
    simpa using h1
  · intro hz
    have hb := (q_iff Q hQ z).1 hz
    let c : ∀ p, Ch z p ⊤ := fun p => (Ch.ex z p ⊤ trivial).some
    have hm : ∀ p, ∃ m : Sp (c p).C ⟶ I.subscheme, m ≫ I.subschemeι = spm (c p).φ ≫ z := fun p => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq (c p).s
      obtain ⟨e, -⟩ := ch p (c p) ρ hρ
      have h5 : ptIdeal Q hQ (fr (c p).U) ≤ RingHom.ker ρ :=
        (Ideal.map_eq_bot_iff_le_ker ρ).1 (e.trans (by rw [hb, Ideal.map_bot]))
      obtain ⟨y, hy⟩ := (lift_iff I (c p).U ρ).2 h5
      exact ⟨y, by rw [hy, hρ, (c p).w]⟩
    choose m hm using hm
    obtain ⟨n, hn⟩ := affineChart_exists_glue c m fun p q C _ α β h => by
      rw [← cancel_mono I.subschemeι, Category.assoc, Category.assoc, hm, hm, ← Category.assoc, h, Category.assoc]
    refine ⟨n, (cov c).hom_ext _ _ fun p => ?_⟩
    show spm (c p).φ ≫ n ≫ I.subschemeι = spm (c p).φ ≫ z
    rw [← Category.assoc, hn, hm]
end MiddleDegreeVanishing.IdealCutOutCondition
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.NoetherianPointIdeal
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Md MiddleDegreeVanishing.IdealCutOutCondition
theorem ideal_eq_of_le_ker_iff {T : Type} [CommRing T] [IsNoetherianRing T] {I J : Ideal T}
    (h : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A), I ≤ RingHom.ker σ ↔ J ≤ RingHom.ker σ) : I = J := by
  have h1 := (h (T ⧸ J) (Ideal.Quotient.mk J)).2 (by rw [Ideal.mk_ker])
  have h2 := (h (T ⧸ I) (Ideal.Quotient.mk I)).1 (by rw [Ideal.mk_ker])
  rw [Ideal.mk_ker] at h1 h2
  exact le_antisymm h1 h2
variable {Z : SmallScheme₄} [IsLocallyNoetherian Z] (Q : ∀ {T : Type} [CommRing T], (Sp T ⟶ Z) → Prop)
  (hQ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z), ∃ J : Ideal T,
    ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A), Q (spm σ ≫ z) ↔ J ≤ RingHom.ker σ)
include hQ
def pointIdeal₂ {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Ideal T := (hQ z).choose
theorem pointIdeal_le_ker_iff {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) (A : Type) [CommRing A] [IsNoetherianRing A]
    (σ : T →+* A) :
    Q (spm σ ≫ z) ↔ pointIdeal₂ Q hQ z ≤ RingHom.ker σ := (hQ z).choose_spec A σ
theorem pointIdeal_comp {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] (ψ : T →+* T')
    (z : Sp T ⟶ Z) : pointIdeal₂ Q hQ (spm ψ ≫ z) = (pointIdeal₂ Q hQ z).map ψ := ideal_eq_of_le_ker_iff fun A _ _ σ => by
  rw [← pointIdeal_le_ker_iff Q hQ (spm ψ ≫ z) A σ, ← Category.assoc, ← specMap_ringHom_comp₂, pointIdeal_le_ker_iff Q hQ z A, Ideal.map_le_iff_le_comap,
    RingHom.comap_ker]
theorem q_iff {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z) : Q z ↔ pointIdeal₂ Q hQ z = ⊥ := by
  have := pointIdeal_le_ker_iff Q hQ z T (RingHom.id T)
  rw [specMap_ringHom_id₆, Category.id_comp] at this
  rw [this, (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id, le_bot_iff]
theorem cutOutN : ∃ (H : SmallScheme₄) (ι : H ⟶ Z), IsClosedImmersion ι ∧ ∀ {T : Type} [CommRing T] [IsNoetherianRing T]
    (z : Sp T ⟶ Z), (∃ y, y ≫ ι = z) ↔ Q z := by
  haveI hN : ∀ U : Z.affineOpens, IsNoetherianRing (AffineOpenSections U) := fun U => IsLocallyNoetherian.component_noetherian U
  have hmap : ∀ (U D : Z.affineOpens) (ρ : AffineOpenSections U →+* AffineOpenSections D), fr D = spm ρ ≫ fr U →
      (pointIdeal₂ Q hQ (fr U)).map ρ = pointIdeal₂ Q hQ (fr D) := fun U D ρ e => by rw [e, pointIdeal_comp Q hQ ρ (fr U)]
  have he : ∀ (U : Z.affineOpens) (f : Γ(Z, U)), fr (Z.affineBasicOpen f) =
      spm (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op).hom ≫ fr U := fun U f => by
    rw [fr_eq, fr_eq]
    exact (IsAffineOpen.map_fromSpec U.2 (Z.affineBasicOpen f).2 (homOfLE (Z.basicOpen_le f)).op).symm
  let I : Z.IdealSheafData := { ideal := fun U => pointIdeal₂ Q hQ (T := AffineOpenSections U) (fr U),
                                map_ideal_basicOpen := fun U f => hmap U (Z.affineBasicOpen f) _ (he U f) }
  have hI : ∀ U : Z.affineOpens, (I.ideal U : Ideal (AffineOpenSections U)) = pointIdeal₂ Q hQ (fr U) := fun _ => rfl
  refine ⟨I.subscheme, I.subschemeι, inferInstance, fun {T _ _} z => ?_⟩
  have hN' : IsLocallyNoetherian (Sp T) := inferInstance
  have ch : ∀ (p : Sp T) (c : Ch z p ⊤) (ρ : AffineOpenSections c.U →+* c.C), spm ρ = c.s →
      (pointIdeal₂ Q hQ (fr c.U)).map ρ = (pointIdeal₂ Q hQ z).map c.φ ∧ IsNoetherianRing c.C := fun p c ρ hρ => by
    haveI : IsNoetherianRing c.C := UnitaryShimuraModels.Hf.noeth_of (spm c.φ)
    refine ⟨?_, inferInstance⟩
    rw [← pointIdeal_comp, ← pointIdeal_comp, hρ, c.w]
  constructor
  · rintro ⟨y, rfl⟩
    rw [q_iff Q hQ]
    refine (Submodule.eq_bot_iff _).2 fun t ht => ?_
    have h0 := affineChart_hom_ext (y ≫ I.subschemeι) ⊤ (fun _ => trivial)
      (m := spm (Polynomial.eval₂RingHom (Int.castRingHom T) t))
      (m' := spm (Polynomial.eval₂RingHom (Int.castRingHom T) 0)) fun p c => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq c.s
      obtain ⟨e, -⟩ := ch p c ρ hρ
      have h1 : I.ideal c.U ≤ RingHom.ker ρ := (lift_iff I c.U ρ).1 ⟨spm c.φ ≫ y, by
        rw [Category.assoc, hρ, c.w]⟩
      have h2 : (pointIdeal₂ Q hQ (y ≫ I.subschemeι)).map c.φ = ⊥ := by
        rw [← e, ← hI]; exact (Ideal.map_eq_bot_iff_le_ker _).2 h1
      have h3 : c.φ t = 0 := by
        have : c.φ t ∈ (pointIdeal₂ Q hQ (y ≫ I.subschemeι)).map c.φ := Ideal.mem_map_of_mem _ ht
        rwa [h2] at this
      have h4 : c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) t) =
          c.φ.comp (Polynomial.eval₂RingHom (Int.castRingHom T) 0) :=
        Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [h3])
      rw [← specMap_ringHom_comp₂, ← specMap_ringHom_comp₂, h4]
    have h1 := congrArg (fun f : Polynomial ℤ →+* T => f Polynomial.X) (eq_of_specMap_eq₄ h0)
    simpa using h1
  · intro hz
    have hb := (q_iff Q hQ z).1 hz
    let c : ∀ p, Ch z p ⊤ := fun p => (Ch.ex z p ⊤ trivial).some
    have hm : ∀ p, ∃ m : Sp (c p).C ⟶ I.subscheme, m ≫ I.subschemeι = spm (c p).φ ≫ z := fun p => by
      obtain ⟨ρ, hρ⟩ := exists_specMap_eq (c p).s
      obtain ⟨e, -⟩ := ch p (c p) ρ hρ
      have h5 : pointIdeal₂ Q hQ (fr (c p).U) ≤ RingHom.ker ρ :=
        (Ideal.map_eq_bot_iff_le_ker ρ).1 (e.trans (by rw [hb, Ideal.map_bot]))
      obtain ⟨y, hy⟩ := (lift_iff I (c p).U ρ).2 h5
      exact ⟨y, by rw [hy, hρ, (c p).w]⟩
    choose m hm using hm
    obtain ⟨n, hn⟩ := affineChart_exists_glue c m fun p q C _ α β h => by
      rw [← cancel_mono I.subschemeι, Category.assoc, Category.assoc, hm, hm, ← Category.assoc, h, Category.assoc]
    refine ⟨n, (cov c).hom_ext _ _ fun p => ?_⟩
    show spm (c p).φ ≫ n ≫ I.subschemeι = spm (c p).φ ≫ z
    rw [← Category.assoc, hn, hm]
end MiddleDegreeVanishing.HeckeCorrespondence.NoetherianPointIdeal
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels
def DvrLiftAfterLocalExtension {X Y : SmallScheme₄} (f : X ⟶ Y) : Prop :=
  ∀ (S : ValuativeCommSq f), IsDiscreteValuationRing S.R →
    ∃ (R' L' : Type) (_ : CommRing R') (_ : IsLocalRing R') (_ : Field L') (φ : S.R →+* R') (_ : IsLocalHom φ)
      (χ : S.K →+* L') (j : R' →+* L') (l : Sp R' ⟶ X),
      j.comp φ = χ.comp (algebraMap S.R S.K) ∧ spm j ≫ l = spm χ ≫ S.i₁ ∧ l ≫ f = spm φ ≫ S.i₂
namespace UniversallyClosedDvrLift

theorem dvrLiftAfterLocalExtension_of_isPullback {X Y X' Y' : SmallScheme₄} {f : X ⟶ Y} {f' : X' ⟶ Y'} {iX : X' ⟶ X} {iY : Y' ⟶ Y}
    (hP : IsPullback iX f' f iY) (H : DvrLiftAfterLocalExtension f) : DvrLiftAfterLocalExtension f' := by
  intro S hS
  let S' : ValuativeCommSq f :=
    { R := S.R
      K := S.K
      i₁ := S.i₁ ≫ iX
      i₂ := S.i₂ ≫ iY
      commSq := ⟨by simp only [Category.assoc, hP.w, reassoc_of% S.commSq.w]⟩ }
  obtain ⟨R', L', _, _, _, φ, _, χ, j, l, hc, h1, h2⟩ := H S' hS
  refine ⟨R', L', inferInstance, inferInstance, inferInstance, φ, inferInstance, χ, j,
    hP.lift l (spm φ ≫ S.i₂) (by simpa [S'] using h2), hc, ?_, hP.lift_snd _ _ _⟩
  apply hP.hom_ext
  · simp only [Category.assoc]; simpa [S'] using h1
  · simp only [Category.assoc]
    have e : spm j ≫ spm φ = spm χ ≫ spm (algebraMap S.R S.K) := by
      rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext1
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]; exact hc
    rw [hP.lift_snd, reassoc_of% e]; exact congrArg (spm χ ≫ ·) S.commSq.w.symm

theorem spec {C : Type} [CommRing C] [IsNoetherianRing C] {X : SmallScheme₄} (g : X ⟶ Sp C) [LocallyOfFiniteType g]
    (H : DvrLiftAfterLocalExtension g) : SpecializingMap g := by
  intro x t hxt
  by_cases hne : g x = t
  · exact ⟨x, specializes_rfl, hne⟩
  let q : Ideal C := (g x).asIdeal
  haveI : q.IsPrime := (g x).isPrime
  haveI := t.isPrime
  have hq : q ≤ t.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hxt
  let K₀ := FractionRing (C ⧸ q)
  let iK : C →+* K₀ := (algebraMap (C ⧸ q) K₀).comp (Ideal.Quotient.mk q)
  have hiK : RingHom.ker iK = q := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (C ⧸ q) K₀),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  let XK := pullback g (spm iK)
  haveI : JacobsonSpace XK := LocallyOfFiniteType.jacobsonSpace (pullback.snd g (spm iK))
  let pt : Sp K₀ := closedPoint K₀
  have hpt : g x = (spm iK) pt := by
    apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    show q = Ideal.comap iK (maximalIdeal K₀)
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField K₀), ← RingHom.ker_eq_comap_bot, hiK]
  obtain ⟨x', hx'1, -⟩ := Scheme.Pullback.exists_preimage_pullback x pt hpt
  obtain ⟨z', hz'cl, hz'c⟩ := nonempty_inter_closedPoints (Z := closure {x'}) ⟨x', subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  rw [mem_closedPoints_iff] at hz'c
  have hxz : x ⤳ (pullback.fst g (spm iK)) z' := by
    rw [← hx'1]
    exact (specializes_iff_mem_closure.mpr hz'cl).map (pullback.fst g _).continuous
  let L : Type := XK.residueField z'
  let ψ : CommRingCat.of K₀ ⟶ XK.residueField z' :=
    Spec.preimage (XK.fromSpecResidueField z' ≫ pullback.snd g (spm iK))
  have hψ : Spec.map ψ = XK.fromSpecResidueField z' ≫ pullback.snd g _ := Spec.map_preimage _
  haveI : IsClosedImmersion (XK.fromSpecResidueField z') := isClosed_singleton_iff_isClosedImmersion.mp hz'c
  have hfinψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hψ]
    exact (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr inferInstance
  obtain ⟨V, φC, hV, hcomm, hmax⟩ := _root_.UnitaryShimuraModels.Hf.exists_discreteValuationRing (L := L) q t.asIdeal hq (fun e => hne (PrimeSpectrum.ext e)) ψ.hom hfinψ
  have w : (XK.fromSpecResidueField z' ≫ pullback.fst g (spm iK)) ≫ g = spm (algebraMap V L) ≫ spm φC := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    exact hcomm
  obtain ⟨R', L'', _, _, _, φ, _, χ, j, l, -, hl₁, hl₂⟩ :=
    H (ValuativeCommSq.mk (R := V) (K := L) _ (spm φC) ⟨w⟩) hV
  dsimp only at hl₁ hl₂
  refine ⟨l (closedPoint R'), hxz.trans ?_, ?_⟩
  · have h1 : (pullback.fst g (spm iK)) z' = l (spm j (closedPoint L'')) := by
      rw [← Scheme.Hom.comp_apply, hl₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Scheme.fromSpecResidueField_apply]
    rw [h1]
    exact (specializes_closedPoint _).map l.continuous
  · rw [← Scheme.Hom.comp_apply, hl₂, Scheme.Hom.comp_apply]
    have e : (spm φ) (closedPoint R') = closedPoint V := IsLocalRing.comap_closedPoint φ
    rw [e]
    apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    exact hmax

theorem universallyClosed_of_dvrLiftAfterLocalExtension {C : Type} [CommRing C] [IsNoetherianRing C] {X : SmallScheme₄} (g : X ⟶ Sp C) [LocallyOfFiniteType g]
    [QuasiCompact g] (H : DvrLiftAfterLocalExtension g) : UniversallyClosed g := by
  apply AlgebraicGeometry.universallyClosed_of_forall_finite_isClosedMap_pullback_snd_mvPolynomial g
  intro ι _
  exact (isClosedMap_iff_specializingMap _).2 (spec _ (dvrLiftAfterLocalExtension_of_isPullback (IsPullback.of_hasPullback _ _) H))

theorem univ_closed {Q X : SmallScheme₄} (c : Q ⟶ X) [LocallyOfFiniteType c] [QuasiCompact c] [IsLocallyNoetherian X]
    (H : DvrLiftAfterLocalExtension c) : UniversallyClosed c := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun U : X.affineOpens => U.1) (iSup_affineOpens_eq_top X)
    fun U => ?_
  have := IsLocallyNoetherian.component_noetherian U
  let e := U.2.isoSpec
  have : LocallyOfFiniteType (c ∣_ U.1) := IsZariskiLocalAtTarget.restrict ‹_› U.1
  have : QuasiCompact (c ∣_ U.1) := IsZariskiLocalAtTarget.restrict ‹_› U.1
  have h1 := dvrLiftAfterLocalExtension_of_isPullback (isPullback_morphismRestrict c U.1).flip H
  have h2 : DvrLiftAfterLocalExtension (c ∣_ U.1 ≫ e.hom) :=
    dvrLiftAfterLocalExtension_of_isPullback (IsPullback.of_horiz_isIso (fst := 𝟙 _) (g := e.inv) ⟨by simp⟩) h1
  have : UniversallyClosed (c ∣_ U.1 ≫ e.hom) := universallyClosed_of_dvrLiftAfterLocalExtension _ h2
  have ee : c ∣_ U.1 = (c ∣_ U.1 ≫ e.hom) ≫ e.inv := by simp
  rw [ee]; infer_instance

end UniversallyClosedDvrLift
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG.ValuativeSection
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Hf
theorem sect {P X : SmallScheme₄} (π : P ⟶ X) [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π] [IsReduced X]
    [IsLocallyNoetherian X]
    (R : ∀ (T : Type) [CommRing T], (Sp T ⟶ P) → Prop)
    (bc : ∀ (T T' : Type) [CommRing T] [CommRing T'] [IsNoetherianRing T] [IsNoetherianRing T'] (φ : T →+* T') z,
      R T z → R T' (spm φ ≫ z))
    (fn : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] z z', R T z → R T z' → z ≫ π = z' ≫ π → z = z')
    {ι : Type} [Finite ι] (Ω : ι → Type) [∀ a, Field (Ω a)] (z : ∀ a, Sp (Ω a) ⟶ P)
    (hd : Dense (⋃ a, Set.range (z a ≫ π)))
    (loc : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (w : Sp T ⟶ P) (J : Set ι) (φ : ∀ b : J, T →+* Ω b),
      (∀ b, spm (φ b) ≫ w = z b) → (∀ t, (∀ b, φ b t = 0) → t = 0) → R T w)
    (ext : ∀ (Q : SmallScheme₄) (ι : Q ⟶ P) [IsClosedImmersion ι], (∀ (L : Type) [Field L] (w : Sp L ⟶ Q), R L (w ≫ ι)) →
      DvrLiftAfterLocalExtension (ι ≫ π)) :
    ∃ σ : X ⟶ P, σ ≫ π = 𝟙 X ∧ (∀ a, z a ≫ π ≫ σ = z a) ∧
      ∀ (k : Type) [Field k] (x : Sp k ⟶ X), R k (x ≫ σ) := by
  let g : ι → SmallScheme₄ := fun a => Sp (Ω a)
  let d : (∐ g : SmallScheme₄) ⟶ P := Sigma.desc z
  have hs : ∀ b : (∐ g : SmallScheme₄), ∃ a p, Sigma.ι g a p = b := fun b => (sigmaOpenCover g).exists_eq b
  haveI : Finite (∐ g : SmallScheme₄) := Finite.of_surjective (fun x : (Σ a, g a) => Sigma.ι g x.1 x.2)
    fun b => by obtain ⟨a, p, h⟩ := hs b; exact ⟨⟨a, p⟩, h⟩
  haveI : QuasiCompact d := ⟨fun U _ _ => (Set.toFinite _).isCompact⟩
  haveI : IsReduced (∐ g : SmallScheme₄) := by
    haveI : ∀ a, IsReduced ((sigmaOpenCover g).X a) := fun a => inferInstanceAs (IsReduced (Sp (Ω a)))
    exact IsReduced.of_openCover _ (sigmaOpenCover g)
  haveI : IsSchemeTheoreticallyDominant d.toImage := by
    rw [isSchemeTheoreticallyDominant_iff]
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : P.affineOpens => ⟨d.imageι ⁻¹ᵁ U, U.2.preimage _⟩) ?_ fun U => ?_
    · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
    · rw [Scheme.Hom.ker_apply]
      exact (RingHom.injective_iff_ker_eq_bot _).1 (d.toImage_app_injective U)
  haveI : IsReduced d.image := IsSchemeTheoreticallyDominant.isReduced d.toImage
  let z' : ∀ a, Sp (Ω a) ⟶ d.image := fun a => Sigma.ι g a ≫ d.toImage
  have hz' : ∀ a, z' a ≫ d.imageι = z a := fun a => by simp [z', d]
  have hd' : Dense (⋃ a, Set.range (z' a)) := d.toImage.denseRange.mono (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, p, rfl⟩ := hs b
    exact Set.mem_iUnion.2 ⟨a, p, Scheme.Hom.comp_apply _ _ _⟩)
  let c := d.imageι ≫ π
  haveI : IsLocallyNoetherian d.image := LocallyOfFiniteType.isLocallyNoetherian c
  have hR : ∀ (T : Type) [CommRing T] (w : Sp T ⟶ d.image) [IsOpenImmersion w], R T (w ≫ d.imageι) := by
    intro T _ w _
    have := noeth_of w
    obtain ⟨J, φ, h1, h2⟩ := fam_of_dense Ω z' hd' w
    exact loc T _ J φ (fun b => by rw [reassoc_of% (h1 b), hz']) h2
  have hR' : ∀ (T₀ T : Type) [CommRing T₀] [CommRing T] [IsNoetherianRing T] (w₀ : Sp T₀ ⟶ d.image)
      [IsOpenImmersion w₀] (w : Sp T ⟶ d.image), Set.range w ⊆ Set.range w₀ → R T (w ≫ d.imageι) := by
    intro T₀ T _ _ _ w₀ _ w h
    have := noeth_of w₀
    obtain ⟨φ, hφ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift w₀ w h)
    have := bc T₀ T φ _ (hR T₀ w₀)
    rwa [hφ, IsOpenImmersion.lift_fac_assoc] at this
  haveI : Mono c := by
    have : pullback.fst c c = pullback.snd c c := by
      haveI : IsLocallyNoetherian (pullback c c) := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst c c)
      refine Scheme.hom_ext_of_forall _ _ fun q => ?_
      obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff (pullback.fst c c q) ⊤ trivial
      obtain ⟨T₂, _, w₂, _, h₂, -⟩ := ex_aff (pullback.snd c c q) ⊤ trivial
      obtain ⟨T, _, w, _, h, h'⟩ := ex_aff q
        (pullback.fst c c ⁻¹ᵁ w₁.opensRange ⊓ pullback.snd c c ⁻¹ᵁ w₂.opensRange) ⟨h₁, h₂⟩
      have := noeth_of w
      refine ⟨w.opensRange, h, ?_⟩
      have e : w ≫ pullback.fst c c = w ≫ pullback.snd c c := by
        rw [← cancel_mono d.imageι]
        refine fn T _ _ (hR' T₁ T w₁ _ ?_) (hR' T₂ T w₂ _ ?_) ?_
        · rintro _ ⟨p, rfl⟩; rw [Scheme.Hom.comp_apply]; exact (h' ⟨p, rfl⟩).1
        · rintro _ ⟨p, rfl⟩; rw [Scheme.Hom.comp_apply]; exact (h' ⟨p, rfl⟩).2
        · simp only [Category.assoc]; rw [pullback.condition (f := c) (g := c)]
      rw [← w.isoOpensRange_inv_comp, Category.assoc, Category.assoc, e]
    exact ⟨fun a b h => by
      rw [← pullback.lift_fst a b h, this, pullback.lift_snd]⟩
  have hF : ∀ (L : Type) [Field L] (w : Sp L ⟶ d.image), R L (w ≫ d.imageι) := by
    intro L _ w
    obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff (w (closedPoint L)) ⊤ trivial
    refine hR' T₁ L w₁ _ ?_
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (closedPoint L)]
  haveI : UniversallyClosed c := UniversallyClosedDvrLift.univ_closed c (ext _ d.imageι hF)
  haveI : IsProper c := {}
  haveI : IsClosedImmersion c := (IsClosedImmersion.iff_isProper_and_mono c).2 ⟨inferInstance, inferInstance⟩
  haveI : IsDominant c := ⟨hd.mono (by
    intro y hy
    obtain ⟨a, p, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨z' a p, by rw [← Scheme.Hom.comp_apply, reassoc_of% (hz' a)]⟩)⟩
  haveI : IsIso c := isIso_of_isClosedImmersion_of_surjective c
  refine ⟨inv c ≫ d.imageι, by rw [Category.assoc]; exact IsIso.inv_hom_id c, fun a => ?_, fun k _ x => ?_⟩
  · rw [← hz' a, Category.assoc, ← Category.assoc d.imageι, IsIso.hom_inv_id_assoc]
  · obtain ⟨T₁, _, w₁, _, h₁, -⟩ := ex_aff ((x ≫ inv c) (closedPoint k)) ⊤ trivial
    rw [← Category.assoc]
    refine hR' T₁ k w₁ _ ?_
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (closedPoint k)]
end MiddleDegreeVanishing.SG.ValuativeSection
end
end
