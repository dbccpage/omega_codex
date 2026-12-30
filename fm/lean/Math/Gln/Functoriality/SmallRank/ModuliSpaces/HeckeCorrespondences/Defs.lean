import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
structure Cx : Type 1 where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  D : Dat k
  i : Lev D
  L : SplitPlaceIdempotents₂ D.O D.I
  O₀ : Type
  [cr : CommRing O₀]
  [dom : IsDomain O₀]
  [dvr : IsDiscreteValuationRing O₀]
  [cz : CharZero O₀]
  s₀ : 𝓞 k →+* O₀
  inj : Function.Injective s₀
  ok : i.Ok s₀
  ov : OvL L s₀
  hn : ¬ L.l ∣ i.n
  ht : ¬ L.l ∣ i.t
  hm : ¬ L.l ∣ i.m
  S : Sh i s₀
  [sm : SmoothOfRelativeDimension D.g S.f]
  Xb : SmallScheme₄
  fb : Xb ⟶ Sp O₀
  proj : EtaleCohomologyTheory.IsProj fb
  j : S.X ⟶ Xb
  [op : IsOpenImmersion j]
  jf : j ≫ fb = S.f
attribute [instance] Cx.fk Cx.nk Cx.cr Cx.dom Cx.dvr Cx.cz Cx.sm Cx.op
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T]
abbrev underlyingSchemeWithAction (u : NaiveModuliObject₃ i T) : AbelianSchemeWithAction₂ D.O T D.g := ⟨u.X, u.ι⟩
def Lvl (m : ℕ) (u u' : NaiveModuliObject₃ i T) (φ : Hom u.X u'.X) : Prop :=
  (∀ j, Hom.app φ _ (show u.X.Pt (𝟙 _) from u.u.P j) = m • (show u'.X.Pt (𝟙 _) from u'.u.P j)) ∧
    ∀ s, Hom.app φ _ (u.Q s) = m • u'.Q s
def TyL (L : SplitPlaceIdempotents₂ D.O D.I) (w : D.I) (j : ℕ) (u u' : NaiveModuliObject₃ i T) (φ : Hom u.X u'.X) : Prop :=
  L.IsHeckeTypeIsogeny w j (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') φ ∧ Lvl L.l u u' φ
end
namespace Cx
variable (c : Cx)
def At {T : Type} [CommRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject₃ c.i T) : Prop := x ≫ c.S.c = c.S.pt s u
def IsImageOfInfiniteLevelPoint {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)) (x : Sp Ω ⟶ c.S.X) : Prop :=
  ∃ u, IsImageAtLevel₃ c.i p u ∧ c.At s x u
end Cx
def IsLevelImageBy {k : Type} [Field k] [NumberField k] {D : Dat k} (i : Lev D) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (p : InfiniteLevelPoint₃ D s)
    (u : NaiveModuliObject₃ i Ω) (θ : Hom p.X u.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
    (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1
def IsAttachedIsogeny₂ {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (m : ℕ) (δ : D.G)
    (p p' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω) (φ : Hom u.X u'.X) : Prop :=
  ∃ (θ : Hom p.X u.X) (θ' : Hom p'.X u'.X), IsLevelImageBy i p u θ ∧ IsLevelImageBy i p' u' θ' ∧
    ∀ y, Hom.app φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))
structure HeckeCorrespondenceScheme₂ (c : Cx) (w : c.D.I) (j : ℕ) : Type 1 where
  C : SmallScheme₄
  c₁ : C ⟶ c.S.X
  c₂ : C ⟶ c.S.X
  ov : c₁ ≫ c.S.f = c₂ ≫ c.S.f
  fin : IsFinite (pullback.lift c₁ c₂ ov)
  flat : Flat (c₂ ≫ c.S.f)
  red : IsReduced C
  Rep : ∀ {T : Type} [CommRing T] (_ : c.O₀ →+* T) (_ : Sp T ⟶ C) (u u' : NaiveModuliObject₃ c.i T), Hom u.X u'.X → Prop
  at₂ : ∀ {T : Type} [CommRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ → c.At s (z ≫ c₂) u
  at₁ : ∀ {T : Type} [CommRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ → c.At s (z ≫ c₁) u'
  ex : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) z u u', c.At s (z ≫ c₂) u → c.At s (z ≫ c₁) u' →
    ∃ φ, Rep s z u u' φ
  eq_iff : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T} {z z' u u' φ φ'}, Rep s z u u' φ →
    Rep s z' u u' φ' → (z = z' ↔ φ = φ')
  bc : ∀ {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] {s : c.O₀ →+* T} (σ : T →+* T')
    {z u u' φ} (v v' : NaiveModuliObject₃ c.i T') (φ' : Hom v.X v'.X) (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A), Rep s z u u' φ →
    IsBaseChangeUpToBundles σ u v g → IsBaseChangeUpToBundles σ u' v' g' → Hom.m φ' ≫ g' = g ≫ Hom.m φ → Rep (σ.comp s) (spm σ ≫ z) v v' φ'
  atPlace₃ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ →
    c.L.AtW w 1 (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') φ ∧ Lvl c.L.l u u' φ ∧
      c.L.DividesAtPlace₂ (c.L.c w) (X := underlyingSchemeWithAction u) (Y₁ := underlyingSchemeWithAction u) (Y₂ := underlyingSchemeWithAction u') (c.L.mul (underlyingSchemeWithAction u) 1) φ
  typ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ →
    TyL c.L w j u u' φ
  gen : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (x x' : Sp Ω ⟶ c.S.X) u u' φ,
    Function.Injective s → c.At s x u → c.At s x' u' → TyL c.L w j u u' φ → ∃ z, Rep s z u u' φ
def ObjAt : Prop := ∀ c : Cx,
  (∀ (T : Type) [CommRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X), x ≫ c.S.f = spm s → ∃ u, c.At s x u) ∧
  (∀ (T : Type) [CommRing T] (s : c.O₀ →+* T) x u, c.At s x u → x ≫ c.S.f = spm s) ∧
  (∀ (T T' : Type) [CommRing T] [CommRing T'] (s : c.O₀ →+* T) (σ : T →+* T') x u v, c.At s x u →
    (c.At (σ.comp s) (spm σ ≫ x) v ↔ ∃ g, IsBaseChangeUpToBundles σ u v g)) ∧
  (∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) x u, c.At s x u →
    KottwitzCondition₃ c.D (s.comp c.s₀) u.X u.ι ∧ KEq u.X u.u.pol c.i.t ∧ IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t) ∧
  (∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) x x' u u' (θ : Hom u.X u'.X) (m : ℕ), c.At s x u →
    c.At s x' u' → IsIso (Hom.m θ) → IsOrderLinearHom u.ι u'.ι θ → Mult (pcl u) (pcl u') θ 1 →
    Lvl (c.L.l ^ m) u u' (c.L.l ^ m • θ) → x = x' ∧ IsBaseChangeUpToBundles (RingHom.id T) u' u (Hom.m θ)) ∧
  (∀ (T : Type) [CommRing T] (u v : NaiveModuliObject₃ c.i T) (s : c.O₀ →+* T) (g : v.X.A ⟶ u.X.A), IsBaseChangeUpToBundles (RingHom.id T) u v g →
    ∃ θ : Hom v.X u.X, Hom.m θ = g ∧ IsIso g ∧ IsOrderLinearHom v.ι u.ι θ ∧ Mult (pcl v) (pcl u) θ 1 ∧ Lvl 1 v u θ) ∧
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (s : c.O₀ →+* κ) [IsLocalHom s] x u, c.At s x u → c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u)
def IsogMult : Prop := ∀ (O : Type) [CommRing O] [StarRing O] (T : Type) [CommRing T] [IsNoetherianRing T] (g : ℕ)
  (X Y : AbelianSchemeWithAction₂ O T g) (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) (c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A) (t m : ℕ) (φ : Hom X.X Y.X), 0 < t → 0 < m →
  IsPol X c t → Mult c c' φ m → ∃ ψ : Hom Y.X X.X, Hom.comp ψ φ = (t * m) • Hom.id X.X
def HensExt : Prop := ∀ (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T],
  ∃ (T' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsDiscreteValuationRing T') (_ : HenselianLocalRing T')
    (φ : T →+* T'), IsLocalHom φ ∧ Function.Injective φ
def IsogenyLatticeDictionary₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (L : SplitPlaceIdempotents₂ D.O D.I) (w : D.I)
  (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : LocalDataAtPlace₂ D L w v) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (j : ℕ), ¬ L.l ∣ i.n → ¬ L.l ∣ i.t → ¬ L.l ∣ i.m → IsUnit (s D.dis) → 1 ≤ j → j ≤ 4 →
  (∀ a : LocalGL4 v, lw.inc a ∈ i.K ↔ a ∈ KLf v) ∧
  (∀ a ∈ i.K, ∃ b ∈ KLf v, ∀ δ, Commute (a * (lw.inc b)⁻¹) (lw.inc δ)) ∧
  (∀ (p p' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω), ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, Rel (lw.inc δ) p p' → IsImageAtLevel₃ i p u → IsImageAtLevel₃ i p' u' →
    ∃ φ, IsAttachedIsogeny₂ L.l (lw.inc δ) p p' u u' φ) ∧
  (∀ (p p' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω) φ, ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, Rel (lw.inc δ) p p' → IsAttachedIsogeny₂ L.l (lw.inc δ) p p' u u' φ →
    TyL L w j u u' φ) ∧
  (∀ (p : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω) φ, IsImageAtLevel₃ i p u → u'.Adm s → TyL L w j u u' φ →
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∃ p', Rel (lw.inc δ) p p' ∧ IsAttachedIsogeny₂ L.l (lw.inc δ) p p' u u' φ) ∧
  ∀ (p p' q q' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω) φ φ' (δ δ' : D.G), Rel δ p p' → Rel δ' q q' → IsAttachedIsogeny₂ L.l δ p p' u u' φ →
    IsAttachedIsogeny₂ L.l δ' q q' u u' φ' → (φ = φ' ↔ ∃ a ∈ i.K, Rel a p q ∧ δ⁻¹ * a * δ' ∈ i.K)
def HeckeCorrespondenceExists₃ : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ), j ≤ 4 → Nonempty (HeckeCorrespondenceScheme₂ c w j)
def HeckeCorrLegsProper : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme₂ c w j), IsProper J.c₁ ∧ IsProper J.c₂
def HeckeCorrLegsFiniteEtale : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme₂ c w j) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (_ : LocalDataAtPlace₂ c.D c.L w v) (K : Type) [Field K] [CharZero K] (s : c.O₀ →+* K) (Xe Ce : SmallScheme₄) (g : Xe ⟶ c.S.X) (fe : Xe ⟶ Sp K)
  (gC : Ce ⟶ J.C) (d : Ce ⟶ Xe), 1 ≤ j → j ≤ 4 → Function.Injective s → IsPullback g fe c.S.f (spm s) →
  (IsPullback gC d J.c₂ g ∨ IsPullback gC d J.c₁ g) → IsFinite d ∧ Etale d
def HeckeCorrTopLegsIso : Prop := ∀ (c : Cx) (w : c.D.I) (J : HeckeCorrespondenceScheme₂ c w 4) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (_ : LocalDataAtPlace₂ c.D c.L w v), IsIso J.c₁ ∧ IsIso J.c₂
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
def MultiplierQuasiInverse : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (u u' : NaiveModuliObject₃ i Ω) (φ : Hom u.X u'.X) (m : ℕ), IsUnit (s D.dis) → u.Adm s → u'.Adm s → 0 < m →
  Mult (pcl u) (pcl u') φ m → ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = m • Hom.id u.X
def IsogenyAtPlaceIffClosedConditions : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type)
  [Fintype W] (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (T : Type) [CommRing T] [IsNoetherianRing T] (w : W) (t : ℕ) (X Y : AbelianSchemeWithAction₂ O T g)
  (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) (c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A) (φ : Hom X.X Y.X), ¬ L.l ∣ t → IsPol X c t → IsPol Y c' t →
  (∀ ψ : Hom Y.X X.X, IsOrderLinearHom X.i Y.i φ → Mult c c' φ (L.l ^ 2) → Hom.comp ψ φ = L.l ^ 2 • Hom.id X.X →
    Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w)))) →
    L.AtW w 1 c c' φ ∧ L.DividesAtPlace₂ (L.c w) (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ ∧ L.DividesAtPlace₂ w (Y₁ := Y) (Y₂ := X) φ (L.mul X 1)) ∧
  ∀ j, L.IsHeckeTypeIsogeny w j c c' φ → Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w))))
def DegreeAtPlaceLocallyConstant : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type)
  [Fintype W] (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (T : Type) [CommRing T] [IsNoetherianRing T] (w : W) (X Y : AbelianSchemeWithAction₂ O T g)
  (φ : Hom X.X Y.X), IsLinearWithQuasiInverse φ → ∃ deg : PrimeSpectrum T → ℕ, IsLocallyConstant deg ∧
    ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (σ : T →+* A) (X' Y' : AbelianSchemeWithAction₂ O A g) (a : X'.X.A ⟶ X.X.A)
      (b : Y'.X.A ⟶ Y.X.A) (φ' : Hom X'.X Y'.X), IsActionBaseChange₂ σ X X' a → IsActionBaseChange₂ σ Y Y' b → Hom.m φ' ≫ b = a ≫ Hom.m φ →
      L.HasDegreeAtPlace w φ' (deg (PrimeSpectrum.comap σ (closedPoint A)))
def QuasiInverseIsLocal : Prop := ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (g : ℕ) (X Y : AbS T g) (φ : Hom X Y) (ψ₀ : Hom Y X)
  (n m : ℕ), 0 < n → Hom.comp ψ₀ φ = n • Hom.id X →
  (∀ x : T, x ≠ 0 → ∃ (A : Type) (_ : CommRing A) (σ : T →+* A) (X' Y' : AbS A g) (a : X'.A ⟶ X.A) (b : Y'.A ⟶ Y.A)
    (φ' : Hom X' Y') (ψ' : Hom Y' X'), σ x ≠ 0 ∧ IsBC σ X X' a ∧ IsBC σ Y Y' b ∧ Hom.m φ' ≫ b = a ≫ Hom.m φ ∧
    Hom.comp ψ' φ' = m • Hom.id X') → ∃ ψ : Hom Y X, Hom.comp ψ φ = m • Hom.id X
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
structure Cy : Type 1 extends Cx where
  Ω : Type
  [fΩ : Field Ω]
  [ac : IsAlgClosed Ω]
  [czΩ : CharZero Ω]
  𝒪 : ValuationSubring Ω
  [tr : EtaleCohomologyTheory.Trait 𝒪 Ω]
  r : O₀ →+* 𝒪
  [loc : IsLocalHom r]
  rinj : Function.Injective r
  alg : ∀ x : Ω, IsAlgebraic (𝒪.subtype.comp r).range x
  algQ : Algebra.IsAlgebraic ℚ Ω
  nf : HasValuesInNumberField r
  lws : ∀ w, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : AutomorphyLiftingStatement.Pl E), Nonempty (LocalDataAtPlace₂ D L w v)
  A : SmoothAmbientOverTrait 𝒪 Ω D.g
  a : A.X ⟶ S.X
  sq : IsPullback a A.f S.f (spm r)
attribute [instance] Cy.fΩ Cy.ac Cy.czΩ Cy.tr Cy.loc
namespace Cy
variable (c : Cy)
abbrev κ : Type := ResidueField c.𝒪
abbrev sκ : c.O₀ →+* c.κ := (residue c.𝒪).comp c.r
abbrev sΩ : c.O₀ →+* c.Ω := c.𝒪.subtype.comp c.r
abbrev sT (T : Type) [CommRing T] [Algebra c.κ T] : c.O₀ →+* T := (algebraMap c.κ T).comp c.sκ
abbrev ia : c.A.Xs ⟶ c.S.X := c.A.i ≫ c.a
def AtK (x : c.A.Pts) (u : NaiveModuliObject₃ c.i c.κ) : Prop := c.toCx.At c.sκ (x.1 ≫ c.ia) u
def Has (Q : AbelianSchemeWithAction₂ c.D.O c.κ c.D.g → Prop) : Set (RationalPointOver c.A.fs) := {x | ∃ u, c.AtK x u ∧ Q (underlyingSchemeWithAction u)}
def NonordinaryStratum (w : c.D.I) : Set (RationalPointOver c.A.fs) := c.Has fun X => ¬ c.L.IsOrdinaryAt₂ w X
def BasicStratum₂ (w : c.D.I) : Set (RationalPointOver c.A.fs) := c.Has fun X => c.L.Bas w X
def PS (w : c.D.I) : Set (RationalPointOver c.A.fs) := c.Has fun X => c.L.SSp w X
def clo (P : Set (RationalPointOver c.A.fs)) : Set c.A.Xs := closure (RationalPointOver.pt '' P)
end Cy
def OrdSymC : Prop := ∀ (c : Cy) (w : c.D.I) (x : c.A.Pts) (u : NaiveModuliObject₃ c.i c.κ), c.AtK x u →
  (c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u) ↔ c.L.IsOrdinaryAt₂ (c.L.c w) (underlyingSchemeWithAction u))
def PtClosed {κ : Type} [Field κ] {X : SmallScheme₄} {f : X ⟶ Sp κ} (P : Set (RationalPointOver f)) : Prop :=
  ∀ y : RationalPointOver f, y ∉ P → ∃ U : X.Opens, y.pt ∈ U ∧ ∀ x : RationalPointOver f, x.pt ∈ U → x ∉ P
def StrEq : Prop := ∀ (c : Cy) (w : c.D.I), PtClosed (c.NonordinaryStratum w) ∧ PtClosed (c.BasicStratum₂ w) ∧ PtClosed (c.PS w) ∧
  ∀ y ∈ c.BasicStratum₂ w, y ∉ c.PS w → LocEq c.A.fs (c.clo (c.BasicStratum₂ w)) y 3
def LineMat : Prop := ∀ (c : Cy) (w : c.D.I) (J : HeckeCorrespondenceScheme₂ c.toCx w 1) (x' : c.A.Pts) (u₀ : NaiveModuliObject₃ c.i c.κ) (d : u₀.X.Lie)
  (b : Fin 2 → d.V) (G₀ : SmallScheme₄) (e : G₀ ⟶ J.C) (p₀ : G₀ ⟶ Sp c.κ) (ln : RationalPointOver p₀ → Fin 2 → c.κ), c.AtK x' u₀ →
  c.L.SSp w (underlyingSchemeWithAction u₀) → LinearIndependent c.κ b → Submodule.span c.κ (Set.range b) = c.L.LieAtPlace (c.L.c w) (underlyingSchemeWithAction u₀) d →
  IsPullback e p₀ J.c₂ (x'.1 ≫ c.ia) →
  (∀ (z : RationalPointOver p₀) u' φ, J.Rep c.sκ (z.1 ≫ e) u₀ u' φ →
    c.L.IsLine w (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u') d φ (Submodule.span c.κ {ln z 0 • b 0 + ln z 1 • b 1})) →
  ∀ z₀ : RationalPointOver p₀, ∃ (T : Type) (_ : CommRing T) (_ : Algebra c.κ T) (u : Sp T ⟶ G₀) (_ : IsOpenImmersion u)
    (r : ℕ) (N : Matrix (Fin r) (Fin 2) T), z₀.pt ∈ Set.range u ∧ u ≫ p₀ = spm (algebraMap c.κ T) ∧
    ∀ (σ : T →ₐ[c.κ] c.κ) (z : RationalPointOver p₀), z.1 = spm σ.toRingHom ≫ u → ∀ v : Fin 2 → c.κ,
      (N.map σ).mulVec v = 0 ↔ ∃ a : c.κ, v = a • ln z
abbrev FTy (c : Cx) (w : c.D.I) {T : Type} [CommRing T] (u u' : NaiveModuliObject₃ c.i T) (φ : Hom u.X u'.X) : Prop :=
  c.L.IsFrobeniusType₂ w (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') φ
structure FrobeniusSectionData₃ (c : Cy) (w : c.D.I) (J : HeckeCorrespondenceScheme₂ c.toCx w 2) where
  F : c.A.Xs ⟶ c.A.Xs
  ov : F ≫ c.A.fs = c.A.fs
  frobeniusIsProper : IsProper F
  sF : c.A.Xs ⟶ J.C
  s₂ : sF ≫ J.c₂ = c.ia
  s₁ : sF ≫ J.c₁ = F ≫ c.ia
  ft : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra c.κ T] (x : Sp T ⟶ c.A.Xs) u u' φ,
    J.Rep (c.sT T) (x ≫ sF) u u' φ → FTy c.toCx w u u' φ
  uniq : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra c.κ T] (x : Sp T ⟶ c.A.Xs)
    (z : Sp T ⟶ J.C) u u' φ, J.Rep (c.sT T) z u u' φ → FTy c.toCx w u u' φ → z ≫ J.c₂ = x ≫ c.ia → z = x ≫ sF
def FEx : Prop := ∀ (c : Cy) (w : c.D.I) (J : HeckeCorrespondenceScheme₂ c.toCx w 2),
  Dense (RationalPointOver.pt '' {x : RationalPointOver c.A.fs | ∃ z u u' φ, J.Rep c.sκ z u u' φ ∧ FTy c.toCx w u u' φ ∧ z ≫ J.c₂ = x.1 ≫ c.ia}) →
  Nonempty (FrobeniusSectionData₃ c w J)
def FrobeniusRadicial₂ : Prop := ∀ (c : Cy) (w : c.D.I) (J : HeckeCorrespondenceScheme₂ c.toCx w 2) (Φ : FrobeniusSectionData₃ c w J) (T : Type) [CommRing T] [IsNoetherianRing T]
  [IsLocalRing T] [Algebra c.κ T] (σ : T →+* T) (x₁ x₂ : Sp T ⟶ c.A.Xs), (∀ a, σ a = a ^ c.L.l) →
  x₁ ≫ c.A.fs = spm (algebraMap c.κ T) → x₂ ≫ c.A.fs = spm (algebraMap c.κ T) → x₁ ≫ Φ.F = x₂ ≫ Φ.F →
  spm σ ≫ x₁ = spm σ ≫ x₂
def KernelConditionOpenAtOrdinary : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type)
  [Fintype W] (L : SplitPlaceIdempotents₂ O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (T : Type) [CommRing T] [IsLocalRing T] [Algebra κ T]
  [Module.Finite κ T] (π : T →ₐ[κ] κ) (w : W) (X Y : AbelianSchemeWithAction₂ O T g) (X₀ Y₀ : AbelianSchemeWithAction₂ O κ g) (a : X₀.X.A ⟶ X.X.A) (b : Y₀.X.A ⟶ Y.X.A)
  (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) (c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A) (φ : Hom X.X Y.X) (φ₀ : Hom X₀.X Y₀.X), (L.l : κ) = 0 →
  IsActionBaseChange₂ π.toRingHom X X₀ a → IsActionBaseChange₂ π.toRingHom Y Y₀ b → Hom.m φ₀ ≫ b = a ≫ Hom.m φ → L.HasHeightFourDimensionTwo X₀ → L.IsOrdinaryAt₂ w X₀ → L.IsHeckeTypeIsogeny w 2 c c' φ →
  L.IsFrobeniusType₂ w (_root_.UnitaryShimuraModels.Cl.pbc a c) (_root_.UnitaryShimuraModels.Cl.pbc b c') φ₀ → L.IsFrobeniusType₂ w c c' φ
def FibDim : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (V U : SmallScheme₄) (f : U ⟶ Sp κ) [LocallyOfFiniteType f]
  (a : V ⟶ U) [LocallyOfFiniteType a] (S : Set U) (Z : Set V) (m r : ℕ), IsClosed Z → EtaleCohomologyTheory.TrLe f S m → a '' Z ⊆ S →
  (∀ (x : RationalPointOver f) (G₀ : SmallScheme₄) (e : G₀ ⟶ V) (p₀ : G₀ ⟶ Sp κ), x.pt ∈ a '' Z → IsPullback e p₀ a x.1 → EtaleCohomologyTheory.TrLe p₀ Set.univ r) →
  EtaleCohomologyTheory.TrLe (a ≫ f) Z (m + r)
def LineDim : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (G₀ : SmallScheme₄) (p₀ : G₀ ⟶ Sp κ) [LocallyOfFiniteType p₀]
  (ln : RationalPointOver p₀ → Fin 2 → κ), (∀ z, ln z ≠ 0) → (∀ z z' (a : κ), ln z' = a • ln z → z = z') →
  (∀ z₀ : RationalPointOver p₀, ∃ (T : Type) (_ : CommRing T) (_ : Algebra κ T) (u : Sp T ⟶ G₀) (_ : IsOpenImmersion u)
    (r : ℕ) (N : Matrix (Fin r) (Fin 2) T), z₀.pt ∈ Set.range u ∧ u ≫ p₀ = spm (algebraMap κ T) ∧
    ∀ (σ : T →ₐ[κ] κ) (z : RationalPointOver p₀), z.1 = spm σ.toRingHom ≫ u → ∀ v : Fin 2 → κ,
      (N.map σ).mulVec v = 0 ↔ ∃ a : κ, v = a • ln z) → EtaleCohomologyTheory.TrLe p₀ Set.univ 1
def IsBaseChangeHeckeCorr {c : Cy} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c.toCx w j) (T : GenericallyEtaleCorrespondence c.A) : Prop :=
  ∃ b : T.C ⟶ J.C, IsPullback b T.c₂ J.c₂ c.a ∧ T.c₁ ≫ c.a = b ≫ J.c₁
def HeckeCorrIntegralPoints : Prop := ∀ (c : Cy) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme₂ c.toCx w j) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (_ : LocalDataAtPlace₂ c.D c.L w v), 1 ≤ j → j ≤ 4 → (∃ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr J T) ∧
  (∀ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr J T → (∀ x' x : c.A.Pts, T.Rel x' x ↔
      ∃ z : Sp c.κ ⟶ J.C, z ≫ J.c₁ = x'.1 ≫ c.ia ∧ z ≫ J.c₂ = x.1 ≫ c.ia) ∧
    ∀ y : c.A.Lifts, ∃ e : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} ≃
        {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a},
      ∀ z (y' : c.A.Lifts), z.1 ≫ T.c₁ = y'.1 ↔ (e z).1 ≫ J.c₁ = spm c.𝒪.subtype ≫ y'.1 ≫ c.a) ∧
  (∀ z : Sp c.κ ⟶ J.C, z ≫ J.c₂ ≫ c.S.f = spm c.sκ →
    ∃ y : Sp c.𝒪 ⟶ J.C, y ≫ J.c₂ ≫ c.S.f = spm c.r ∧ spm (residue c.𝒪) ≫ y = z) ∧
  ∀ (z : Sp c.Ω ⟶ J.C) (y : Sp c.𝒪 ⟶ c.S.X), y ≫ c.S.f = spm c.r →
    (z ≫ J.c₂ = spm c.𝒪.subtype ≫ y → ∃! z' : Sp c.𝒪 ⟶ J.C, spm c.𝒪.subtype ≫ z' = z ∧ z' ≫ J.c₂ = y) ∧
    (z ≫ J.c₁ = spm c.𝒪.subtype ≫ y → ∃! z' : Sp c.𝒪 ⟶ J.C, spm c.𝒪.subtype ≫ z' = z ∧ z' ≫ J.c₁ = y)
def IsPt {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j) {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (δ : c.D.G) (z : Sp Ω ⟶ J.C)
    (p p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)) : Prop :=
  Rel δ p p' ∧ ∃ u u' φ, IsAttachedIsogeny₂ c.L.l δ p p' u u' φ ∧ J.Rep s z u u' φ
def HeckeCorrGeometricPoints : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme₂ c w j) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (lw : LocalDataAtPlace₂ c.D c.L w v) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω), 1 ≤ j → j ≤ 4 →
  Function.Injective s → ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j,
  (∀ p p', Rel (lw.inc δ) p p' → ∃! z, IsPt J s (lw.inc δ) z p p') ∧
  (∀ z p p', IsPt J s (lw.inc δ) z p p' → c.IsImageOfInfiniteLevelPoint s p (z ≫ J.c₂) ∧ c.IsImageOfInfiniteLevelPoint s p' (z ≫ J.c₁)) ∧
  (∀ z : Sp Ω ⟶ J.C, z ≫ J.c₂ ≫ c.S.f = spm s → ∃ p p', IsPt J s (lw.inc δ) z p p') ∧
  (∀ (z : Sp Ω ⟶ J.C) p, c.IsImageOfInfiniteLevelPoint s p (z ≫ J.c₂) → ∃ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∃ p', IsPt J s (lw.inc δ') z p p') ∧
  ∀ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∀ z z' p p' q q', IsPt J s (lw.inc δ) z p p' → IsPt J s (lw.inc δ') z' q q' →
    (z = z' ↔ ∃ a ∈ c.i.K, Rel a p q ∧ (lw.inc δ)⁻¹ * a * lw.inc δ' ∈ c.i.K)
def CorLoc : Prop := ∀ (c : Cy) (ι : Type) [Fintype ι] (w : ι → c.D.I) (E : Type) [Field E] [NumberField E]
  (v : ι → AutomorphyLiftingStatement.Pl E) (_ : ∀ a, LocalDataAtPlace₂ c.D c.L (w a) (v a)), (∀ u, ∃ a, u = w a ∨ u = c.L.c (w a)) →
  (∀ U : Set c.A.Xs, IsClopen U → U.Nonempty → ∃ (x : c.A.Pts) (u : NaiveModuliObject₃ c.i c.κ), x.pt ∈ U ∧ c.AtK x u ∧
    Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g) →
  ∃ G : ∀ a, Geo c.A (v a), Stab G ∧
    (∀ (x : c.A.Pts) (u : NaiveModuliObject₃ c.i c.κ), c.AtK x u →
      (x.pt ∈ ⋃ a, (G a).Y ↔ Nat.card {y : u.X.P c.κ // c.L.l • y = 0} ≠ c.L.l ^ c.D.g)) ∧
    ∀ a j, 1 ≤ j → j ≤ 4 → ∃ J : HeckeCorrespondenceScheme₂ c.toCx (w a) j, IsBaseChangeHeckeCorr J ((G a).T j)
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
structure GoodReductionPoints (c : Cy) (w : c.D.I) (lw : LocalDataAtPlace₂ c.D c.L w v) where
  P : Type 1
  act : P → LocalGL4 v → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p a b, act p (a * b) = act (act p a) b
  tpt : P → InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)
  rel : ∀ p δ, Rel (lw.inc δ) (tpt p) (tpt (act p δ))
  pt : P → c.A.Lifts
  gen : ∀ p, c.toCx.IsImageOfInfiniteLevelPoint c.sΩ (tpt p) (spm c.𝒪.subtype ≫ (pt p).1 ≫ c.a)
  surj : ∀ (y : c.A.Lifts) q, c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a) → ∃ p, tpt p = q ∧ pt p = y
  u : P → NaiveModuliObject₃ c.i c.κ
  holds_at_field : ∀ p, c.AtK (pt p).red (u p)
  pol : ∀ p, IsPol (underlyingSchemeWithAction (u p)) (pcl (u p)) c.i.t
  rk : ∀ p, c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction (u p))
  sp : ∀ p, c.D.V →+ (u p).X.P c.κ
  sp₁ : ∀ p, IsPrimarySpecialisationMap c.L w (underlyingSchemeWithAction (u p)) ((sp p).comp lw.ι₁)
  sp₂ : ∀ p, IsPrimarySpecialisationMap c.L (c.L.c w) (underlyingSchemeWithAction (u p)) ((sp p).comp lw.ι₂)
  isog : ∀ p δ r, IsBoundedDenominator₂ c.L.l r δ → ∃ φ, IsRed c.L w r δ (X := underlyingSchemeWithAction (u p)) (Y := underlyingSchemeWithAction (u (act p δ))) (pcl _) (pcl _)
    ((sp p).comp lw.ι₁) ((sp p).comp lw.ι₂) ((sp (act p δ)).comp lw.ι₁) ((sp (act p δ)).comp lw.ι₂) φ ∧
    Lvl (c.L.l ^ r) (u p) (u (act p δ)) φ
  redJ : ∀ j (J : HeckeCorrespondenceScheme₂ c.toCx w j) p, 1 ≤ j → j ≤ 4 → ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∀ (z : Sp c.𝒪 ⟶ J.C) φ,
    IsPt J c.sΩ (lw.inc δ) (spm c.𝒪.subtype ≫ z) (tpt p) (tpt (act p δ)) →
    J.Rep c.sκ (spm (residue c.𝒪) ≫ z) (u p) (u (act p δ)) φ →
    IsRed c.L w 1 δ (X := underlyingSchemeWithAction (u p)) (Y := underlyingSchemeWithAction (u (act p δ))) (pcl _) (pcl _)
      ((sp p).comp lw.ι₁) ((sp p).comp lw.ι₂) ((sp (act p δ)).comp lw.ι₁) ((sp (act p δ)).comp lw.ι₂) φ
def GoodReductionPoints.sys {c : Cy} {w : c.D.I} {lw : LocalDataAtPlace₂ c.D c.L w v} (R : GoodReductionPoints c w lw) : ReductionSystem₂ c.κ c.D.g c.L w v c.i.t where
  P := R.P
  act := R.act
  act_one := R.act_one
  act_mul := R.act_mul
  ob p := underlyingSchemeWithAction (R.u p)
  c p := pcl (R.u p)
  pol := R.pol
  rk := R.rk
  s₁ p := (R.sp p).comp lw.ι₁
  s₂ p := (R.sp p).comp lw.ι₂
  sp₁ := R.sp₁
  sp₂ := R.sp₂
  isog p δ r h := (R.isog p δ r h).imp fun _ h => h.1
def ReductionSystemExists : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : LocalDataAtPlace₂ c.D c.L w v),
  Nonempty (GoodReductionPoints c w lw)
structure GD₀ (c : Cy) (w : c.D.I) (v : AutomorphyLiftingStatement.Pl E) where
  lw : LocalDataAtPlace₂ c.D c.L w v
  J : ∀ j, 1 ≤ j → j ≤ 4 → HeckeCorrespondenceScheme₂ c.toCx w j
  T : ℕ → GenericallyEtaleCorrespondence c.A
  hT : ∀ j h₁ h₂, IsBaseChangeHeckeCorr (J j h₁ h₂) (T j)
  R : GoodReductionPoints c w lw
structure LocalCorrespondenceData (c : Cy) (w : c.D.I) (v : AutomorphyLiftingStatement.Pl E) extends GD₀ c w v where
  Φ : FrobeniusSectionData₃ c w (J 2 (by omega) (by omega))
  S : c.A.Xs ≅ c.A.Xs
  S_over₂ : S.hom ≫ c.A.fs = c.A.fs
  S_rel : ∀ x' x : c.A.Pts, (T 4).Rel x' x ↔ x' = x.map S.hom S_over₂
def OrdDense (c : Cy) (w : c.D.I) : Prop := Dense (RationalPointOver.pt '' (c.NonordinaryStratum w)ᶜ)
def StrMem : Prop := ∀ (c : Cy) (w : c.D.I),
  (∀ x : c.A.Pts, ∃ u, c.AtK x u) ∧ c.clo (c.BasicStratum₂ w) ⊆ c.clo (c.NonordinaryStratum w) ∧ c.clo (c.PS w) ⊆ c.clo (c.BasicStratum₂ w) ∧
  ∀ (x : c.A.Pts) u, c.AtK x u → IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t ∧ c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u) ∧
    (x.pt ∈ c.clo (c.NonordinaryStratum w) ↔ ¬ c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u)) ∧ (x.pt ∈ c.clo (c.BasicStratum₂ w) ↔ c.L.Bas w (underlyingSchemeWithAction u)) ∧
    (x.pt ∈ c.clo (c.PS w) ↔ c.L.SSp w (underlyingSchemeWithAction u)) ∧ (c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u) ↔ c.L.IsOrdinaryAt₂ (c.L.c w) (underlyingSchemeWithAction u))
def ClosedPointLiftsAndCounts : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (G : GD₀ c w v),
  (∀ p, ∀ a ∈ KLf v, G.R.pt (G.R.act p a) = G.R.pt p) ∧ (∀ y : c.A.Lifts, ∃ p, G.R.pt p = y) ∧
  (∀ x : c.A.Pts, ∃ p, (G.R.pt p).red = x) ∧ ∀ j (h₁ : 1 ≤ j) (h₂ : j ≤ 4),
  (∀ p, ∃ e : {y : Sp c.𝒪 ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.R.pt p).1} ≃
    {δ : LocalGL4 v ⧸ KLf v // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j}, ∀ y, y.1 ≫ (G.T j).c₁ = (G.R.pt (G.R.act p (e y).1.out)).1) ∧
  (∀ p, ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∃ z : Sp c.𝒪 ⟶ (G.J j h₁ h₂).C, z ≫ (G.J j h₁ h₂).c₂ = (G.R.pt p).1 ≫ c.a ∧
    z ≫ (G.J j h₁ h₂).c₁ = (G.R.pt (G.R.act p δ)).1 ≫ c.a ∧
    IsPt (G.J j h₁ h₂) c.sΩ (G.lw.inc δ) (spm c.𝒪.subtype ≫ z) (G.R.tpt p) (G.R.tpt (G.R.act p δ))) ∧
  (∀ x' x : c.A.Pts, (G.T j).Rel x' x ↔
    ∃ p, ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, (G.R.pt p).red = x ∧ (G.R.pt (G.R.act p δ)).red = x') ∧
  ∀ (x' x : c.A.Pts) u u', c.AtK x u → c.AtK x' u' → ((G.T j).Rel x' x ↔
    ∃ z φ, (G.J j h₁ h₂).Rep c.sκ z u u' φ ∧ TyL c.L w j u u' φ)
def StrataStabilityOffBasicLocus : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (G : GD₀ c w v),
  (∀ p δ δ', (G.R.pt p).red.pt ∉ c.clo (c.BasicStratum₂ w) → SameInv (G.R.sys.W₁ p) (G.R.sys.W₂ p) δ δ' →
    (G.R.pt (G.R.act p δ)).red = (G.R.pt (G.R.act p δ')).red) ∧
  (∀ j, 1 ≤ j → j ≤ 4 → ∀ x : c.A.Pts, x.pt ∉ c.clo (c.BasicStratum₂ w) → {x' | (G.T j).Rel x' x}.Finite) ∧
  (∀ w' j, 1 ≤ j → j ≤ 4 → ∀ x' x : c.A.Pts, (G.T j).Rel x' x →
    (x'.pt ∈ c.clo (c.NonordinaryStratum w') ↔ x.pt ∈ c.clo (c.NonordinaryStratum w')) ∧ (x'.pt ∈ c.clo (c.BasicStratum₂ w') ↔ x.pt ∈ c.clo (c.BasicStratum₂ w'))) ∧
  (∀ y : c.A.Pts, y.pt ∈ c.clo (c.BasicStratum₂ w) → y.pt ∉ c.clo (c.PS w) →
    (∃! x' : c.A.Pts, x'.pt ∈ c.clo (c.PS w) ∧ (G.T 1).Rel y x') ∧
    ∀ z z' : Sp c.κ ⟶ (G.J 1 le_rfl (by omega)).C, z ≫ (G.J 1 le_rfl (by omega)).c₁ = y.1 ≫ c.ia →
      z' ≫ (G.J 1 le_rfl (by omega)).c₁ = y.1 ≫ c.ia → z = z') ∧
  ∀ (r : ℕ) (x : c.A.Pts), {x' : c.A.Pts | x'.pt ∈ c.clo (c.PS w) ∧
    Reach (fun a b => ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (G.T j).Rel a b) r x x'}.Finite
def FrobeniusCentralElementExist : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (G : GD₀ c w v),
  OrdDense c w → ∃ G' : LocalCorrespondenceData c w v, G'.toGD₀ = G
def CorrespondenceClosedPointProperties : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (G : LocalCorrespondenceData c w v),
  (∀ x : c.A.Pts, (G.T 2).Rel (x.map G.Φ.F G.Φ.ov) x) ∧
  (∀ p δ, (G.R.pt p).red.pt ∉ c.clo (c.NonordinaryStratum w) → IsFLat (G.R.sys.W₁ p) 1 δ →
    (G.R.pt (G.R.act p δ)).red = (G.R.pt p).red.map G.Φ.F G.Φ.ov) ∧
  (∀ x : c.A.Pts, x.pt ∈ c.clo (c.PS w) → x.1 ≫ G.Φ.F ≫ G.Φ.F = x.1 ≫ G.S.hom) ∧
  (∀ (y y' : c.A.Pts) u u', y'.1 = y.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv → c.AtK y u → c.AtK y' u' →
    ∃ h, c.L.IsPhi w (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') h ∧ Lvl c.L.l u u' h) ∧
  (∀ x : c.A.Pts, (x.pt ∈ c.clo (c.PS w) ↔ (x.map G.Φ.F G.Φ.ov).pt ∈ c.clo (c.PS w)) ∧
    (x.pt ∈ c.clo (c.PS w) ↔ (x.map G.S.hom G.S_over₂).pt ∈ c.clo (c.PS w))) ∧ G.Φ.F ≫ G.S.hom = G.S.hom ≫ G.Φ.F
def SuperspecialCodimFour : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (_ : LocalCorrespondenceData c w v) (m : ℕ),
  OrdDense c w → m + 4 = c.D.g → EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.PS w)) m
def SuperspecialNeighboursBasicDimension : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (G : LocalCorrespondenceData c w v) (m : ℕ),
  m + 4 = c.D.g → EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.PS w)) m → EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.BasicStratum₂ w)) (m + 1) ∧
  ∀ x' : c.A.Pts, x'.pt ∈ c.clo (c.PS w) → (∀ y : c.A.Pts, (G.T 1).Rel y x' → y.pt ∈ c.clo (c.PS w)) ∨
    ∃ (Q : EtaleCohomologyTheory.P1 (Sp c.κ)) (Fr : Q.P ⟶ Q.P) (G' : SmallScheme₄) (a : G' ⟶ c.A.Xs) (b : G' ⟶ Q.P) (h : a ≫ c.A.fs = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q (UnitarySimilitudeShimura.qw v ^ 2) Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G' ∧
      (∀ t : Sp c.κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp c.κ ⟶ G', z ≫ b = t) ∧
      (∀ y : c.A.Pts, (G.T 1).Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp c.κ ⟶ G', z ≫ a ≫ c.A.fs = 𝟙 _ →
        ∃ z', z' ≫ a = z ≫ a ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : c.A.Pts) (z z' : Sp c.κ ⟶ G'), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ c.clo (c.PS w) → z = z') ∧
      ∀ (y : c.A.Pts) (z : Sp c.κ ⟶ G'), z ≫ a = y.1 → y.pt ∈ c.clo (c.PS w) → z ≫ b ≫ Fr = z ≫ b
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace CorrespondenceGeometry
instance (c : Cy) : IsAlgClosed c.κ := c.tr.cl'
theorem four_le {k : Type} [Field k] [NumberField k] (D : Dat k) : 4 ≤ D.g := by
  have h1 := D.rk; have h2 := D.cardI; have h3 := D.g_pos
  have : Nonempty D.I := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j⟩ := this
  have : 1 < Fintype.card D.I := Fintype.one_lt_card_iff.2 ⟨_, _, D.cI_ne j⟩
  omega
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem gd0 (hJ : HeckeCorrespondenceExists₃) (hC : HeckeCorrIntegralPoints) (hR : ReductionSystemExists) (c : Cy) (w : c.D.I) (lw : LocalDataAtPlace₂ c.D c.L w v) :
    Nonempty (GD₀ c w v) := by
  let J : ∀ j, 1 ≤ j → j ≤ 4 → HeckeCorrespondenceScheme₂ c.toCx w j := fun j _ h => (hJ c.toCx w j h).some
  have h : ∀ j h₁ h₂, ∃ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr (J j h₁ h₂) T := fun j h₁ h₂ => (hC c w j _ E v lw h₁ h₂).1
  choose T hT using h
  classical
  exact ⟨⟨lw, J, fun j => if h : 1 ≤ j ∧ j ≤ 4 then T j h.1 h.2 else T 1 le_rfl (by omega),
    fun j h₁ h₂ => by simp only [dif_pos (And.intro h₁ h₂)]; exact hT j h₁ h₂, (hR c w E v lw).some⟩⟩
def geo (sm : StrMem) (ga : ClosedPointLiftsAndCounts) (gb : StrataStabilityOffBasicLocus) (gf : CorrespondenceClosedPointProperties) (gl : SuperspecialNeighboursBasicDimension) (rw' : ReductionSystemSubspaces₂) {c : Cy} {w : c.D.I} (G : LocalCorrespondenceData c w v)
    (hκ : (c.L.l : c.κ) = 0) (m : ℕ) (hm : m + 4 = c.D.g) (hY : EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.NonordinaryStratum w)) (m + 3))
    (hS : EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.PS w)) m) : Geo c.A v where
  P := G.R.P
  act := G.R.act
  act_one := G.R.act_one
  act_mul := G.R.act_mul
  pt := G.R.pt
  pt_K := (ga c w E v G.toGD₀).1
  red_surj := (ga c w E v G.toGD₀).2.2.1
  T := G.T
  cnt j h₁ h₂ := ((ga c w E v G.toGD₀).2.2.2 j h₁ h₂).1
  Y := c.clo (c.NonordinaryStratum w)
  B := c.clo (c.BasicStratum₂ w)
  SS := c.clo (c.PS w)
  clY := isClosed_closure
  clB := isClosed_closure
  clS := isClosed_closure
  BY := (sm c w).2.1
  SubsetIntermediate := (sm c w).2.2.1
  dimY := ⟨m + 3, by omega, hY⟩
  dimB := ⟨m + 1, by omega, (gl c w E v G m hm hS).1⟩
  W₁ := G.R.sys.W₁
  W₂ := G.R.sys.W₂
  W₁_act p δ := ((rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).1 δ).1
  W₂_act p δ := ((rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).1 δ).2
  W_ord p h := (rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).2.2.2.2.1
    (not_not.1 fun h' => h (((sm c w).2.2.2 _ _ (G.R.holds_at_field p)).2.2.1.2 h'))
  W_non p h := (rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).2.2.2.2.2
    (((sm c w).2.2.2 _ _ (G.R.holds_at_field p)).2.2.1.1 h)
  red_eq := (gb c w E v G.toGD₀).1
  fin := (gb c w E v G.toGD₀).2.1
  F := G.Φ.F
  F_over := G.Φ.ov
  F_rel := (gf c w E v G).1
  F_ord := (gf c w E v G).2.1
  S := G.S
  S_over₂ := G.S_over₂
  S_rel := G.S_rel
  frobeniusSqOnSupersingular := (gf c w E v G).2.2.1
  w_B y x' h h' := (((gb c w E v G.toGD₀).2.2.1 w 1 le_rfl (by omega) y x' h).2).2 ((sm c w).2.2.1 h')
  w_uniq y h h' := ((gb c w E v G.toGD₀).2.2.2.1 y h h').1
  w_phi y y' x' h h' e := by
    rcases (gl c w E v G m hm hS).2 x' h' with h₁ | ⟨Q, Fr, G', a, b, -, -, -, -, -, h₂, h₃, -⟩
    · have e' : y' = y := Subtype.ext (by
        rw [e, ← Category.assoc G.Φ.F, ← Category.assoc, (gf c w E v G).2.2.1 y (h₁ y h)]; simp)
      exact e' ▸ h
    · obtain ⟨z, hz⟩ := (h₂ y).1 h
      obtain ⟨z', hz', -⟩ := h₃ z (by rw [← Category.assoc, hz, y.2])
      exact (h₂ y').2 ⟨z', by rw [hz', e, ← hz, Category.assoc]⟩
  supersingularFinite := (gb c w E v G.toGD₀).2.2.2.2
  fibre := (gl c w E v G m hm hS).2
end CorrespondenceGeometry
open CorrespondenceGeometry in
theorem corLoc_of (hJ : HeckeCorrespondenceExists₃) (hC : HeckeCorrIntegralPoints) (hR : ReductionSystemExists) (sm : StrMem) (ga : ClosedPointLiftsAndCounts) (gb : StrataStabilityOffBasicLocus) (gd : FrobeniusCentralElementExist) (gf : CorrespondenceClosedPointProperties)
    (gl : SuperspecialNeighboursBasicDimension) (ds : SuperspecialCodimFour) (rw' : ReductionSystemSubspaces₂) (oc : OrdinaryCMPoints₃) (cp : ClosedPointsClosure) : CorLoc := by
  intro c ι _ w E _ _ v lw hw hd
  have hκ : (c.L.l : c.κ) = 0 := by
    have := (residue_eq_zero_iff _).2 (map_nonunit c.r _ c.ov.1)
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, m + 4 = c.D.g := ⟨c.D.g - 4, by have := four_le c.D; omega⟩
  have hc : Fintype.card c.D.I * 2 = c.D.g := by have := c.D.rk; have := c.D.cardI; omega
  have hall : ∀ (x : c.A.Pts) u, c.AtK x u → ((∀ w', c.L.IsOrdinaryAt₂ w' (underlyingSchemeWithAction u)) ↔
      Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g) := fun x u h =>
    (oc _ _ c.L _ c.κ hκ (underlyingSchemeWithAction u) ((sm c (w := c.D.cI (Classical.choice (Fintype.card_pos_iff.1 (by omega))))).2.2.2 x u h).2.1 hc).1
  have : SmoothOfRelativeDimension (m + 3 + 1) c.A.fs := by
    rw [show m + 3 + 1 = c.D.g by omega]
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.g)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c.D.g) c.A.sqs c.A.sm
  have : Smooth c.A.fs := SmoothOfRelativeDimension.smooth (m + 3 + 1) _
  have : QuasiCompact c.A.f := by
    have := c.A.qs.qc; exact (quasiCompact_iff_compactSpace _).2 this
  have : QuasiCompact c.A.fs := MorphismProperty.of_isPullback (P := @QuasiCompact) c.A.sqs inferInstance
  have hY : ∀ w', OrdDense c w' ∧ EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.NonordinaryStratum w')) (m + 3) := fun w' => by
    obtain ⟨h1, h2⟩ := (cp c.κ _ c.A.fs).2.2.2.2 (m + 3) (c.clo (c.NonordinaryStratum w')) isClosed_closure fun U hU hne hs => by
      obtain ⟨x, u, hx, hu, hn⟩ := hd U hU hne
      exact ((sm c w').2.2.2 x u hu).2.2.1.1 (hs hx) ((hall x u hu).2 hn w')
    refine ⟨?_, h2⟩
    have h3 := (cp c.κ _ c.A.fs).2.2.1 _ isClosed_closure h1
    refine h3.mono (Set.image_mono fun x hx hx' => ?_)
    exact (hx : x.pt ∉ c.clo (c.NonordinaryStratum w')) (subset_closure ⟨x, hx', rfl⟩)
  have hG : ∀ a, Nonempty (LocalCorrespondenceData c (w a) (v a)) := fun a => by
    obtain ⟨G₀⟩ := gd0 hJ hC hR c (w a) (lw a)
    obtain ⟨G, -⟩ := gd c _ E _ G₀ (hY _).1
    exact ⟨G⟩
  let G := fun a => (hG a).some
  refine ⟨fun a => geo sm ga gb gf gl rw' (G a) hκ m hm (hY _).2 (ds c _ E _ (G a) m (hY _).1 hm), ?_, ?_, ?_⟩
  · intro a a' j h₁ h₂ x' x h
    exact (gb c _ E _ (G a).toGD₀).2.2.1 (w a') j h₁ h₂ x' x h
  · intro x u hu
    rw [Ne, ← hall x u hu, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha⟩ h
      exact ((sm c (w a)).2.2.2 x u hu).2.2.1.1 ha (h _)
    · intro h
      obtain ⟨w', hw'⟩ := not_forall.1 h
      obtain ⟨a, rfl | rfl⟩ := hw w'
      · exact ⟨a, ((sm c (w a)).2.2.2 x u hu).2.2.1.2 hw'⟩
      · exact ⟨a, ((sm c (w a)).2.2.2 x u hu).2.2.1.2 fun h' => hw' (((sm c (w a)).2.2.2 x u hu).2.2.2.2.2.1 h')⟩
  · exact fun a j h₁ h₂ => ⟨(G a).J j h₁ h₂, (G a).hT j h₁ h₂⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
namespace SG.Lvc.PolarizationRootMarking
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Lvc
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}
structure PolarizationRootDatum (u : NaiveModuliObject₃ i Ω) (μ : Mark D u.X u.ι u.u.pol i.t) : Type 1 where
  M : u.X.A.Modules
  inv : Inv M
  ker : KEq u.X M 1
  nrm : Nrm u.X u.ι (D.a : D.O) M
  ros : Ros u.X u.ι M
  pos : Pos u.X M
  ν : Mark D u.X u.ι M 1
  hν : ∀ y, ν.η y = μ.η y
  li : LocallyIsomorphicOnBase u.X u.u.pol (tp M i.t)
def PolarizationRootDatum.toInfiniteLevelPoint {u : NaiveModuliObject₃ i Ω} {μ : Mark D u.X u.ι u.u.pol i.t} (r : PolarizationRootDatum u μ) (hk : KottwitzCondition₃ D s u.X u.ι) : InfiniteLevelPoint₃ D s :=
  { X := u.X, i := u.ι, L := r.M, inv := r.inv, ker := r.ker, nrm := r.nrm, ros := r.ros, pos := r.pos, kott := hk,
    μ := r.ν }
variable [IsAlgClosed Ω] [CharZero Ω]
theorem nonempty_polarizationRootDatum₂ (bc : AbelianSchemeBaseChangeExists) (u : NaiveModuliObject₃ i Ω) (hk : KottwitzCondition₃ D s u.X u.ι) (μ : Mark D u.X u.ι u.u.pol i.t)
    (h1 : ∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1)
    (h2 : ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1) : Nonempty (PolarizationRootDatum u μ) := by
  have K := kEq_of_admissible (s := s) u ⟨hk, μ, h1, h2⟩
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have ht := t_pos i
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bc Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bc) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have li := (locallyIso_iff_class_eq hL (invertible_tensorPower hM _)).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))
  obtain ⟨ε⟩ := cl_eq.1 li
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => by
    have := u.u.pol_finrank k' sk
    exact (Nat.succ_pos _).trans_eq this.symm
  refine ⟨{ M := M, inv := hM, ker := K1, nrm := hn, ros := r1 _ _ h₀ hM e ro,
            pos := (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp, ν := ⟨μ.η, μ.lin, μ.ker, μ.surj, ?_⟩, hν := fun _ => rfl,
            li := r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn) }⟩
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have a : ∀ z : D.V, m • z ∈ D.Λ → (m * i.t) • (i.t : ℚ)⁻¹ • z ∈ D.Λ := fun z hz => by
    rwa [mul_smul, nsmul_inv _ ht]
  have := (W.root hM hm ht (eta_tors μ (a y hy)) (eta_tors μ (a y' hy'))).1
    (W.iso ε.symm (hw _ _ _ (Nat.mul_pos hm ht) (a y hy) (a y' hy')))
  rw [← map_nsmul, ← map_nsmul, nsmul_inv _ ht, nsmul_inv _ ht, mul_smul, mul_smul, nsmul_inv _ ht,
    map_nsmul D.ψ i.t, AddMonoidHom.nsmul_apply, ← map_nsmul, nsmul_inv _ ht] at this
  rw [one_mul]
  exact this
theorem exists_mark_of_isLevelImageBy {p : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ i Ω} {θ : Hom p.X u.X} (h : HeckeCorrespondence.IsLevelImageBy i p u θ) :
    ∃ μ : Mark D u.X u.ι u.u.pol i.t, ∀ y, μ.η y = Hom.app θ _ (p.μ.η y) := by
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  obtain ⟨ε⟩ := cl_eq.1 ((locallyIso_iff_class_eq (invertible_pullback _ hL) (invertible_tensorPower p.inv _)).1 hp)
  refine ⟨⟨(Hom.app θ _).comp p.μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ?_⟩, fun _ => rfl⟩
  · exact (congrArg (Hom.app θ _) (p.μ.lin b y)).trans (app_orderActionOnPoints hl b _)
  · exact (map_eq_zero_iff _ (app_inj θ _)).trans (p.μ.ker y)
  · obtain ⟨x, rfl⟩ := app_surj θ _ x
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn (app_inj θ _ (by rw [map_nsmul, hx, map_zero]))
    exact ⟨y, rfl⟩
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
  have hx := eta_tors p.μ hy
  have hx' := eta_tors p.μ hy'
  obtain ⟨c, hc, -⟩ := W.existsUnique_weilPairing_value (x := Hom.app θ _ (p.μ.η y)) (y := Hom.app θ _ (p.μ.η y')) hL hm
    (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hx', map_zero])
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (t_pos i).ne'
  have h3 := W.tp p.inv hm hx hx' (hw m y y' hm hy hy') r
  rw [← Nat.succ_eq_add_one, ← hr] at h3
  have := (W.existsUnique_weilPairing_value (invertible_pullback _ hL) hm hx hx').unique (W.pb θ hx hc) (h3.iso ε)
  rw [this, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, one_mul, ← AddMonoidHom.nsmul_apply,
    ← map_nsmul, ← mul_smul] at hc
  exact hc
theorem PolarizationRootDatum.isLevelImageBy_toInfiniteLevelPoint {u : NaiveModuliObject₃ i Ω} {μ : Mark D u.X u.ι u.u.pol i.t} (r : PolarizationRootDatum u μ) (hk : KottwitzCondition₃ D s u.X u.ι)
    (h1 : ∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1)
    (h2 : ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1) : HeckeCorrespondence.IsLevelImageBy i (r.toInfiniteLevelPoint hk) u (Hom.id u.X) := by
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  refine ⟨(inferInstance : IsIso (𝟙 u.X.A)), isOrderLinearHom_iff.2 fun b => (Category.comp_id _).trans (Category.id_comp _).symm,
    (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower r.inv _)).2 ((picPullback_id _).trans ((locallyIso_iff_class_eq hL (invertible_tensorPower r.inv _)).1 r.li)),
    fun j => (Category.comp_id _).trans ?_, fun j => (Category.comp_id _).trans ?_⟩
  · show (r.ν.η _).1 = _
    rw [r.hν]; exact h1 j
  · show (r.ν.η _).1 = _
    rw [r.hν]; exact h2 j
end SG.Lvc.PolarizationRootMarking
end
end MiddleDegreeVanishing
end
end
