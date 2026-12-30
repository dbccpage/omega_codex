import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.CompletedGroupRing
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

def PlaceLiesAbove {A B : Fld} (w : RamanujanSelberg.Pl B) (v : RamanujanSelberg.Pl A) : Prop :=
  ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 B) = w.asIdeal ∧ P.under (𝓞 A) = v.asIdeal
def rs {A B : Fld} (h : A ≤ B) {R : Type} [CommRing R] (σ : B →+* R) : A →+* R :=
  σ.comp (IntermediateField.inclusion h).toRingHom
def Ind {A : Fld} {p : ℕ} [Fact p.Prime] (σ : A →+* Ql p) (v : RamanujanSelberg.Pl A) : Prop :=
  ∀ x : 𝓞 A, x ∈ v.asIdeal ↔ ‖σ x‖ < 1

structure Base where
  b : ℕ
  p : ℕ
  [fp : Fact p.Prime]
  hp : p = 2 * b + 1
  h7 : 7 ≤ p
  κ : ℕ
  hκ : 2 ≤ κ
  iC : Ql p ≃+* ℂ
  jp : Qb →+* Ql p
  E : Fld
  [nE : NumberField E]
  [tcE : IsTotallyComplex E]
  dE : Module.finrank ℚ E = 2
  spl : ∃ v v' : RamanujanSelberg.Pl E, v ≠ v' ∧ (p : 𝓞 E) ∈ v.asIdeal ∧ (p : 𝓞 E) ∈ v'.asIdeal
attribute [instance] Base.fp Base.nE Base.tcE

structure Datum (B : Base) where
  F : Fld
  K : Fld
  [nF : NumberField F]
  [nK : NumberField K]
  [trF : IsTotallyReal F]
  hEK : B.E ≤ K
  hFK : F ≤ K
  hEF : B.E ⊓ F = ⊥
  kk : Fld
  hkk : kk ≤ B.E ⊔ F
  vv : RamanujanSelberg.Pl kk
  hvv : (B.p : 𝓞 kk) ∈ vv.asIdeal
  usesPlaceSet : Bool
  S0 : Finset (RamanujanSelberg.Pl F)
  hS0 : ∀ v : RamanujanSelberg.Pl F, (B.p : 𝓞 F) ∈ v.asIdeal → v ∈ S0
  nn : Ideal (𝓞 F)
  hnn : nn ≠ ⊥
  r : ℕ
  q : Fin r → ℕ → RamanujanSelberg.Pl F
  hq : Function.Injective fun x : Fin r × ℕ => q x.1 x.2
  qS : ∀ i n, q i n ∉ S0
  qt : Fin r → ℕ → RamanujanSelberg.Pl ↥(B.E ⊔ F)
  hqt : ∀ i n, PlaceLiesAbove (qt i n) (q i n)
  q_splitsCompletely : ∀ i n (P : Ideal Zb), P.IsMaximal → P.under (𝓞 F) = (q i n).asIdeal →
    DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal F ≤ DworkFamily.St.Gal K
  qnorm : ∀ i n, (Ideal.absNorm (q i n).asIdeal : ZMod (B.p ^ n)) = 1
  unif : ∀ i n, (q i n).adicCompletion F
  hunif : ∀ i n, Valued.v (unif i n) = WithZero.exp (-1 : ℤ)
  lg : ∀ i n, (𝓞 F ⧸ (q i n).asIdeal)ˣ →* Multiplicative (ZMod (B.p ^ n))
  hlg : ∀ i n, Function.Surjective (lg i n)
attribute [instance] Datum.nF Datum.nK Datum.trF

namespace Datum
variable {B : Base} (D : Datum B)
instance subfieldInclusion_algebra : Algebra D.F D.K := (IntermediateField.inclusion D.hFK).toRingHom.toAlgebra
abbrev N (_D : Datum B) : ℕ := B.p
def kF : Fld := B.E ⊔ D.F
def P : Set (RamanujanSelberg.Pl D.F) := if D.usesPlaceSet then
  {v | ∃ w : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w v ∧ (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧ PlaceLiesAbove w D.vv} else ∅
def AuxiliaryPlaceSet₂ (n : ℕ) : Set (RamanujanSelberg.Pl D.F) := if n = 0 then ∅ else Set.range fun i => D.q i n
def AbP (w : RamanujanSelberg.Pl D.K) : Prop := ∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E Qb)) e
def LiesAbovePlaceSet₂ (Z : Set (RamanujanSelberg.Pl D.F)) (w : RamanujanSelberg.Pl D.K) : Prop := ∃ v ∈ Z, PlaceLiesAbove w v
def Above (σ : D.K →+* Ql B.p) (τ : D.F →+* Ql B.p) : Prop :=
  rs D.hFK σ = τ ∧ rs D.hEK σ = B.jp.comp (algebraMap B.E Qb)
def LevelSupportedAwayFromP : Prop := ∀ v : RamanujanSelberg.Pl D.F, D.nn ≤ v.asIdeal → v ∈ D.S0 ∧ v ∉ D.P
end Datum

structure RegularWeightTuple {B : Base} (D : Datum B) where
  l : (D.F →+* Ql B.p) → Fin D.N → ℤ
  mono : ∀ τ, StrictMono (l τ)
def RegularWeightTuple.a {B : Base} {D : Datum B} (lam : RegularWeightTuple D) (τ : D.F →+* Ql B.p) (i : Fin D.N) : ℤ := (B.b : ℤ) - i.val - lam.l τ i
def basic {B : Base} (D : Datum B) : RegularWeightTuple D where
  l τ i := (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)
  mono τ := by
    intro i j h
    have hk := B.hκ
    have : (i.val : ℤ) < j.val := by exact_mod_cast h
    nlinarith
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
def Oof (B : Base) (Ep : IntermediateField ℚ_[B.p] (Ql B.p)) : Subring (Ql B.p) :=
  Ep.toSubalgebra.toSubring ⊓ ((Valued.v : Valuation (Ql B.p) NNReal).valuationSubring).toSubring
structure Coef (B : Base) where
  Ep : IntermediateField ℚ_[B.p] (Ql B.p)
  fin : FiniteDimensional ℚ_[B.p] Ep
abbrev Coef.O {B : Base} (c : Coef B) : Type := Oof B c.Ep
section rings
variable {B : Base} (D : Datum B) (c : Coef B)
abbrev WeightGroup : Type := (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) ⧸
  CommGroup.torsion (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ)
abbrev Dg : Type := Multiplicative (Fin D.r → ℤ_[B.p])
abbrev DiamondGroupModPow (n : ℕ) : Type := Multiplicative (Fin D.r → ZMod (B.p ^ n))
abbrev WeightDiamondIwasawaAlgebra : Type := CompletedGroupAlgebra c.O (Ideal.span {(B.p : c.O)}) (WeightGroup D × Dg D)
abbrev WeightIwasawaAlgebra : Type := CompletedGroupAlgebra c.O (Ideal.span {(B.p : c.O)}) (WeightGroup D)
def LevelWeightDiamondAlgebra (n : ℕ) : Type := MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)
instance (n : ℕ) : CommRing (LevelWeightDiamondAlgebra D c n) := inferInstanceAs (CommRing (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))
instance (n : ℕ) : Algebra (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) := inferInstanceAs (Algebra (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))
def LevelWeightDiamondAlgebra.of {n : ℕ} (d : DiamondGroupModPow D n) : LevelWeightDiamondAlgebra D c n := MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d
def bS : Type := ∀ n : ℕ, LevelWeightDiamondAlgebra D c n
instance : CommRing (bS D c) := inferInstanceAs (CommRing (∀ n : ℕ, LevelWeightDiamondAlgebra D c n))
end rings

section arith
variable {B : Base} {D : Datum B}
abbrev Emb (v : RamanujanSelberg.Pl D.F) : Type := {σ : v.adicCompletion D.F →+* Ql B.p // Continuous σ}
def Emb.res {v : RamanujanSelberg.Pl D.F} (σ : Emb (D := D) v) : D.F →+* Ql B.p := σ.1.comp (algebraMap D.F (v.adicCompletion D.F))
def atv (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ :=
  Pi.mulSingle v x
variable (D) in
structure Arith where
  μ : WeightGroup D →* (Ql B.p)ˣ
  δ : Dg D →* (Ql B.p)ˣ
  cμ : Continuous fun x => (μ x : Ql B.p)
  cδ : Continuous fun x => (δ x : Ql B.p)
  fδ : IsOfFinOrder δ
  χ : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ
  fχ : ∀ v, IsOfFinOrder (χ v)
  m : (D.F →+* Ql B.p) → ℕ
  m0 : ∀ τ, (∀ v ∈ D.P, ¬ Ind τ v) → m τ = 0
  eq : ∀ (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ),
    (μ (QuotientGroup.mk (atv v x)) : Ql B.p) =
      (χ v x : Ql B.p) * ∏ᶠ σ : Emb (D := D) v.1, σ.1 (x : v.1.adicCompletion D.F) ^ (-(m σ.res : ℤ))
def Arith.Lev (χ : Arith D) (n : ℕ) : Prop :=
  ∀ x : Fin D.r → ℤ_[B.p], χ.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1
def Arith.dl (χ : Arith D) (i : Fin D.r) (n : ℕ) (m : ZMod (B.p ^ n)) : Ql B.p :=
  χ.δ (Multiplicative.ofAdd (Pi.single i ((m.val : ℕ) : ℤ_[B.p])))
def Arith.IsOrigin (χ : Arith D) : Prop := χ.μ = 1 ∧ χ.δ = 1
def lamOf (χ : Arith D) : RegularWeightTuple D where
  l τ i := (basic D).l τ i + if i.val + 1 = D.N then (χ.m τ : ℤ) else 0
  mono τ := by
    intro i j h
    have h1 := (basic D).mono τ h
    have hi : i.val + 1 ≠ D.N := by have := j.2; omega
    simp only [hi, if_false, add_zero]
    split_ifs <;> omega
end arith
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

def lastIndex₂ {B : Base} (D : Datum B) : Fin D.N := ⟨D.N - 1, by have := B.h7; unfold Datum.N; omega⟩
def parOf (lam : RegularWeightTuple D) (τ : D.F →+* Ql B.p) : Multiset (ℤ × ℂ) :=
  (Finset.univ : Finset (Fin D.N)).val.map fun i => (2 * lam.a τ i, 0)
def pe (e : D.K →+* ℂ) : D.K →+* Ql B.p := (B.iC.symm : ℂ →+* Ql B.p).comp e
def HasWt (lam : RegularWeightTuple D) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ (w : InfinitePlace D.K) (hw : w.IsComplex) (τ : D.F →+* Ql B.p),
    (D.Above (pe w.embedding) τ → ArtinGalois.Aut.HasComplexLocalParameter w hw φ (parOf lam τ)) ∧
    (D.Above (pe (ComplexEmbedding.conjugate w.embedding)) τ →
      ArtinGalois.Aut.HasComplexLocalParameter w hw φ ((parOf lam τ).map fun x => (-x.1, x.2)))
def ChV (a : LocalCorrespondence.ArtinMapFamily) {w : RamanujanSelberg.Pl D.K} (U : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ) : Prop :=
  ∀ g : (LocalCorrespondence.lf w).W, a (LocalCorrespondence.lf w) g = x → U.ρ g 0 0 = z
def baseToCompletion (w : RamanujanSelberg.Pl D.K) (x : D.F) : w.adicCompletion D.K :=
  algebraMap D.K (w.adicCompletion D.K) (IntermediateField.inclusion D.hFK x)
def Ucg (w : RamanujanSelberg.Pl D.K) : Set (GL (Fin D.N) (w.adicCompletion D.K)) :=
  {k | (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ (∀ i j, Valued.v (k⁻¹.val i j) ≤ 1) ∧
    ∀ i j, ∃ x ∈ D.nn, Valued.v (k.val i j - if i = j then 1 else 0) ≤ Valued.v (baseToCompletion w (x : D.F))}
def Ord (lam : RegularWeightTuple D) (v : RamanujanSelberg.Pl D.F) (χv : (v.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ) (w : RamanujanSelberg.Pl D.K)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → (D.AbP w → V' = V) → (¬ D.AbP w → LocalCorrespondence.WD.IsDual V V') →
    ∃ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V' ∧
    (∀ i : Fin D.N, i ≠ lastIndex₂ D → (U i).Unr) ∧
    (∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), e.Over → ∀ (x : (v.adicCompletionIntegers D.F)ˣ) (u : (LocalCorrespondence.lf w).Kˣ),
      e.nm u = ((x : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) → ChV a (U (lastIndex₂ D)) u (B.iC (χv x))) ∧
    ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = (B.p : (LocalCorrespondence.lf w).K) → ChV a (U (lastIndex₂ D)) x z →
      ‖B.iC.symm z‖ = (B.p : ℝ) ^ (∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, lam.a (rs D.hFK ι.1) (lastIndex₂ D))
def Blk (χ : Arith D) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → (PlaceLiesAbove w (D.qt i n) → V' = V) →
    (¬ PlaceLiesAbove w (D.qt i n) → LocalCorrespondence.WD.IsDual V V') → ∃ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V' ∧
    ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over → ∀ j : Fin D.N,
      (j.val < B.b + 1 → (U j).Unr ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) → ChV a (U j) x z → ‖B.iC.symm z - 1‖ < 1) ∧
      (B.b + 1 ≤ j.val →
        (∀ (u : (LocalCorrespondence.lf w).Kˣ) (y : 𝓞 D.F) (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ), Valued.v (u : (LocalCorrespondence.lf w).K) = 1 →
          (t : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y →
          Valued.v (e.nm u - algebraMap D.F ((D.q i n).adicCompletion D.F) (y : D.F)) < 1 →
          ChV a (U j) u (B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n t))))) ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) → ChV a (U j) x z → ‖B.iC.symm z + 1‖ < 1)
def IsForm (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  RamanujanSelberg.IsCuspForm φ ∧ χ.Lev n ∧ HasWt (lamOf χ) φ ∧
  (∀ w : RamanujanSelberg.Pl D.K, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ArtinGalois.Aut.Unr w φ) ∧
  (∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ k ∈ Ucg w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) ∧
  (∀ (v : D.P) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w v.1 → Ord (lamOf χ) v.1 (χ.χ v) w φ) ∧
  (∀ (i : Fin D.r) (w : RamanujanSelberg.Pl D.K), n ≠ 0 → PlaceLiesAbove w (D.q i n) → Blk χ i n w φ)
def Datum.Neat {B : Base} (D : Datum B) : Prop :=
  ∃ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w ∧ ∀ k ∈ Ucg w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1

def HasSatakeParameters₂ (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ) (a : Multiset ℂ) : Prop :=
  ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat w ψ a
def GalK {B : Base} (D : Datum B) (g : AbsGaloisRat) : Prop := g ∈ DworkFamily.St.Gal D.F ∧ ∀ x ∈ D.K, g x ∈ D.K
def MapsPlaceTo₅ {B : Base} (D : Datum B) (g : AbsGaloisRat) (w w' : RamanujanSelberg.Pl D.K) : Prop :=
  ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 D.K) = w.asIdeal ∧ (g • P).under (𝓞 D.K) = w'.asIdeal
def IsInv (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ g, GalK D g → ∀ᶠ w in Filter.cofinite, ∀ w' a, MapsPlaceTo₅ D g w w' → HasSatakeParameters₂ w φ a →
    HasSatakeParameters₂ w' φ (if g ∈ DworkFamily.St.Gal B.E then a else a.map (·⁻¹))
def IsOld (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  IsForm 0 χ φ ∧ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), IsForm n χ φ
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
section hecke
variable {B : Base} (D : Datum B) (c : Coef B)
abbrev PlaceOutsideLevel (n : ℕ) : Type := {w : RamanujanSelberg.Pl D.K // ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}
abbrev Gen (n : ℕ) : Type := (PlaceOutsideLevel D n × Fin D.N) ⊕ PlaceOutsideLevel D n
abbrev heckeRelationIdeal (n : ℕ) : Ideal (MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) := Ideal.span (Set.range fun w : PlaceOutsideLevel D n =>
    (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1 : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)))
def AbstractLevelHeckeAlgebra (n : ℕ) : Type := MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) ⧸ heckeRelationIdeal D c n
instance (n : ℕ) : CommRing (AbstractLevelHeckeAlgebra D c n) := inferInstanceAs (CommRing (MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) ⧸ heckeRelationIdeal D c n))
instance (n : ℕ) : Algebra (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) :=
  inferInstanceAs (Algebra (LevelWeightDiamondAlgebra D c n) (MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) ⧸ heckeRelationIdeal D c n))
def AbstractLevelHeckeAlgebra.mk {n : ℕ} (P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : AbstractLevelHeckeAlgebra D c n := Ideal.Quotient.mk (heckeRelationIdeal D c n) P
def T (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ) : AbstractLevelHeckeAlgebra D c n :=
  if h : 0 < i ∧ i ≤ D.N then AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, ⟨i - 1, by omega⟩)))
  else if i = 0 then 1 else 0
def bT : Type := ∀ n : ℕ, AbstractLevelHeckeAlgebra D c n
instance : CommRing (bT D c) := inferInstanceAs (CommRing (∀ n : ℕ, AbstractLevelHeckeAlgebra D c n))
def levelwiseAlgebraMap : bS D c →+* bT D c := RingHom.pi fun n => (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n)
instance : Algebra (bS D c) (bT D c) := (levelwiseAlgebraMap D c).toAlgebra

def ringZPow {R : Type} [CommRing R] (x : R) (e : ℤ) : R := if 0 ≤ e then x ^ e.toNat else Ring.inverse x ^ (-e).toNat
def LevelHeckePolynomial (n : ℕ) (w : PlaceOutsideLevel D n) : Polynomial (AbstractLevelHeckeAlgebra D c n) :=
  ∑ i ∈ Finset.range (D.N + 1), Polynomial.monomial i
    ((-1) ^ i * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) *
      T D c n w i)
def LimitHeckePolynomial₂ (w : ℕ → RamanujanSelberg.Pl D.K) : Polynomial (bT D c) :=
  ∑ i ∈ Finset.range (D.N + 1), Polynomial.monomial i (show bT D c from fun n =>
    if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i else if i = 0 then 1 else 0)
variable {D c}
def bT.at (t : bT D c) (n : ℕ) : AbstractLevelHeckeAlgebra D c n := t n
def IsIwasawaCharacterExtension (χ : Arith D) (f : WeightIwasawaAlgebra D c →+* Ql B.p) : Prop :=
  (∀ o : c.O, f (algebraMap c.O _ o) = o) ∧ (∀ g : WeightGroup D, f (gl g) = χ.μ g) ∧
  ∀ k : ℕ, ∃ U : OpenSubgroup (WeightGroup D), ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ((B.p : ℝ)⁻¹) ^ k
def diamondRepresentativeLift {n : ℕ} (d : DiamondGroupModPow D n) : Dg D := Multiplicative.ofAdd fun i => ((Multiplicative.toAdd d i).val : ℤ_[B.p])
def EvS (χ : Arith D) (n : ℕ) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : Prop :=
  IsIwasawaCharacterExtension χ (f.comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))) ∧ ∀ d : DiamondGroupModPow D n, f (LevelWeightDiamondAlgebra.of D c d) = χ.δ (diamondRepresentativeLift d)
def EvSr (χ : Arith D) (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p) : Prop :=
  (∀ o : c.O, f (algebraMap c.O _ o) = o) ∧ (∀ g : WeightGroup D × Dg D, f (gl g) = (χ.μ g.1 : Ql B.p) * χ.δ g.2) ∧
  ∀ k : ℕ, ∃ U : OpenSubgroup (WeightGroup D × Dg D), ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ((B.p : ℝ)⁻¹) ^ k
def EvF (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : Prop :=
  EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
    ∀ (w : PlaceOutsideLevel D n) (i : ℕ) (a : Multiset ℂ), 0 < i → i ≤ D.N → HasSatakeParameters₂ w.1 φ a →
      f (T D c n w i) = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ (i * (D.N - i)) * a.esymm i)
abbrev Pt (L : Type) [Field L] : Type := bT D c →+* L
def IsLim (y : bT D c →+* Ql B.p) (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : Prop :=
  ∀ t : bT D c, Tendsto (fun n => f n (t n)) (Filter.hyperfilter ℕ : Filter ℕ) (nhds (y t))
def LimOf (χ : Arith D) (y : bT D c →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∃ f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p,
    (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (f n)) ∧ IsLim y f
def IsOldFormLimitPoint (χ : Arith D) (y : bT D c →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  IsOld χ φ ∧ LimOf χ y fun _ => φ
end hecke
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
section cx
open Matrix
variable {B : Base} (D : Datum B) (c : Coef B)
def levelAlgebraAugmentation (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* c.O :=
  ((MonoidAlgebra.liftNCRingHom (RingHom.id c.O) (1 : (WeightGroup D ⧸ (⊤ : OpenSubgroup (WeightGroup D)).toSubgroup) →* c.O)
      fun _ _ => Commute.one_right _).comp (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup (WeightGroup D))).toRingHom).comp
    (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _)
def InMax (n : ℕ) (x : LevelWeightDiamondAlgebra D c n) : Prop := ‖((levelAlgebraAugmentation D c n x : c.O) : Ql B.p)‖ < 1
def IsChain {rk : ℕ → ℕ} {R : Type} [CommRing R] (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
    (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : Prop := ∀ i, d i * t i = t (i + 1) * d i
def ChainHomotopic {rk : ℕ → ℕ} {R : Type} [CommRing R] (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
    (t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : Prop :=
  ∃ h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R,
    (t 0 - t' 0 = h 0 * d 0) ∧ ∀ i, t (i + 1) - t' (i + 1) = d i * h i + h (i + 1) * d (i + 1)
set_option maxHeartbeats 1000000 in
structure Cx (H : Type) where
  rk : ℕ → ℕ → ℕ
  d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  dd : ∀ n i, d n (i + 1) * d n i = 0
  bnd : ∃ m, ∀ n i, m < i → rk n i = 0
  minimal : ∀ n i a b, InMax D c n (d n i a b)
  opT : ∀ n, AbstractLevelHeckeAlgebra D c n → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  opT_isChain : ∀ n t, IsChain (d n) (opT n t)
  opT_mul : ∀ n s t, ChainHomotopic (d n) (opT n (s * t)) (fun i => opT n s i * opT n t i)
  opT_add : ∀ n s t, ChainHomotopic (d n) (opT n (s + t)) (fun i => opT n s i + opT n t i)
  opT1 : ∀ n, ChainHomotopic (d n) (opT n 1) 1
  opT_algebraMap : ∀ n (s : LevelWeightDiamondAlgebra D c n), ChainHomotopic (d n) (opT n (algebraMap _ _ s)) (fun i => s • 1)
  opH : ∀ n, H → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  opHc : ∀ n h, IsChain (d n) (opH n h)
  operatorsCommuteHomotopic : ∀ n h t, ChainHomotopic (d n) (fun i => opH n h i * opT n t i) (fun i => opT n t i * opH n h i)
  opG : ∀ n, AbsGaloisRat → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  opGc : ∀ n g, IsChain (d n) (opG n g)
  opU : ∀ n, RamanujanSelberg.Pl D.K → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  opU_isChain : ∀ n w, IsChain (d n) (opU n w)
  opL : ∀ n, RamanujanSelberg.Pl D.K → Bool → ℕ → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)
  opLc : ∀ n w pl j, IsChain (d n) (opL n w pl j)

variable {D c} {L : Type} [Field L]
def ind (A : Set ℕ) : bT D c := show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n => if n ∈ A then 1 else 0
def rankAtPoint (y : bT D c →+* L) (rk : ℕ → ℕ) : ℕ := if h : ∃ r, y (ind {n | rk n = r}) = 1 then Nat.find h else 0
def matrixFamilyAtPoint (y : bT D c →+* L) {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L := fun a b =>
  y (show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
    if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0)
variable {H : Type}
def CyclesAtPoint₂ (y : bT D c →+* L) (rk : ℕ → ℕ → ℕ) (d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n))
    (i : ℕ) : Submodule L (Fin (rankAtPoint y fun n => rk n i) → L) := LinearMap.ker (matrixFamilyAtPoint y fun n => d n i).mulVecLin
def BoundariesAtPoint₂ (y : bT D c →+* L) (rk : ℕ → ℕ → ℕ) (d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)) :
    ∀ i : ℕ, Submodule L (Fin (rankAtPoint y fun n => rk n i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range (matrixFamilyAtPoint y fun n => d n i).mulVecLin
def GEy (y : bT D c →+* L) (rk : ℕ → ℕ → ℕ) (d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n))
    (op : ∀ n, AbstractLevelHeckeAlgebra D c n → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)) (i : ℕ) :
    Set (Fin (rankAtPoint y fun n => rk n i) → L) :=
  {x | x ∈ CyclesAtPoint₂ y rk d i ∧ ∀ t : bT D c, ∃ k : ℕ,
    ((matrixFamilyAtPoint y fun n => op n (t.at n) i) - y t • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈ BoundariesAtPoint₂ y rk d i}
def mvF (g : AbsGaloisRat) (w : RamanujanSelberg.Pl D.K) : RamanujanSelberg.Pl D.K := Classical.epsilon fun w' => MapsPlaceTo₅ D g w w'
def HeckeGenerator (n : ℕ) (w : RamanujanSelberg.Pl D.K) (i : ℕ) : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) :=
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then
    (if hi : 0 < i ∧ i ≤ D.N then MvPolynomial.X (Sum.inl (⟨w, h⟩, ⟨i - 1, by omega⟩)) else if i = 0 then 1 else 0)
  else 0
def InverseCentralHeckeGenerator (n : ℕ) (w : RamanujanSelberg.Pl D.K) : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) :=
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then MvPolynomial.X (Sum.inr ⟨w, h⟩) else 0
def galoisActionFreeHeckeAlgebra (n : ℕ) (g : AbsGaloisRat) : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →ₐ[LevelWeightDiamondAlgebra D c n] MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) :=
  MvPolynomial.aeval fun x => match x with
    | Sum.inl (w, i) => if g ∈ DworkFamily.St.Gal B.E then HeckeGenerator n (mvF g w.1) (i.val + 1)
        else HeckeGenerator n (mvF g w.1) (D.N - (i.val + 1)) * InverseCentralHeckeGenerator n (mvF g w.1)
    | Sum.inr w => if g ∈ DworkFamily.St.Gal B.E then InverseCentralHeckeGenerator n (mvF g w.1) else HeckeGenerator n (mvF g w.1) D.N
def ActRel (g : AbsGaloisRat) (t t' : bT D c) : Prop :=
  ∀ n, ∃ P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n), AbstractLevelHeckeAlgebra.mk D c P = t.at n ∧ AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g P) = t'.at n
def InvAt (g : AbsGaloisRat) (y : bT D c →+* L) : Prop := ∀ t t', ActRel g t t' → y t' = y t
variable (C : Cx D c H)
def Cx.OccursInDegree (i : ℕ) (y : bT D c →+* L) : Prop := ∃ x ∈ GEy y C.rk C.d C.opT i, x ∉ BoundariesAtPoint₂ y C.rk C.d i
def Cx.hY (y : bT D c →+* L) (h : H) (i : ℕ) := matrixFamilyAtPoint y fun n => C.opH n h i
def Cx.galoisMatrixAtPoint (y : bT D c →+* L) (g : AbsGaloisRat) (i : ℕ) := matrixFamilyAtPoint y fun n => C.opG n g i
def Cx.Simple (β : ℕ) (y : bT D c →+* L) : Prop :=
  (∀ i < β, ¬ C.OccursInDegree i y) ∧ C.OccursInDegree β y ∧
  ∀ f : Module.End L (Fin (rankAtPoint y fun n => C.rk n β) → L),
    (∀ x ∈ GEy y C.rk C.d C.opT β, f x ∈ GEy y C.rk C.d C.opT β) → (∀ x ∈ BoundariesAtPoint₂ y C.rk C.d β, f x ∈ BoundariesAtPoint₂ y C.rk C.d β) →
    ∃ m ∈ Submodule.span L (Set.range fun h : H => C.hY y h β),
      ∀ x ∈ GEy y C.rk C.d C.opT β, m *ᵥ x - f x ∈ BoundariesAtPoint₂ y C.rk C.d β
def Cx.HeckeGaloisSubalgebra (y : bT D c →+* L) (i : ℕ) : Subalgebra L (Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L) :=
  Algebra.adjoin L (Set.range (fun h : H => C.hY y h i) ∪ {m | ∃ g, GalK D g ∧ m = C.galoisMatrixAtPoint y g i})
def Cx.IsUnobstructed₂ (β : ℕ) (y : bT D c →+* L) : Prop :=
  C.Simple β y ∧ (∀ g, GalK D g → InvAt g y) ∧
  ∃ P : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g}),
    let e : ∀ i, Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L := fun i =>
      FreeAlgebra.lift L (Sum.elim (fun h => C.hY y h i) (fun g => C.galoisMatrixAtPoint y g.1 i)) P
    (∀ x ∈ GEy y C.rk C.d C.opT β, x ∉ BoundariesAtPoint₂ y C.rk C.d β → e β *ᵥ x ∉ BoundariesAtPoint₂ y C.rk C.d β) ∧
    ∀ x ∈ GEy y C.rk C.d C.opT (β + 1), e (β + 1) *ᵥ x ∈ BoundariesAtPoint₂ y C.rk C.d (β + 1)
def Datum.β {B : Base} (D : Datum B) : ℕ := Fintype.card (InfinitePlace D.K) * (D.N * (D.N - 1) / 2)
def Datum.βs {B : Base} (D : Datum B) : ℕ := D.β + D.N * Fintype.card (InfinitePlace D.K) - 1
def evN (n : ℕ) : bT D c →+* AbstractLevelHeckeAlgebra D c n := Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra D c n) n
def EisSys (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) : Prop :=
  ∃ S : RamanujanSelberg.RealIsobaricSum D.K, 2 ≤ S.r ∧ S.rank = D.N ∧
    (∀ i, ∃ ρ : DworkFamily.St.Rep B.p 1, DworkFamily.St.IsRep D.K ρ ∧ ∀ᶠ w in Filter.cofinite, ∃ b, RamanujanSelberg.Sat w (S.f i).φ b ∧
      ∀ (P : Ideal Zb) (g : AbsGaloisRat), P.IsMaximal → P.under (𝓞 D.K) = w.asIdeal → DworkFamily.St.IsFrob D.K P g →
        B.iC ((ρ g⁻¹).val 0 0) = (b.map fun z => z * ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ)).prod) ∧
    ∀ᶠ w in Filter.cofinite, ∀ (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w),
    ∃ a : Multiset ℂ, S.HasIsobaricSatakeParameters w a ∧ ∀ i, 0 < i → i ≤ D.N →
      f (T D c n ⟨w, hw⟩ i) = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (D.N - i)) * a.esymm i)
def Cx.EisensteinPointSet : Set (PrimeSpectrum (bT D c)) :=
  {𝔭 | ∃ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), 1 ≤ n ∧ IsOfFinOrder χ.μ ∧ (∀ τ, χ.m τ = 0) ∧
    EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧ EisSys n f ∧ C.OccursInDegree D.β (f.comp (evN n)) ∧
    𝔭.asIdeal = RingHom.ker (f.comp (evN n))}
def Cx.InE (y : bT D c →+* L) : Prop := (⟨RingHom.ker y, RingHom.ker_isPrime y⟩ : PrimeSpectrum (bT D c)) ∈ closure C.EisensteinPointSet
def Cx.Good (y : bT D c →+* L) : Prop := CharZero L ∧ C.IsUnobstructed₂ D.β y ∧ ¬ C.InE y
end cx
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
section coh
variable {B : Base} (D : Datum B)
abbrev FiniteAdelicGL₁₁ : Type := GL (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)
def iK : GL (Fin D.N) D.K →* FiniteAdelicGL₁₁ D := Matrix.GeneralLinearGroup.map (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K))
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def Fu (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : Submodule R (FiniteAdelicGL₁₁ D → M) where
  carrier := {f | ∀ (u : U) g, f (g * u) = ρ u⁻¹ (f g)}
  add_mem' {f f'} hf hf' u g := by simp only [Pi.add_apply, hf u g, hf' u g, map_add]
  zero_mem' u g := by simp
  smul_mem' r f hf u g := by simp only [Pi.smul_apply, hf u g, map_smul]
def EquivariantFunctionsRep (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : Representation R (GL (Fin D.N) D.K) (Fu D U ρ) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => f.1 ((iK D γ)⁻¹ * g), fun u g => by
        show f.1 _ = _
        rw [← mul_assoc]; exact f.2 u _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp)
  map_mul' γ γ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp [mul_assoc])
abbrev LevelCochainComplex₃ (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : CochainComplex (ModuleCat R) ℕ :=
  groupCohomology.inhomogeneousCochains (Rep.of (EquivariantFunctionsRep D U ρ))
abbrev LevelCohomology₄ (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (i : ℕ) : ModuleCat R :=
  groupCohomology (Rep.of (EquivariantFunctionsRep D U ρ)) i
def LevelInvariantFunctions₂ (U : Subgroup (FiniteAdelicGL₁₁ D)) : Submodule R (FiniteAdelicGL₁₁ D → M) where
  carrier := {f | ∀ u ∈ U, ∀ g, f (g * u) = f g}
  add_mem' {f f'} hf hf' u hu g := by simp only [Pi.add_apply, hf u hu g, hf' u hu g]
  zero_mem' u _ g := rfl
  smul_mem' r f hf u hu g := by simp only [Pi.smul_apply, hf u hu g]
def DiagonalInvariantFunctionsRep (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) :
    Representation R (GL (Fin D.N) D.K) (LevelInvariantFunctions₂ D (R := R) (M := M) U) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => σ γ (f.1 ((iK D γ)⁻¹ * g)), fun u hu g => by
        show σ γ (f.1 _) = σ γ (f.1 _)
        rw [← mul_assoc]; exact congrArg _ (f.2 u hu _)⟩
      map_add' := fun f f' => Subtype.ext (funext fun g => map_add _ _ _)
      map_smul' := fun r f => Subtype.ext (funext fun g => map_smul _ _ _) }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp)
  map_mul' γ γ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp [mul_assoc])
abbrev HcV (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (i : ℕ) : ModuleCat R :=
  groupCohomology (Rep.of (DiagonalInvariantFunctionsRep D U σ)) i
end coh
end ArtinGalois.Fam
