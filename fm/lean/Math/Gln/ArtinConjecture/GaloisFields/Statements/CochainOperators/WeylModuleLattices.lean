import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

def inverseTransposeHom₄ {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] : GL n R →* GL n R where
  toFun X := ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' X Y := Units.ext (by simp [_root_.mul_inv_rev, Matrix.transpose_mul])

section weyl
abbrev TensorModelFactor (L : Type) [Field L] (n m : ℕ) (j : Fin m ⊕ Unit) : Type := Sum.elim (fun _ => Fin n → L) (fun _ => L) j
instance tensorFactor_addCommGroup (L : Type) [Field L] (n m : ℕ) : ∀ j, AddCommGroup (TensorModelFactor L n m j)
  | .inl _ => inferInstanceAs (AddCommGroup (Fin n → L))
  | .inr _ => inferInstanceAs (AddCommGroup L)
instance tensorFactor_module (L : Type) [Field L] (n m : ℕ) : ∀ j, Module L (TensorModelFactor L n m j)
  | .inl _ => inferInstanceAs (Module L (Fin n → L))
  | .inr _ => inferInstanceAs (Module L L)
abbrev TensorPowerDetModel (L : Type) [Field L] (n m : ℕ) : Type := PiTensorProduct L (TensorModelFactor L n m)
def tensorPowerDetRep (L : Type) [Field L] (n m k : ℕ) : Representation L (GL (Fin n) L) (TensorPowerDetModel L n m) :=
  (PiTensorProduct.mapMonoidHom (R := L) (s := TensorModelFactor L n m)).comp (MonoidHom.pi fun j : Fin m ⊕ Unit => match j with
    | .inl _ => (Matrix.toLinAlgEquiv' (R := L) (n := Fin n)).toRingEquiv.toMonoidHom.comp (Units.coeHom _)
    | .inr _ => (Algebra.lsmul L L L).toRingHom.toMonoidHom.comp
        ((Units.coeHom L).comp ((zpowGroupHom (-(k : ℤ))).comp Matrix.GeneralLinearGroup.det)))
def TensorPowerLattice (L : Type) [Field L] (n m : ℕ) (O : Subring L) : Submodule O (TensorPowerDetModel L n m) :=
  Submodule.span O {x | ∃ f : ∀ j, TensorModelFactor L n m j, (∀ (q : Fin m) (r : Fin n), (show Fin n → L from f (.inl q)) r ∈ O) ∧
    (show L from f (.inr ())) ∈ O ∧ x = PiTensorProduct.tprod L f}
structure WeylData (L : Type) [Field L] [CharZero L] (n : ℕ) (a : Fin n → ℤ) where
  m : ℕ
  k : ℕ
  S : Submodule L (TensorPowerDetModel L n m)
  rat : S = Submodule.span L ((S : Set (TensorPowerDetModel L n m)) ∩ Submodule.span ℚ (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m)))
  stab : ∀ g, ∀ x ∈ S, tensorPowerDetRep L n m k g x ∈ S
  irr : ∀ S' : Submodule L (TensorPowerDetModel L n m), S' ≤ S → (∀ g, ∀ x ∈ S', tensorPowerDetRep L n m k g x ∈ S') → S' = ⊥ ∨ S' = S
  v : TensorPowerDetModel L n m
  vS : v ∈ S
  ne : v ≠ 0
  lw : ∀ b : GL (Fin n) L, (∀ i j, i < j → b.val i j = 0) → tensorPowerDetRep L n m k b v = (∏ i, b.val i i ^ a i) • v
variable {L : Type} [Field L] [CharZero L]
def WeylData.ξ {n : ℕ} {a : Fin n → ℤ} (W : WeylData L n a) : Representation L (GL (Fin n) L) (TensorPowerDetModel L n W.m) :=
  tensorPowerDetRep L n W.m W.k
def WeylData.lat {n : ℕ} {a : Fin n → ℤ} (W : WeylData L n a) (O : Subring L) : Submodule O (TensorPowerDetModel L n W.m) :=
  Submodule.span O {x | x ∈ W.S ∧ x ∈ TensorPowerLattice L n W.m O}
end weyl

section lattice
variable {B : Base} (D : Datum B)
abbrev PlP : Type := {w : RamanujanSelberg.Pl D.K // (B.p : 𝓞 D.K) ∈ w.asIdeal}
abbrev Fac : Type := Σ w : PlP D, {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}
variable {D}
def Fac.res (i : Fac D) : D.K →+* Ql B.p := i.2.1.comp (algebraMap D.K (i.1.1.adicCompletion D.K))
def Fac.tau (i : Fac D) : D.F →+* Ql B.p := rs D.hFK i.res
def Fac.Up (i : Fac D) : Prop := D.Above i.res i.tau
variable (D)
abbrev PadicGeneralLinearProduct : Type := ∀ w : PlP D, GL (Fin D.N) (w.1.adicCompletion D.K)
def embeddingFactorHom (i : Fac D) : PadicGeneralLinearProduct D →* GL (Fin D.N) (Ql B.p) :=
  if i.Up then (Matrix.GeneralLinearGroup.map i.2.1).comp (Pi.evalMonoidHom _ i.1)
  else inverseTransposeHom₄.comp ((Matrix.GeneralLinearGroup.map i.2.1).comp (Pi.evalMonoidHom _ i.1))
abbrev LowestWeightDataChoice (lam : RegularWeightTuple D) : Type := ∀ τ : D.F →+* Ql B.p, WeylData (Ql B.p) D.N (lam.l τ)
variable {D}
abbrev AmbientWeightTensorSpace {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Type := PiTensorProduct (Ql B.p) fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (W i.tau).m
def WeylModulePadicRepresentation {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Representation (Ql B.p) (PadicGeneralLinearProduct D) (AmbientWeightTensorSpace W) :=
  (PiTensorProduct.mapMonoidHom (R := Ql B.p) (s := fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (W i.tau).m)).comp
    (MonoidHom.pi fun i : Fac D => (W i.tau).ξ.comp (embeddingFactorHom D i))
abbrev CoeffIntegerSubring (c : Coef B) : Subring (Ql B.p) := Oof B c.Ep
def WeylModuleLattice (O : Subring (Ql B.p)) {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Submodule O (AmbientWeightTensorSpace W) :=
  Submodule.span O {x | ∃ f : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N (W i.tau).m,
    (∀ i, f i ∈ (W i.tau).lat O) ∧ x = PiTensorProduct.tprod (Ql B.p) f}
def Coef.Big (D : Datum B) (c : Coef B) : Prop := ∀ (ι : D.K →+* Ql B.p) (x : 𝓞 D.K), ι x ∈ CoeffIntegerSubring c
end lattice
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
section levels
variable {B : Base} (D : Datum B)
def atW (w : RamanujanSelberg.Pl D.K) : FiniteAdelicGL₁₁ D →* GL (Fin D.N) (w.adicCompletion D.K) :=
  Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom _ w)
def IntegralGeneralLinear₃ (w : RamanujanSelberg.Pl D.K) : Set (GL (Fin D.N) (w.adicCompletion D.K)) :=
  {k | (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ ∀ i j, Valued.v (k⁻¹.val i j) ≤ 1}
def Str (w : RamanujanSelberg.Pl D.K) : Prop :=
  if (B.p : 𝓞 D.K) ∈ w.asIdeal then D.AbP w else ∃ i n, PlaceLiesAbove w (D.qt i n)
def BlockCongruenceSubgroup (w : RamanujanSelberg.Pl D.K) (k c : ℕ) : Set (GL (Fin D.N) (w.adicCompletion D.K)) :=
  {g | g ∈ IntegralGeneralLinear₃ D w ∧ ∀ i j : Fin D.N, (if Str D w then k ≤ i.val ∧ j.val < k else i.val < k ∧ k ≤ j.val) →
    Valued.v (g.val i j) ≤ WithZero.exp (-(c : ℤ))}
def LevelSubgroupConditions (n c : ℕ) : Set (FiniteAdelicGL₁₁ D) :=
  {g | ∀ w : RamanujanSelberg.Pl D.K,
    (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → atW D w g ∈ Ucg (D := D) w) ∧
    (D.LiesAbovePlaceSet₂ D.P w → atW D w g ∈ BlockCongruenceSubgroup D w (D.N - 1) c) ∧
    (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → atW D w g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) ∧
    (¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w → atW D w g ∈ IntegralGeneralLinear₃ D w)}
def LevelSubgroup (n c : ℕ) : Subgroup (FiniteAdelicGL₁₁ D) := Subgroup.closure (LevelSubgroupConditions D n c)
end levels

section zero
variable {B : Base} {D : Datum B}
def IsUnif {w : RamanujanSelberg.Pl D.K} (π : w.adicCompletion D.K) : Prop := Valued.v π = WithZero.exp (-1 : ℤ)
def IsUniformiserDiagonalElement (w : PlP D) (π : w.1.adicCompletion D.K) (g : PadicGeneralLinearProduct D) : Prop :=
  (∀ w', w' ≠ w → g w' = 1) ∧ (g w).val = Matrix.diagonal fun i => if i = lastIndex₂ D then 1 else if Str D w.1 then π else π⁻¹
def lowestWeightEigenvalue (lam : RegularWeightTuple D) (w : PlP D) (π : w.1.adicCompletion D.K) : Ql B.p :=
  ∏ᶠ (i : Fac D) (_ : i.1 = w), i.2.1 (cast (by rw [‹i.1 = w›]) π) ^ (∑ k : Fin D.N, if k = lastIndex₂ D then 0 else lam.l i.tau k)
end zero
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
section descent
variable {B : Base} {D : Datum B}
abbrev BasicWeightData (D : Datum B) : Type := WeylData (Ql B.p) D.N fun i => (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)
def WFb (W0 : BasicWeightData D) : LowestWeightDataChoice D (basic D) := fun _ => W0
def sT {L : Type} [Field L] {n m : ℕ} (s : L →+* L) (f : ∀ j, TensorModelFactor L n m j) : ∀ j, TensorModelFactor L n m j
  | .inl q => (show Fin n → L from fun r => s ((show Fin n → L from f (.inl q)) r))
  | .inr _ => (show L from s (show L from f (.inr ())))
abbrev Zbp (B : Base) : Subring (Ql B.p) := ((Valued.v : Valuation (Ql B.p) NNReal).valuationSubring).toSubring
def IsGalV (c : Coef B) (W0 : BasicWeightData D) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)) : Prop :=
  (∀ (r : Ql B.p) x, f (r • x) = s r • f x) ∧
  ∀ m m' : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j,
    (∀ (w : PlP D) (σ σ' : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}),
      (s : Ql B.p →+* Ql B.p).comp σ'.1 = σ.1 → m' ⟨w, σ⟩ = sT s.toRingEquiv.toRingHom (m ⟨w, σ'⟩)) →
    f (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i)) =
      PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m' i)
def DescendedBasicLattice (c : Coef B) (W0 : BasicWeightData D) : Submodule c.O (AmbientWeightTensorSpace (WFb W0)) :=
  Submodule.span c.O {x | x ∈ WeylModuleLattice (Zbp B) (WFb W0) ∧ ∀ s f, IsGalV c W0 s f → f x = x}
end descent

section CoefficientModules
variable {B : Base} (D : Datum B)
def lowerBlockDet {R : Type} [CommRing R] (k : ℕ) (g : GL (Fin D.N) R) : R :=
  (Matrix.of fun i j : {i : Fin D.N // k ≤ i.val} => g.val i j).det
def pPart (u : FiniteAdelicGL₁₁ D) : PadicGeneralLinearProduct D := fun w => atW D w.1 u
variable {D}
def IsNorm {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (x : w.adicCompletion D.K) (y : v.adicCompletion D.F) : Prop :=
  ∀ τ : Emb (D := D) v, τ.1 y = ∏ᶠ (σ : {σ : w.adicCompletion D.K →+* Ql B.p // Continuous σ})
    (_ : rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K))) = τ.res), σ.1 x
variable (D)
def normDetCharacter (u : FiniteAdelicGL₁₁ D) : WeightGroup D :=
  ∏ᶠ (w : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ D.P w), if h : ∃ v : D.P, PlaceLiesAbove w v.1 then
    (QuotientGroup.mk (atv h.choose (Classical.epsilon fun y : (h.choose.1.adicCompletionIntegers D.F)ˣ =>
      IsNorm (lowerBlockDet D (D.N - 1) (atW D w u)) ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F))) : WeightGroup D) ^
      (if Str D w then (1 : ℤ) else -1) else 1
def logLowerBlockDet (n : ℕ) (u : FiniteAdelicGL₁₁ D) : DiamondGroupModPow D n :=
  ∏ᶠ (w : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w), if h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) then
    (Multiplicative.ofAdd (Pi.single h.choose (Multiplicative.toAdd (D.lg h.choose n (Classical.epsilon
      fun r : (𝓞 D.F ⧸ (D.q h.choose n).asIdeal)ˣ => ∃ y : 𝓞 D.F, Ideal.Quotient.mk _ y = (r : 𝓞 D.F ⧸ (D.q h.choose n).asIdeal) ∧
        Valued.v (lowerBlockDet D (B.b + 1) (atW D w u) - baseToCompletion (D := D) w (y : D.F)) < 1)))) : DiamondGroupModPow D n) ^
      (if Str D w then (1 : ℤ) else -1) else 1
def inverseNebentypus (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (u : FiniteAdelicGL₁₁ D) : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ :=
  Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom
    (Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) *
      (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) (logLowerBlockDet D n u)⁻¹)
end CoefficientModules
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
section twist
variable {B : Base} {D : Datum B}
def twAct {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
    [Algebra O A] {U : Type} (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (u : U) : TensorProduct O A Lt →ₗ[A] TensorProduct O A Lt :=
  if h : ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt then
    (ε u : A) • LinearMap.baseChange A (((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict h)
  else 0
def twRep {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
    [Algebra O A] {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) : Representation A U (TensorProduct O A Lt) :=
  if h : twAct Lt A act ε 1 = 1 ∧ ∀ u v, twAct Lt A act ε (u * v) = twAct Lt A act ε u * twAct Lt A act ε v then
    { toFun := twAct Lt A act ε, map_one' := h.1, map_mul' := h.2 } else 1
def TwIsAct {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
    [Algebra O A] {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) : Prop :=
  (∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt) ∧ twAct Lt A act ε 1 = 1 ∧
    ∀ u v, twAct Lt A act ε (u * v) = twAct Lt A act ε u * twAct Lt A act ε v
variable (D)
instance completedGroupRing_algebra (c : Coef B) (n : ℕ) : Algebra c.O (LevelWeightDiamondAlgebra D c n) :=
  ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).comp (algebraMap c.O (WeightIwasawaAlgebra D c))).toAlgebra
abbrev LatticeCoefficientModule (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : Type :=
  TensorProduct c.O (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (DescendedBasicLattice c W0)
def coefficientModuleRep (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) :
    Representation (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (LevelSubgroup D n cc) (LatticeCoefficientModule D c W0 n 𝔞) :=
  twRep (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1)
def IsInverseNebentypus (c : Coef B) (n : ℕ) {A : Type} [CommRing A] [Algebra c.O A] (ψ : LevelWeightDiamondAlgebra D c n →+* A)
    (m : (D.F →+* Ql B.p) → ℕ) (ε : FiniteAdelicGL₁₁ D → Aˣ) : Prop :=
  ∀ u : FiniteAdelicGL₁₁ D, ∃ o : c.O, (o : Ql B.p) = ∏ᶠ (i : Fac D) (_ : D.LiesAbovePlaceSet₂ D.P i.1.1),
      i.2.1 (lowerBlockDet D (D.N - 1) (atW D i.1.1 u)) ^ ((m i.tau : ℤ) * if Str D i.1.1 then 1 else -1) ∧
    (((ε u)⁻¹ : Aˣ) : A) * algebraMap c.O A o =
      ψ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D u)) * LevelWeightDiamondAlgebra.of D c (logLowerBlockDet D n u))
abbrev MaW (c : Coef B) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A] [Algebra c.O A] : Type :=
  TensorProduct c.O A Lt
def twistedWeightModuleRep (c : Coef B) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A] [Algebra c.O A]
    (n cc : ℕ) (ε : FiniteAdelicGL₁₁ D → Aˣ) : Representation A (LevelSubgroup D n cc) (MaW D c Lt A) :=
  twRep Lt A (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => ε u.1)
end twist
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section ops
variable {B : Base} (D : Datum B)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def IsLocAt (w : RamanujanSelberg.Pl D.K) (a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (x : FiniteAdelicGL₁₁ D) : Prop :=
  (atW D w x).val = a ∧ ∀ w', w' ≠ w → atW D w' x = 1
def IsReps (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) (Rs : Finset (FiniteAdelicGL₁₁ D)) : Prop :=
  (∀ x ∈ Rs, ∃ u ∈ U, ∃ u' ∈ U, x = u * t * u') ∧
    ∀ y, (∃ u ∈ U, ∃ u' ∈ U, y = u * t * u') → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ U
abbrev FuR (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : Rep R (GL (Fin D.N) D.K) := Rep.of (EquivariantFunctionsRep D U ρ)
def Rep.fn {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) :
    Fu D U ρ → Fu D U ρ := fun f => ψ.hom.toLinearMap f
def IsDoubleCosetOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M)
    (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D U t Rs → ∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, mact x (f.1 (g * x))
def IsDoubleCosetOperatorOnReps (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (A : M →ₗ[R] M)
    (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D U t Rs → (∀ x ∈ Rs, x * t⁻¹ ∈ U) → ∀ f g, (Rep.fn D ψ f).1 g =
    ∑ x ∈ Rs, (if h : x * t⁻¹ ∈ U then ρ ⟨_, h⟩ ∘ₗ A else 0) (f.1 (g * x))
def cosetMonoidAction (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (t : FiniteAdelicGL₁₁ D) (A : M →ₗ[R] M) (x : FiniteAdelicGL₁₁ D) : M →ₗ[R] M :=
  if h : x * t⁻¹ ∈ U then ρ ⟨_, h⟩ ∘ₗ A else 0
def IsTop (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (i : ℕ)
    (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) : Prop :=
  ∀ π, IsUnif π → ∀ t, IsLocAt D w (Matrix.diagonal fun j => if j.val < i then π else 1) t →
    IsDoubleCosetOperatorOnReps D U ρ t LinearMap.id ψ
def IsInverseCentralHeckeOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K)
    (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) : Prop :=
  ∀ π, IsUnif π → ∀ t, IsLocAt D w (Matrix.diagonal fun _ => π⁻¹) t → IsDoubleCosetOperatorOnReps D U ρ t LinearMap.id ψ
def IsUpOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K)
    (A : M →ₗ[R] M) (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) : Prop :=
  IsUnif π ∧ ∀ t, IsLocAt D w (Matrix.diagonal fun j => if j = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) t →
    IsDoubleCosetOperatorOnReps D U ρ t A ψ
def blockDiagonalUniformizerMatrix (w : RamanujanSelberg.Pl D.K) (plus : Bool) (i : ℕ) (π : w.adicCompletion D.K) : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) :=
  Matrix.diagonal fun j => if (if plus then j.val < i else B.b + 1 ≤ j.val ∧ j.val < B.b + 1 + i) then
    (if Str D w then π else π⁻¹) else 1
def IsAuxiliaryDiagonalOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (plus : Bool) (i : ℕ) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M)
    (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) : Prop :=
  ∀ (n : ℕ) (j : Fin D.r), PlaceLiesAbove w (D.q j n) → ∀ (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K),
    (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) → ∀ t, IsLocAt D w (blockDiagonalUniformizerMatrix D w plus i (e (D.unif j n))) t →
    IsDoubleCosetOperator D U ρ t mact ψ
def cochainMapOfHom {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) :
    LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ :=
  (groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map ψ
end ops
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section maops
variable {B : Base} (D : Datum B)
def scAct {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type) [CommRing A]
    [Algebra O A] (r : Ql B.p) (g : PadicGeneralLinearProduct D) : TensorProduct O A Lt →ₗ[A] TensorProduct O A Lt :=
  if h : ∀ x ∈ Lt, (r • WeylModulePadicRepresentation W g) x ∈ Lt then LinearMap.baseChange A (((r • WeylModulePadicRepresentation W g).restrictScalars O).restrict h) else 0
def normalizedActionOnCoefficients (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞 :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then
    scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (lowestWeightEigenvalue (basic D) ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0
def logUnitPartLowerBlockDet (n : ℕ) (x : FiniteAdelicGL₁₁ D) : DiamondGroupModPow D n :=
  ∏ᶠ (w : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w), if h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) then
    (Multiplicative.ofAdd (Pi.single h.choose (Multiplicative.toAdd (D.lg h.choose n (Classical.epsilon
      fun r : (𝓞 D.F ⧸ (D.q h.choose n).asIdeal)ˣ => ∃ (e : (D.q h.choose n).adicCompletion D.F →+* w.adicCompletion D.K)
        (a : ℤ) (y : 𝓞 D.F), (∀ z : D.F, e (algebraMap D.F _ z) = baseToCompletion (D := D) w z) ∧
        Ideal.Quotient.mk _ y = (r : 𝓞 D.F ⧸ (D.q h.choose n).asIdeal) ∧
        Valued.v (lowerBlockDet D (B.b + 1) (atW D w x) * (e (D.unif h.choose n)) ^ (-a) - baseToCompletion (D := D) w (y : D.F)) < 1)))) : DiamondGroupModPow D n) ^
      (if Str D w then (1 : ℤ) else -1) else 1
def auxiliaryMonoidAction (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (x : FiniteAdelicGL₁₁ D) : LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞 :=
  (Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) *
      LevelWeightDiamondAlgebra.of D c (logUnitPartLowerBlockDet D n x)⁻¹)) • scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) 1 (pPart D x)
def LocalLevelProductSet : Set (FiniteAdelicGL₁₁ D) :=
  {g | ∀ w, (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → atW D w g ∈ Ucg (D := D) w) ∧ (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → atW D w g = 1)}
structure RamifiedHeckeFunction (c : Coef B) (W0 : BasicWeightData D) where
  h : FiniteAdelicGL₁₁ D → c.O
  supp : ∀ g, h g ≠ 0 → ∀ w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → atW D w g = 1
  cpt : ∃ Rs : Finset (FiniteAdelicGL₁₁ D), ∀ g, h g ≠ 0 → ∃ x ∈ Rs, ∃ u ∈ LocalLevelProductSet D, ∃ u' ∈ LocalLevelProductSet D, g = u * x * u'
  binv : ∀ g u u', u ∈ LocalLevelProductSet D → u' ∈ LocalLevelProductSet D → h (u * g * u') = h g
  integ : ∀ g, ∀ x ∈ DescendedBasicLattice c W0, (((h g : c.O) : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D g)) x ∈ DescendedBasicLattice c W0
def IsHeckeAlgebraOperator (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (hh : RamifiedHeckeFunction D c W0)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) → (∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D) →
    ∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x) (f.1 (g * x))
def gRes (γ : AbsGaloisRat) (hγ : GalK D γ) : D.K →+* D.K where
  toFun x := ⟨γ (x : Qb), hγ.2 (x : Qb) x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
def FixesBaseFieldPointwise (γ : AbsGaloisRat) : Prop := ∀ x ∈ B.E, γ x = x
def gK (γ : AbsGaloisRat) (hγ : GalK D γ) : GL (Fin D.N) D.K →* GL (Fin D.N) D.K :=
  if FixesBaseFieldPointwise (B := B) γ then Matrix.GeneralLinearGroup.map (gRes D γ hγ) else inverseTransposeHom₄.comp (Matrix.GeneralLinearGroup.map (gRes D γ hγ))
def gA (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D :=
  if FixesBaseFieldPointwise (B := B) γ then Matrix.GeneralLinearGroup.map (a : _ →+* _) else inverseTransposeHom₄.comp (Matrix.GeneralLinearGroup.map (a : _ →+* _))
def IsPermV (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) : Prop :=
  ∀ m m' : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m, (∀ i j : Fac D, j.res = i.res.comp (gRes D γ hγ) → m' i = m j) →
    P (PiTensorProduct.tprod (Ql B.p) m) = PiTensorProduct.tprod (Ql B.p) m'
def IsGalOp (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (φ : Rep.res (gK D γ hγ) (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶
      FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  ∀ (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0))
    (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0),
    (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → Continuous a → IsPermV D W0 γ hγ P →
    ∀ f g, (φ.hom.toLinearMap f).1 (gA D a γ g) =
      LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP) (f.1 g)
def galMap (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (φ : Rep.res (gK D γ hγ) (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶
      FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) :
    LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) :=
  groupCohomology.cochainsMap (gK D γ hγ) φ
def diagonalPadicEmbedding : GL (Fin D.N) D.K →* PadicGeneralLinearProduct D :=
  MonoidHom.pi fun w : PlP D => Matrix.GeneralLinearGroup.map (algebraMap D.K (w.1.adicCompletion D.K))
def weylModuleRationalRepresentation {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Representation (Ql B.p) (GL (Fin D.N) D.K) (AmbientWeightTensorSpace W) := (WeylModulePadicRepresentation W).comp (diagonalPadicEmbedding D)
end maops
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section sym
def symAct {L : Type} [CommRing L] {N : ℕ} (g : Matrix (Fin N) (Fin N) L) : MvPolynomial (Fin N) L →ₐ[L] MvPolynomial (Fin N) L :=
  MvPolynomial.aeval fun j => ∑ i, MvPolynomial.C (g i j) * MvPolynomial.X i
def IntegralHomogeneousPolynomials {L : Type} [CommRing L] (N m : ℕ) (O : Subring L) : Set (MvPolynomial (Fin N) L) :=
  {P | P.IsHomogeneous m ∧ ∀ d, P.coeff d ∈ O}
def IntegralHomogeneousNoLastPower {L : Type} [CommRing L] (N m : ℕ) (hN : 0 < N) (O : Subring L) : Set (MvPolynomial (Fin N) L) :=
  {P | P ∈ IntegralHomogeneousPolynomials N m O ∧ P.coeff (Finsupp.single ⟨N - 1, by omega⟩ m) = 0}
end sym

section nodes
variable {B : Base}
def WeylModuleTensorSpan {D : Datum B} {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Submodule (Ql B.p) (AmbientWeightTensorSpace W) :=
  Submodule.span (Ql B.p) {x | ∃ f : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N (W i.tau).m, (∀ i, f i ∈ (W i.tau).S) ∧
    x = PiTensorProduct.tprod (Ql B.p) f}
def IsIntegralAboveP {D : Datum B} (g : PadicGeneralLinearProduct D) : Prop := ∀ w : PlP D, g w ∈ IntegralGeneralLinear₃ D w.1
def OpenId {D : Datum B} {c : Coef B} {n : ℕ} (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : Prop :=
  ∃ (k : ℕ) (U : OpenSubgroup (WeightGroup D)), (B.p : LevelWeightDiamondAlgebra D c n) ^ k ∈ 𝔞 ∧
    ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 → algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x ∈ 𝔞
def HasTorsionFreeLocalFactor {D : Datum B} (U : Subgroup (FiniteAdelicGL₁₁ D)) : Prop :=
  ∃ w : RamanujanSelberg.Pl D.K, ∀ u ∈ U, ∀ k : ℕ, 0 < k → (atW D w u) ^ k = 1 → atW D w u = 1

def WeylDataExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (a : Fin n → ℤ), Monotone a → Nonempty (WeylData (PadicAlgCl p) n a)
def DescendedLatticeFreeSpanning : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D),
  Module.Free c.O (DescendedBasicLattice c W0) ∧ Module.Finite c.O (DescendedBasicLattice c W0) ∧ Submodule.span (Ql B.p) (DescendedBasicLattice c W0 : Set (AmbientWeightTensorSpace (WFb W0))) = WeylModuleTensorSpan (WFb W0)
def DescendedLatticeIntegralStable : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (g : PadicGeneralLinearProduct D), IsIntegralAboveP g → ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) g x ∈ DescendedBasicLattice c W0
def NormalisedDiagonalPreservesLattice : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (w : PlP D) (π : w.1.adicCompletion D.K) (g : PadicGeneralLinearProduct D),
  D.LiesAbovePlaceSet₂ D.P w.1 → IsUnif π → IsUniformiserDiagonalElement w π g → ∀ x ∈ DescendedBasicLattice c W0, ((lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g) x ∈ DescendedBasicLattice c W0
def BasicWeightGaloisActionExists : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p), ∃ f, IsGalV c W0 s f
def LevelSubgroupOpenCompact : Prop := ∀ (D : Datum B) (n cc : ℕ), 1 ≤ cc → ((LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) = LevelSubgroupConditions D n cc ∧
  IsOpen (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) ∧ IsCompact (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)))
def LevelActionOnCoefficientsExists : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), OpenId 𝔞 →
  ∃ c0, ∀ cc ≥ c0, TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1)
def CochainOperatorsExist : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), OpenId 𝔞 → 1 ≤ cc →
  TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1) →
  let U := LevelSubgroup D n cc; let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  (∀ w : RamanujanSelberg.Pl D.K, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → (∀ i, 1 ≤ i → i ≤ D.N → ∃ ψ, IsTop D U ρ w i ψ) ∧ ∃ ψ, IsInverseCentralHeckeOperator D U ρ w ψ) ∧
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ D.P w → ∀ π, IsUnif π → ∃ ψ, IsUpOperator D U ρ w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ) ∧
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → (∀ i ≤ B.b + 1, ∃ ψ, IsAuxiliaryDiagonalOperator D U ρ w true i (auxiliaryMonoidAction D c W0 n 𝔞) ψ) ∧
    ∀ i ≤ B.b, ∃ ψ, IsAuxiliaryDiagonalOperator D U ρ w false i (auxiliaryMonoidAction D c W0 n 𝔞) ψ) ∧
  (∀ hh : RamifiedHeckeFunction D c W0, ∃ ψ, IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) ∧
  (∀ γ (hγ : GalK D γ), (∀ u ∈ U, ∀ a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K,
      (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → gA D a γ u ∈ U) → ∃ φ, IsGalOp D c W0 n 𝔞 cc γ hγ φ)
def CochainOperatorsCommute : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (w w' : RamanujanSelberg.Pl D.K),
  w ≠ w' →
  ((∃ i, IsTop D _ _ w i ψ) ∨ IsInverseCentralHeckeOperator D _ _ w ψ ∨ (∃ π, IsUpOperator D _ _ w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ) ∨ ∃ b i, IsAuxiliaryDiagonalOperator D _ _ w b i (auxiliaryMonoidAction D c W0 n 𝔞) ψ) →
  ((∃ i, IsTop D _ _ w' i ψ') ∨ IsInverseCentralHeckeOperator D _ _ w' ψ' ∨ (∃ π, IsUpOperator D _ _ w' π (normalizedActionOnCoefficients D c W0 n 𝔞 w' π) ψ') ∨ ∃ b i, IsAuxiliaryDiagonalOperator D _ _ w' b i (auxiliaryMonoidAction D c W0 n 𝔞) ψ') →
  ψ ≫ ψ' = ψ' ≫ ψ
def Lem5 : Prop := ∀ (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (ρ : Representation R U M), HasTorsionFreeLocalFactor U → IsOpen (U : Set (FiniteAdelicGL₁₁ D)) → IsCompact (U : Set (FiniteAdelicGL₁₁ D)) →
  ∃ (C : CochainComplex (ModuleCat R) ℕ) (top : ℕ), (∀ i, top < i → Limits.IsZero (C.X i)) ∧
    (∀ i, ∃ (r : ℕ) (s : C.X i →ₗ[R] (Fin r → M)) (t : (Fin r → M) →ₗ[R] C.X i), t ∘ₗ s = LinearMap.id) ∧
    Nonempty (HomotopyEquiv (LevelCochainComplex₃ D U ρ) C)
def IntegralSymmetricPowerStability : Prop := ∀ (L : Type) [Field L] (O : Subring L) (N m : ℕ) (hN : 0 < N) (g : Matrix (Fin N) (Fin N) L),
  (∀ i j, g i j ∈ O) → (∀ j : Fin N, j.val < N - 1 → g ⟨N - 1, by omega⟩ j = 0) →
  (∀ P ∈ IntegralHomogeneousNoLastPower N m hN O, symAct g P ∈ IntegralHomogeneousNoLastPower N m hN O) ∧
  (∀ P ∈ IntegralHomogeneousPolynomials N m O, (symAct g P).coeff (Finsupp.single ⟨N - 1, by omega⟩ m) =
      g ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ ^ m * P.coeff (Finsupp.single ⟨N - 1, by omega⟩ m)) ∧
  ∀ π : L, π ∈ O → ∀ P ∈ IntegralHomogeneousNoLastPower N m hN O, ∃ Q ∈ IntegralHomogeneousNoLastPower N m hN O,
    symAct (Matrix.diagonal fun j : Fin N => if j.val = N - 1 then 1 else π) P = π • Q
end nodes
end ArtinGalois.Fam
