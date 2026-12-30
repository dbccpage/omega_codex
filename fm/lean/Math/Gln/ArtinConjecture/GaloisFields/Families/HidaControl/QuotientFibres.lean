import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.CohomologyEmbedding
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def extendPureTensor {L : Type} [Field L] {n m : ℕ} (m' : ℕ) (e : Fin n) (f : ∀ j, TensorModelFactor L n m j) : ∀ j, TensorModelFactor L n (m + m') j
  | .inl q => if h : q.val < m then (show Fin n → L from f (.inl ⟨q.val, h⟩)) else (show Fin n → L from Pi.single e 1)
  | .inr _ => (show L from f (.inr ()))

def IsBuiltFromBasicWeight {B : Base} {D : Datum B} (W0 : BasicWeightData D) (χ : Arith D) (W : LowestWeightDataChoice D (lamOf χ)) : Prop :=
  ∀ τ : D.F →+* Ql B.p,
    (χ.m τ = 0 → HEq (W τ) W0) ∧
    (0 < χ.m τ → (W τ).m = W0.m + χ.m τ ∧ (W τ).k = W0.k ∧
      ∃ (t : ℕ) (fs : Fin t → ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j),
        W0.v = ∑ i, PiTensorProduct.tprod (Ql B.p) (fs i) ∧
        HEq (W τ).S (Submodule.span (Ql B.p) (Set.range fun g : GL (Fin D.N) (Ql B.p) =>
          tensorPowerDetRep (Ql B.p) D.N (W0.m + χ.m τ) W0.k g
            (∑ i, PiTensorProduct.tprod (Ql B.p) (extendPureTensor (χ.m τ) (lastIndex₂ D) (fs i))))))

set_option maxHeartbeats 800000 in
def DescendedLatticeAgrees : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      IsBuiltFromBasicWeight W0 χ W →
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
      ∃ e : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) (WFb W0)) R ≃ₗ[R] MaW D c (DescendedBasicLattice c W0) R, ∀ (c' : ℕ) (u : LevelSubgroup D 0 c'),
        e.toLinearMap ∘ₗ twAct (WeylModuleLattice (CoeffIntegerSubring c) (WFb W0)) R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun _ => 1) u =
          twAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun _ => 1) u ∘ₗ e.toLinearMap

set_option maxHeartbeats 800000 in
def ContrB : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      IsBuiltFromBasicWeight W0 χ W →
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
      ∃ a : FiniteAdelicGL₁₁ D → c.O, (∀ u ∈ LevelSubgroup D 0 cc, ((a u : c.O) : Ql B.p) = algebraicNebentypusPart χ u) ∧
        ∃ π : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R →ₗ[R] MaW D c (WeylModuleLattice (CoeffIntegerSubring c) (WFb W0)) R, Function.Surjective π ∧
          ∃ c1, ∀ c', c1 ≤ c' → ∀ u : LevelSubgroup D 0 c',
            π ∘ₗ twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun _ => 1) u =
              algebraMap c.O R (a u.1) •
                (twAct (WeylModuleLattice (CoeffIntegerSubring c) (WFb W0)) R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun _ => 1) u ∘ₗ π)

set_option maxHeartbeats 800000 in
def TwistedFormulasAreActions : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      IsBuiltFromBasicWeight W0 χ W →
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
      ∃ c1, cc ≤ c1 ∧ ∀ c', c1 ≤ c' →
        TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun u => Units.map φR.toMonoidHom (εA u.1)) ∧
        TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D 0 c' => pPart D u.1)
          (fun u => Units.map φR.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u.1)))

set_option maxHeartbeats 800000 in
def TwistIsInverseNebentypus : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      IsBuiltFromBasicWeight W0 χ W →
      ∀ (m : ℕ) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R), IsQuotientAsCoefficientAlgebra f0 I m φR →
      ∀ a : FiniteAdelicGL₁₁ D → c.O, (∀ u ∈ LevelSubgroup D 0 cc, ((a u : c.O) : Ql B.p) = algebraicNebentypusPart χ u) →
        ∃ c1, ∀ c', c1 ≤ c' → ∀ u ∈ LevelSubgroup D 0 c',
          φR (εA u : f0.range) * algebraMap c.O R (a u) = φR (f0.rangeRestrict (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0))

set_option maxHeartbeats 800000 in
def LatticeQuotientFibrePinned : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∀ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw →
      IsBuiltFromBasicWeight W0 χ W →
      ∀ m, CoefficientModuleQuotientIso f0 I W0 W εA cc m

def LatticeQuotientPinnedOfParts : Prop := DescendedLatticeAgrees → ContrB → TwistedFormulasAreActions → TwistIsInverseNebentypus → LatticeQuotientFibrePinned

set_option maxHeartbeats 800000 in
def NebentypusDataPinned : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p), χ.δ = 1 →
    (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) → EvS χ 0 f0 →
    (∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : f0.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal f0.range, (∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite (f0.range ⧸ I m)) →
    (∀ s : ℕ → f0.range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    ∃ (W : LowestWeightDataChoice D (lamOf χ)) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))), IsNebentypusData f0 χ W ε εA cc U Uw ∧ IsBuiltFromBasicWeight W0 χ W

def CohomologyEmbeddingOfPinned : Prop := NebentypusDataPinned → LatticeQuotientFibrePinned → UpNilpotentOnCochains → FiniteCochainModel → TwistedCohomologyEmbedding
end ArtinGalois.Fam
