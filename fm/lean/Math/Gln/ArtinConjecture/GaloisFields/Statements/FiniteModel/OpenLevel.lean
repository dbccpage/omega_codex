import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.IntegralModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
section FiniteModelOpenIdeals
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
abbrev InvertibleOperatorIndex (D : Datum B) (n : ℕ) : Type := {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}
abbrev NilpotentOperatorIndex (D : Datum B) (n : ℕ) : Type :=
  ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1))
def Uop (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) : InvertibleOperatorIndex D n → Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc i)
  | Sum.inl w => cohomologyEndomorphism i (cochainMapOfHom D (o.U w))
  | Sum.inr w => cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))
def Nop (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) : NilpotentOperatorIndex D n → Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc i)
  | Sum.inl (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w j.val)) -
        ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1
  | Sum.inr (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • cohomologyEndomorphism i (cochainMapOfHom D (o.M w j.val)) -
        (Nat.choose B.b j.val : Ql B.p) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))
end FiniteModelOpenIdeals

def PreimageIdealsOpen : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    ∀ m, IsOpenLevelIdeal n ((I m).comap (chS f).rangeRestrict)

set_option maxHeartbeats 800000 in
def FinModelO : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
    ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) →
    (∀ m, Finite ((chS f).range ⧸ I m)) →
    (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
    (∀ m, IsOpenLevelIdeal n ((I m).comap (chS f).rangeRestrict)) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU),
      ∃ (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (uZ : InvertibleOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (nZ : NilpotentOperatorIndex D n → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (tZ : PlaceOutsideLevel D n × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∀ i, dZ (i + 1) * dZ i = 0) ∧ (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ x y : (InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n) ⊕ (PlaceOutsideLevel D n × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (C.rk n i)) ((chS f).range ⧸ I m))
            (hF : IsCM (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
          (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
            LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
              ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
          ∀ t : PlaceOutsideLevel D n × Fin D.N,
            MatrixFamiliesHomotopic (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
              (fun i => F i * ((C.opT n (T D c n t.1 (t.2.val + 1)) i).map (chS f).rangeRestrict).map
                (Ideal.Quotient.mk (I m)))
              (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          ∀ i, (∀ (j : InvertibleOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((huZ j).map (chS f).range.subtype) i z) = Uop o i j (e i z)) ∧
            (∀ (k : NilpotentOperatorIndex D n) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((hnZ k).map (chS f).range.subtype) i z) = Nop o i k (e i z)) ∧
            ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map (chS f).range.subtype) i z) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (e i z)

def FinModelN : Prop := PreimageIdealsOpen → FinModelO → FinModel
end ArtinGalois.Fam
