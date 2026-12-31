import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
open DworkFamily.St (Ql)
section defs
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
def P3 {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) :
    Submodule (Ql B.p) (TwistedPadicCohomology W0 f cc i) :=
  ((⨅ w, unitPart (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)))) ⊓ (⨅ w, unitPart (cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))))) ⊓
  ((⨅ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : Fin (B.b + 2)),
      nilPart (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w j.val)) -
        ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1)) ⊓
   (⨅ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : Fin (B.b + 1)),
      nilPart (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • cohomologyEndomorphism i (cochainMapOfHom D (o.M w j.val)) -
        (Nat.choose B.b j.val : Ql B.p) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1))))))
theorem fixedPart_eq_inf_maxGenEigenspace {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) :
    UnitPartEigenspace o i = P3 o i ⊓ ⨅ (w : PlaceOutsideLevel D n) (j : Fin D.N),
      (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j))).maxGenEigenspace (f (T D c n w (j.val + 1))) := rfl
end defs
def baseChangedCycles {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (n : ℕ) {L : Type} [Field L]
    (h : LevelWeightDiamondAlgebra D c n →+* L) (i : ℕ) : Submodule L (Fin (C.rk n i) → L) :=
  LinearMap.ker ((C.d n i).map h).mulVecLin
def baseChangedBoundaries {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (n : ℕ) {L : Type} [Field L]
    (h : LevelWeightDiamondAlgebra D c n →+* L) : ∀ i : ℕ, Submodule L (Fin (C.rk n i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range ((C.d n i).map h).mulVecLin
def FibreComparisonAtFiniteOrderPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU) (i : ℕ), i ≤ D.β →
        ∃ g : (Fin (C.rk n i) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          (∀ x ∈ baseChangedCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i) ∧
          (baseChangedCycles C n (chS f) i).map g = P3 o i ∧
          ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangedCycles C n (chS f) i,
            g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x)
end ArtinGaloisProofs.cmpin
