import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.IdeleNorm

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

section
variable {p : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {ps : primeToPTower k L A p ≃+* primeToPTower k L A p} [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)]
  {V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)} {N : Subgroup (primeToPGaloisGroup k L A p)} {j m : ℕ}
  {F F' : Type} [Field F] [Field F'] [Algebra F (levelFixedField₂ ps V N j)] [Algebra F' (levelFixedField₂ ps V N (j * m))]

def placeBelowDeeperLevel (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j))
    (e' : V.orbitPlaces (V.levelSubgroup₃ N (j * m)) ≃ HPlace F' (levelFixedField₂ ps V N (j * m)))
    (y' : HPlace F' (levelFixedField₂ ps V N (j * m))) : HPlace F (levelFixedField₂ ps V N j) :=
  e (levelOrbitMap V N j m (e'.symm y'))

noncomputable def levelResidueDegree (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j))
    (e' : V.orbitPlaces (V.levelSubgroup₃ N (j * m)) ≃ HPlace F' (levelFixedField₂ ps V N (j * m)))
    (y' : HPlace F' (levelFixedField₂ ps V N (j * m))) : ℕ :=
  (j * m * y'.deg) / (j * (placeBelowDeeperLevel e e' y').deg)

end

def LevelEmbeddingResidueNorms : Prop :=
    ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p), TowerConverseHypotheses p q g ps →
    ∀ (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
      (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), IsTowerGroupData (q := q) ps V →
    ∀ (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ), V.Lev N j →
    ∀ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F (levelFixedField₂ ps V N j))
      (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j)), IsLevelFieldData (q := q) ps V N j F e →
    ∀ (_ : ∀ v : HPlace F (levelFixedField₂ ps V N j), Fintype (PlaceResidueField F (levelFixedField₂ ps V N j) v))
      (pi : HPlace F (levelFixedField₂ ps V N j) → (levelFixedField₂ ps V N j)ˣ), (∀ v, IsUnif v (pi v : levelFixedField₂ ps V N j)) →
    ∀ rd, IsIdeleReduction pi rd →
    ∀ (m : ℕ) (_ : V.Lev N (j * m)) (F' : Type) (_ : Field F') (_ : Fintype F')
      (_ : Algebra F' (levelFixedField₂ ps V N (j * m)))
      (e' : V.orbitPlaces (V.levelSubgroup₃ N (j * m)) ≃ HPlace F' (levelFixedField₂ ps V N (j * m))),
      IsLevelFieldData (q := q) ps V N (j * m) F' e' →
    ∀ (_ : ∀ v : HPlace F' (levelFixedField₂ ps V N (j * m)), Fintype (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) v))
      (pi' : HPlace F' (levelFixedField₂ ps V N (j * m)) → (levelFixedField₂ ps V N (j * m))ˣ),
      (∀ v, IsUnif v (pi' v : levelFixedField₂ ps V N (j * m))) →
    ∀ rd', IsIdeleReduction pi' rd' →
    letI : ∀ v : HPlace F (levelFixedField₂ ps V N j), Algebra F (PlaceResidueField F (levelFixedField₂ ps V N j) v) := fun v => PlaceResidueAlgebra v
    letI : ∀ v : HPlace F' (levelFixedField₂ ps V N (j * m)), Algebra F' (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) v) := fun v => PlaceResidueAlgebra v
    ∃ ι : levelFixedField₂ ps V N j →+* levelFixedField₂ ps V N (j * m),
      (∀ a : levelFixedField₂ ps V N j, ((ι a : levelFixedField₂ ps V N (j * m)) : primeToPTower k L A p) = (a : primeToPTower k L A p)) ∧
    ∃ nr : ∀ y' : HPlace F' (levelFixedField₂ ps V N (j * m)),
        PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) y' →* ((y : HPlace F (levelFixedField₂ ps V N j)) → PlaceResidueField F (levelFixedField₂ ps V N j) y),
      (∀ y' r' y, y ≠ placeBelowDeeperLevel e e' y' → nr y' r' y = 1) ∧
      (∀ x (f : ℕ), f * (j * (e (Quot.mk _ x)).deg) = j * m * (e' (Quot.mk _ x)).deg →
        ∀ (r : (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x)))ˣ) (b : (e (Quot.mk _ x)).1)
          (r' : (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) (e' (Quot.mk _ x)))ˣ) (b' : (e' (Quot.mk _ x)).1)
          (a : k), IsLocalRing.residue _ b = (r : PlaceResidueField F _ _) →
          IsLocalRing.residue _ b' = (r' : PlaceResidueField F' _ _) →
          x.1.valuation (((b' : (levelFixedField₂ ps V N (j * m))) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L a)) < 1 →
          x.1.valuation (((b : (levelFixedField₂ ps V N j)) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L
            (a ^ ((Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) ^ f - 1) /
              (Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) - 1))))) < 1 →
          nr (e' (Quot.mk _ x)) (r' : PlaceResidueField F' _ _) = Pi.mulSingle (e (Quot.mk _ x)) (r : PlaceResidueField F _ _)) ∧
      (∀ y', j * (placeBelowDeeperLevel e e' y').deg ∣ j * m * y'.deg) ∧
      (∀ y', IsUnif y' (ι (pi (placeBelowDeeperLevel e e' y') : levelFixedField₂ ps V N j))) ∧
      letI : Algebra (levelFixedField₂ ps V N j) (levelFixedField₂ ps V N (j * m)) := ι.toAlgebra
      ∀ (a' : levelFixedField₂ ps V N (j * m)) (o : HPlace F' (levelFixedField₂ ps V N (j * m)) → ℤ), a' ≠ 0 →
        (∀ y', y'.1.valuation a' = y'.1.valuation (ι (pi (placeBelowDeeperLevel e e' y') : levelFixedField₂ ps V N j)) ^ (o y')) →
        ∀ (y : HPlace F (levelFixedField₂ ps V N j)) (S : Finset (HPlace F' (levelFixedField₂ ps V N (j * m)))),
          (∀ y', y' ∈ S ↔ placeBelowDeeperLevel e e' y' = y) →
          y.1.valuation (Algebra.norm (levelFixedField₂ ps V N j) a') =
            y.1.valuation (pi y : levelFixedField₂ ps V N j) ^ (∑ y' ∈ S, (levelResidueDegree e e' y' : ℤ) * o y') ∧
          ∀ (b : y.1) (b' : (y' : HPlace F' (levelFixedField₂ ps V N (j * m))) → y'.1),
            (b : levelFixedField₂ ps V N j) = Algebra.norm (levelFixedField₂ ps V N j) a' *
              (pi y : levelFixedField₂ ps V N j) ^ (-(∑ y' ∈ S, (levelResidueDegree e e' y' : ℤ) * o y')) →
            (∀ y' ∈ S, (b' y' : levelFixedField₂ ps V N (j * m)) =
              a' * (ι (pi (placeBelowDeeperLevel e e' y') : levelFixedField₂ ps V N j)) ^ (-(o y'))) →
            IsLocalRing.residue _ b = ∏ y' ∈ S, nr y' (IsLocalRing.residue _ (b' y')) y

end G
end PadicSections
