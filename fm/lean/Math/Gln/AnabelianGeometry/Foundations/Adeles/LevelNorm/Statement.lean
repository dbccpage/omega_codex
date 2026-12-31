import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.LocalComponents

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

def LevelIdeleNormExists : Prop :=
    ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p), TowerConverseHypotheses p q g ps →
    ∀ (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
      (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), IsTowerGroupData (q := q) ps V →
    ∀ (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ), V.Lev N j → ∀ (l : ℕ) (_ : Fact l.Prime), l ≠ p →
    ∀ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F (levelFixedField₂ ps V N j))
      (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j)), IsLevelFieldData (q := q) ps V N j F e →
    ∀ (_ : ∀ v : HPlace F (levelFixedField₂ ps V N j), Fintype (PlaceResidueField F (levelFixedField₂ ps V N j) v))
      (pi : HPlace F (levelFixedField₂ ps V N j) → (levelFixedField₂ ps V N j)ˣ), (∀ v, IsUnif v (pi v : levelFixedField₂ ps V N j)) →
    ∀ rd, IsIdeleReduction pi rd →
    ∀ Th : (V.levelSubgroup₃ N j →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)) →* (PadicAlgCl l)ˣ), IsHeckeCharacterAssignment (l := l) e rd Th →
    ∀ (m : ℕ) (_ : V.Lev N (j * m)) (F' : Type) (_ : Field F') (_ : Fintype F')
      (_ : Algebra F' (levelFixedField₂ ps V N (j * m)))
      (e' : V.orbitPlaces (V.levelSubgroup₃ N (j * m)) ≃ HPlace F' (levelFixedField₂ ps V N (j * m))),
      IsLevelFieldData (q := q) ps V N (j * m) F' e' →
    ∀ (_ : ∀ v : HPlace F' (levelFixedField₂ ps V N (j * m)), Fintype (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) v))
      (pi' : HPlace F' (levelFixedField₂ ps V N (j * m)) → (levelFixedField₂ ps V N (j * m))ˣ),
      (∀ v, IsUnif v (pi' v : levelFixedField₂ ps V N (j * m))) →
    ∀ rd', IsIdeleReduction pi' rd' →
    ∀ Th' : (V.levelSubgroup₃ N (j * m) →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F' (levelFixedField₂ ps V N (j * m)))
          (PlaceResidueField F' (levelFixedField₂ ps V N (j * m))) →* (PadicAlgCl l)ˣ), IsHeckeCharacterAssignment (l := l) e' rd' Th' →
    ∃ nm : DivisorUnitIdele (HPlace F' (levelFixedField₂ ps V N (j * m))) (PlaceResidueField F' (levelFixedField₂ ps V N (j * m))) →*
        DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)),
      (∀ χ ∈ tameHeckeCharacters (Om := PadicAlgCl l) rd, χ.comp nm ∈ tameHeckeCharacters rd') ∧
      (∀ x (f : ℕ), f * (j * (e (Quot.mk _ x)).deg) = j * m * (e' (Quot.mk _ x)).deg →
        (nm (Multiplicative.ofAdd (Finsupp.single (e' (Quot.mk _ x)) 1), 1)).1 =
          Multiplicative.ofAdd (Finsupp.single (e (Quot.mk _ x)) (f : ℤ))) ∧
      (∀ x (f : ℕ), f * (j * (e (Quot.mk _ x)).deg) = j * m * (e' (Quot.mk _ x)).deg →
        ∀ (r : (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x)))ˣ) (b : (e (Quot.mk _ x)).1)
          (r' : (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) (e' (Quot.mk _ x)))ˣ) (b' : (e' (Quot.mk _ x)).1)
          (a : k), IsLocalRing.residue _ b = (r : PlaceResidueField F _ _) →
          IsLocalRing.residue _ b' = (r' : PlaceResidueField F' _ _) →
          x.1.valuation (((b' : levelFixedField₂ ps V N (j * m)) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L a)) < 1 →
          x.1.valuation (((b : levelFixedField₂ ps V N j) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L
            (a ^ ((Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) ^ f - 1) /
              (Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) - 1))))) < 1 →
          nm (1, Pi.mulSingle (e' (Quot.mk _ x)) r') = (1, Pi.mulSingle (e (Quot.mk _ x)) r)) ∧
      ∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l),
        Th' (ch.comp (Subgroup.inclusion (levelSubgroup_mul_le V N j m))) = (Th ch).comp nm

end G
end PadicSections
