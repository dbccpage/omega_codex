import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.TameCharacters

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

def LocalComponentEqOfInertia : Prop :=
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
    letI : ∀ v : HPlace F (levelFixedField₂ ps V N j), Algebra F (PlaceResidueField F (levelFixedField₂ ps V N j) v) :=
      fun v => PlaceResidueAlgebra v
    ∀ Th : (V.levelSubgroup₃ N j →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)) →* (PadicAlgCl l)ˣ), IsHeckeCharacterAssignment (l := l) e rd Th →
      ∀ ch₁ ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ ch₂ ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ x (h : V.levelSubgroup₃ N j),
        (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl (V.c x ^ V.levelRamificationIndex N x) → ch₁ h = ch₂ h →
        ideleCharLocalComponent (Th ch₁) (e (Quot.mk _ x)) = ideleCharLocalComponent (Th ch₂) (e (Quot.mk _ x))

def KummerLocalComponent : Prop :=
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
    letI : ∀ v : HPlace F (levelFixedField₂ ps V N j), Algebra F (PlaceResidueField F (levelFixedField₂ ps V N j) v) :=
      fun v => PlaceResidueAlgebra v
    ∀ Th : (V.levelSubgroup₃ N j →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)) →* (PadicAlgCl l)ˣ), IsHeckeCharacterAssignment (l := l) e rd Th →
      ∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ x,
        Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) = Fintype.card F →
        ∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl (V.c x ^ V.levelRamificationIndex N x) →
        ∃ ku ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ku h = ch h ∧
          ∀ (a : ℕ) (r : (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x)))ˣ) (b : (e (Quot.mk _ x)).1),
            IsLocalRing.residue _ b = (r : PlaceResidueField F _ _) →
            x.1.valuation (((b : levelFixedField₂ ps V N j) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L
              (V.ze (Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) - 1) ^ a))) < 1 →
            ideleCharLocalComponent (Th ku) (e (Quot.mk _ x)) r = (ku h)⁻¹ ^ a

theorem levelSubgroup_mul_le {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {p : ℕ}
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (N : Subgroup (primeToPGaloisGroup k L A p)) (j m : ℕ) : V.levelSubgroup₃ N (j * m) ≤ V.levelSubgroup₃ N j :=
  Subgroup.closure_mono fun _ hs =>
    ⟨hs.1, dvd_trans (by exact_mod_cast Dvd.intro m rfl) hs.2⟩

def DeeperLevelDegreeOne : Prop :=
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
    letI : ∀ v : HPlace F (levelFixedField₂ ps V N j), Algebra F (PlaceResidueField F (levelFixedField₂ ps V N j) v) :=
      fun v => PlaceResidueAlgebra v
    ∀ Th : (V.levelSubgroup₃ N j →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)) →* (PadicAlgCl l)ˣ), IsHeckeCharacterAssignment (l := l) e rd Th →
      ∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ x,
      ∃ (m : ℕ) (_ : V.Lev N (j * m)) (F' : Type) (_ : Field F') (_ : Fintype F')
        (_ : Algebra F' (levelFixedField₂ ps V N (j * m)))
        (e' : V.orbitPlaces (V.levelSubgroup₃ N (j * m)) ≃ HPlace F' (levelFixedField₂ ps V N (j * m)))
        (_ : IsLevelFieldData (q := q) ps V N (j * m) F' e')
        (_ : ∀ v : HPlace F' (levelFixedField₂ ps V N (j * m)), Fintype (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) v))
        (pi' : HPlace F' (levelFixedField₂ ps V N (j * m)) → (levelFixedField₂ ps V N (j * m))ˣ)
        (rd' : Ide F' (levelFixedField₂ ps V N (j * m)) →*
          DivisorUnitIdele (HPlace F' (levelFixedField₂ ps V N (j * m))) (PlaceResidueField F' (levelFixedField₂ ps V N (j * m))))
        (Th' : (V.levelSubgroup₃ N (j * m) →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F' (levelFixedField₂ ps V N (j * m)))
          (PlaceResidueField F' (levelFixedField₂ ps V N (j * m))) →* (PadicAlgCl l)ˣ)),
        (∀ v, IsUnif v (pi' v : levelFixedField₂ ps V N (j * m))) ∧ IsIdeleReduction pi' rd' ∧
        IsHeckeCharacterAssignment (l := l) e' rd' Th' ∧
        Fintype.card (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) (e' (Quot.mk _ x))) = Fintype.card F' ∧
        ∀ (a : ℕ) (r : (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x)))ˣ) (b : (e (Quot.mk _ x)).1),
          IsLocalRing.residue _ b = (r : PlaceResidueField F _ _) →
          x.1.valuation (((b : levelFixedField₂ ps V N j) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L
            (V.ze (Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) - 1) ^ a))) < 1 →
          ∃ (r' : (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) (e' (Quot.mk _ x)))ˣ) (b' : (e' (Quot.mk _ x)).1),
            IsLocalRing.residue _ b' = (r' : PlaceResidueField F' _ _) ∧
            x.1.valuation (((b' : levelFixedField₂ ps V N (j * m)) : primeToPTower k L A p) - algebraMap L _
              (algebraMap k L (V.ze (Fintype.card (PlaceResidueField F' (levelFixedField₂ ps V N (j * m))
                (e' (Quot.mk _ x))) - 1) ^ a))) < 1 ∧
            ideleCharLocalComponent (Th ch) (e (Quot.mk _ x)) r =
              ideleCharLocalComponent (Th' (ch.comp (Subgroup.inclusion (levelSubgroup_mul_le V N j m)))) (e' (Quot.mk _ x)) r'

end G
end PadicSections
