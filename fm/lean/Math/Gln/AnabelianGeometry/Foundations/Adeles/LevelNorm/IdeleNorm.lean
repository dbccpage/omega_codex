import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.Statement

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

def levelOrbitMap {k Ga XX : Type} [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (N : Subgroup Ga) (j m : ℕ) :
    V.orbitPlaces (V.levelSubgroup₃ N (j * m)) → V.orbitPlaces (V.levelSubgroup₃ N j) :=
  Quot.map id fun _ _ h => by
    obtain ⟨s, hs, hx⟩ := h
    refine ⟨s, ?_, hx⟩
    refine Subgroup.closure_mono (fun t ht => ?_) hs
    obtain ⟨h1, h2⟩ := ht
    exact ⟨h1, dvd_trans (by exact_mod_cast Dvd.intro m rfl) h2⟩

theorem levelOrbitMap_mk {k Ga XX : Type} [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (N : Subgroup Ga) (j m : ℕ) (x : XX) :
    levelOrbitMap V N j m (Quot.mk _ x) = Quot.mk _ x := rfl

def FinitePlacesOverLevel : Prop :=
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
    ∀ y : HPlace F (levelFixedField₂ ps V N j),
      {y' : HPlace F' (levelFixedField₂ ps V N (j * m)) | e (levelOrbitMap V N j m (e'.symm y')) = y}.Finite

def LevelIdeleNormFormula : Prop :=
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
    ∃ nm : DivisorUnitIdele (HPlace F' (levelFixedField₂ ps V N (j * m))) (PlaceResidueField F' (levelFixedField₂ ps V N (j * m))) →* DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)),
      (∀ x (f : ℕ), f * (j * (e (Quot.mk _ x)).deg) = j * m * (e' (Quot.mk _ x)).deg →
        (nm (Multiplicative.ofAdd (Finsupp.single (e' (Quot.mk _ x)) 1), 1)).1 =
          Multiplicative.ofAdd (Finsupp.single (e (Quot.mk _ x)) (f : ℤ))) ∧
      (∀ x (f : ℕ), f * (j * (e (Quot.mk _ x)).deg) = j * m * (e' (Quot.mk _ x)).deg →
        ∀ (r : (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x)))ˣ) (b : (e (Quot.mk _ x)).1)
          (r' : (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) (e' (Quot.mk _ x)))ˣ) (b' : (e' (Quot.mk _ x)).1)
          (a : k), IsLocalRing.residue _ b = (r : PlaceResidueField F _ _) →
          IsLocalRing.residue _ b' = (r' : PlaceResidueField F' _ _) →
          x.1.valuation (((b' : (levelFixedField₂ ps V N (j * m))) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L a)) < 1 →
          x.1.valuation (((b : (levelFixedField₂ ps V N j)) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L
            (a ^ ((Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) ^ f - 1) /
              (Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) - 1))))) < 1 →
          nm (1, Pi.mulSingle (e' (Quot.mk _ x)) r') = (1, Pi.mulSingle (e (Quot.mk _ x)) r)) ∧
      (∀ x, ∃ (f : ℕ) (w : (y : HPlace F (levelFixedField₂ ps V N j)) → (PlaceResidueField F (levelFixedField₂ ps V N j) y)ˣ),
        f * (j * (e (Quot.mk _ x)).deg) = j * m * (e' (Quot.mk _ x)).deg ∧
        nm (Multiplicative.ofAdd (Finsupp.single (e' (Quot.mk _ x)) 1), 1) =
          (Multiplicative.ofAdd (Finsupp.single (e (Quot.mk _ x)) (f : ℤ)), w) ∧
        ∀ y, y ≠ e (Quot.mk _ x) → w y = 1) ∧
      (∀ (u' : (y' : HPlace F' (levelFixedField₂ ps V N (j * m))) → (PlaceResidueField F' (levelFixedField₂ ps V N (j * m)) y')ˣ) (S : Set (HPlace F (levelFixedField₂ ps V N j))),
        (∀ y', e (levelOrbitMap V N j m (e'.symm y')) ∈ S → u' y' = 1) →
        ∃ w : (y : HPlace F (levelFixedField₂ ps V N j)) → (PlaceResidueField F (levelFixedField₂ ps V N j) y)ˣ, nm (1, u') = (1, w) ∧ ∀ y ∈ S, w y = 1) ∧
      (∀ X, residueDivisorDegree (F := F) (R := PlaceResidueField F (levelFixedField₂ ps V N j)) (Multiplicative.toAdd (nm X).1) =
        (m : ℤ) * residueDivisorDegree (F := F') (R := PlaceResidueField F' (levelFixedField₂ ps V N (j * m))) (Multiplicative.toAdd X.1)) ∧
      ∀ x' : Ide F' (levelFixedField₂ ps V N (j * m)), (∃ a', ∀ v, (x' : HPlace F' (levelFixedField₂ ps V N (j * m)) → (levelFixedField₂ ps V N (j * m))ˣ) v = a') →
        ∃ x : Ide F (levelFixedField₂ ps V N j), (∃ a, ∀ v, (x : HPlace F (levelFixedField₂ ps V N j) → (levelFixedField₂ ps V N j)ˣ) v = a) ∧ nm (rd' x') = rd x

def CharTrivialOnDegreeZeroStabilizer : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (N : Subgroup Ga) (j : ℕ), V.Lev N j →
    ∀ (Om : Type) [Field Om], ∀ ch ∈ V.levelFiniteOrderCharacters N j Om, ∀ x : XX,
      (∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl (V.c x ^ V.levelRamificationIndex N x) → ch h = 1) →
      ∀ s : V.levelSubgroup₃ N j, V.act (s : V.FrobeniusSemidirectProduct) x = x → V.dg (s : V.FrobeniusSemidirectProduct) = 0 → ch s = 1

def CharUnramifiedOffFiniteOrbits : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (N : Subgroup Ga) (j : ℕ), V.Lev N j →
    ∀ (m : ℕ), V.Lev N (j * m) →
    ∀ (Om : Type) [Field Om], ∀ ch ∈ V.levelFiniteOrderCharacters N j Om,
      ∃ S : Finset (V.orbitPlaces (V.levelSubgroup₃ N (j * m))), ∀ x : XX, Quot.mk _ x ∉ S →
        ∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl (V.c x ^ V.levelRamificationIndex N x) → ch h = 1

def IdeleReductionSurjective : Prop :=
  ∀ (ka K : Type) [Field ka] [Fintype ka] [Field K] [Algebra ka K]
    [∀ v : HPlace ka K, Fintype (PlaceResidueField ka K v)], IsFunField ka K →
    ∀ pi : HPlace ka K → Kˣ, (∀ v, IsUnif v (pi v : K)) →
      ∀ rd : Ide ka K →* DivisorUnitIdele (HPlace ka K) (PlaceResidueField ka K), IsIdeleReduction pi rd → Function.Surjective rd

end G
end PadicSections
