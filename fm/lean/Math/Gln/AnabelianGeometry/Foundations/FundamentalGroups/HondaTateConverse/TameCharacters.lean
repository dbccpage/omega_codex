import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.FunctionFieldData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.GroupForm

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

variable (k L A) in
abbrev primeToPTower (p : ℕ) : IntermediateField L A := sgT k L A {r | r.Prime ∧ r ≠ p} Set.univ

variable (k L A) in
abbrev primeToPGaloisGroup (p : ℕ) : Type := sigmaGaloisGroup k L A {r | r.Prime ∧ r ≠ p} Set.univ

variable (k L A) in
abbrev primeToPTowerPlaces (p : ℕ) : Type := sigmaTowerPlace k L A {r | r.Prime ∧ r ≠ p} Set.univ

def IsCanonicalInertiaGen {p : ℕ} (c : primeToPTowerPlaces k L A p → primeToPGaloisGroup k L A p) (ze : ℕ → k) : Prop :=
  ∀ (x : primeToPTowerPlaces k L A p) (t : L) (r v : primeToPTower k L A p) (n : ℕ),
    (x.1.comap (algebraMap L _)).valuation t < 1 →
    (∀ a : L, (x.1.comap (algebraMap L _)).valuation a < 1 →
      (x.1.comap (algebraMap L _)).valuation a ≤ (x.1.comap (algebraMap L _)).valuation t) →
    0 < n → ¬ p ∣ n → x.1.valuation v = 1 → r ^ n = algebraMap L _ t * v →
    x.1.valuation (c x r / r - algebraMap L _ (algebraMap k L (ze n))) < 1

def IsTowerGroupData {p q : ℕ} (ps : primeToPTower k L A p ≃+* primeToPTower k L A p)
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)) : Prop :=
  (∀ (σ : primeToPGaloisGroup k L A p) (W : primeToPTowerPlaces k L A p), σ • W = sigmaPlaceMap σ W) ∧ V.p = p ∧ V.q = q ∧
  (∀ σ t, V.ph σ t = ps (σ (ps.symm t))) ∧ (∀ W, (V.Ph W).1 = W.1.comap ps.symm.toRingHom) ∧
  IsCanonicalInertiaGen V.c V.ze

def TowerConverseHypotheses (p q : ℕ) (g : ℤ) (ps : primeToPTower k L A p ≃+* primeToPTower k L A p) : Prop :=
  p.Prime ∧ IsAlgClosed k ∧ CharP k p ∧ (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) ∧
  IsAlgClosure L A ∧ IsFunField k L ∧ IsGenus k L g ∧ isSigmaFrobenius q ps

def TowerGroupDataExists : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p), TowerConverseHypotheses p q g ps →
    ∃ (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
      (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), IsTowerGroupData (q := q) ps V

def fixedSubfieldOfSet {T : Type} [Field T] (S : Set (T ≃+* T)) : Subfield T where
  carrier := {t | ∀ s ∈ S, s t = t}
  mul_mem' := fun {a b} ha hb s hs => by rw [map_mul, ha s hs, hb s hs]
  one_mem' := fun s _ => map_one s
  add_mem' := fun {a b} ha hb s hs => by rw [map_add, ha s hs, hb s hs]
  zero_mem' := fun s _ => map_zero s
  neg_mem' := fun {a} ha s hs => by rw [map_neg, ha s hs]
  inv_mem' := fun a ha s hs => by rw [map_inv₀, ha s hs]

def towerAutOfSubgroup {p : ℕ} (ps : primeToPTower k L A p ≃+* primeToPTower k L A p)
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (H : Subgroup V.FrobeniusSemidirectProduct) : Set (primeToPTower k L A p ≃+* primeToPTower k L A p) :=
  {r | ∃ h ∈ H, ∀ t, r t = h.left (((ps : RingAut (primeToPTower k L A p)) ^ Multiplicative.toAdd h.right) t)}

def levelFixedField₂ {p : ℕ} (ps : primeToPTower k L A p ≃+* primeToPTower k L A p)
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ) : Subfield (primeToPTower k L A p) :=
  fixedSubfieldOfSet (towerAutOfSubgroup ps V (V.levelSubgroup₃ N j))

def LevelFieldIsFunctionField : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p), TowerConverseHypotheses p q g ps →
    ∀ (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
      (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), IsTowerGroupData (q := q) ps V →
    ∀ (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ), V.Lev N j →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F (levelFixedField₂ ps V N j)),
      Fintype.card F = q ^ j ∧
      (∀ c : F, ∃ a : k, ((algebraMap F (levelFixedField₂ ps V N j) c : levelFixedField₂ ps V N j) : primeToPTower k L A p)
        = algebraMap L _ (algebraMap k L a)) ∧
      IsFunField F (levelFixedField₂ ps V N j) ∧
      ∃ e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j),
        (∀ x, (e (Quot.mk _ x)).1 = x.1.comap (levelFixedField₂ ps V N j).subtype) ∧
        ∀ x, (∃ s ∈ V.levelSubgroup₃ N j, V.act s x = x ∧ V.dg s = ((j * (e (Quot.mk _ x)).deg : ℕ) : ℤ)) ∧
          (∀ s ∈ V.levelSubgroup₃ N j, V.act s x = x → ((j * (e (Quot.mk _ x)).deg : ℕ) : ℤ) ∣ V.dg s) ∧
          ∃ jR : PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x)) →+* k, ∀ (b : (e (Quot.mk _ x)).1) (a : k),
            x.1.valuation (((b : levelFixedField₂ ps V N j) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L a)) < 1 →
            jR (IsLocalRing.residue _ b) = a

def IsLevelFieldData {p q : ℕ} (ps : primeToPTower k L A p ≃+* primeToPTower k L A p)
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
    (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ) (F : Type) [Field F] [Fintype F]
    [Algebra F (levelFixedField₂ ps V N j)] (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j)) : Prop :=
  Fintype.card F = q ^ j ∧
  (∀ c : F, ∃ a : k, ((algebraMap F (levelFixedField₂ ps V N j) c : levelFixedField₂ ps V N j) : primeToPTower k L A p)
    = algebraMap L _ (algebraMap k L a)) ∧
  IsFunField F (levelFixedField₂ ps V N j) ∧ ∀ x, (e (Quot.mk _ x)).1 = x.1.comap (levelFixedField₂ ps V N j).subtype

def IsHeckeCharacterAssignment {p : ℕ} {ps : primeToPTower k L A p ≃+* primeToPTower k L A p}
    [MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)] {V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)}
    {N : Subgroup (primeToPGaloisGroup k L A p)} {j l : ℕ} [Fact l.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra F (levelFixedField₂ ps V N j)] (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j))
    [∀ v : HPlace F (levelFixedField₂ ps V N j), Fintype (PlaceResidueField F (levelFixedField₂ ps V N j) v)]
    (rd : Ide F (levelFixedField₂ ps V N j) →* DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)))
    (Th : (V.levelSubgroup₃ N j →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)) →* (PadicAlgCl l)ˣ)) : Prop :=
  (∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), Th ch ∈ tameHeckeCharacters rd) ∧
  (∀ ch₁ ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ ch₂ ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l),
    Th (ch₁ * ch₂) = Th ch₁ * Th ch₂) ∧
  ∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ x,
    (∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl (V.c x ^ V.levelRamificationIndex N x) → ch h = 1) →
    ∀ s : V.levelSubgroup₃ N j, V.act (s : V.FrobeniusSemidirectProduct) x = x →
      V.dg (s : V.FrobeniusSemidirectProduct) = ((j * (e (Quot.mk _ x)).deg : ℕ) : ℤ) →
      Th ch (Multiplicative.ofAdd (Finsupp.single (e (Quot.mk _ x)) 1), 1) = ch s

def GaloisTowerEmbedsAlgClosure : Prop :=
    ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p), TowerConverseHypotheses p q g ps →
    ∀ (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
      (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), IsTowerGroupData (q := q) ps V →
    ∀ (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ), V.Lev N j → ∀ (l : ℕ) (_ : Fact l.Prime), l ≠ p →
    ∀ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F (levelFixedField₂ ps V N j))
      (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j)), IsLevelFieldData (q := q) ps V N j F e →
    ∃ ι : primeToPTower k L A p →+* HE.Cl (levelFixedField₂ ps V N j),
      (∀ a : levelFixedField₂ ps V N j, ι a = algebraMap (levelFixedField₂ ps V N j) (HE.Cl (levelFixedField₂ ps V N j)) a) ∧
      ∃ Ps : (V.levelSubgroup₃ N j →* (PadicAlgCl l)ˣ) → (HE.GK (levelFixedField₂ ps V N j) →* (PadicAlgCl l)ˣ),
        Set.InjOn Ps (V.levelFiniteOrderCharacters N j (PadicAlgCl l)) ∧
        (∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), IsOfFinOrder (Ps ch) ∧
          IsOpen ((Ps ch).ker : Set (HE.GK (levelFixedField₂ ps V N j)))) ∧
        (∀ ch₁ ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ ch₂ ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l),
          Ps (ch₁ * ch₂) = Ps ch₁ * Ps ch₂) ∧
        (∀ et : HE.GK (levelFixedField₂ ps V N j) →* (PadicAlgCl l)ˣ, (∃ n : ℕ, ¬ p ∣ n ∧ et ^ n = 1) →
          IsOpen (et.ker : Set (HE.GK (levelFixedField₂ ps V N j))) → ∃ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), Ps ch = et) ∧
        (∀ (gk : HE.GK (levelFixedField₂ ps V N j)) (m : ℕ),
          (∀ a : k, gk (ι (algebraMap L _ (algebraMap k L a))) = ι (algebraMap L _ (algebraMap k L a)) ^ (q ^ (j * m))) →
          ∃ h : V.levelSubgroup₃ N j, V.dg (h : V.FrobeniusSemidirectProduct) = ((j * m : ℕ) : ℤ) ∧ ∀ t, gk (ι t) = ι ((h : V.FrobeniusSemidirectProduct).left
            (((ps : RingAut (primeToPTower k L A p)) ^ Multiplicative.toAdd (h : V.FrobeniusSemidirectProduct).right) t))) ∧
        ∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ (gk : HE.GK (levelFixedField₂ ps V N j)) (h : V.levelSubgroup₃ N j),
          (∀ t, gk (ι t) = ι ((h : V.FrobeniusSemidirectProduct).left
            (((ps : RingAut (primeToPTower k L A p)) ^ Multiplicative.toAdd (h : V.FrobeniusSemidirectProduct).right) t))) →
          Ps ch gk = ch h

def HeckeCharacterAssignmentExists : Prop :=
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
    ∃ Th : (V.levelSubgroup₃ N j →* (PadicAlgCl l)ˣ) → (DivisorUnitIdele (HPlace F (levelFixedField₂ ps V N j)) (PlaceResidueField F (levelFixedField₂ ps V N j)) →* (PadicAlgCl l)ˣ), IsHeckeCharacterAssignment (l := l) e rd Th

def HeckeLocalComponent : Prop :=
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
      ∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ x (a : ℕ) (r : (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x)))ˣ)
          (b : (e (Quot.mk _ x)).1), IsLocalRing.residue _ b = (r : PlaceResidueField F _ _) →
        x.1.valuation (((b : levelFixedField₂ ps V N j) : primeToPTower k L A p) - algebraMap L _ (algebraMap k L
          (V.ze (Fintype.card (PlaceResidueField F (levelFixedField₂ ps V N j) (e (Quot.mk _ x))) - 1) ^ a))) < 1 →
        ∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct) = SemidirectProduct.inl (V.c x ^ V.levelRamificationIndex N x) →
          ideleCharLocalComponent (Th ch) (e (Quot.mk _ x)) r = (ch h)⁻¹ ^ a

def HeckeCharacterAssignmentExhausts : Prop :=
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
      Set.InjOn Th (V.levelFiniteOrderCharacters N j (PadicAlgCl l)) ∧
      ∀ ch' ∈ tameHeckeCharacters (Om := PadicAlgCl l) rd, ∃ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∃ z : (PadicAlgCl l)ˣ,
        ∀ y, ch' y = Th ch y * z ^ residueDivisorDegree (F := F) (R := PlaceResidueField F (levelFixedField₂ ps V N j)) (Multiplicative.toAdd y.1)

def AbelianDataTransport : Prop :=
  ∀ (F Om Pl Pl' : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (e : Pl' ≃ Pl) (A : IdeleCharacterData F Om Pl R), IsWeaklyAdmissibleCharData A →
    ∃ A' : IdeleCharacterData F Om Pl' (fun y => R (e y)), A'.ps = A.ps ∧ A'.g = A.g ∧ A'.P = A.P ∧ A'.s = A.s ∧
      (∀ ch' : DivisorUnitIdele Pl' (fun y => R (e y)) →* Omˣ, ch' ∈ A'.CC ↔ ∃ ch ∈ A.CC,
        ∀ (E : Pl' →₀ ℤ) (u : (y : Pl') → (R (e y))ˣ),
          ch' (Multiplicative.ofAdd E, u)
            = ch (Multiplicative.ofAdd (E.equivMapDomain e), Equiv.piCongrLeft (fun y => (R y)ˣ) e u)) ∧
      IsWeaklyAdmissibleCharData A'

def LevelGenusUnique : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (Om : Type) [Field Om] [IsAlgClosed Om] [CharZero Om]
    (N : Subgroup Ga) (j : ℕ) (D D' : V.LevelCoreData N j Om), D.A.g = D'.A.g

def ResidueFieldsFinite : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K], IsFunField F K →
    ∀ v : HPlace F K, Finite (PlaceResidueField F K v)

def GenusAndUniformisersExist : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K], IsFunField F K →
    (∃ g : ℕ, IsGenus F K (g : ℤ)) ∧ ∀ v : HPlace F K, ∃ t : Kˣ, IsUnif v (t : K)

def TopLevelFieldGenus : Prop :=
  ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p), TowerConverseHypotheses p q g ps →
    ∀ (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
      (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), IsTowerGroupData (q := q) ps V →
    ∀ j : ℕ, V.Lev ⊤ j →
    ∀ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F (levelFixedField₂ ps V ⊤ j))
      (e : V.orbitPlaces (V.levelSubgroup₃ ⊤ j) ≃ HPlace F (levelFixedField₂ ps V ⊤ j)), IsLevelFieldData (q := q) ps V ⊤ j F e →
      IsGenus F (levelFixedField₂ ps V ⊤ j) g

def TowerConverseGroupFormOfParts : Prop :=
  TowerGroupDataExists → LevelFieldIsFunctionField → TopLevelFieldGenus → ResidueFieldsFinite → GenusAndUniformisersExist →
    IdeleReductionExists → FunctionFieldGivesAbelianData → HeckeCharacterAssignmentExists → HeckeLocalComponent → HeckeCharacterAssignmentExhausts →
    AbelianDataTwist → AbelianDataTransport → LevelGenusUnique → TowerConverseGroupForm

end G
end PadicSections
