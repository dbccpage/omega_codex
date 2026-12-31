import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Complexes
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def Cx.RkB (C : Cx D c H) (R : ℕ → ℕ) : Prop := ∀ n i, C.rk n i ≤ R i
def Cx.PS (C : Cx D c H) (R : ℕ → ℕ) (i : ℕ) : Matrix (Fin (R i)) (Fin (R i)) (bS D c) :=
  diagonal fun a => show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if a.val < C.rk n i then 1 else 0
def Cx.dS (C : Cx D c H) (R : ℕ → ℕ) (i : ℕ) : Matrix (Fin (R (i + 1))) (Fin (R i)) (bS D c) := fun a b =>
  show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if h : a.val < C.rk n (i + 1) ∧ b.val < C.rk n i then C.d n i ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
def Cx.tS (C : Cx D c H) (R : ℕ → ℕ) (t : bT D c) (i : ℕ) : Matrix (Fin (R i)) (Fin (R i)) (bS D c) := fun a b =>
  show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if h : a.val < C.rk n i ∧ b.val < C.rk n i then C.opT n (t.at n) i ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

structure MatrixComplex (B Z : Type) [CommRing B] [CommRing Z] where
  rk : ℕ → ℕ
  P : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) B
  Pid : ∀ i, P i * P i = P i
  d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) B
  dP : ∀ i, P (i + 1) * d i * P i = d i
  dd : ∀ i, d (i + 1) * d i = 0
  bnd : ∃ m, ∀ i, m < i → rk i = 0
  op : Z → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) B
  opP : ∀ z i, P i * op z i * P i = op z i
  opc : ∀ z, IsChain d (op z)
  opMul : ∀ z z', ChainHomotopic d (op (z * z')) fun i => op z i * op z' i
  opAdd₂ : ∀ z z', ChainHomotopic d (op (z + z')) fun i => op z i + op z' i
  op1 : ChainHomotopic d (op 1) P
def MatrixComplex.Bd {B Z L : Type} [CommRing B] [CommRing Z] [Field L] (C : MatrixComplex B Z) (f : B →+* L) :
    ∀ i, Submodule L (Fin (C.rk i) → L)
  | 0 => ⊥
  | j + 1 => LinearMap.range ((C.d j).map f).mulVecLin
def MatrixComplex.Factor {B Z : Type} [CommRing B] [CommRing Z] (C : MatrixComplex B Z) (θ : Z →+* B) (i : ℕ) (𝔯 : PrimeSpectrum B) : Prop :=
  ∃ x : Fin (C.rk i) → 𝔯.asIdeal.ResidueField, (C.P i).map (algebraMap B 𝔯.asIdeal.ResidueField) *ᵥ x = x ∧
    (C.d i).map (algebraMap B 𝔯.asIdeal.ResidueField) *ᵥ x = 0 ∧
    (∀ z : Z, ∃ k : ℕ, ((C.op z i).map (algebraMap B 𝔯.asIdeal.ResidueField) - algebraMap B 𝔯.asIdeal.ResidueField (θ z) •
      (1 : Matrix (Fin (C.rk i)) (Fin (C.rk i)) 𝔯.asIdeal.ResidueField)) ^ k *ᵥ x ∈
      C.Bd (algebraMap B 𝔯.asIdeal.ResidueField) i) ∧ x ∉ C.Bd (algebraMap B 𝔯.asIdeal.ResidueField) i
def MatrixComplexFactorLocusClosed : Prop := ∀ (B Z : Type) [CommRing B] [CommRing Z] (C : MatrixComplex B Z) (θ : Z →+* B) (i : ℕ),
  IsClosed {𝔯 : PrimeSpectrum B | C.Factor θ i 𝔯}

section hyp
variable (C : Cx D c H)
abbrev Cx.GeneralizedEigenvectorsAtPoint {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) := GEy y C.rk C.d C.opT i
abbrev Cx.CyclesAtPoint {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) := CyclesAtPoint₂ y C.rk C.d i
abbrev Cx.Bc {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) := BoundariesAtPoint₂ y C.rk C.d i
def Cx.hdim {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) : ℕ :=
  Module.finrank L (Submodule.span L (C.GeneralizedEigenvectorsAtPoint y i)) - Module.finrank L (C.Bc y i)
def Cx.IsHeckeIrreducibleCohomology {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) : Prop :=
  ∀ W : Submodule L (Fin (rankAtPoint y fun n => C.rk n i) → L), (∀ x ∈ C.Bc y i, x ∈ W) → (∀ x ∈ W, x ∈ C.GeneralizedEigenvectorsAtPoint y i) →
    (∀ (h : H), ∀ x ∈ W, C.hY y h i *ᵥ x ∈ W) → (∀ x ∈ W, x ∈ C.Bc y i) ∨ ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y i, x ∈ W
def Z0 {L : Type} [Field L] (f0 : LevelWeightDiamondAlgebra D c 0 →+* L) (rk : ℕ → ℕ → ℕ) (d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n))
    (i : ℕ) : Submodule L (Fin (rk 0 i) → L) := LinearMap.ker ((d 0 i).map f0).mulVecLin
def B0 {L : Type} [Field L] (f0 : LevelWeightDiamondAlgebra D c 0 →+* L) (rk : ℕ → ℕ → ℕ) (d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)) :
    ∀ i : ℕ, Submodule L (Fin (rk 0 i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range ((d 0 i).map f0).mulVecLin
def IsLevelZeroEmbedding (y : bT D c →+* Ql B.p) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (rk : ℕ → ℕ → ℕ)
    (d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n))
    (op : ∀ n, AbstractLevelHeckeAlgebra D c n → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)) (i : ℕ)
    (ι : (Fin (rankAtPoint y fun n => rk n i) → Ql B.p) →ₗ[Ql B.p] (Fin (rk 0 i) → Ql B.p)) : Prop :=
  (∀ x ∈ CyclesAtPoint₂ y rk d i, ι x ∈ Z0 f0 rk d i) ∧ (∀ x ∈ BoundariesAtPoint₂ y rk d i, ι x ∈ B0 f0 rk d i) ∧
  (∀ x ∈ CyclesAtPoint₂ y rk d i, ι x ∈ B0 f0 rk d i → x ∈ BoundariesAtPoint₂ y rk d i) ∧
  ∀ (t : bT D c) (t0 : ℕ → AbstractLevelHeckeAlgebra D c 0), (∀ n, HeckeMapsToLevelZero n (t.at n) (t0 n)) → ∀ x ∈ CyclesAtPoint₂ y rk d i,
    ∃ b : ℕ → Fin (rk 0 i) → Ql B.p, (∀ n, b n ∈ B0 f0 rk d i) ∧
      Tendsto (fun n => (op 0 (t0 n) i).map f0 *ᵥ ι x + b n) NatHyperfilter₂ (𝓝 (ι ((matrixFamilyAtPoint y fun n => op n (t.at n) i) *ᵥ x)))
def Cx.OccursAtLevelZero {L : Type} [Field L] (f0 : LevelWeightDiamondAlgebra D c 0 →+* L) (s : RamanujanSelberg.Pl D.K → ℕ → L) (i : ℕ) : Prop :=
  ∃ E0 : Set (RamanujanSelberg.Pl D.K), E0.Finite ∧ ∃ x ∈ Z0 f0 C.rk C.d i, x ∉ B0 f0 C.rk C.d i ∧
    ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → ∃ k : ℕ,
      ((C.opT 0 (T D c 0 w j) i).map f0 - s w.1 j • (1 : Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) L)) ^ k *ᵥ x ∈ B0 f0 C.rk C.d i
def heckeOperatorFamily (w : RamanujanSelberg.Pl D.K) (j : ℕ) : bT D c := show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then T D c n ⟨w, h⟩ j else 0
def LiesOverCharacter (χ : Arith D) (y : bT D c →+* Ql B.p) : Prop :=
  ∃ fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, EvSr χ fS ∧ ∀ s x, IsLimS D c s x → y (levelwiseAlgebraMap D c s) = fS x

def SmallU (w : RamanujanSelberg.Pl D.K) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ0 V → ∃ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
    ∀ (i : Fin D.N) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), Valued.v (x : (LocalCorrespondence.lf w).K) = 1 →
      (∃ a ∈ D.nn, Valued.v ((x : (LocalCorrespondence.lf w).K) - 1) ≤ Valued.v (baseToCompletion w (a : D.F))) → ChV ar (U i) x z → z = 1
def IcO (c : Coef B) (w : RamanujanSelberg.Pl D.K) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ0 V → ∀ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V →
    ∀ (i : Fin D.N) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), Valued.v (x : (LocalCorrespondence.lf w).K) = 1 → ChV ar (U i) x z → B.iC.symm z ∈ Oof B c.Ep
def SysIs (S : RamanujanSelberg.RealIsobaricSum D.K) (s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p) : Prop :=
  ∀ᶠ w in Filter.cofinite, ∃ a, S.HasIsobaricSatakeParameters w a ∧ ∀ j, 0 < j → j ≤ D.N →
    s w j = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a.esymm j)
def AlgCen (S : RamanujanSelberg.RealIsobaricSum D.K) : Prop :=
  ∀ i, ArtinGalois.Aut.Sph (S.f i).φ ∧ ∃ ρ : DworkFamily.St.Rep B.p 1, DworkFamily.St.IsRep D.K ρ ∧ ∀ᶠ w in Filter.cofinite, ∀ (P : Ideal DworkFamily.St.Zb) f b,
    P.IsMaximal → P.under (𝓞 D.K) = w.asIdeal → DworkFamily.St.IsFrob D.K P f → RamanujanSelberg.Sat w (S.f i).φ b →
    B.iC ((ρ f⁻¹).val 0 0) = (b.map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ)).prod
def SameInertialClass (w : RamanujanSelberg.Pl D.K) (φ φ' : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V' →
    ∃ X : GL (Fin D.N) ℂ, ∀ u : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg u = 0 → V'.ρ u * X.val = X.val * V.ρ u
structure Cx.FamilyComplexHypotheses : Prop where
  rankBounded : ∃ R : ℕ → ℕ, ∀ n i, C.rk n i ≤ R i
  gT : ∀ g, GalK D g → ∀ t t' : bT D c, ActRel g t t' → ∀ n,
    ChainHomotopic (C.d n) (fun i => C.opG n g i * C.opT n (t.at n) i) (fun i => C.opT n (t'.at n) i * C.opG n g i)
  hmul : ∀ h h' : H, ∃ h'' : H, ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h' i) (C.opH n h'')
  hone : ∃ h : H, ∀ n, ChainHomotopic (C.d n) (C.opH n h) 1
  gK : ∀ g ∈ Gal D.K, ∀ n, ChainHomotopic (C.d n) (C.opG n g) 1
  gmul : ∀ g g', GalK D g → GalK D g' → ∀ n, ChainHomotopic (C.d n) (C.opG n (g * g')) (fun i => C.opG n g i * C.opG n g' i)
  form : ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
    IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → y = f.comp (prT D c n) →
    (∀ i < D.β, ¬ C.OccursInDegree i y) ∧ C.OccursInDegree D.β y ∧ C.IsHeckeIrreducibleCohomology y D.β
  sign : D.IsGal → ∃ (m : ℕ) (ρ : AbsGaloisRat → Matrix (Fin m) (Fin m) (Ql B.p)),
    (∀ g ∈ Gal D.K, ρ g = 1) ∧ (∀ g g', GalK D g → GalK D g' → ρ (g * g') = ρ g * ρ g') ∧
    (∀ v : Fin m → Ql B.p, (∀ g, GalK D g → ρ g *ᵥ v = v) → v = 0) ∧
    ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
      IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → IsInv φ → EvF n χ φ f → y = f.comp (prT D c n) →
      ∃ ι : (Fin (rankAtPoint y fun k => C.rk k (D.β + 1)) → Ql B.p) →ₗ[Ql B.p] (Fin m → Fin (rankAtPoint y fun k => C.rk k D.β) → Ql B.p),
        (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), ∀ j, ι x j ∈ C.GeneralizedEigenvectorsAtPoint y D.β) ∧ (∀ x ∈ C.Bc y (D.β + 1), ∀ j, ι x j ∈ C.Bc y D.β) ∧
        (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), (∀ j, ι x j ∈ C.Bc y D.β) → x ∈ C.Bc y (D.β + 1)) ∧
        (∀ (h : H), ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), ∀ j, ι (C.hY y h (D.β + 1) *ᵥ x) j - C.hY y h D.β *ᵥ ι x j ∈ C.Bc y D.β) ∧
        ∀ g, GalK D g → ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), ∀ j,
          ι (C.galoisMatrixAtPoint y g (D.β + 1) *ᵥ x) j - ∑ k, ρ g j k • (C.galoisMatrixAtPoint y g D.β *ᵥ ι x k) ∈ C.Bc y D.β
  lvl0 : ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (y : bT D c →+* Ql B.p), IsOfFinOrder χ.μ → χ.δ = 1 → EvS χ 0 f0 →
    LiesOverCharacter χ y → ∀ i,
    ∃ ι, IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι ∧
      (∀ (h : H), ∀ x ∈ C.CyclesAtPoint y i, ι (C.hY y h i *ᵥ x) - (C.opH 0 h i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i) ∧
      ∀ g, GalK D g → ∀ x ∈ C.CyclesAtPoint y i, ι (C.galoisMatrixAtPoint y g i *ᵥ x) - (C.opG 0 g i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i
  old : ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p), IsOfFinOrder χ.μ → IsForm 0 χ φ → ArtinGalois.Aut.Sph φ → EvF 0 χ φ f →
    (IsOld χ φ ↔ ∀ᶠ n in NatHyperfilter₂, ∀ w : PlaceOutsideLevel D 0, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w.1 → ∀ k,
      ‖((LevelHeckePolynomial D c 0 w).map f).coeff k - (((1 - Polynomial.X) ^ (B.b + 1) * (1 + Polynomial.X) ^ B.b : Polynomial (Ql B.p))).coeff k‖ < 1)
  isoN : ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), χ.Lev n → IsOfFinOrder χ.μ →
    EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → C.OccursInDegree D.β (f.comp (prT D c n)) →
    ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ AlgCen S ∧ SysIs S (fun w j => (f.comp (prT D c n)) (heckeOperatorFamily w j)) ∧
      (S.r = 1 → ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f)
  iso0 : ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p) (i : ℕ), χ.δ = 1 → IsOfFinOrder χ.μ →
    EvS χ 0 f0 → C.OccursAtLevelZero f0 s i →
    ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ AlgCen S ∧ SysIs S s ∧ (S.r = 1 → ∃ φ f, IsForm 0 χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF 0 χ φ f ∧
      ∃ E0 : Set (RamanujanSelberg.Pl D.K), E0.Finite ∧ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → f (T D c 0 w j) = s w.1 j)
  bern : ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
    ∃ (h : H) (k : ℕ), (∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) ∧
      ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
        IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → y = f.comp (prT D c n) →
        ((∃ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y h D.β *ᵥ x ∉ C.Bc y D.β) ↔ SameInertialClass w φ φ0)
  bernK : ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w →
    ∃ (h : H) (k : ℕ), (∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) ∧
      ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
        IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → y = f.comp (prT D c n) →
        ((∃ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y h D.β *ᵥ x ∉ C.Bc y D.β) ↔ UnrAt w φ)
  toral : ∀ (n : ℕ) (χ χ0 : Arith D) (φ φ0 : RamanujanSelberg.G D.K D.N → ℂ) (f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → IsOfFinOrder χ0.μ → IsForm n χ φ → IsForm n χ0 φ0 → EvF n χ φ f → EvF n χ0 φ0 f0 → (∀ w, Toral w φ0) →
    (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
    (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → SameInertialClass w φ φ0) →
    C.hdim (f.comp (prT D c n)) D.β = C.hdim (f0.comp (prT D c n)) D.β → ∀ w, Toral w φ
end hyp


def OccurringPointsClosed : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → ∀ (i : ℕ),
  IsClosed {𝔯 : PrimeSpectrum (bT D c) | C.OccursInDegree i (algebraMap (bT D c) 𝔯.asIdeal.ResidueField)}
def Cx.IsUnobstructedOutside (C : Cx D c H) (J : Ideal (bT D c)) {L : Type} [Field L] (y : bT D c →+* L) : Prop :=
  CharZero L ∧ C.IsUnobstructed₂ D.β y ∧ ∃ a ∈ J, y a ≠ 0

def levelIndicator (X : Set ℕ) : bS D c := show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if n ∈ X then 1 else 0
def matrixFamilyInAlgebra {A : Type} [CommRing A] (σ : bS D c →+* A) {rk rk' : ℕ → ℕ} (a b : ℕ)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) : Matrix (Fin b) (Fin a) A := fun i j =>
  σ (show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => if h : i.val < rk' n ∧ j.val < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
def Cx.opE {A : Type} [CommRing A] (C : Cx D c H) (σ : bS D c →+* A) (r : ℕ → ℕ) (e : List (bT D c × A)) (i : ℕ) :
    Matrix (Fin (r i)) (Fin (r i)) A :=
  (e.map fun p => p.2 • matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (p.1.at n) i)).sum
def PointFactorsThroughQuotient {A L : Type} [CommRing A] [Field L] {I : Ideal A} (θ : bT D c →+* A ⧸ I) (yt : bT D c →+* L) (yb : A →+* L) : Prop :=
  ∃ ψ : A ⧸ I →+* L, ψ.comp (Ideal.Quotient.mk I) = yb ∧ ψ.comp θ = yt
def SimplePointLifting : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (A : Type) [CommRing A] (s : bS D c →+* A) (𝔯 : Ideal A) [𝔯.IsPrime] (y : bT D c →+* 𝔯.ResidueField),
  y.comp (levelwiseAlgebraMap D c) = (algebraMap A 𝔯.ResidueField).comp s → C.Simple D.β y →
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* 𝔯.ResidueField),
    ρ.comp (algebraMap A A') = algebraMap A 𝔯.ResidueField ∧
  ∃ (r : ℕ → ℕ) (I : Ideal A') (hI : I ≤ RingHom.ker ρ) (θ : bT D c →+* A' ⧸ I) (e : List (bT D c × A')),
    (algebraMap A A').comp s (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1 ∧
    θ.comp (levelwiseAlgebraMap D c) = (Ideal.Quotient.mk I).comp ((algebraMap A A').comp s) ∧
    (Ideal.Quotient.lift I ρ fun _ ha => RingHom.mem_ker.mp (hI ha)).comp θ = y ∧
    (e.map fun p => Ideal.Quotient.mk I p.2 * θ p.1).sum = 1 ∧
    (∃ (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A')
        (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A') (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A'),
      (∀ i, dD (i + 1) * dD i = 0) ∧ (∀ i < D.β, rD i = 0) ∧ (∃ m, ∀ i, m < i → rD i = 0) ∧
      (∀ i, matrixFamilyInAlgebra ((algebraMap A A').comp s) (r i) (r (i + 1)) (fun n => C.d n i) * f i = f (i + 1) * dD i) ∧
      (∀ i, dD i * g i = g (i + 1) * matrixFamilyInAlgebra ((algebraMap A A').comp s) (r i) (r (i + 1)) (fun n => C.d n i)) ∧
      ChainHomotopic (fun i => matrixFamilyInAlgebra ((algebraMap A A').comp s) (r i) (r (i + 1)) (fun n => C.d n i))
        (fun i => C.opE ((algebraMap A A').comp s) r e i * C.opE ((algebraMap A A').comp s) r e i)
        (C.opE ((algebraMap A A').comp s) r e) ∧
      ChainHomotopic dD (fun i => g i * f i) 1 ∧
      ChainHomotopic (fun i => matrixFamilyInAlgebra ((algebraMap A A').comp s) (r i) (r (i + 1)) (fun n => C.d n i)) (fun i => f i * g i)
        (C.opE ((algebraMap A A').comp s) r e) ∧
      Ideal.span {x | ∃ a b, dD D.β a b = x} = I ∧
      ∀ t : bT D c, (g D.β * matrixFamilyInAlgebra ((algebraMap A A').comp s) (r D.β) (r D.β) (fun n => C.opT n (t.at n) D.β) * f D.β).map
        (Ideal.Quotient.mk I) = θ t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) (A' ⧸ I)) ∧
      ∀ (L : Type) [Field L] (yt : bT D c →+* L) (yb : A' →+* L), yt.comp (levelwiseAlgebraMap D c) = yb.comp ((algebraMap A A').comp s) →
        (e.map fun p => yb p.2 * yt p.1).sum ≠ 0 →
        (C.OccursInDegree D.β yt ↔ PointFactorsThroughQuotient θ yt yb) ∧ (PointFactorsThroughQuotient θ yt yb → C.Simple D.β yt ∧ C.hdim yt D.β = rD D.β)) ∧
    (C.IsUnobstructed₂ D.β y → I = ⊥ ∧ ∀ (L : Type) [Field L] (ψ : A' ⧸ I →+* L), C.IsUnobstructed₂ D.β (ψ.comp θ))

structure Bse (D : Datum B) (c : Coef B) where
  A : Type
  [cr : CommRing A]
  s : bS D c →+* A
  kind : (∃ e : A ≃+* WeightDiamondIwasawaAlgebra D c, ∀ x z, IsLimS D c x z → e (s x) = z) ∨
    ∃ (b : FiniteOrderDiamondBase D c) (e : A ≃+* WeightIwasawaAlgebra D b.c') (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c'), b.IsTo f ∧
      ((∀ x z, IsLimS D c x z → e (s x) = f z) ∨
        ∃ n : ℕ, 1 ≤ n ∧ (∀ x : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1) ∧
          ∀ x : bS D c, e (s x) = f (liftLevelToIwasawa D c (x n)))
attribute [instance] Bse.cr
instance (b : Bse D c) : Algebra (bS D c) b.A := b.s.toAlgebra
abbrev Bse.T (b : Bse D c) : Type := b.A ⊗[bS D c] bT D c
def Bse.incl (b : Bse D c) : bT D c →+* b.T := Algebra.TensorProduct.includeRight.toRingHom
def Bse.OccurringPointsIdeal (b : Bse D c) (C : Cx D c H) : Ideal b.T :=
  sInf {P | ∃ (L : Type) (_ : Field L) (y : b.T →+* L), RingHom.ker y = P ∧ C.OccursInDegree D.β (y.comp b.incl)}
abbrev Bse.X (b : Bse D c) (C : Cx D c H) : Type := b.T ⧸ b.OccurringPointsIdeal C
def Bse.pt (b : Bse D c) (C : Cx D c H) {L : Type} [Field L] (y : b.X C →+* L) : bT D c →+* L :=
  (y.comp (Ideal.Quotient.mk (b.OccurringPointsIdeal C))).comp b.incl
def SimplePointEtaleOverBase : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → ∀ (b : Bse D c)
  (L : Type) [Field L] [CharZero L] (y : b.X C →+* L), C.Simple D.β (b.pt C y) →
  (C.IsUnobstructed₂ D.β (b.pt C y) ∨ ∃ Q ∈ minimalPrimes (b.X C), Q ≤ RingHom.ker y ∧
      Function.Injective ((Ideal.Quotient.mk Q).comp (algebraMap b.A (b.X C)))) →
  ∃ g : b.X C, y g ≠ 0 ∧ Algebra.Etale b.A (Localization.Away g) ∧
    ∀ (L' : Type) [Field L'] (y' : b.X C →+* L'), y' g ≠ 0 →
      C.Simple D.β (b.pt C y') ∧ (C.IsUnobstructed₂ D.β (b.pt C y) → C.IsUnobstructed₂ D.β (b.pt C y'))
structure Bse.GoodFamilyComponent (b : Bse D c) (C : Cx D c H) (J : Ideal (bT D c)) where
  Z : Type
  [cr : CommRing Z]
  [dom : IsDomain Z]
  [alg : Algebra b.A Z]
  π : b.T →+* Z
  surj : Function.Surjective π
  hπ : ∀ a : b.A, π (algebraMap b.A b.T a) = algebraMap b.A Z a
  comp : RingHom.ker π ∈ (b.OccurringPointsIdeal C).minimalPrimes
  good : ∃ (L : Type) (_ : Field L) (y : Z →+* L), C.IsUnobstructedOutside J ((y.comp π).comp b.incl)
attribute [instance] Bse.GoodFamilyComponent.cr Bse.GoodFamilyComponent.dom Bse.GoodFamilyComponent.alg
def SimplePointIdealCorollary : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → ∀ (J : Ideal (bT D c)) (b : Bse D c),
  (∀ (L : Type) [Field L] (y : b.T →+* L), C.IsUnobstructedOutside J (y.comp b.incl) →
    ∃! Q, Q ∈ (b.OccurringPointsIdeal C).minimalPrimes ∧ Q ≤ RingHom.ker y) ∧
  ∀ Z : b.GoodFamilyComponent C J, IsLocalRing Z.Z ∧ Function.Injective (algebraMap b.A Z.Z) ∧ Module.Finite b.A Z.Z ∧
    (∃ J' : Ideal Z.Z, (∀ (L : Type) [Field L] (y : Z.Z →+* L), C.IsUnobstructedOutside J ((y.comp Z.π).comp b.incl) ↔ ∃ a ∈ J', y a ≠ 0) ∧
      ∀ a ∈ J', Algebra.Etale b.A (Localization.Away a)) ∧
    ∀ g, GalK D g → ∀ t t' : bT D c, ActRel g t t' → Z.π (b.incl t') = Z.π (b.incl t)
def FamilyRecognition : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → ∀ (J : Ideal (bT D c)) (b : Bse D c)
  (Z : b.GoodFamilyComponent C J) (𝔸 : Type) [CommRing 𝔸] [IsDomain 𝔸] (φ : b.T →+* 𝔸) (pts : Set (Ideal 𝔸)),
  (∀ P ∈ pts, ∃ (L : Type) (_ : Field L) (y : 𝔸 →+* L), RingHom.ker y = P ∧ C.OccursInDegree D.β ((y.comp φ).comp b.incl)) →
  sInf pts = ⊥ →
  (∃ (L : Type) (_ : Field L) (y : 𝔸 →+* L), C.IsUnobstructedOutside J ((y.comp φ).comp b.incl) ∧ RingHom.ker Z.π ≤ RingHom.ker (y.comp φ)) →
  RingHom.ker Z.π ≤ RingHom.ker φ ∧
    ∃ ψ : integralClosure Z.Z (FractionRing Z.Z) →+* integralClosure 𝔸 (FractionRing 𝔸),
      ∀ a, (ψ (algebraMap Z.Z (integralClosure Z.Z (FractionRing Z.Z)) (Z.π a)) : FractionRing 𝔸) =
        algebraMap 𝔸 (FractionRing 𝔸) (φ a)

def OccurrenceClosedStatement : Prop := MatrixComplexFactorLocusClosed
def OccurringPointsClosedOfGeneral : Prop := MatrixComplexFactorLocusClosed → OccurringPointsClosed
def SimplePointLiftingStatement : Prop := SimplePointLifting
def EtaleFamilyOfLifting : Prop := SimplePointLifting → SimplePointEtaleOverBase
def SimplePointFamilyImplication : Prop := OccurringPointsClosed → SimplePointEtaleOverBase → SimplePointIdealCorollary
def RecognitionOfClosedPoints : Prop := OccurringPointsClosed → SimplePointEtaleOverBase → SimplePointIdealCorollary → FamilyRecognition
end ArtinGalois.Fam
