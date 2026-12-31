import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGalois.Loc
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IsPadicPlace (p : ℕ) (k : Fld) (P : Ideal Zb) : Prop := FiniteDimensional ℚ k ∧ P.IsMaximal ∧ (p : Zb) ∈ P
def RepAt (k : Fld) (P : Ideal Zb) (U : Rep n (Ql p)) : Prop :=
  IsHom (loc k P) U ∧ ContinuousOn (fun g => (U g).val) (loc k P)
def CrysAt (k : Fld) (P : Ideal Zb) (U : Rep n (Ql p)) : Prop :=
  ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j U)
def IsPotentiallyCrystallineAt (k : Fld) (P : Ideal Zb) (U : Rep n (Ql p)) : Prop :=
  RepAt k P U ∧ ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ CrysAt k' P U

def IsCrystallineOverFiniteAlgebra (E : Cf p) (A : Type) [CommRing A] [Algebra E A] (H : Subgroup (DworkFamily.St.Γ p))
    (ρ : DworkFamily.St.Γ p → GL (Fin n) A) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) E A) (σ : DworkFamily.St.LocalGaloisMatrixFunction p (n * m)), DworkFamily.St.IsCrystallineRep H σ ∧
    ∀ g ∈ H, ∀ i j a c, (σ g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) =
      ((Algebra.leftMulMatrix b ((ρ g).val i j) a c : E) : Ql p)
def CrysAAt (E : Cf p) (A : Type) [CommRing A] [Algebra E A] (k : Fld) (P : Ideal Zb) (ρ : Rep n A) : Prop :=
  ∀ j, DworkFamily.St.Ind j P → IsCrystallineOverFiniteAlgebra E A (DworkFamily.St.localGaloisSubgroup j k P) fun γ => ρ (DworkFamily.St.res j γ)
def IsCrystallineArtinianQuotients (E : Cf p) (D : Type) [CommRing D] [Algebra (OE E) D] (k : Fld) (P : Ideal Zb) (ρ : Rep n D) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra E A] [FiniteDimensional E A] (f : D →+* A),
    (∀ o : OE E, f (algebraMap _ D o) = algebraMap E A ⟨o, o.2.1⟩) → CrysAAt E A k P (push f ρ)

structure CrysRing (E : Cf p) (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily p) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R) :
    Prop where
  fd : FiniteDimensional ℚ_[p] E
  large : Large E k P
  univ : IsUniv E (loc k P) (fun _ => 1) R ρ
  quot : IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I

def Connect (k : Fld) (P : Ideal Zb) (ρ₁ ρ₂ : Rep n (Ol p)) : Prop :=
  (∀ g ∈ loc k P, red ρ₁ g = 1 ∧ red ρ₂ g = 1) ∧ ∃ (h : HodgeTateWeightFamily p) (E : Cf p) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R)
    (I : Ideal R.R), CrysRing E k P h R ρ I ∧ PadicHodge.D.S k k P h ρ₁ ∧ PadicHodge.D.S k k P h ρ₂ ∧
      OnQuot (loc k P) R ρ I ρ₁ ρ₂
def Lat (k : Fld) (P : Ideal Zb) (U : Rep n (Ql p)) (ρ : Rep n (Ol p)) : Prop := Iso (loc k P) U (gen ρ)
def Approx (k : Fld) (P : Ideal Zb) (U U' : Rep n (Ql p)) : Prop :=
  ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ ∃ ρ ρ', Lat k' P U ρ ∧ Lat k' P U' ρ' ∧ Connect k' P ρ ρ'

def IsSum {m : ℕ} {A : Type} [CommRing A] (H : Subgroup G) (U : Rep n A) (V : Rep m A) (W : Rep (n + m) A) : Prop :=
  ∀ g ∈ H, (W g).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (U g).val 0 0 (V g).val)
def SameWt (k : Fld) (P : Ideal Zb) (U U' : Rep n (Ql p)) : Prop :=
  ∀ j, DworkFamily.St.Ind j P → ∀ M, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j U) 1 M ↔
    DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j U') 1 M

def KisinCrystallineLiftingRings : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily p) (E : Cf p), IsPadicPlace p k P →
  FiniteDimensional ℚ_[p] E → Large E k P →
  (∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R), CrysRing E k P h R ρ I) ∧
  ∀ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R), CrysRing E k P h R ρ I →
    FSmooth E (R.R ⧸ I) ∧ IsCrystallineArtinianQuotients E (R.R ⧸ I) k P (push (Ideal.Quotient.mk I) ρ)

structure ApproxFacts : Prop where
  refl : ∀ (p n : ℕ) [Fact p.Prime] k P (U : Rep n (Ql p)), IsPadicPlace p k P → IsPotentiallyCrystallineAt k P U → Approx k P U U
  symm : ∀ (p n : ℕ) [Fact p.Prime] k P (U U' : Rep n (Ql p)), IsPadicPlace p k P → Approx k P U U' → Approx k P U' U
  trans : ∀ (p n : ℕ) [Fact p.Prime] k P (U U' U'' : Rep n (Ql p)), IsPadicPlace p k P → Approx k P U U' →
    Approx k P U' U'' → Approx k P U U''
  sum : ∀ (p n m : ℕ) [Fact p.Prime] k P (U U' : Rep n (Ql p)) (V V' : Rep m (Ql p)) W W', IsPadicPlace p k P →
    Approx k P U U' → Approx k P V V' → IsSum (loc k P) U V W → IsSum (loc k P) U' V' W' → Approx k P W W'
  twist : ∀ (p n : ℕ) [Fact p.Prime] k P (U U' : Rep n (Ql p)) (χ χ' : G → (Ql p)ˣ), IsPadicPlace p k P →
    Approx k P U U' → Approx k P (TensorProductLifting.dg fun _ : Fin 1 => χ) (TensorProductLifting.dg fun _ : Fin 1 => χ') →
    Approx k P (TensorProductLifting.tw U χ) (TensorProductLifting.tw U' χ')
  big : ∀ (p n : ℕ) [Fact p.Prime] k P (U U' : Rep n (Ql p)) (ρ ρ' : Rep n (Ol p)), IsPadicPlace p k P →
    Approx k P U U' → RepAt k P U → RepAt k P U' → Lat k P U ρ → Lat k P U' ρ' →
    ∃ k₁, k ≤ k₁ ∧ FiniteDimensional ℚ k₁ ∧ ∀ k' : Fld, FiniteDimensional ℚ k' → loc k' P ≤ loc k₁ P → Connect k' P ρ ρ'
  res : ∀ (p n : ℕ) [Fact p.Prime] (k k' : Fld) P (ρ ρ' : Rep n (Ol p)) (X X' : GL (Fin n) (Ol p)), IsPadicPlace p k P → k ≤ k' →
    FiniteDimensional ℚ k' → Connect k P ρ ρ' → Connect k' P (cj X ρ) (cj X' ρ')
  chars : ∀ (p : ℕ) [Fact p.Prime] k P (χ χ' : Rep 1 (Ql p)), IsPadicPlace p k P → IsPotentiallyCrystallineAt k P χ → IsPotentiallyCrystallineAt k P χ' →
    SameWt k P χ χ' → Approx k P χ χ'

def LemmaB5_1 : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily p) (X : Type)
  (r : X → Rep n (Ol p)) (𝒜 : Subalgebra (Ql p) (X → ℂ_[p])), IsPadicPlace p k P →
  (∀ x, PadicHodge.D.S k k P h (r x)) →
  (∀ x, ∀ g ∈ loc k P, ∀ i j, ‖((gen (r x) g).val - 1) i j‖ ≤ ‖(p : Ql p)‖) →
  IsDomain 𝒜 → (∀ (f : ℕ → X → ℂ_[p]) (g : X → ℂ_[p]), (∀ m, f m ∈ 𝒜) → TendstoUniformly f g Filter.atTop → g ∈ 𝒜) →
  (∀ g ∈ loc k P, ∀ i j, (fun x => (((gen (r x) g).val i j : Ql p) : ℂ_[p])) ∈ 𝒜) →
  ∀ x y, Connect k P (r x) (r y)
def LemmaB5_1T : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (E : Cf p) (r : Ol p → Rep n (Ql p)), IsPadicPlace p k P →
  FiniteDimensional ℚ_[p] E → (∀ s, RepAt k P (r s) ∧ CrysAt k P (r s)) → (∀ s s', SameWt k P (r s) (r s')) →
  (∀ g ∈ loc k P, ∀ i j, ∀ ε > (0 : ℝ), ∃ f : Polynomial E, ∀ s : Ol p, ‖(r s g).val i j - Polynomial.aeval (s : Ql p) f‖ ≤ ε) →
  (∀ ε > (0 : ℝ), ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ loc k P → ∀ s i j, ‖((r s g).val - 1) i j‖ ≤ ε) →
  ∀ s s', Approx k P (r s) (r s')
end ArtinGalois.Loc
