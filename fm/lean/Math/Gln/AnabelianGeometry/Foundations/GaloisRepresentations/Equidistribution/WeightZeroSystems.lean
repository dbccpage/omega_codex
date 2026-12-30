import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE
variable (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime]
variable (A : Type) [CommRing A] [IsDomain A] [Algebra ka A]
abbrev FractionFieldClosure := Cl (FractionRing A)
abbrev FractionFieldGaloisGroup := GK (FractionRing A)
abbrev Ab := integralClosure A (FractionFieldClosure A)
variable {ka kb A}
def Frb (z : A →ₐ[ka] kb) (n : ℕ) (g : FractionFieldGaloisGroup A) : Prop := ∃ ph : Ab A →+* kb, (∀ a, ph (algebraMap A _ a) = z a) ∧
  ∀ x y : Ab A, g (x : FractionFieldClosure A) = y → ph y = ph x ^ (Nat.card ka ^ n)
def Rat (n : ℕ) (z : A →ₐ[ka] kb) : Prop := ∀ a, z a ^ (Nat.card ka ^ n) = z a
def Geo (g : FractionFieldGaloisGroup A) : Prop := ∀ x : FractionFieldClosure A, IsOfFinOrder x → g x = x
variable (ka kb A)
structure LadicGaloisSystem where
  d : ℕ
  ρ : FractionFieldGaloisGroup A →* GL (Fin d) (PadicAlgCl l)
  cont : ∀ i j, Continuous fun g => (ρ g).val i j
  fin : ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ ∀ g i j, (ρ g).val i j ∈ E
variable {ka kb A l}
def LadicGaloisSystem.Unr (R : LadicGaloisSystem l A) (kb : Type) [Field kb] (ka : Type) [Field ka] [Algebra ka kb] [Algebra ka A] (a : A) : Prop :=
  ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z 0 g → R.ρ g = 1
def LadicGaloisSystem.ev (R : LadicGaloisSystem l A) (n : ℕ) (z : A →ₐ[ka] kb) : Multiset (PadicAlgCl l) :=
  if h : ∃ g, Frb z n g then (R.ρ h.choose⁻¹).val.charpoly.roots else 0
def LadicGaloisSystem.Simple (R : LadicGaloisSystem l A) : Prop := 1 ≤ R.d ∧ Submodule.span (PadicAlgCl l) (Set.range fun g => (R.ρ g).val) = ⊤
def LadicGaloisSystem.Pure (R : LadicGaloisSystem l A) (kb : Type) [Field kb] (ka : Type) [Field ka] [Algebra ka kb] [Algebra ka A] (a : A) (io : PadicAlgCl l →+* ℂ) (w : ℝ) : Prop :=
  ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ x ∈ R.ev n z, ‖io x‖ ^ 2 = (Nat.card ka : ℝ) ^ (w * n)
def LadicGaloisSystem.cofix (R : LadicGaloisSystem l A) (H : Set (FractionFieldGaloisGroup A)) : Submodule (PadicAlgCl l) (Fin R.d → PadicAlgCl l) :=
  ⨅ g ∈ H, LinearMap.eqLocus (Matrix.vecMulLinear (R.ρ g).val) LinearMap.id
def Nice (ka A : Type) [Field ka] [CommRing A] [IsDomain A] [Algebra ka A] (a : A) : Prop :=
  a ≠ 0 ∧ Algebra.FiniteType ka A ∧ IsIntegrallyClosed (Localization.Away a)
def Base (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) : Prop := Finite ka ∧ IsAlgClosure ka kb ∧ (l : ka) ≠ 0
def Pull : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A B : Type) [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B] (f : A →ₐ[ka] B) (a : A) (b : B) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → Nice ka B b → f a ∣ b → R.Unr kb ka a →
  ∃ R' : LadicGaloisSystem l B, R'.Unr kb ka b ∧ (∃ e : R'.d = R.d, ∀ g, ∃ g', (R'.ρ g).val = (R.ρ g').val.submatrix (Fin.cast e) (Fin.cast e)) ∧
    ∀ n, 1 ≤ n → ∀ z : B →ₐ[ka] kb, z b ≠ 0 → Rat n z → R'.ev n z = R.ev n (z.comp f)
def PushforwardRelDimOne : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A B : Type) [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B] (b : B) (R : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B), Base ka kb l → Algebra.FiniteType ka A → Nice ka B b →
  (∀ x : A, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x)) → Algebra.trdeg A B = 1 → (∀ g : FractionFieldGaloisGroup A, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x)) → R.Unr kb ka b →
  ∃ (a : A) (R1 R2 : LadicGaloisSystem l A), Nice ka A a ∧ R1.Unr kb ka a ∧ R2.Unr kb ka a ∧
    (∃ i : (Fin R2.d → PadicAlgCl l) ≃ₗ[PadicAlgCl l] R.cofix {g | ∀ x, g (e x) = e x}, ∃ cy : FractionFieldGaloisGroup A →* (PadicAlgCl l)ˣ,
      (∀ n (z : A →ₐ[ka] kb) g, Frb z n g → (cy g : PadicAlgCl l) = (Nat.card ka : PadicAlgCl l) ^ n) ∧
      ∀ g g', (∀ x, g' (e x) = e (g x)) → ∀ v, (cy g : PadicAlgCl l) • (i (Matrix.vecMul v (R2.ρ g).val) : Fin R.d → PadicAlgCl l) = Matrix.vecMul (i v).1 (R.ρ g').val) ∧
    (∀ n, 1 ≤ n → ∀ u : A →ₐ[ka] kb, u a ≠ 0 → Rat n u → ∑ᶠ (z : B →ₐ[ka] kb) (_ : z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x), (R.ev n z).sum =
      (R2.ev n u).sum - (R1.ev n u).sum) ∧
    ∀ u : A →ₐ[ka] kb, u a ≠ 0 → ∃ Q : Ideal (Ab B), Q.IsPrime ∧ algebraMap B (Ab B) b ∉ Q ∧
      (∀ y : B, algebraMap B (Ab B) y ∈ Q ↔ ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = u x) → z y = 0) ∧
      R.ρ '' {g | ∀ x, g (e x) = e x} = R.ρ '' {g | Geo g ∧ (∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (x ∈ Q ↔ y ∈ Q)) ∧
        ∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (∃ n, 2 ≤ n ∧ x ^ n - x ∈ Q) → y - x ∈ Q}
def Real : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A]
  (a : A) (N : ℕ) (R : Fin N → LadicGaloisSystem l A), Base ka kb l → Nice ka A a → (∀ i, (R i).Simple ∧ (R i).Unr kb ka a) →
  ∃ a', a' ≠ 0 ∧ a ∣ a' ∧ ∀ io : PadicAlgCl l →+* ℂ, (∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → (io (∑ i, ((R i).ev n z).sum)).im = 0) → ∀ i, ∃ w, (R i).Pure kb ka a' io w
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE Matrix Kronecker
section
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
def LadicGaloisSystem.tr (R : LadicGaloisSystem l A) (n : ℕ) (z : A →ₐ[ka] kb) : PadicAlgCl l := (R.ev n z).sum
def LadicGaloisSystem.IsGeometricallySimple (R : LadicGaloisSystem l A) : Prop := 1 ≤ R.d ∧ Submodule.span (PadicAlgCl l) ((fun g => (R.ρ g).val) '' {g | Geo g}) = ⊤
def LadicGaloisSystem.HasFiniteDeterminant (R : LadicGaloisSystem l A) : Prop := (Set.range fun g => (R.ρ g).val.det).Finite
def LadicGaloisSystem.IsSimpleConstituent (T R : LadicGaloisSystem l A) : Prop := T.Simple ∧ R.ρ.ker ≤ T.ρ.ker ∧ ∃ R' : LadicGaloisSystem l A, ∀ g, (R.ρ g).val.charpoly = (T.ρ g).val.charpoly * (R'.ρ g).val.charpoly
def LadicGaloisSystem.Hom (P R R' : LadicGaloisSystem l A) : Prop := ∃ e : Fin P.d ≃ Fin R.d × Fin R'.d, ∀ g, (P.ρ g).val = ((R.ρ g).val ⊗ₖ (R'.ρ g⁻¹).valᵀ).submatrix e e
variable (ka) in
def Deg (g : FractionFieldGaloisGroup A) (n : ℕ) : Prop := ∀ x : FractionFieldClosure A, IsOfFinOrder x → g x = x ^ (Nat.card ka ^ n)
variable (ka kb) in
def RationalPointsOfBasicOpen (a : A) (n : ℕ) : Set (A →ₐ[ka] kb) := {z | z a ≠ 0 ∧ Rat n z}
variable (ka kb) in
def LadicGaloisSystem.IsNormalizedPureSystem (R : LadicGaloisSystem l A) (a : A) : Prop := R.Simple ∧ R.HasFiniteDeterminant ∧ R.Unr kb ka a ∧ ∀ io, R.Pure kb ka a io 0
def IsCombinationOfNormalizedSystems (Λ : Subring (PadicAlgCl l)) (a : A) (h : ℕ → (A →ₐ[ka] kb) → PadicAlgCl l) : Prop := Nice ka A a ∧
  ∃ L : List (Λ × PadicAlgCl l × LadicGaloisSystem l A), (∀ t ∈ L, t.2.1 ≠ 0 ∧ IsAlgebraic ℚ t.2.1 ∧ t.2.2.IsNormalizedPureSystem ka kb a) ∧
    ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, h n z = (L.map fun t => (t.1 : PadicAlgCl l) * t.2.1 ^ n * t.2.2.tr n z).sum
variable (ka) in
def IsGenericallySystemCombination (Λ : Subring (PadicAlgCl l)) {σ : Type} (h : ℕ → (σ → kb) → PadicAlgCl l) : Prop := ∀ (I : Ideal (MvPolynomial σ ka)) [I.IsPrime],
  ∃ a, IsCombinationOfNormalizedSystems (ka := ka) Λ a fun n (z : (MvPolynomial σ ka ⧸ I) →ₐ[ka] kb) => h n fun i => z (Ideal.Quotient.mk I (MvPolynomial.X i))
end
def Pts : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A], Base ka kb l → Algebra.FiniteType ka A →
  (∀ a : A, a ≠ 0 → ∃ a', a ∣ a' ∧ Nice ka A a' ∧ Algebra.Smooth ka (Localization.Away a')) ∧ (∀ d : ℕ, Algebra.trdeg ka A = d → ∃ C : ℕ, ∀ n, 1 ≤ n →
    (RationalPointsOfBasicOpen ka kb (1 : A) n).Finite ∧ (RationalPointsOfBasicOpen ka kb (1 : A) n).ncard ≤ C * (Nat.card ka ^ n) ^ d) ∧ ∀ a n, Nice ka A a → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (∃ g, Frb z n g) ∧
    ∀ g (R : LadicGaloisSystem l A), Frb z n g → R.Unr kb ka a → Deg ka g n ∧ R.ev n z = (R.ρ g⁻¹).val.charpoly.roots
def Str : Prop := ∀ (ka kb σ : Type) [Field ka] [Field kb] [Algebra ka kb] [Finite σ] (a : Ideal (MvPolynomial σ ka) → MvPolynomial σ ka), (∀ I, I.IsPrime → a I ∉ I) →
  ∃ (S : Finset (Ideal (MvPolynomial σ ka))) (b : _ → MvPolynomial σ ka), (∀ I ∈ S, I.IsPrime ∧ b I ∉ I ∧ a I ∣ b I) ∧
    ∀ z : σ → kb, ∃! I, I ∈ S ∧ MvPolynomial.aeval z (b I) ≠ 0 ∧ ∀ P ∈ I, MvPolynomial.aeval z P = 0
def Lin : Prop := ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A], (∀ R R' : LadicGaloisSystem l A, ∃ P : LadicGaloisSystem l A, P.Hom R R') ∧
  (∀ R : LadicGaloisSystem l A, ∃ L : List (LadicGaloisSystem l A), (∀ T ∈ L, T.IsSimpleConstituent R) ∧ (∀ g, (R.ρ g).val.charpoly = (L.map fun T => (T.ρ g).val.charpoly).prod) ∧ ∀ T : LadicGaloisSystem l A, T.IsSimpleConstituent R →
    ∃ T' ∈ L, ∀ g, (T.ρ g).val.charpoly = (T'.ρ g).val.charpoly) ∧ ∀ (H : Subgroup (FractionFieldGaloisGroup A)) (N : ℕ) (R : Fin N → LadicGaloisSystem l A),
    (∀ i, 1 ≤ (R i).d ∧ Submodule.span (PadicAlgCl l) ((fun g => ((R i).ρ g).val) '' H) = ⊤) →
    Function.Injective (fun i (g : H) => ((R i).ρ g).val.trace) → LinearIndependent (PadicAlgCl l) fun i (g : H) => ((R i).ρ g).val.trace
def PushforwardRelDimZero : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (B : Type) [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B] (b : B) (R : LadicGaloisSystem l B), Base ka kb l → Algebra.FiniteType ka A → Nice ka B b →
  Function.Injective (algebraMap A B) → Algebra.IsAlgebraic A B → R.Unr kb ka b → ∃ (a : A) (R' : LadicGaloisSystem l A), Nice ka A a ∧ R'.Unr kb ka a ∧
    (∀ io w, R.Pure kb ka b io w → R'.Pure kb ka a io w) ∧ ∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen ka kb a n,
      ∑ᶠ z ∈ {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}, R.tr n z = R'.tr n u
def WeightZeroRankOne : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → R.Unr kb ka a → R.d = 1 → (R.ρ '' {g | Geo g}).Finite
def Nrm : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → R.Unr kb ka a → R.Simple →
  ∃ (ga : PadicAlgCl l) (R₀ : LadicGaloisSystem l A) (e : R₀.d = R.d), ga ≠ 0 ∧ R₀.Simple ∧ R₀.HasFiniteDeterminant ∧ R₀.Unr kb ka a ∧
    ∀ g n, Deg ka g n → (R.ρ g⁻¹).val.submatrix (Fin.cast e) (Fin.cast e) = ga ^ n • (R₀.ρ g⁻¹).val
def Det : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (N : ℕ) (R : Fin N → LadicGaloisSystem l A) (T : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → (∀ i, (R i).Simple ∧ (R i).HasFiniteDeterminant) → T.Unr kb ka a →
  (∀ g, ∀ x ∈ (T.ρ g).val.charpoly.roots, x ∈ Submonoid.closure {y | ∃ i, y ∈ ((R i).ρ g).val.charpoly.roots ∨ y ∈ ((R i).ρ g⁻¹).val.charpoly.roots}) → T.HasFiniteDeterminant
def RealC : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (N : ℕ) (R : Fin N → LadicGaloisSystem l A) (io : PadicAlgCl l →+* ℂ), Base ka kb l → Nice ka A a → Algebra.trdeg ka A = 1 →
  (∀ i, (R i).Simple ∧ (R i).Unr kb ka a) → (∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (io (∑ i, (R i).tr n z)).im = 0) → ∀ i, ∃ w, (R i).Pure kb ka a io w
def Mean : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (d : ℕ) (P : LadicGaloisSystem l A) (io : PadicAlgCl l →+* ℂ), Base ka kb l → Nice ka A a → Algebra.trdeg ka A = d → P.Unr kb ka a →
  P.Pure kb ka a io 0 → ∃ (c r : ℕ) (U : Matrix (Fin r) (Fin P.d) (PadicAlgCl l)) (C de : ℝ), 1 ≤ c ∧ (∀ n, 1 ≤ n → (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n)) ∧ 0 < de ∧
    LinearIndependent (PadicAlgCl l) U ∧ Submodule.span (PadicAlgCl l) (Set.range U) = P.cofix {g | Geo g} ∧ ∀ n g (M : Matrix (Fin r) (Fin r) (PadicAlgCl l)), 1 ≤ n → Deg ka g n → M * U = U * (P.ρ g⁻¹).val →
      (∀ x ∈ M.charpoly.roots, ‖io x‖ = 1) ∧ ‖∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, io (P.tr n z) - c * ((Nat.card ka : ℂ) ^ n) ^ d * io M.trace‖ ≤ C * ((Nat.card ka : ℝ) ^ n) ^ (d - de)
def Cheb : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (U : Subgroup (FractionFieldGaloisGroup A)), Base ka kb l → Nice ka A a → IsOpen (U : Set (FractionFieldGaloisGroup A)) →
  ∃ n₀, ∀ n g, n₀ ≤ n → Deg ka g n → ∃ z ∈ RationalPointsOfBasicOpen ka kb a n, ∃ g', Frb z n g' ∧ g⁻¹ * g' ∈ U
def TeichmullerTraceCharacters : Prop := ∀ (ka kb σ : Type) [Field ka] [Field kb] [Algebra ka kb] [Finite σ] (l p f : ℕ) [Fact l.Prime] [Fact p.Prime] (Λ : Subring (PadicAlgCl l))
  (L : List (AddChar (WittVector p kb) (PadicAlgCl l) × MvPolynomial σ ka)), Base ka kb l → Nat.card ka = p ^ f → (∀ x ∈ L, ∃ j, ∀ w, x.1 ((p ^ j) • w) = 1) →
  IsGenericallySystemCombination ka Λ fun n (z : σ → kb) => (L.map fun y => y.1 (∑ i ∈ Finset.range (f * n), WittVector.teichmuller p (MvPolynomial.aeval z y.2 ^ p ^ i))).prod
def RPush : Prop := ∀ (ka kb σ : Type) [Field ka] [Field kb] [Algebra ka kb] [Finite σ] (l : ℕ) [Fact l.Prime] (Λ : Subring (PadicAlgCl l)), Base ka kb l →
  (∀ h : ℕ → (Option σ → kb) → PadicAlgCl l, IsGenericallySystemCombination ka Λ h → IsGenericallySystemCombination ka Λ fun n (z : σ → kb) => ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), h n fun i => i.elim t z) ∧
  ∀ (h h' : ℕ → (σ → kb) → PadicAlgCl l) (c : Λ) (ga : PadicAlgCl l), IsGenericallySystemCombination ka Λ h → IsGenericallySystemCombination ka Λ h' → ga ≠ 0 → IsAlgebraic ℚ ga →
    IsGenericallySystemCombination ka Λ (h + h') ∧ IsGenericallySystemCombination ka Λ (h * h') ∧ IsGenericallySystemCombination ka Λ fun n z => (c : PadicAlgCl l) * ga ^ n * h n z
def Rig : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (B : Type) [CommRing B] [IsDomain B] [Algebra ka B] (D : Type) [CommRing D] [IsDomain D] [Algebra ka D] (e : TensorProduct ka A B ≃ₐ[ka] D) (d : D) (R : LadicGaloisSystem l D) (b : ℕ), Base ka kb l →
  Algebra.FiniteType ka A → Algebra.FiniteType ka B → Nice ka D d → Algebra.trdeg ka A = 1 → (∃ g : FractionFieldGaloisGroup D, Deg ka g 1) → R.IsNormalizedPureSystem ka kb d → R.IsGeometricallySimple → 1 ≤ b →
  (∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb d n, ∀ z' ∈ RationalPointsOfBasicOpen ka kb d n, (∀ x, z' (e (x ⊗ₜ 1)) = z (e (x ⊗ₜ 1)) ^ Nat.card ka ^ b) → (∀ y, z' (e (1 ⊗ₜ y)) = z (e (1 ⊗ₜ y))) → R.tr n z' = R.tr n z) →
  ∃ (a : A) (a' : B) (S : LadicGaloisSystem l A) (S' : LadicGaloisSystem l B), Nice ka A a ∧ Nice ka B a' ∧ S.IsNormalizedPureSystem ka kb a ∧ S'.IsNormalizedPureSystem ka kb a' ∧ S.IsGeometricallySimple ∧ S'.IsGeometricallySimple ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb d n,
    ∀ x ∈ RationalPointsOfBasicOpen ka kb a n, ∀ y ∈ RationalPointsOfBasicOpen ka kb a' n, (∀ u v, z (e (u ⊗ₜ v)) = x u * y v) → R.tr n z = S.tr n x * S'.tr n y
def Lar : Prop := ∀ (r : ℕ) [Fact r.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (N : ℕ) (d : Fin N → ℕ)
  (ρ : (i : Fin N) → G →* Matrix (Fin (d i)) (Fin (d i)) (PadicAlgCl r)), (∀ i, Continuous (ρ i)) →
  (∃ E : IntermediateField ℚ_[r] (PadicAlgCl r), FiniteDimensional ℚ_[r] E ∧ ∀ i g a b, ρ i g a b ∈ E) → (∀ i, (Set.range fun g => (ρ i g).det).Finite) →
  (∀ (k : ℕ) (w : Fin k → Fin N), IsSemisimpleRing (Algebra.adjoin (PadicAlgCl r) (Set.range fun g => (Matrix.of fun u v : (s : Fin k) → Fin (d (w s)) => ∏ s, ρ (w s) g (u s) (v s)))) ∧
    (k ≤ 12 → Module.finrank (PadicAlgCl r) (Subalgebra.centralizer (PadicAlgCl r) (Set.range fun g => (Matrix.of fun u v : (s : Fin k) → Fin (d (w s)) => ∏ s, ρ (w s) g (u s) (v s)))) =
      Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w})) →
  ∀ (U : Subgroup G) (F : MvPolynomial ((i : Fin N) × Fin (d i) × Fin (d i)) (PadicAlgCl r)), IsOpen (U : Set G) →
    (∀ g ∈ U, MvPolynomial.eval (fun x => ρ x.1 g x.2.1 x.2.2) F = 0) → ∀ s : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) (PadicAlgCl r), (∀ i, (s i).det = 1) →
      MvPolynomial.eval (fun x => s x.1 x.2.1 x.2.2) F = 0
def HStr : Prop := ∀ (ka kb σ : Type) [Field ka] [Field kb] [Algebra ka kb] [Finite σ] (l : ℕ) [Fact l.Prime] (h : ℕ → (σ → kb) → PadicAlgCl l) (io : PadicAlgCl l →+* ℂ) (C₀ : ℝ) (j : ℕ),
  Base ka kb l → IsGenericallySystemCombination ka ⊥ h → (∀ n, 1 ≤ n → ∑ᶠ (z : σ → kb) (_ : ∀ i, z i ^ Nat.card ka ^ n = z i), ‖io (h n z)‖ ^ 2 ≤ C₀) →
  ∃ (C de : ℝ) (a : ℂ →₀ ℤ), 0 < de ∧ (∀ x ∈ a.support, ‖x‖ = 1) ∧ ∀ n, 1 ≤ n → ∃ Z : Finset (σ → kb), (Z.card : ℝ) ≤ C * ((Nat.card ka : ℝ) ^ n) ^ j ∧
    (∀ z ∈ Z, ∀ i, z i ^ Nat.card ka ^ n = z i) ∧ (∀ z ∉ Z, (∀ i, z i ^ Nat.card ka ^ n = z i) → ‖io (h n z)‖ ^ 2 ≤ C / ((Nat.card ka : ℝ) ^ n) ^ (j + 1)) ∧
    ‖((∑ z ∈ Z, ‖io (h n z)‖ ^ 2 : ℝ) : ℂ) - a.sum fun x b => (b : ℂ) * x ^ n‖ ≤ C * ((Nat.card ka : ℝ) ^ n) ^ (-de)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE PadicSections.B PadicSections.V IsLocalRing
def TowerSpecialisationEqualChar : Prop := ∀ (l : ℕ) (Ω L A Fb A' : Type) [Field Ω] [Field L] [Field A] [Field Fb] [Field A'] [Algebra Ω L] [Algebra L A] [Algebra Fb A'] [IsAlgClosure L A]
  [IsAlgClosure Fb A'] (O : ValuationSubring Ω) [Algebra (ResidueField O) Fb] (S : Set (HPlace Ω L)) (R : GoodReductionWithPlaces Ω O L Fb S), l.Prime → IsClosedEquicharRankOneValuedField Ω O → (l : ResidueField O) ≠ 0 →
  ∃ (w : ValuationSubring (twT Ω L A l S)) (r : w →+* twT (ResidueField O) Fb A' l R.redSet) (sp : towerGaloisGroup₂ Ω L A l S ≃ₜ* towerGaloisGroup₂ (ResidueField O) Fb A' l R.redSet),
    (∀ w' : ValuationSubring (twT Ω L A l S), w'.comap (algebraMap L _) = R.Gr.A ↔ w' = w) ∧ Function.Surjective r ∧ (∀ a : w, r a = 0 ↔ w.valuation a.1 < 1) ∧
    (∀ (x : L) (h : algebraMap L _ x ∈ w), r ⟨_, h⟩ = algebraMap Fb _ (R.Gr.red x)) ∧ ∀ σ (a : w) (h : σ a.1 ∈ w), r ⟨σ a.1, h⟩ = sp σ (r a)
def GoodReductionAtUnitConstants : Prop := ∀ (Ω L : Type) [Field Ω] [IsAlgClosed Ω] [Field L] [Algebra Ω L] (S : Set (HPlace Ω L)) (m : ℕ) (u : Fin m → L) (x : L) (T : Finset L) (J : Finset (MvPolynomial (Fin m) Ω)),
  IsFunField Ω L → S.Finite → Transcendental Ω x → 0 ∉ T → (∀ f, f ∈ Algebra.adjoin Ω (Set.range u) ↔ ∀ V ∉ S, f ∈ V.1) →
  Ideal.span (J : Set _) = RingHom.ker (MvPolynomial.aeval u : MvPolynomial (Fin m) Ω →ₐ[Ω] L) → ∃ C : Finset Ω, 0 ∉ C ∧ ∀ O : ValuationSubring Ω, IsClosedEquicharRankOneValuedField Ω O →
    (∀ c ∈ C, O.valuation c = 1) → ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (ResidueField O) Fb) (R : GoodReductionWithPlaces Ω O L Fb S), (∀ f ∈ T, R.Gr.A.valuation f = 1) ∧
      (∀ B : ValuationSubring L, B = R.Gr.A ↔ (∀ c, algebraMap Ω L c ∈ B ↔ c ∈ O) ∧ ∀ c ∈ O, B.valuation (x - algebraMap Ω L c) = 1) ∧ (∀ i, u i ∈ R.Gr.A) ∧
      (∀ f, f ∈ Algebra.adjoin (ResidueField O) (Set.range fun i => R.Gr.red (u i)) ↔ ∀ W ∉ R.redSet, f ∈ W.1) ∧
      ∀ z : Fin m → O, (∀ P ∈ J, O.valuation (MvPolynomial.eval (fun i => (z i : Ω)) P) < 1) ↔
        ∃ W ∉ R.redSet, ∀ i, W.1.valuation (R.Gr.red (u i) - algebraMap _ Fb (residue O (z i))) < 1
def Arc : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (n : ℕ) (z : A →ₐ[ka] kb), Base ka kb l → Nice ka A a → Algebra.Smooth ka (Localization.Away a) → ¬ Algebra.IsAlgebraic ka A →
  1 ≤ n → z a ≠ 0 → Rat n z → ∃ (O : ValuationSubring (FractionFieldClosure A)) (e : ResidueField O ≃+* kb) (g : FractionFieldGaloisGroup A), IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O ∧
    (∀ x : A, ∃ h : algebraMap A (FractionFieldClosure A) x ∈ O, e (residue O ⟨_, h⟩) = z x) ∧ (∀ y, g y ∈ O ↔ y ∈ O) ∧ ∀ y ∈ O, O.valuation (g y - y ^ Nat.card ka ^ n) < 1
def HeightOnePrimesLocallyPrincipal : Prop := ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.Smooth k A] (P m : Ideal A), P.IsPrime → P.height = 1 → m.IsMaximal →
  ∃ b ∈ P, ∃ s ∉ m, ∀ y ∈ P, b ∣ s * y
def BranchLocusPurity : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a →
  (∀ (O : ValuationSubring (FractionFieldClosure A)) (g : FractionFieldGaloisGroup A), IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → (∀ x : A, algebraMap A (FractionFieldClosure A) x ∈ O) → O.valuation (algebraMap A (FractionFieldClosure A) a) = 1 → InertAt g O → R.ρ g = 1) →
  ∃ a', a ∣ a' ∧ Nice ka A a' ∧ R.Unr kb ka a'
def Lat : Prop := ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] (R : LadicGaloisSystem l A), ∃ (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (P : GL (Fin R.d) (PadicAlgCl l)),
  FiniteDimensional ℚ_[l] E ∧ ∀ g i j, (P * R.ρ g * P⁻¹).val i j ∈ E ∧ ‖(P * R.ρ g * P⁻¹).val i j‖ ≤ 1
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE Matrix
section
variable {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
def ContinuousRowCocycles (R : LadicGaloisSystem l B) (H J : Set (FractionFieldGaloisGroup B)) : Set (FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l) := {c | ContinuousOn c H ∧
  (∀ g ∈ H, ∀ h ∈ H, c (g * h) = c g + c h ᵥ* (R.ρ g⁻¹).val) ∧ ∀ g, g ∈ J ∨ g ∉ H → c g = 0}
def IsValuationCenteredAtZeroLocus (b : B) (O : ValuationSubring (FractionFieldClosure B)) : Prop := (∀ x : B, algebraMap B (FractionFieldClosure B) x ∈ O) ∧ O.valuation (algebraMap B (FractionFieldClosure B) b) = 1
def ImageFixingElements (e : FractionFieldClosure A →+* FractionFieldClosure B) : Set (FractionFieldGaloisGroup B) := {g | ∀ x, g (e x) = e x}
def ChartInertia (b : B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (O : ValuationSubring (FractionFieldClosure A)) (w : ValuationSubring (FractionFieldClosure B)) : Set (FractionFieldGaloisGroup B) :=
  {g | ∃ O', O' ≤ w ∧ IsValuationCenteredAtZeroLocus b O' ∧ O'.comap e = O ∧ InertAt g O'}
def IsGaussRingOnChart (b : B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (O : ValuationSubring (FractionFieldClosure A)) (w : ValuationSubring (FractionFieldClosure B)) : Prop := IsValuationCenteredAtZeroLocus b w ∧ w.comap e = O ∧
  ∃ x : B, ∀ c ∈ O, w.valuation (algebraMap B (FractionFieldClosure B) x - e c) = 1
def cj (R : LadicGaloisSystem l B) (g : FractionFieldGaloisGroup B) (c : FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l) (h : FractionFieldGaloisGroup B) : Fin R.d → PadicAlgCl l := c (g⁻¹ * h * g) ᵥ* (R.ρ g⁻¹).val
def PushforwardHypotheses (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] [Algebra ka B] [Algebra ka A] [Algebra A B] (b : B) (R : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B) : Prop :=
  Base ka kb l ∧ Algebra.FiniteType ka A ∧ Nice ka B b ∧ (∀ x : A, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x)) ∧ Algebra.trdeg A B = 1 ∧
    (∀ g : FractionFieldGaloisGroup A, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x)) ∧ R.Unr kb ka b
end
def ZFg : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A B : Type) [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
  [Algebra A B] [IsScalarTower ka A B] (b : B) (R : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B), PushforwardHypotheses ka kb b R e →
  ∃ T : Finset (FractionFieldGaloisGroup B), (T : Set _) ⊆ ImageFixingElements e ∧ ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), (∀ g ∈ T, c g = 0) → c = 0
def TM : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A B : Type) [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
  [Algebra A B] [IsScalarTower ka A B] (b : B) (R : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B), PushforwardHypotheses ka kb b R e → IsField A → ∀ (m : ℕ) (c : Fin m → FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l), LinearIndependent (PadicAlgCl l) c →
  (Submodule.span (PadicAlgCl l) (Set.range c) : Set (FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l)) = ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤) →
  ∀ (n : ℕ) (u : A →ₐ[ka] kb) (g : FractionFieldGaloisGroup B) (T : Matrix (Fin m) (Fin m) (PadicAlgCl l)), 1 ≤ n → (∀ x, g (e x) = e x ^ Nat.card ka ^ n) → (∀ i, cj R g (c i) = ∑ j, T i j • c j) →
    ∑ᶠ (z : B →ₐ[ka] kb) (_ : z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x), (R.ev n z).sum = (Nat.card ka : PadicAlgCl l) ^ n * ((R.ρ g⁻¹).val.trace - T.trace)
def SpZ : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A B : Type) [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
  [Algebra A B] [IsScalarTower ka A B] (b : B) (R : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B), PushforwardHypotheses ka kb b R e → ∃ a : A, a ≠ 0 ∧ ∀ O, IsClosedEquicharRankOneValuedField (FractionFieldClosure A) O → IsValuationCenteredAtZeroLocus a O → ∃ w, IsGaussRingOnChart b e O w ∧ (∀ w', IsGaussRingOnChart b e O w' → ∃ g ∈ ImageFixingElements e, act g w = w') ∧
    (∀ g ∈ ImageFixingElements e, ∃ h ∈ ImageFixingElements e, act h w = w ∧ R.ρ h = R.ρ g ∧ ∀ c ∈ ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤), c h = c g) ∧
    Set.BijOn (fun c => Set.indicator {g | act g w = w} c) (ContinuousRowCocycles R (ImageFixingElements e) (ChartInertia b e ⊤ ⊤)) (ContinuousRowCocycles R {g ∈ ImageFixingElements e | act g w = w} (ChartInertia b e O w)) ∧
    ∀ ph : Ab A →+* kb, (∀ x : Ab A, ph x = 0 ↔ O.valuation (x : FractionFieldClosure A) < 1) → ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = ph (algebraMap A _ x)) →
      ∃ O₁, ∀ O', (O' ≤ w ∧ O'.comap e = O ∧ IsValuationCenteredAtZeroLocus b O' ∧ ∀ (y : B) (x : Ab A), O'.valuation (algebraMap B (FractionFieldClosure B) y - e x) < 1 ↔ z y = ph x) ↔
        ∃ g ∈ ImageFixingElements e, act g w = w ∧ act g O₁ = O'
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE
def CurveAsChartDictionary : Prop := ∀ (ka kb ka' K : Type) [Field ka] [Field kb] [Field ka'] [Field K] [Algebra ka K] [Algebra ka kb] [Algebra ka ka'] [Algebra ka' kb] [IsScalarTower ka ka' kb] [IsAlgClosure ka kb]
  (C : FunctionFieldLanglands.CoordinateChart K) (S : ValuationSubringSet K) (j : kb →ₐ[ka] Cl K) (c : ℕ), IsAdmissibleCurveCoordinates C ka S → 1 ≤ c → Module.finrank ka ka' = c →
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ka' A) (t : Fin C.m → A) (i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c), Algebra.adjoin ka' (Set.range t) = ⊤ ∧ Algebra.trdeg ka' A = 1 ∧
    (∀ g, Geo g ↔ (i g : GK K) ∈ barPart C.p (⊤ : Subgroup (GK K))) ∧ (∃ g : FractionFieldGaloisGroup A, Deg ka' g 1) ∧ ∀ (S₁ : ValuationSubringSet K) (a₁ : A), S₁.Finite → a₁ ≠ 0 →
      ∃ (S' : ValuationSubringSet K) (a : A), S ∪ S₁ ⊆ S' ∧ S'.Finite ∧ a₁ ∣ a ∧ Nice ka' A a ∧ (∀ n, 1 ≤ n → Set.BijOn (fun z k => j (z (t k))) (RationalPointsOfBasicOpen ka' kb a n) (RationalChartPoints C S' (c * n))) ∧
        ∀ (z : A →ₐ[ka'] kb) g, z a ≠ 0 → (Frb z 0 g ↔ ∃ (b : ℕ) (s : _), ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ InertAt (i g : GK K) s) ∧
          ∀ n, 1 ≤ n → (Frb z n g ↔ ∃ (b : ℕ) (s : _), ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ Fr C.p (i g : GK K) s (C.f * (c * n)) ∧ Rat n z)
def Clf : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A),
  Base ka kb l → Nice ka A a → (∃ g : FractionFieldGaloisGroup A, Deg ka g 1) → R.IsNormalizedPureSystem ka kb a → ∃ c, 1 ≤ c ∧ ∀ (ka' A' : Type) [Field ka'] [Algebra ka ka'] [Algebra ka' kb] [IsScalarTower ka ka' kb]
    [CommRing A'] [IsDomain A'] [Algebra ka' A'] [Algebra A A'] (e : TensorProduct ka ka' A ≃ₐ[ka'] A') (c' : ℕ), (∀ x, e (1 ⊗ₜ x) = algebraMap A A' x) → Module.finrank ka ka' = c' → 1 ≤ c' → c ∣ c' →
    Nice ka' A' (algebraMap A A' a) ∧ ∃ T : Fin c → LadicGaloisSystem l A', (∀ i, (T i).IsNormalizedPureSystem ka' kb (algebraMap A A' a) ∧ (T i).IsGeometricallySimple) ∧
      Function.Injective (fun i (g : {g : FractionFieldGaloisGroup A' // Geo g}) => ((T i).ρ g).val.trace) ∧ (∀ n (z : A →ₐ[ka] kb), ¬ c ∣ n → z a ≠ 0 → R.tr n z = 0) ∧
      ∀ n, 1 ≤ n → ∀ z' ∈ RationalPointsOfBasicOpen ka' kb (algebraMap A A' a) n, (∀ z : A →ₐ[ka] kb, (∀ x, z x = z' (algebraMap A A' x)) → R.tr (c' * n) z = ∑ i, (T i).tr n z') ∧
        ∀ z'' : A' →ₐ[ka'] kb, (∀ x, z'' (algebraMap A A' x) = z' (algebraMap A A' x) ^ Nat.card ka) → ∀ i, (T i).tr n z'' = (T (finRotate c i)).tr n z'
def Kep : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (φ φ' : A →ₐ[ka] A) (b N : ℕ)
  (R : Fin N → LadicGaloisSystem l A) (c ga : Fin N → PadicAlgCl l), Base ka kb l → Nice ka A a → (∀ x, φ (φ' x) = x ^ Nat.card ka ^ b ∧ φ' (φ x) = x ^ Nat.card ka ^ b) →
  (∀ i, (R i).IsNormalizedPureSystem ka kb a ∧ c i ≠ 0 ∧ ga i ≠ 0) → (∀ i j, (∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ga i ^ n * (R i).tr n z = ga j ^ n * (R j).tr n z) → i = j) →
  (∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb (a * φ a) n, ∑ i, c i * ga i ^ n * (R i).tr n (z.comp φ) = ∑ i, c i * ga i ^ n * (R i).tr n z) →
  ∃ m, 1 ≤ m ∧ ∃ a', a' ≠ 0 ∧ ∀ i n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a' n, (R i).tr n (z.comp (φ ^ m)) = (R i).tr n z
def WildTestFunctionsExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : FunctionFieldLanglands.CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl l) (N b : ℕ) (R : Fin N → Sys C l S),
  IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → ∃ (S' : ValuationSubringSet K) (D : ℕ) (u : Fin D → MvPolynomial (Fin C.m) ka) (v : MvPolynomial (Fin C.m) ka) (a₀ : MvPolynomial (Fin D) ka) (ta : Sys C l S') (tv : ℕ → (Fin 1 → ClosureCoordinateTuple C) → HR.Qb),
    S ⊆ S' ∧ S'.Finite ∧ a₀ ≠ 0 ∧ ta.c = 1 ∧ ta.d = 1 ∧ (∀ g, ta.ρ g ^ 4 = 1) ∧ IsFiniteSumOfTermsOnPoints C S' 1 1 tv ∧ (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, ta.tr n z = j (tv n fun _ => z) ∧ MvPolynomial.aeval z v ≠ 0) ∧
    (C.p = 2 → ∃ (s : ValuationSubring (Cl K)) (g : ConstantExtensionFixingSubgroup C ta.c), s ≠ ⊤ ∧ below s ∉ S ∧ InertAt g.1 s ∧ ta.ρ g ^ 2 ≠ 1) ∧
    (∀ n (x : Fin b → ClosureCoordinateTuple C), 1 ≤ n → Function.Injective x → (∀ k, x k ∈ RationalChartPoints C S' n) → LinearIndependent (Cl K) fun k i => MvPolynomial.aeval (x k) (u i)) ∧
    ∀ (g : Fin D → Cl K) (y : Cl K), (∀ i, g i ∈ kSet (K := K) C.p) → MvPolynomial.aeval g a₀ ≠ 0 →
      (y ^ C.p - y) * algebraMap K _ (MvPolynomial.aeval C.t v) = ∑ i, g i * algebraMap K _ (MvPolynomial.aeval C.t (u i)) →
      ∀ s, s ≠ ⊤ → below s ∈ S' → ∃ γ : GK K, InertAt γ s ∧ γ y ≠ y ∧ (∀ h, ta.ρ ⟨γ, h⟩ = 1) ∧ ∀ i h, (R i).ρ ⟨γ, h⟩ = 1
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
def ConjugateInductionRestriction : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → ∀ R : Sys C l S,
  (∃ R' : Sys C l S, R'.c = R.c ∧ R'.d = R.d ∧ (R.Simple → R'.Simple) ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R'.ev n z = R.ev n (th C 1 z)) ∧
  (∃ R' : Sys C l S, R'.c = 1 ∧ R'.d = R.c * R.d ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R'.tr n z = ∑ i ∈ Finset.range R.c, R.tr n (th C i z)) ∧
  ∀ e, 1 ≤ e → ∃ R' : Sys C l S, R'.c = R.c * e ∧ R'.GeoEq R ∧ ∀ n, 1 ≤ n → R.c * e ∣ n → ∀ z ∈ RationalChartPoints C S n, R'.ev n z = R.ev n z
def SumOfTwistedInductions : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → ∀ R : Sys C l S, R.c = 1 → ∃ (N : ℕ) (T : Fin N → Sys C l S) (ga : Fin N → PadicAlgCl l),
  (∀ i, (T i).Simple ∧ ‖ga i‖ = 1 ∧ (Set.range fun g => Matrix.GeneralLinearGroup.det ((T i).ρ g)).Finite) ∧ ∑ i, (T i).c * (T i).d = R.d ∧
  ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R.tr n z = ∑ i, ga i ^ n * ∑ b ∈ Finset.range (T i).c, (T i).tr n (th C b z)
def SimpleSystemTraceIndependence : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → ∀ (S' : ValuationSubringSet K) (N : ℕ) (R : Fin N → Sys C l S), S ⊆ S' → S'.Finite → (∀ i, (R i).Simple) → (∀ i j, (R i).GeoEq (R j) → i = j) →
  ∃ n₀, ∀ n, n₀ ≤ n → (∀ i, (R i).c ∣ n) → ∃ z : Fin N → ClosureCoordinateTuple C, (∀ j, z j ∈ RationalChartPoints C S' n ∧ ∀ b, 0 < b → b < n → th C b (z j) ≠ z j) ∧
    (Matrix.of fun i j => (R i).tr n (z j)).det ≠ 0
end PadicSections.G.FunctionFieldLanglands
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE
def one (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] : LadicGaloisSystem l A :=
  ⟨1, 1, fun _ _ => continuous_const, ⊥, inferInstance, fun _ i j => by rw [Subsingleton.elim i j]; simp⟩
def Mem : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l d : ℕ) [Fact l.Prime], Base ka kb l →
  Nice ka (MvPolynomial (Fin d) ka) 1 ∧ (one l (MvPolynomial (Fin d) ka)).IsNormalizedPureSystem ka kb 1 ∧ (one l (MvPolynomial (Fin d) ka)).IsGeometricallySimple ∧ (∃ g : FractionFieldGaloisGroup (MvPolynomial (Fin d) ka), Deg ka g 1) ∧
  (∃ e : FractionFieldClosure (MvPolynomial (Fin d) ka) →+* FractionFieldClosure (Polynomial (MvPolynomial (Fin d) ka)), PushforwardHypotheses ka kb 1 (one l _) e) ∧
  (∃ R : LadicGaloisSystem l (Polynomial ka), R.IsNormalizedPureSystem ka kb 1 ∧ ∃ g, Geo g ∧ R.ρ g ≠ 1) ∧ IsGenericallySystemCombination ka ⊥ fun (_ : ℕ) (_ : Fin d → kb) => (1 : PadicAlgCl l)
def Mem0 : Prop := haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; Base (ZMod 2) (AlgebraicClosure (ZMod 2)) 3
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE
def Fib : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (d : ℕ), Base ka kb l → Nice ka A a → Algebra.trdeg ka A = (d + 1 : ℕ) →
  ∃ (a' : A) (_ : IsDomain (Localization.Away a')) (A₀ : Subalgebra ka (Localization.Away a')) (e : FractionFieldClosure A₀ →+* FractionFieldClosure (Localization.Away a')), a ∣ a' ∧ a' ≠ 0 ∧
    Algebra.trdeg ka A₀ = d ∧ PushforwardHypotheses ka kb 1 (one l (Localization.Away a')) e
def Res : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (B : Type) [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B] (b : B) (R : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B), PushforwardHypotheses ka kb b R e →
  ∃ a : A, Nice ka A a ∧ ∀ u : A →ₐ[ka] kb, u a ≠ 0 → ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ka D) (f : B →ₐ[ka] D) (φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B), Nice ka D 1 ∧ Algebra.trdeg ka D = 1 ∧
    (∀ n, 1 ≤ n → Set.BijOn (fun z : D →ₐ[ka] kb => z.comp f) (RationalPointsOfBasicOpen ka kb 1 n) {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, u x = 0 → z (algebraMap A B x) = 0}) ∧
    (∃ T : LadicGaloisSystem l D, ∃ h : T.d = R.d, ∀ g, (T.ρ g).val = (R.ρ (φ g)).val.submatrix (Fin.cast h) (Fin.cast h)) ∧ R.ρ '' (φ '' {g | Geo g}) = R.ρ '' ImageFixingElements e ∧
    ∀ n (z : D →ₐ[ka] kb) g, Frb z n g → Frb (z.comp f) n (φ g)
def Gap : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (P : LadicGaloisSystem l A) (io : PadicAlgCl l →+* ℂ), Base ka kb l → Nice ka A a → Algebra.trdeg ka A = 1 → P.Unr kb ka a → P.Pure kb ka a io 0 →
  ∀ (c : ℕ) (B₁ B₂ : Multiset (PadicAlgCl l)), 1 ≤ c → (∃ g : FractionFieldGaloisGroup A, Deg ka g c) → (∀ g : FractionFieldGaloisGroup A, ∀ n, Deg ka g n → c ∣ n) → B₂.card = Module.finrank (PadicAlgCl l) (P.cofix {g | Geo g}) →
    (∀ x ∈ B₂, ‖io x‖ = (Nat.card ka : ℝ) ^ c) → (∀ n, 1 ≤ n → ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a (c * n), P.tr (c * n) z = c * ((B₂.map (· ^ n)).sum - (B₁.map (· ^ n)).sum)) →
    ∀ x ∈ B₁, ‖io x‖ < (Nat.card ka : ℝ) ^ c
def ChebotarevOnCurve₂ : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (U : Subgroup (FractionFieldGaloisGroup A)), Base ka kb l → Nice ka A a → Algebra.trdeg ka A = 1 → IsOpen (U : Set (FractionFieldGaloisGroup A)) →
  ∃ n₀, ∀ n g, n₀ ≤ n → Deg ka g n → ∃ z ∈ RationalPointsOfBasicOpen ka kb a n, ∃ g', Frb z n g' ∧ g⁻¹ * g' ∈ U
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
