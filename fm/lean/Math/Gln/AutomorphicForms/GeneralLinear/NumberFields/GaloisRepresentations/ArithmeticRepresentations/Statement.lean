import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.AlgebraicityStatement
open NumberField Filter RamanujanSelberg Matrix
open scoped Kronecker Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open FiniteCoverTheory.Statement (GaloisGroup)

def Subquotient {G k : Type} [Group G] [Field k] {d n : ℕ} (r : G → GL (Fin d) k) (s : G → GL (Fin n) k) : Prop :=
  ∃ (m : ℕ) (t : G →* GL (Fin m) k) (B : Matrix (Fin n) (Fin m) k) (A : Matrix (Fin d) (Fin m) k), Function.Injective B.mulVec ∧ Function.Surjective A.mulVec ∧
    ∀ g, (s g).val * B = B * (t g).val ∧ A * (t g).val = (r g).val * A

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
variable (K ℓ) in
abbrev LAdicRep (n : ℕ) : Type := Rep K (PadicAlgCl ℓ) n
variable (ℓ) in
def cycloChar (σ : GaloisGroup K) : PadicAlgCl ℓ := algebraMap ℚ_[ℓ] _ ((cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).val : ℚ_[ℓ])
def IsTateTwist (m : ℤ) (s t : LAdicRep K ℓ n) : Prop := ∀ σ, (t σ).val = cycloChar ℓ σ ^ m • (s σ).val
def tateRank (r : LAdicRep K ℓ n) (w : ℤ) : ℕ :=
  if Even w then Set.finrank (PadicAlgCl ℓ) {x : Fin n → PadicAlgCl ℓ | ∀ σ, (r σ).val *ᵥ x = cycloChar ℓ σ ^ (w / 2) • x} else 0
def weighted (w : ℤ) (a : Sys K) : Sys K := fun v => (a v).map ((√(q v) : ℂ) ^ w * ·)
def PureOf (j : PadicAlgCl ℓ ≃+* ℂ) (r : LAdicRep K ℓ n) (w : ℤ) (a : Sys K) : Prop := (∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ = 1) ∧ Matches j r (weighted w a)
def EulerPole (b : Sys K) (n : ℕ) : Prop := ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v => (eulerFactorPolynomial (b v) (qs v s))⁻¹) (F s / (s - 1) ^ n)
def HasPole (a : Sys K) (n : ℕ) : Prop := (∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ ≤ 1) ∧ ∀ b : Sys K, b =ᶠ[cofinite] a → (∀ v, ∀ z ∈ b v, ‖z‖ ≤ 1) → EulerPole b n

variable (K ℓ) in
structure Examples : Prop where
  family (E : Type) [Field E] [NumberField E] (n B b : ℕ) (t : Pl K → 𝓞 E) (r : (E →+* PadicAlgCl ℓ) → LAdicRep K ℓ n) :
    (∀ μ, Unramified (r μ) ∧ ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ → (r μ σ).val.trace = μ (t v)) → (∀ᶠ v in cofinite, ∀ τ : E →+* ℂ, ‖τ (t v)‖ ≤ B * q v ^ b) → ∀ μ, Arithmetic (r μ)
  finite (n : ℕ) (r : LAdicRep K ℓ n) : (Set.range r).Finite → Arithmetic r
variable (K ℓ) in
structure ClosedUnder : Prop where
  twist (n : ℕ) (m : ℤ) (r : LAdicRep K ℓ n) : Arithmetic r → ∃ t, IsTateTwist m r t ∧ Arithmetic t
  subquotient (d n : ℕ) (r : LAdicRep K ℓ d) (s : LAdicRep K ℓ n) : Arithmetic s → Subquotient r s → Arithmetic r ∧ ∀ j w a, PureOf j s w a → ∃ a', PureOf j r w a'
  semisimple (n : ℕ) (r : LAdicRep K ℓ n) : Arithmetic r → ∃ s : LAdicRep K ℓ n, Semisimple s ∧ Arithmetic s ∧ ∀ σ, (s σ).val.charpoly = (r σ).val.charpoly
  tensor (d n : ℕ) (r : LAdicRep K ℓ d) (s : LAdicRep K ℓ n) : Arithmetic r → Arithmetic s →
    ∃ t : LAdicRep K ℓ (d * n), (∀ σ, (t σ).val = reindex finProdFinEquiv finProdFinEquiv ((r σ).val ⊗ₖ (s σ).val)) ∧ Arithmetic t
  dual (n : ℕ) (r : LAdicRep K ℓ n) : Arithmetic r → ∃ t : LAdicRep K ℓ n, (∀ σ, (t σ).val = (r σ⁻¹).valᵀ) ∧ Arithmetic t
variable (K ℓ) in
def Restricts : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] (ψ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure E) (n : ℕ) (r : LAdicRep K ℓ n) (s : LAdicRep E ℓ n),
  (∀ (σ : GaloisGroup K) (τ : GaloisGroup E), (∀ x, ψ (σ x) = τ (ψ x)) → s τ = r σ) → (Arithmetic s ↔ Arithmetic r)
variable (K ℓ) in
def Zeros : Prop := ∀ (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (r : LAdicRep K ℓ d), Arithmetic r → (Irreducible r → ∃ w a, PureOf j r w a) ∧
  ∀ w a, PureOf j r w a → ∃ n, HasPole a n ∧ tateRank r w ≤ n ∧ (Semisimple r ∨ Odd w → n = tateRank r w)

def IsCohomology {ι : Type} {b : ℕ → ℕ} (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (S : Set (MvPolynomial ι (𝓞 K))) (H : ∀ i, LAdicRep K ℓ (b i)) : Prop :=
  (∀ i ≤ 2 * d, Unramified (H i)) ∧ ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ →
    (∀ i ≤ 2 * d, ∀ z ∈ ((H i σ⁻¹).val.charpoly.map (j : PadicAlgCl ℓ →+* ℂ)).roots, ‖z‖ ^ 2 = q v ^ i) ∧
    ∀ (E : Type) [Field E] [Finite E] (φ : 𝓞 K →+* E) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card E = Ideal.absNorm v.asIdeal ^ m →
      ((solutions S φ).ncard : PadicAlgCl ℓ) = ∑ i ∈ .range (2 * d + 1), (-1) ^ i * (H i (σ⁻¹ ^ m)).val.trace
abbrev SmoothOver (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))) : Prop := GaussianCohomology.Weil.SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' S) c
def degreeSys (α : Pl K → ℕ → Multiset ℂ) (i : ℕ) : Sys K := fun v => (α v i).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ i : ℝ))
variable (K ℓ) in
def SemisimpleCohomologyRepsExist : Prop := ∀ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))), SmoothOver d c S →
  (∃ (b : ℕ → ℕ) (H : ∀ i, LAdicRep K ℓ (b i)), (∀ i ≤ 2 * d, Semisimple (H i)) ∧ ∀ j, IsCohomology j d S H) ∧
  ∀ (j₀) (b : ℕ → ℕ) (H : ∀ i, LAdicRep K ℓ (b i)), IsCohomology j₀ d S H → ∀ i ≤ 2 * d, Arithmetic (H i) ∧
    ∀ α : Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K d S v (α v)) → ∀ j : PadicAlgCl ℓ ≃+* ℂ, PureOf j (H i) (-i) (degreeSys α i) ∧
      ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ → ∀ x : PadicAlgCl ℓ, j (1 - x • (H i σ⁻¹).val).det = eulerFactorPolynomial (α v i) (j x)
variable (K) in
def TatePoles : Prop := ∀ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))), SmoothOver d c S →
  ∀ α : Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K d S v (α v)) → ∀ i ≤ 2 * d, ∃ n, HasPole (degreeSys α i) n ∧ (Odd i → n = 0) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j) (b : ℕ → ℕ) (H : ∀ i, LAdicRep K ℓ (b i)), IsCohomology j d S H → tateRank (H i) (-i) ≤ n ∧ (Semisimple (H i) → n = tateRank (H i) (-i))
def FromGeometry (r : LAdicRep K ℓ n) : Prop := ∃ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))) (j : PadicAlgCl ℓ ≃+* ℂ) (b : ℕ → ℕ) (H : ∀ i, LAdicRep K ℓ (b i))
  (i : ℕ) (m : ℤ) (t : LAdicRep K ℓ (b i)), SmoothOver d c S ∧ IsCohomology j d S H ∧ i ≤ 2 * d ∧ IsTateTwist m (H i) t ∧ Subquotient r t

def GaloisSide : Prop := ∀ (K : Type) [Field K] [NumberField K], TatePoles K ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Examples K ℓ ∧ ClosedUnder K ℓ ∧ Restricts K ℓ ∧ Zeros K ℓ ∧ SemisimpleCohomologyRepsExist K ℓ ∧
  ∀ (n : ℕ) (r : LAdicRep K ℓ n), FromGeometry r → Arithmetic r ∧ ∃ w, ∀ j, ∃ a, PureOf j r w a

def IsFormOf (w : ℤ) (a : Sys K) : Prop := ∃ (Y : RealIsobaricSum K) (c : Fin Y.r → Sys K) (l : Fin Y.r → (K →+* ℂ) → Multiset ℂ) (n : Fin Y.r → ℕ),
  Has Y a ∧ IsLAlgebraicWith ⟨Y.r, Y.f, fun _ => -(w : ℝ) / 2⟩ (weighted w a) ∧
  (∀ k, (∀ᶠ v in cofinite, Sat v (Y.f k).φ (c k v)) ∧ HasIsobaricInfinitesimalCharacter₂ (c k) (l k) ∧ Whole (c k) (∑ τ, l k τ) (Multiset.replicate (n k) 0)) ∧
  lr a =ᶠ[cofinite] a ∧ lr a = ∑ k, lr (c k) ∧ HasIsobaricInfinitesimalCharacter₂ a (∑ k, l k) ∧ HasPole a (∑ k, n k) ∧ Whole a (∑ τ, ∑ k, l k τ) (Multiset.replicate (∑ k, n k) 0) ∧
  (∀ l' T, Whole a l' T → T = Multiset.replicate (∑ k, n k) 0) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ), ∃ u : ∀ k, LAdicRep K ℓ (Y.f k).n, (∀ k, Irreducible (u k) ∧ Arithmetic (u k) ∧ PureOf j (u k) w (c k) ∧ n k = tateRank (u k) w) ∧
    ∀ (d : ℕ) (r : LAdicRep K ℓ d), PureOf j r w a → d = Y.rank ∧ (Irreducible r ↔ Y.r = 1) ∧ ∀ σ, (r σ).val.trace = ∑ k, (u k σ).val.trace
def FormSide : Prop := ∀ (K : Type) [Field K] [NumberField K], (EachDegree K fun i a => IsFormOf (-i) a) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (r : LAdicRep K ℓ d), (∀ w a, Arithmetic r → PureOf j r w a → IsFormOf w a) ∧
    (FromGeometry r → ∃ w a, PureOf j r w a ∧ IsFormOf w a)
end GeneralLinearForms.Reciprocity
