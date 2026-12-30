import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Main
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup)
open GaussianFoundations.Motives (Qbar GalQ InInertia)
open GaussianFoundations.SlidingFunctions.Systems (char IsChar IsMotive pieces mult eigen cycloPow unit dim)

structure St_lin : Prop where
  sub (G k : Type) [Group G] [Field k] (d n : ℕ) (r : G →* GL (Fin d) k) (s : G →* GL (Fin n) k) : Subquotient r s → (∀ g, s g = 1 → r g = 1) ∧
    ∃ (d' : ℕ) (r' : G →* GL (Fin d') k), ∀ g, (s g).val.trace = (r g).val.trace + (r' g).val.trace
  det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) : (1 - x • A).det = eulerFactorPolynomial A.charpoly.roots x
  inv (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) : A * B = 1 → B.charpoly.roots = A.charpoly.roots.map (·⁻¹)

structure Chart (K : Type) [Field K] [NumberField K] where
  k : IntermediateField ℚ Qbar
  [nf : NumberField k]
  e : k ≃+* K
  g : GaloisGroup K ≃ₜ* k.fixingSubgroup
  ok : FiniteCoverTheory.Join.Identifies e g
attribute [instance] Chart.nf
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ)
abbrev Chart.H : Subgroup GalQ := C.k.fixingSubgroup
abbrev emb : ℚ_[ℓ] →+* ℂ := j.toRingHom.comp (algebraMap ℚ_[ℓ] _)
def Chart.ch {d : ℕ} (r : LAdicRep K ℓ d) : GalQ → ℂ := char (Back.carry j C.g r.toMonoidHom)
def Chart.Good (f : GalQ → ℂ) : Prop := IsChar C.H f ∧ ∀ u ∈ pieces C.H f, IsMotive (emb j) C.H u
def eig {d : ℕ} (r : LAdicRep K ℓ d) (σ : GaloisGroup K) : Multiset ℂ := ((r σ).val.charpoly.map (j : PadicAlgCl ℓ →+* ℂ)).roots

structure St_chart : Prop where
  val (d : ℕ) (r : LAdicRep K ℓ d) (σ) : C.ch j r (C.g σ) = j (r σ).val.trace ∧ eigen (C.ch j r) (C.g σ).1 = eig j r σ
  cyc (σ) : GaussianFoundations.SlidingFunctions.cyclo (emb j) (C.g σ) = j (cycloChar ℓ σ)
  twist (d : ℕ) (m : ℤ) (r t : LAdicRep K ℓ d) : IsTateTwist m r t → t = Tate.tw ℓ m r ∧ C.ch j t = ⇑(cycloPow (emb j) m) * C.ch j r ∧ ∀ w a, PureOf j r w a → PureOf j t (w + 2 * m) a
  unr (d : ℕ) (r : LAdicRep K ℓ d) : Unramified r ↔ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, InInertia p (C.g σ).1 → r σ = 1
  mat (d : ℕ) (r : LAdicRep K ℓ d) (β : Sys K) : Matches j r β ↔ Unramified r ∧ ∀ᶠ v in cofinite, ∃ σ, IsArithmeticFrobenius v σ ∧ eig j r σ = β v
  purity₄ (d : ℕ) (r : LAdicRep K ℓ d) (w : ℤ) : (∃ a, PureOf j r w a) ↔ Unramified r ∧ ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ → ∀ z ∈ eig j r σ, ‖z‖ = √(q v) ^ w
structure CharacterDictionary : Prop where
  int (d : ℕ) (r : LAdicRep K ℓ d) : Integral r ↔ Unramified r ∧ C.Good j (C.ch j r)
  ari (d : ℕ) (r : LAdicRep K ℓ d) : Arithmetic r ↔ Unramified r ∧ ∃ m : ℤ, C.Good j (⇑(cycloPow (emb j) m) * C.ch j r)
  rep (d : ℕ) (f : GalQ → ℂ) : C.Good j f → dim f = d → ∃ r : LAdicRep K ℓ d, Semisimple r ∧ Integral r ∧ C.ch j r = f
variable (K) in
theorem Chart.nonempty : Nonempty (Chart K) := by
  obtain ⟨k, _, ⟨e⟩⟩ := FiniteCoverTheory.Join.exists_subfield K
  obtain ⟨g, hg⟩ := FiniteCoverTheory.Join.exists_identifies e
  exact ⟨⟨k, e, g, hg⟩⟩
variable (K ℓ) in
structure Base : Prop where
  lin : St_lin
  chart (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) : St_chart C j
  dict (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) : CharacterDictionary C j
variable (K ℓ) in
def St_integers : Prop := ∀ (d B b : ℕ) (r : LAdicRep K ℓ d), Unramified r →
  (∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ → ∃ a : ℤ, (r σ).val.trace = a ∧ |(a : ℝ)| ≤ B * q v ^ b) → Integral r
variable (K) in
structure St_pole : Prop where
  one (a b : Sys K) (n : ℕ) : b =ᶠ[cofinite] a → (∀ v, ∀ z ∈ b v, ‖z‖ ≤ 1) → EulerPole b n → HasPole a n
  sum (s : ℕ) (a : Sys K) (c : Fin s → Sys K) (n : Fin s → ℕ) : a =ᶠ[cofinite] ∑ i, c i → (∀ i, HasPole (c i) (n i)) → HasPole a (∑ i, n i)
  uniq (a : Sys K) (m n : ℕ) : HasPole a m → HasPole a n → m = n
  whole (a : Sys K) (n : ℕ) (l T) : HasPole a n → lr a =ᶠ[cofinite] a → Whole a l T → T = Multiset.replicate n 0
def St_inv : Prop := ∀ (d : ℕ) (r : LAdicRep K ℓ d) (m : ℤ) (n : ℕ), n = mult C.H (C.ch j r) (unit C.H * ⇑(cycloPow (emb j) m)) →
  tateRank r (2 * m) ≤ n ∧ (Semisimple r → n = tateRank r (2 * m))
variable (K) in
def St_form : Prop := ∀ (d : ℕ) (r : LAdicRep K ℓ d) (w a), Arithmetic r → PureOf j r w a → IsFormOf w a
end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
