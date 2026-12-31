import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement

open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (OfWeight pol)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial IsWeil IsCompatible IsAdic polynomial)

section
variable {K : Type} [Field K] [NumberField K]
def Algebraic (α : Sys K) (d a : ℕ) : Prop :=
  ∃ Y : RealIsobaricSum K, Y.Unitary ∧ Y.rank = d ∧ (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (α v)) ∧ ∀ τ, ∃ l, Y.HasIsobaricInfinitesimalCharacter τ l ∧ OfWeight a l
variable (K) in
structure Weak : Prop where
  compatible (α : Sys K) (d a : ℕ) : Algebraic α d a ↔ IsWeil α a ∧ IsCompatible α d a
  onePrime (α : Sys K) (d a ℓ : ℕ) [Fact ℓ.Prime] : Algebraic α d a ↔ IsWeil α a ∧ IsAdic ℓ α d a
  conjugates (α : Sys K) (d a : ℕ) (σ : ℂ →+* ℂ) : Algebraic α d a → ∃ α', Algebraic α' d a ∧ ∀ᶠ v in cofinite, polynomial α' a v = (polynomial α a v).map σ
  riemann (α : Sys K) (d a ℓ : ℕ) [Fact ℓ.Prime] : IsWeil α a → IsAdic ℓ α d a →
    (∀ v, IsLr α v (lr α v)) ∧ lr α =ᶠ[cofinite] α ∧ ∃ l T, HasIsobaricInfinitesimalCharacter₂ α l ∧ (∀ τ, OfWeight a (l τ)) ∧ Whole α (∑ τ, l τ) T
end

section
variable {G k : Type} [Field k] {d : ℕ}
def Stable (r : G → GL (Fin d) k) (V : Submodule k (Fin d → k)) : Prop := ∀ g, ∀ x ∈ V, (r g).val *ᵥ x ∈ V
def Irreducible (r : G → GL (Fin d) k) : Prop := 0 < d ∧ ∀ V, Stable r V → V = ⊥ ∨ V = ⊤
def Semisimple (r : G → GL (Fin d) k) : Prop := ∀ V, Stable r V → ∃ W, Stable r W ∧ IsCompl V W
def Isomorphic (r r' : G → GL (Fin d) k) : Prop := ∃ A : GL (Fin d) k, ∀ g, r' g = A * r g * A⁻¹
end

abbrev Rep (K k : Type) [Field K] [Field k] [TopologicalSpace k] (d : ℕ) : Type := GaloisGroup K →ₜ* GL (Fin d) k

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}
def Unramified {k : Type} [Field k] (r : GaloisGroup K → GL (Fin d) k) : Prop := ∀ᶠ v in cofinite, ∃ P, HasPolynomial r v P
def IsArithmeticFrobenius (v : Pl K) (σ : GaloisGroup K) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓
def IntegralTraces (m : ℕ) (V : Rep K ℚ_[ℓ] d) : Prop := Unramified V ∧ ∃ b : ℕ, ∀ᶠ v in cofinite, ∀ σ, IsArithmeticFrobenius v σ →
  ∃ a : ℤ, (v.asIdeal.absNorm : ℚ_[ℓ]) ^ m * (V σ).val.trace = a ∧ |a| ≤ v.asIdeal.absNorm ^ b
def Occurs {n : ℕ} (r : Rep K (PadicAlgCl ℓ) d) (V : Rep K ℚ_[ℓ] n) : Prop := ∃ (d' : ℕ) (r' : GaloisGroup K →* GL (Fin d') (PadicAlgCl ℓ)),
  ∀ σ, algebraMap ℚ_[ℓ] _ (V σ).val.trace = (r σ).val.trace + (r' σ).val.trace
def Arithmetic (r : Rep K (PadicAlgCl ℓ) d) : Prop := Unramified r ∧ ∃ (m n : ℕ) (V : Rep K ℚ_[ℓ] n), IntegralTraces m V ∧ Occurs r V
def Matches (j : PadicAlgCl ℓ ≃+* ℂ) (r : Rep K (PadicAlgCl ℓ) d) (β : Sys K) : Prop :=
  ∀ᶠ v in cofinite, HasPolynomial r v ((pol (β v)).map (j.symm : ℂ →+* PadicAlgCl ℓ))
def IsLAlgebraicWith (Y : RealIsobaricSum K) (β : Sys K) : Prop := (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (β v)) ∧ ∀ τ, ∃ l, Y.HasIsobaricInfinitesimalCharacter τ l ∧ ∀ z ∈ l, ∃ m : ℤ, z = m
def IsPureWeilSystem (β : Sys K) : Prop := ∃ (α : Sys K) (a : ℕ) (m : ℤ), IsWeil α a ∧ ∀ᶠ v in cofinite, polynomial α a v = pol ((β v).map ((q v : ℂ) ^ m * ·))

variable (K d) in
abbrev Sums (P : RealIsobaricSum K → Prop) : Type := {x : RealIsobaricSum K × Sys K // IsLAlgebraicWith x.1 x.2 ∧ x.1.rank = d ∧ P x.1}
def Classes (j : PadicAlgCl ℓ ≃+* ℂ) (P : RealIsobaricSum K → Prop) (Q : Rep K (PadicAlgCl ℓ) d → Prop) : Prop :=
  ∃ e : Quot (fun x y : Sums K d P => x.1.2 =ᶠ[cofinite] y.1.2) ≃ Quot (fun r r' : {r // Arithmetic r ∧ Q r} => Isomorphic r.1 r'.1),
    ∀ x r, e (Quot.mk _ x) = Quot.mk _ r ↔ Matches j r.1 x.1.2

variable (K) in
structure Bijection (j : PadicAlgCl ℓ ≃+* ℂ) : Prop where
  cuspidal (d : ℕ) : Classes (K := K) (d := d) j (fun Y => Y.r = 1) fun r => Irreducible r
  isobaric (d : ℕ) : Classes (K := K) (d := d) j (fun _ => True) fun r => Semisimple r
  members (Y Y' : RealIsobaricSum K) (β : Sys K) : (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (β v) ∧ Y'.HasIsobaricSatakeParameters v (β v)) →
    ∃ e : Fin Y.r ≃ Fin Y'.r, ∀ i, Y'.x (e i) = Y.x i ∧ ∀ᶠ v in cofinite, ∃ a, Sat v (Y.f i).φ a ∧ Sat v (Y'.f (e i)).φ a
  unique (d : ℕ) (r r' : Rep K (PadicAlgCl ℓ) d) (β) : Semisimple r → Semisimple r' → Matches j r β → Matches j r' β → Isomorphic r r'
  irreducible (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d) (Y β) : IsLAlgebraicWith Y β → Matches j r β → (Irreducible r ↔ Y.r = 1)
  onto (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d) : Arithmetic r → ∃ Y β, IsLAlgebraicWith Y β ∧ Y.rank = d ∧ Matches j r β
  integral (m d : ℕ) (V : Rep K ℚ_[ℓ] d) : IntegralTraces m V → ∃ (Y : RealIsobaricSum K) (β : Sys K), IsLAlgebraicWith Y β ∧ Y.rank = d ∧
    ∀ᶠ v in cofinite, ∃ P, HasPolynomial V v P ∧ P.map (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) = pol (β v)
  pure (Y : RealIsobaricSum K) (β) : IsLAlgebraicWith Y β → Y.r = 1 → IsPureWeilSystem β
  ontoPure (d : ℕ) (β : Sys K) : IsPureWeilSystem β → (∀ j' : PadicAlgCl ℓ ≃+* ℂ, ∃ r : Rep K (PadicAlgCl ℓ) d, Matches j' r β) → ∃ Y, IsLAlgebraicWith Y β ∧ Y.rank = d
  ontoRational (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d) (β) : IsPureWeilSystem β → Matches j r β → (∀ᶠ v in cofinite, ∃ P : Polynomial ℚ, P.map (algebraMap ℚ ℂ) = pol (β v)) →
    ∃ Y, IsLAlgebraicWith Y β ∧ Y.rank = d
  riemann (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d) : Arithmetic r → Irreducible r → ∃ (w : ℤ) (α : Sys K) (l : (K →+* ℂ) → Multiset ℂ) (T : Multiset ℝ),
    Matches j r (fun v => (α v).map ((√(q v) : ℂ) ^ w * ·)) ∧ (∀ v, IsLr α v (lr α v)) ∧ lr α =ᶠ[cofinite] α ∧ HasIsobaricInfinitesimalCharacter₂ α l ∧ Whole α (∑ τ, l τ) T ∧ (2 ≤ d → T = 0)

def AlmostEverywhere : Prop := ∀ (K : Type) [Field K] [NumberField K], Weak K ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime],
  Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ j : PadicAlgCl ℓ ≃+* ℂ, Bijection K j

end GeneralLinearForms.Reciprocity
