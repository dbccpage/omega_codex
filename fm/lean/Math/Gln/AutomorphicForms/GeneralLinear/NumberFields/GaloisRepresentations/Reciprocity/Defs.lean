import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Statement

open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (OfWeight pol IsWeaklyAutomorphic)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial IsWeil IsAdic IsMotiveAt polynomial)

section
variable {K : Type} [Field K] [NumberField K]
def scale (a : ℕ) (α : Sys K) : Sys K := fun v => (α v).map ((√(q v) : ℂ) ^ a * ·)
def shift (m : ℤ) (β : Sys K) : Sys K := fun v => (β v).map ((q v : ℂ) ^ m * ·)
theorem polynomial_eq (α : Sys K) (a : ℕ) (v : Pl K) : polynomial α a v = pol (scale a α v) := by
  simp [polynomial, pol, scale, q, Multiset.map_map]
def Integral {ℓ d : ℕ} [Fact ℓ.Prime] (r : Rep K (PadicAlgCl ℓ) d) : Prop := Unramified r ∧ ∃ (n : ℕ) (V : Rep K ℚ_[ℓ] n), IntegralTraces 0 V ∧ Occurs r V
end

def BrauerNesbittTheorem₃ : Prop := ∀ (G k : Type) [Group G] [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) (r : G →* GL (Fin d) k),
  (∀ r' : G →* GL (Fin d) k, Semisimple r → Semisimple r' → (∀ g, (r g).val.trace = (r' g).val.trace) → Isomorphic r r') ∧
  (∀ (d' : ℕ) (r' : G →* GL (Fin d') k), Irreducible r → (∀ g, (r g).val.trace = (r' g).val.trace) → Irreducible r') ∧
  ∀ (s : ℕ) (n : Fin s → ℕ) (u : ∀ i, G →* GL (Fin (n i)) k), Irreducible r → (∀ i, 0 < n i) → (∀ g, (r g).val.trace = ∑ i, (u i g).val.trace) → s = 1

variable (K : Type) [Field K] [NumberField K]
def St_dense : Prop := ∀ Q : Pl K → Prop, (∀ᶠ v in cofinite, Q v) → Dense {σ | ∃ v, Q v ∧ IsArithmeticFrobenius v σ}
def St_members : Prop := ∀ (Y Y' : RealIsobaricSum K) (β : Sys K), (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (β v) ∧ Y'.HasIsobaricSatakeParameters v (β v)) →
  ∃ e : Fin Y.r ≃ Fin Y'.r, ∀ i, Y'.x (e i) = Y.x i ∧ ∀ᶠ v in cofinite, ∃ a, Sat v (Y.f i).φ a ∧ Sat v (Y'.f (e i)).φ a
def St_par : Prop := ∀ (f : Form K) (α : Sys K) (a : ℕ), (∀ᶠ v in cofinite, Sat v f.φ (α v)) → (∀ τ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ OfWeight a l) →
  Algebraic α f.n a ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), IsMotiveAt ι α a
def St_split : Prop := ∀ (Y : RealIsobaricSum K) β, IsLAlgebraicWith Y β → ∃ (α : Fin Y.r → Sys K) (a : Fin Y.r → ℕ) (m : Fin Y.r → ℤ),
  (∀ i, (∀ᶠ v in cofinite, Sat v (Y.f i).φ (α i v)) ∧ (∀ τ, ∃ l, HasInfinitesimalCharacter τ (Y.f i).φ l ∧ OfWeight (a i) l) ∧ -Y.x i = m i + a i / 2) ∧
  β =ᶠ[cofinite] ∑ i, shift (m i) (scale (a i) (α i))
def St_join : Prop := ∀ (s : ℕ) (α : Fin s → Sys K) (n a : Fin s → ℕ) (m : ℤ), (∀ i, Algebraic (α i) (n i) (a i)) →
  ∃ Y : RealIsobaricSum K, IsLAlgebraicWith Y (shift m (∑ i, scale (a i) (α i)))

variable {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ)
structure St_tr : Prop where
  sum (d s : ℕ) (r : Rep K (PadicAlgCl ℓ) d) (n : Fin s → ℕ) (u : ∀ i, Rep K (PadicAlgCl ℓ) (n i)) (β : Fin s → Sys K) :
    Matches j r (∑ i, β i) → (∀ i, Matches j (u i) (β i)) → ∀ σ, (r σ).val.trace = ∑ i, (u i σ).val.trace
  iso (d : ℕ) (r r' : Rep K (PadicAlgCl ℓ) d) (v P) : Isomorphic r r' → HasPolynomial r v P → HasPolynomial r' v P
  inj (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d) (β β') : Matches j r β → Matches j r β' → β =ᶠ[cofinite] β'
  card (d n : ℕ) (r : Rep K (PadicAlgCl ℓ) d) (β) : Matches j r β → (∀ᶠ v in cofinite, (β v).card = n) → d = n
  base (m d : ℕ) (V : Rep K ℚ_[ℓ] d) : IntegralTraces m V → ∃ r : Rep K (PadicAlgCl ℓ) d, Arithmetic r ∧ ∀ β, Matches j r β →
    ∀ᶠ v in cofinite, ∃ P, HasPolynomial V v P ∧ P.map (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) = pol (β v)
variable (ℓ) in
def St_sum : Prop := ∀ (s : ℕ) (n : Fin s → ℕ) (u : ∀ i, Rep K (PadicAlgCl ℓ) (n i)), ∃ r : Rep K (PadicAlgCl ℓ) (∑ i, n i),
  ((∀ i, Semisimple (u i)) → Semisimple r) ∧ ((∀ i, Arithmetic (u i)) → Arithmetic r) ∧ (∀ σ, (r σ).val.trace = ∑ i, (u i σ).val.trace) ∧
  ∀ v (P : Fin s → Polynomial (PadicAlgCl ℓ)), (∀ i, HasPolynomial (u i) v (P i)) → HasPolynomial r v (∏ i, P i)
variable (ℓ) in
def St_tate : Prop := ∃ (χ : GaloisGroup K →* (PadicAlgCl ℓ)ˣ) (tw : ∀ d : ℕ, ℤ → Rep K (PadicAlgCl ℓ) d → Rep K (PadicAlgCl ℓ) d),
  (∀ (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (N : ℕ) (σ : GaloisGroup K), 𝔓.IsPrime → (ℓ : 𝓞 (AlgebraicClosure K)) ∉ 𝔓 → (∀ x, σ • x - x ^ N ∈ 𝔓) → (χ σ).val = N) ∧
  ∀ (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d), (Arithmetic r → ∃ m, Integral (tw d m r)) ∧ ∀ m : ℤ, (∀ σ, (tw d m r σ).val = (χ σ).val ^ m • (r σ).val) ∧
    tw d (-m) (tw d m r) = r ∧ (Irreducible r → Irreducible (tw d m r)) ∧ (Semisimple r → Semisimple (tw d m r)) ∧ (Arithmetic r → Arithmetic (tw d m r)) ∧
    ∀ j : PadicAlgCl ℓ ≃+* ℂ, (∀ β, Matches j r β → Matches j (tw d m r) (shift m β)) ∧ ∀ (v : Pl K) (s : Multiset ℂ), (ℓ : 𝓞 K) ∉ v.asIdeal →
      HasPolynomial r v ((pol s).map (j.symm : ℂ →+* PadicAlgCl ℓ)) → HasPolynomial (tw d m r) v ((pol (s.map ((q v : ℂ) ^ m * ·))).map (j.symm : ℂ →+* PadicAlgCl ℓ))
variable (ℓ) in
def St_adic : Prop := ∀ (d a : ℕ) (α : Sys K), IsWeil α a → (∀ j : PadicAlgCl ℓ ≃+* ℂ, ∃ r : Rep K (PadicAlgCl ℓ) d, Matches j r (scale a α)) → IsAdic ℓ α d a
def MotiveGivesIrreducibleRep : Prop := ∀ (α : Sys K) (a : ℕ), IsMotiveAt (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) α a →
  ∃ (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d), Irreducible r ∧ Integral r ∧ Matches j r (scale a α)
def St_back : Prop := ∀ (d : ℕ) (r : Rep K (PadicAlgCl ℓ) d), Integral r → ∃ (s : ℕ) (α : Fin s → Sys K) (n a : Fin s → ℕ),
  (∀ i, Algebraic (α i) (n i) (a i)) ∧ Matches j r (∑ i, scale (a i) (α i))

end GeneralLinearForms.Reciprocity
