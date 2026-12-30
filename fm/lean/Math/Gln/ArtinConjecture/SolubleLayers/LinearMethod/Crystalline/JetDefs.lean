import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinSoluble.L.Crys
open Lines
variable {p : ℕ} [Fact p.Prime] {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  {S S' : Site p C A (ZMod p)}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]

variable (p C A) in
structure Root where
  D : Setting p
  seed : D.Seed
  g : 𝔾 p
  g_mem : g ∈ D.B.E₀
  g_bar : g ∉ D.B.LimitFieldOfE
  W : Witt p C
  Λ : Type
  [ring : CommRing Λ]
  [cnl : CA.IsCNL Λ]
  [pComplete : PComplete p Λ]
  [algebra : Algebra W.Λ Λ]
  ι : Λ →+* A
  point : IsPoint ι
  ι_eq : ∀ a, ι (algebraMap W.Λ Λ a) = algebraMap C A (W.ι a)
  basis : ∃ (d : ℕ) (e : Module.Basis (Fin d) W.Λ Λ) (f : Module.Basis (Fin d) C A), ∀ k, ι (e k) = f k
  ρ : MatRep D.GK (ZMod p) Λ
  rep : ρ.IsRep Λ D.pR
  ρ_seed : ∀ (g : D.GK) i j, IsJet.r (C := C) (ι (ρ g i j)) = if i = D.act g j then algebraMap (PadicAlgCl p) C (seed.ψ j g) else 0
  ψ : Place p → ZMod p → 𝔾 p → Aˣ
  ψ_mul : ∀ w ∈ pPlaces p, ∀ j, ∀ x ∈ w.D ⊓ D.K, ∀ y ∈ w.D ⊓ D.K, ψ w j (x * y) = ψ w j x * ψ w j y
  ψ_cont : ∀ w ∈ pPlaces p, ∀ j, ContinuousOn (ψ w j) (w.D ⊓ D.K : Subgroup _)
  ψ_smul : ∀ w ∈ pPlaces p, ∀ j, ∀ x ∈ w.D ⊓ D.K, ∀ a ∈ D.K, ψ (a • w) (D.act a j) (a * x * a⁻¹) = ψ w j x
  ψ_red : ∀ w ∈ pPlaces p, ∀ j, ∀ x ∈ w.D ⊓ D.K, IsJet.r (C := C) (ψ w j x : A) = algebraMap (PadicAlgCl p) C (seed.ψ j x)
  ψ_inertia : ∀ w ∈ pPlaces p, ∀ j, ∀ x ∈ w.I ⊓ D.K, (ψ w j x : A) = algebraMap (PadicAlgCl p) A (seed.ψ j x)
  ψ_algebraic : ∀ w ∈ pPlaces p, ∀ j, Algebraic p C ((fun x => (ψ w j x : A)) '' (w.D ⊓ D.K : Subgroup _))
  γ : D.GK
  γ_mem : ∃ q ∉ D.pR, γ.1 ∈ q.D
  eps_γ : eps p γ = 1
  ell_γ : D.B.ell γ = 0
  root : (ρ γ).charpoly.eval 1 = 0
  simple : IsUnit (ι ((ρ γ).charpoly.derivative.eval 1))

namespace Root
attribute [instance] ring cnl pComplete algebra
variable (R : Root p C A) (D D' : Setting p)

def loc (s : PadicAbsoluteGaloisGroup₂ p) : Matrix (ZMod p) (ZMod p) A := R.ρ.map R.ι (inK _ (R.D.B.dec R.g s))

structure Above : Prop where
  B_eq : D.B = R.D.B
  basic_eq : D.basic = R.D.basic
  le : D.K.toSubgroup ≤ R.D.K.toSubgroup
  R_eq : D.R = R.D.R
  rot : ∃ g ∈ D.K, R.D.ω g = 1 ∧ R.D.rot g ≠ 0
  good : ∀ a ∈ R.D.K, D.IsNontrivialInGamma (a * R.γ * a⁻¹)
  emb : (D.B.pr D.K R.g).emb = R.g

structure Level extends R.Above D where
  T : Set (Place p)
  level : IsLevel D.K.toSubgroup T
  modulus : D.IsGoodModulus T
  G : Type
  [group : CommGroup G]
  [topology : TopologicalSpace G]
  [zpFinite : IsFiniteZpModule p G]
  [torsionFree : IsMulTorsionFree G]
  tor : D.K.toSubgroup →ₜ* G
  onto : Function.Surjective tor
  tor_unr : ∀ g ∈ inertiaOff D.K.toSubgroup T, tor g = 1
  tor_eps : ∀ g, tor g = 1 → eps p g = 1
  through : ∀ a ∈ R.D.K, tor (inK _ (a * R.γ * a⁻¹)) = 1
  wide : ∀ f : ∀ u : D.B.PrimesAboveP D.K, u.K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∃ F : G →ₜ* Multiplicative ℤ_[p],
    ∀ (u : D.B.PrimesAboveP D.K) g, F (tor (D.B.loc D.K u.emb g)) = f u g
  tame : ∃ l : G →ₜ* Multiplicative ℤ_[p], l ≠ 1 ∧ ∀ (u : D.B.PrimesAboveP D.K) g, l (tor (D.B.loc D.K u.emb g)) = 1
  E : Edge p G
  ell : ∀ g, E.ℓ (tor g) = .ofAdd (D.B.ell g)
  units : E.D = unitsIn tor (pPlaces p)
  base : ∀ u : D.B.PrimesAboveP D.K, u.K.fixingSubgroup
  clean : Set (Chars G C)
  nonempty : clean.Nonempty
  isOpen : ∀ χ ∈ clean, ∃ f : Chars G C → C, Chars.Hol f ∧ f χ ≠ 0 ∧ ∀ χ, f χ ≠ 0 → χ ∈ clean
  clean_mul : ∀ χ ∈ clean, ∀ ξ, IsOfFinOrder ξ → χ * ξ ∈ clean
  base_ne : ∀ χ ∈ clean, ∀ b : D.B.PrimesAboveP D.K × ZMod p, ¬ IsOfFinOrder ((χ (tor (D.B.loc D.K b.1.emb (base b.1))) : C) *
    IsJet.r (C := C) (R.ψ (D.B.place b.1.emb) b.2 (D.B.dec b.1.emb (base b.1)) : A))
  τ : D.K.toSubgroup
  τ_mem : ∃ w ∈ T \ D.pR, τ.1 ∈ w.I
  clean_τ : ∀ χ ∈ clean, ¬ IsOfFinOrder (χ (tor τ))
  clean_tame : ∀ χ ∈ clean, ∀ w ∈ T \ pPlaces p, ∃ g : D.K.toSubgroup, g.1 ∈ w.D ∧ eps p g = 1 ∧
    ∀ N > 0, IsUnit (((χ (tor g) : C) • (R.ρ.res le).map R.ι g) ^ N - 1)
  nonsplit : ∀ w ∈ T, ∃ g : D.K.toSubgroup, g.1 ∈ w.D ∧ tor g ≠ 1
attribute [instance] Level.group Level.topology Level.zpFinite Level.torsionFree

structure IsStep : Prop where
  galois : IsGaloisExt D.K.toSubgroup D'.K
  degree : D'.K.toSubgroup.relIndex D.K = p
  nonsplit : ∃ s, R.D.B.dec R.g s ∈ D.K ∧ R.D.B.dec R.g s ∉ D'.K
  c : D.c⁻¹ * D'.c ∈ D.K

end Root
end ArtinSoluble.L.Crys
