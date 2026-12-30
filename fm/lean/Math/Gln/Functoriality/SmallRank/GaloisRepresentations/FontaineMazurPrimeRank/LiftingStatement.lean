import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

structure PrimeSwitchHypotheses (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ) (L : Fld) [NumberField L] (c : Qb)
    (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) : Prop where
  par : Par N n u
  comp : ∀ x : Qb, ιl (jl x) = ιp (jp x)
  fd : Fd L
  k0 : K0 N n u ≤ L
  c0 : c ≠ 0
  const_mem_plusField : c ∈ kp L
  rep : IsRep (Gal L) r
  pol : Pol (kp L) L (eps p) (gen r)
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P r ∧ PadicHodge.D.dR n p L P r (eta p n)
  finI : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L r
  unrAe : AutomorphyLifting.UnrAe L r
  ψrp : IsRep (Gal L) (c1 ψp)
  ψrl : IsRep (Gal L) (c1 ψl)
  ψcd : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
    eps l g ^ (N - n - 1) * (((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  psiConjugateDual : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
    eps p g ^ (N - n - 1) * (((ψp g : Ol p) : Ql p) * ((ψp (s * g * s⁻¹) : Ol p) : Ql p)) = 1
  ψcmp : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → (p : Zb) ∉ P → (l : Zb) ∉ P →
    Unram L P (c1 ψp) ∧ Unram L P (c1 ψl) ∧ ∀ φ, IsFrob L P φ →
      ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)
  ψl1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l L P (c1 ψl)
  wtW : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.dR n l L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n)
  lC : C < l
  pl : p ≠ l
  pn : p ≠ n
  lN : ¬ l ∣ N
  l1N : l ≡ 1 [MOD N]
  pN : ¬ p ∣ N
  lsplit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L
  cl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c
  ep : e.Prime
  eN : e ∣ N
  dv0 : IsSplitPlaceSetAwayFromEll l L D₀
  two0 : Two D₀ ∅
  tyW : ∀ P ∈ D₀, TyG ιl L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) e
  unrW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₀ → (l : Zb) ∉ P → Unram L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹)

structure BigOut {n : ℕ} (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Fld) (r : Rep n (Ol p))
    (Wl : Rep n (Ol l)) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) : Prop where
  bigr : Big K (TensorProductLifting.tw (red r) η)
  bigW : Big K (TensorProductLifting.tw (red Wl) η')

def SWc : Prop := ∀ N n : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
  (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ),
  PrimeSwitchHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e →
  ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η' →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), W0 π ∧ IsAttachedIntegerExponent π ιp (hf n) r
def FermatFibreAutomorphyPrimeDivisor : Prop := ∀ (N n u l e : ℕ) [Fact l.Prime] (jl : Qb →+* Ql l) (ιl : Ql l ≃+* ℂ) (Jl : Jac l jl)
  (Fl : Fam N n u l jl Jl) (K : Fld) [NumberField K] (c : Qb) (χ : G → (Ol l)ˣ) (D : Set (Ideal Zb)),
  Par N n u → e.Prime → e ∣ N → ¬ l ∣ N → Fd K → K0 N n u ≤ K → c ∈ kp K → c ≠ 0 → IsSplitPlaceSetAwayFromEll l K D → Two D ∅ →
  (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) χ) e) → IsRep (Gal K) (c1 χ) →
  (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
    ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K ∧
    PadicHodge.D.cris n l K P (TensorProductLifting.tw (Fl.R c 0) χ) ∧ PadicHodge.D.dR n l K P (TensorProductLifting.tw (Fl.R c 0) χ) (eta l n)) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P (TensorProductLifting.tw (Fl.R c 0) χ)) →
  ∃ π' : Cusp K (Fin n), W0 π' ∧ IsAttachedIntegerExponent π' ιl (hf n) (TensorProductLifting.tw (Fl.R c 0) χ) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) ∧ (∀ P ∈ D, IsSupercuspidalAt₂ π' P) ∧ ∀ P ∈ D, ∃ X, IsPotentiallyPrincipalSeries π' P X
end DworkFamily.F
