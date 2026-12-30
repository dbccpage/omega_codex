import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F

structure IsAutomorphicOfWeight (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (μ : HodgeTateWeightFamily l) (π : Cusp K (Fin n)) : Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  ra : π.IsRegularAlgebraic
  inf : InfMu ι μ π
  att : IsAttachedIntegerExponent π ι (hf n) r

structure PrimeSwitchDataRegular (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ) (L : Fld) [NumberField L] (c : Qb)
    (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p) : Prop where
  par : Par N n u
  comp : ∀ x : Qb, ιl (jl x) = ιp (jp x)
  fd : Fd L
  k0 : K0 N n u ≤ L
  c0 : c ≠ 0
  const_mem_plusField : c ∈ kp L
  rep : IsRep (Gal L) r
  pol : Pol (kp L) L (eps p) (gen r)
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ L P r ∧ PadicHodge.D.dR n p L P r μ
  reg : IsRegularHodgeTate n μ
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


def SWw : Prop := ∀ n : ℕ, ∃ Cp : ℕ, ∀ N : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p)
  (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p),
  Cp < p → PrimeSwitchDataRegular N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ →
  ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η' →
  n * n < (Gal (cyc p)).relIndex (Gal (Lp ⊔ L : Fld)) →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), IsAutomorphicOfWeight p n (Lp ⊔ L) ιp r μ π

def DescCW : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  Odd n → 1 < n → Fd L → TR Lp → GalOver (kp L) Lp → RamSpl L Lp →
  IsRep (Gal L) r → Pol (kp L) L (eps l) (gen r) → Irr (Gal (Lp ⊔ L)) (gen r) → AutomorphyLifting.UnrAe L r →
  IsAutomorphicOfWeight l n (Lp ⊔ L) ι r μ π' → ∃ π : Cusp L (Fin n), IsAutomorphicOfWeight l n L ι r μ π

def AutomorphyTowerDescentRegular : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K']
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (π' : Cusp K' (Fin n)),
  Odd n → 1 < n → Fd K → FieldTower₃ K K' → IsRep (Gal K) r → Pol (kp K) K (eps l) (gen r) → Irr (Gal K') (gen r) →
  AutomorphyLifting.UnrAe K r → IsAutomorphicOfWeight l n K' ι r μ π' → ∃ π : Cusp K (Fin n), IsAutomorphicOfWeight l n K ι r μ π ∧ IsWeakBaseChangeOf π π'

def AutomorphyBiquadraticDescentRegular : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (B₀ : Finset (AutomorphicTensorProduct.Pl F)),
  Odd n → 1 < n → IsRep (Gal F) r → Pol (kp F) F (eps l) (gen r) →
  (∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeight l n Q.k ι r μ π) →
  ∃ π : Cusp F (Fin n), IsAutomorphicOfWeight l n F ι r μ π

def InitialReductionRegular : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (a : ℕ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), n.Prime → n ≠ 2 → p ≠ 2 → p ≠ n → n < p → C < p →
  Odd a → Nat.Coprime a n → ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) → n * n < (Gal (cyc p)).relIndex (Gal F) →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (e f u l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : Par e n u) (hp : ¬ p ∣ e) (hl : ¬ l ∣ e) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld),
      FieldTower₃ Q.k L ∧ C < l ∧ Cl e < l ∧ p ^ (f * n ^ 2) < l ∧ 0 < f ∧ f = orderOf (p : ZMod e) ∧ e.Prime ∧
      PolarisedDeformation.PrimeOrderBound n < e ∧ orderOf (u : ZMod e) = n ∧ ¬ n ∣ e ∧
      (∀ a b : ℕ, (p : ZMod e) ^ a * (u : ZMod e) ^ b ≠ -1) ∧
      (∀ a b : ℕ, (p : ZMod e) ^ a = (u : ZMod e) ^ b → (p : ZMod e) ^ a = 1) ∧
      ResHg e n u p f l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchDataRegular e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) (Cl e) L c (cj X r) ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → n * n < (Gal (cyc p)).relIndex (Gal K')) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) e u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r


def FontaineMazurOddResidueDegree : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (a : ℕ), C < p → Odd a → Nat.Coprime a n →
  n * n < (Gal (cyc p)).relIndex (Gal F) →
  ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r


def FontaineMazurOddResidueAssembly : Prop := DworkFamilyAndJacobiCharsExist → BigMonodromyGoursatFormFq → GoursatOfBigMonodromyFq → ResidualMatchAnyImage → SWw → DescCW → AutomorphyTowerDescentRegular → AutomorphyBiquadraticDescentRegular → QuadraticStepKeepsDisjoint → BigImageTwistStable → InitialReductionRegular → FontaineMazurOddResidueDegree
end DworkFamily.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F

theorem automorphyTowerDescentRegular_of_DeT0_of_Up (det0 : AutomorphyLifting.TowerDescentOddRank) (up : PolarisedDeformation.K.Up) : AutomorphyTowerDescentRegular := by
  intro l n _ K K' _ _ ι r μ π' ho h1 fd tw rep pol irr ae a
  have e2 : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨m, rfl⟩ := ho
    omega
  have pole : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp K) K (eps l) (gen r) := by
    intro s hs sn g hg
    rw [e2]
    exact pol s hs sn g hg
  obtain ⟨π, c, ra, bc, att, -⟩ :=
    det0 l n ((n - 1) / 2) K K' ι π' r ho h1 fd tw a.conjSelfDual₂ a.ra rep ae pole irr a.att
  refine ⟨π, ⟨c, ra, ?_, att⟩, bc⟩
  intro j
  have h := (up n K K' π π' fd tw c.1 a.conjSelfDual₂.1 bc).2.2.1 (ι.toRingHom.comp j)
  rw [← h]
  exact a.inf j
end DworkFamily.X

end
end
