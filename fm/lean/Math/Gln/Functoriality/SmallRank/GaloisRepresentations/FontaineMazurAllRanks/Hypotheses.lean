import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.TotallyRealStatement
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X

structure IsAutomorphicOfWeightAllRanks (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (μ : HodgeTateWeightFamily l) (π : Cusp K (Fin n)) : Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  ra : π.IsRegularAlgebraic
  inf : InfMu ι μ π
  att : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r

structure DworkParameterChoices (N n u p f a : ℕ) : Prop where
  par : IsDworkParameterAnyRank N n u
  pN : ¬ p ∣ N
  sqf : Squarefree N
  cop : Nat.Coprime n N
  lg : ∀ e : ℕ, e.Prime → e ∣ N → PolarisedDeformation.PrimeOrderBound n < e
  ed : ∀ d : ℕ, d ∣ n → 1 < d → ∃ e : ℕ, e.Prime ∧ e ∣ N ∧ orderOf (u : ZMod e) = d ∧
    Odd (orderOf (p : ZMod e)) ∧ Nat.Coprime (orderOf (p : ZMod e)) n
  e0 : ∃ e : ℕ, e.Prime ∧ e ∣ N ∧ 1 < orderOf (u : ZMod e)
  f0 : 0 < f
  fo : f = orderOf (p : ZMod N)
  a0 : 0 < a
  af : a ∣ f
  div2 : 2 * n * Nat.totient n * a ∣ f
  pw : 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1
  neg : ∀ i j : ℕ, (p : ZMod N) ^ i * (u : ZMod N) ^ j ≠ -1
  triv : ∀ i j : ℕ, (p : ZMod N) ^ i = (u : ZMod N) ^ j → (p : ZMod N) ^ i = 1

structure ResidualModelDetPower (N n p q : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) : Prop where
  hom : IsHom (Gal L) ρb
  sm : Sm (Gal L) ρb
  fix : ∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal L) ρ₀ ∧ (∀ g ∈ Gal L, C.Fix q (ρ₀ g).val) ∧
    (∀ g ∈ Gal L, (ρb g).val = (χ g : kl p) • (ρ₀ g).val) ∧
    ∀ g ∈ Gal L, ∃ b : kl p, b ^ q = b ∧ b ^ n = (ρ₀ g).val.det
  irr : Irr (Gal L) ρb
  pol : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ Jm : GL (Fin n) (kl p), ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
    ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val
  sym : Even n → ∀ s ∈ Gal (kp L), s ∉ Gal L → PolarisedDeformation.GreenbergWilesCohomology.Conj s → ∀ Jm : GL (Fin n) (kl p),
    (∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
      ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val) →
    Jm.valᵀ = Jm.val
  auxiliarySquare : Even n → ∀ s ∈ Gal (kp L), s ∉ Gal L → PolarisedDeformation.GreenbergWilesCohomology.Conj s → ∀ Jm : GL (Fin n) (kl p),
    (∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
      ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val) →
    ∀ μ : (kl p)ˣ, C.Fix q ((μ : kl p) • Jm.val) → ∃ x : kl p, x ^ q = x ∧ x ^ 2 = ((μ : kl p) • Jm.val).det

structure DworkCurveStepHyp (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (ρb : Rep n (kl p)) (Y : Fld) : Prop where
  par : IsDworkParameterAnyRank N n u
  pl : p ≠ l
  pN : ¬ p ∣ N
  lN : ¬ l ∣ N
  pf : p ^ f ≡ 1 [MOD N]
  l1 : l ≡ 1 [MOD N]
  p2 : p ≠ 2
  np : n < p
  fd : Fd L
  k0 : K0 N n u ≤ L
  om : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)
  const_mem_plusField : c ∈ kp L
  c0 : c ≠ 0
  rho : ResidualModelDetPower N n p (p ^ f) L ρb
  atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1
  fY : FiniteDimensional ℚ Y
  gY : GalOver ⊥ Y
  lY : L ≤ Y

def DworkBigImageGoursat : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (N u p f a l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), DworkParameterChoices N n u p f a → ¬ l ∣ N → l ≡ 1 [MOD N] → C < p → (∀ e : ℕ, e.Prime → e ∣ N → C < e) →
  p ^ (f * n ^ 2) < l → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n p Fp.rhob → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l Fl.rhob → BigMonodromyGoursatFq Fp Fl (p ^ f)

def DworkCurveStep : Prop := ∀ (N n u p f a l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  DworkParameterChoices N n u p f a → DworkCurveStepHyp N n u p f l Fp Fl L c ρb Y → BigMonodromyGoursatFq Fp Fl (p ^ f) →
  DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n p Fp.rhob → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l Fl.rhob →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y

structure PrimeSwitchInput (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ) (L : Fld) [NumberField L] (c : Qb)
    (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p) : Prop where
  par : IsDworkParameterAnyRank N n u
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

def PrimeSwitchAllRanks : Prop := ∀ n : ℕ, 3 ≤ n → ∃ Cp : ℕ, ∀ N : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p),
  Cp < p → PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ →
  ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η' →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal (Lp ⊔ L : Fld)) →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), IsAutomorphicOfWeightAllRanks p n (Lp ⊔ L) ιp r μ π

def PrimeSwitchIrreducible : Prop := ∀ n : ℕ, 3 ≤ n → ∃ Cp : ℕ, ∀ N : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p),
  Cp < p → PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ →
  ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η' →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal (Lp ⊔ L : Fld)) →
  Irr (Gal ((Lp ⊔ L : Fld) ⊔ cyc N)) (TensorProductLifting.tw (red r) η) →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), IsAutomorphicOfWeightAllRanks p n (Lp ⊔ L) ιp r μ π

def AutomorphyDescentAllRanks : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  1 < n → Fd L → TR Lp → GalOver (kp L) Lp → RamSpl L Lp →
  IsRep (Gal L) r → Pol (kp L) L (eps l) (gen r) → Irr (Gal (Lp ⊔ L)) (gen r) → AutomorphyLifting.UnrAe L r →
  IsAutomorphicOfWeightAllRanks l n (Lp ⊔ L) ι r μ π' → ∃ π : Cusp L (Fin n), IsAutomorphicOfWeightAllRanks l n L ι r μ π

def AutomorphicTowerDescent : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K']
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (π' : Cusp K' (Fin n)),
  1 < n → Fd K → FieldTower₃ K K' → IsRep (Gal K) r → Pol (kp K) K (eps l) (gen r) → Irr (Gal K') (gen r) →
  AutomorphyLifting.UnrAe K r → IsAutomorphicOfWeightAllRanks l n K' ι r μ π' → ∃ π : Cusp K (Fin n), IsAutomorphicOfWeightAllRanks l n K ι r μ π ∧ IsWeakBaseChangeOf π π'

def AutomorphicCMFieldDescent : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (B₀ : Finset (AutomorphicTensorProduct.Pl F)),
  1 < n → IsRep (Gal F) r → Pol (kp F) F (eps l) (gen r) →
  (∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeightAllRanks l n Q.k ι r μ π) →
  ∃ π : Cusp F (Fin n), IsAutomorphicOfWeightAllRanks l n F ι r μ π

def DworkParameterChoice : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), 3 ≤ n → p ≠ 2 → n < p → C < p →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) → (Even n → SymPol F r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) → 4 * (n * n) < (Gal (cyc p)).relIndex (Gal F) →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (N f a u l e : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ N) (hl : ¬ l ∣ N) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld),
      FieldTower₃ Q.k L ∧ C < l ∧ Cl N < l ∧ p ^ (f * n ^ 2) < l ∧ DworkParameterChoices N n u p f a ∧
      (∀ e' : ℕ, e'.Prime → e' ∣ N → C < e') ∧
      DworkCurveStepHyp N n u p f l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchInput N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) (Cl N) L c (cj X r) ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → 4 * (n * n) < (Gal (cyc p)).relIndex (Gal K')) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Irr (Gal (K' ⊔ cyc N)) (red (cj X r))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r

def FontaineMazurAllReduction : Prop := DworkPicardLefschetz.DworkFamilyPicardLefschetzUnipotent → DworkBigImageGoursat → DworkCurveStep → PrimeSwitchIrreducible → AutomorphyDescentAllRanks → AutomorphicTowerDescent → AutomorphicCMFieldDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → DworkParameterChoice → FontaineMazurRankAtLeastThree

end DworkFamily.FontaineMazurAllRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X

theorem automorphicTowerDescent_of_DeT0_of_Up (det0 : AutomorphyLifting.E.TowerDescentEveryRank) (up : PolarisedDeformation.K.Up) : AutomorphicTowerDescent := by
  intro l n _ K K' _ _ ι r μ π' h1 fd tw rep pol irr ae a
  obtain ⟨π, c, ra, bc, att, -⟩ := det0 l n K K' ι π' r h1 fd tw a.conjSelfDual₂ a.ra rep ae pol irr a.att
  refine ⟨π, ⟨c, ra, ?_, att⟩, bc⟩
  intro j
  have h := (up n K K' π π' fd tw c.1 a.conjSelfDual₂.1 bc).2.2.1 (ι.toRingHom.comp j)
  rw [← h]
  exact a.inf j
end DworkFamily.FontaineMazurAllRanks

end
end
