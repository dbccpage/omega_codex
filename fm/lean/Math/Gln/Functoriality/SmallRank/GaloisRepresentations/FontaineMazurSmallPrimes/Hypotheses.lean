import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddRank
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ResidualHypothesis

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks

structure DworkCurveStepHypSmallPrime (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (ρb : Rep n (kl p)) (Y : Fld) : Prop where
  par : IsDworkParameterAnyRank N n u
  pl : p ≠ l
  pN : ¬ p ∣ N
  lN : ¬ l ∣ N
  pf : p ^ f ≡ 1 [MOD N]
  l1 : l ≡ 1 [MOD N]
  p2 : p ≠ 2
  np : ¬ p ∣ n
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

def DworkCurveStepOddSmallPrime : Prop := ∀ (N n u p f a l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld),
  Odd n → DworkParameterChoices N n u p f a → DworkCurveStepHypSmallPrime N n u p f l Fp Fl L c ρb Y → BigMonodromyGoursatFq Fp Fl (p ^ f) →
  DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n p Fp.rhob → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l Fl.rhob →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y

def DworkBigImageGoursatNonDvd : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ C : ℕ, ∀ (N u p f a l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), DworkParameterChoices N n u p f a → ¬ l ∣ N → l ≡ 1 [MOD N] → ¬ p ∣ 2 * n → ¬ (p - 1) ∣ (n - 1) →
  (∀ e : ℕ, e.Prime → e ∣ N → C < e) →
  p ^ (f * n ^ 2) < l → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n p Fp.rhob → DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l Fl.rhob → BigMonodromyGoursatFq Fp Fl (p ^ f)

def PrimeSwitchSmallPrime : Prop := ∀ n : ℕ, 3 ≤ n → ∀ N : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p),
  ¬ p ∣ 2 * n → AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L r → PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ →
  ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η' →
  Irr (Gal ((Lp ⊔ L : Fld) ⊔ cyc N)) (TensorProductLifting.tw (red r) η) →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), IsAutomorphicOfWeightAllRanks p n (Lp ⊔ L) ιp r μ π

def AuxiliaryRepresentationSmallPrime : Prop := ∀ (N n p f a : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (L : Fld)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ), 3 ≤ n → n < N → p ≠ 2 → ¬ p ∣ n → 0 < a → a ∣ f →
  2 * n * n.totient * a ∣ f → 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1 →
  F ≤ L → Fd L → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) → (Even n → SymPol F r) →
  (∀ g ∈ Gal F, C.Fix (p ^ a) (red r g).val) → IsRep (Gal L) (c1 ψp) →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
    eps p g ^ (N - n - 1) * (((ψp g : Ol p) : Ql p) * ((ψp (s * g * s⁻¹) : Ol p) : Ql p)) = 1) →
  ResidualRepHypothesesFq N n p (p ^ f) L (red (TensorProductLifting.tw r ψp)) → ResidualModelDetPower N n p (p ^ f) L (red (TensorProductLifting.tw r ψp))

def InitialReductionSmallPrime : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), 3 ≤ n → p ≠ 2 → ¬ p ∣ n →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) → (Even n → SymPol F r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (N f a u l e : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ N) (hl : ¬ l ∣ N) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld),
      FieldTower₃ Q.k L ∧ C < l ∧ Cl N < l ∧ p ^ (f * n ^ 2) < l ∧ DworkParameterChoices N n u p f a ∧
      (∀ e' : ℕ, e'.Prime → e' ∣ N → C < e') ∧
      DworkCurveStepHypSmallPrime N n u p f l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchInput N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) (Cl N) L c (cj X r) ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Irr (Gal (K' ⊔ cyc N)) (red (cj X r))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r

def FontaineMazurOddNonDvdAssembly : Prop := DworkPicardLefschetz.FamilyUnipotentOdd → DworkBigImageGoursatNonDvd → DworkCurveStepOddSmallPrime → PrimeSwitchSmallPrime → AutomorphyDescentAllRanks → AutomorphicTowerDescent → AutomorphicCMFieldDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → InitialReductionSmallPrime →
  FontaineMazurOddNonDvd

end DworkFamily.FontaineMazurCoprimeCase
