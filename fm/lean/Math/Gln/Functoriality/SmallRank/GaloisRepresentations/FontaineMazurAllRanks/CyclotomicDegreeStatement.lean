import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddRank
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily

def FontaineMazurOddRankSqDegree : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r

def FontaineMazurAllRankSqDegree : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (Even n → SymPol F r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) → IsRegularHodgeTate n μ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r
end DworkFamily

namespace DworkFamily.CyclotomicDegreeBound
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.X DworkFamily.FontaineMazurAllRanks

def PrimeSwitchWithHypSqDegree (X : ∀ (N n p : ℕ) [Fact p.Prime], Fld → Rep n (Ol p) → (G → (kl p)ˣ) → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ Cp : ℕ, ∀ N : ℕ, ∃ C : ℕ, ∀ (u p l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
  (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) [NumberField L] (c : Qb)
  (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb)
  (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e : ℕ) (μ : HodgeTateWeightFamily p),
  Cp < p → PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ →
  ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η' →
  BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η' →
  n * n < (Gal (cyc p)).relIndex (Gal (Lp ⊔ L : Fld)) → X N n p (Lp ⊔ L) r η →
  ∃ (_ : NumberField (Lp ⊔ L : Fld)) (π : Cusp (Lp ⊔ L : Fld) (Fin n)), IsAutomorphicOfWeightAllRanks p n (Lp ⊔ L) ιp r μ π

def PrimeSwitchIrreducibleSqDegree : Prop := PrimeSwitchWithHypSqDegree IrreducibleTwistOverCyclotomic

def DworkParameterChoiceSqDegree : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), 3 ≤ n → p ≠ 2 → n < p → C < p →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) → (Even n → SymPol F r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) → n * n < (Gal (cyc p)).relIndex (Gal F) →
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
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → n * n < (Gal (cyc p)).relIndex (Gal K')) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Irr (Gal (K' ⊔ cyc N)) (red (cj X r))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r

end DworkFamily.CyclotomicDegreeBound
