import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.CompatibleSystemStatement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.CompatibleSystemFrobeniusLemmas
open PolarisedDeformation DworkFamily DworkFamily.F

theorem frobH_unique {n l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {F : Fld} [NumberField F] {P : Ideal Zb}
    (hP : P.IsMaximal) {R : Rep n (Ol l)} {A A' : ℂ[X]} (h : UnramifiedWithFrobeniusCharpoly ι F P R A) (h' : UnramifiedWithFrobeniusCharpoly ι F P R A') :
    A = A' := by
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  exact (h.2 φ hφ).symm.trans (h'.2 φ hφ)

theorem off_left {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P :=
  fun q hq => h q (Finset.mem_union_left _ hq)
theorem off_right {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B' P :=
  fun q hq => h q (Finset.mem_union_right _ hq)
theorem off_single {q : ℕ} (hq : q.Prime) {P : Ideal Zb} (h : Off {q} P) : (q : Zb) ∉ P :=
  h q (Finset.mem_singleton_self q) hq
end DworkFamily.X.CompatibleSystemFrobeniusLemmas

namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F CompatibleSystemFrobeniusLemmas

theorem fontaineMazurCompatibleSystem_of_oddResidueDegree (fm : DworkFamily.X.FontaineMazurOddResidueDegree) : DworkFamily.X.FontaineMazurSystemOddPrimeRank := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := fm n hn hn2
  refine ⟨C, ?_⟩
  intro F _ _ φ₀ r H B p _ ιp μ a hrep hcomp hCp ha hcop hmod hidx htr polarization_condition hreg hcr norms_le_uniformBound
  have hpp : p.Prime := Fact.out
  have hunr : ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → Unram F P (r p ιp) :=
    ⟨B ∪ {p}, fun P hP hoff =>
      (hcomp p ιp P hP (off_left hoff) (off_single hpp (off_right hoff))).1⟩
  obtain ⟨π, hcsd, hRA, hinf, hatt⟩ :=
    hC p F ιp (r p ιp) μ a hCp ha hcop hidx hmod htr (hrep p ιp) polarization_condition hunr hreg hcr norms_le_uniformBound
  refine ⟨π, hcsd, hRA, hinf, ?_⟩
  intro l _ ι
  have hlp : l.Prime := Fact.out
  obtain ⟨-, Bπ, hBπ⟩ := hatt
  refine ⟨hrep l ι, (B ∪ Bπ) ∪ ({p} ∪ {l}), fun P hP hoff => ?_⟩
  have h1 := off_left hoff
  have h2 := off_right hoff
  have hB := off_left h1
  have hpi := off_right h1
  have hpP := off_single hpp (off_left h2)
  have hlP := off_single hlp (off_right h2)
  obtain ⟨hsph, hfr⟩ := hBπ P hP hpi
  have heq : hp π (hf n) P hP = (H P).map φ₀ := frobH_unique hP hfr (hcomp p ιp P hP hB hpP)
  refine ⟨hsph, ?_⟩
  rw [heq]
  exact hcomp l ι P hP hB hlP
end DworkFamily.X

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.Q

def FontaineMazurRegularFirstCase : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (a : ℕ), C < p → 0 < a →
  n * n < (Gal (cyc p)).relIndex (Gal F) →
  ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r


def InitialReductionRegularCaseOne : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (a : ℕ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), n.Prime → n ≠ 2 → p ≠ 2 → p ≠ n → n < p → C < p →
  0 < a → ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) → n * n < (Gal (cyc p)).relIndex (Gal F) →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (e e3 f u l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : Par (e * e3) n u) (hp : ¬ p ∣ e * e3) (hl : ¬ l ∣ e * e3) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld),
      FieldTower₃ Q.k L ∧ C < l ∧ Cl (e * e3) < l ∧ p ^ (f * n ^ 2) < l ∧ 0 < f ∧ f = orderOf (p : ZMod (e * e3)) ∧
      e.Prime ∧ e3.Prime ∧ PolarisedDeformation.PrimeOrderBound n < e ∧ orderOf (u : ZMod e) = n ∧ ¬ n ∣ e * e3 ∧
      (∀ i j : ℕ, (p : ZMod e) ^ i * (u : ZMod e) ^ j ≠ -1) ∧
      (∀ i j : ℕ, (p : ZMod e) ^ i = (u : ZMod e) ^ j → (p : ZMod e) ^ i = 1) ∧
      (∀ i j : ℕ, (p : ZMod (e * e3)) ^ i = (u : ZMod (e * e3)) ^ j → (p : ZMod (e * e3)) ^ i = 1) ∧
      ResHg (e * e3) n u p f l (Fm p (jOf ιp φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchDataRegular (e * e3) n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) (Cl (e * e3)) L c (cj X r)
        ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → n * n < (Gal (cyc p)).relIndex (Gal K')) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r


def FontaineMazurCaseOneAssembly : Prop := DworkFamilyAndJacobiCharsExist → BigMonodromyGoursatFormFq → GoursatOfBigMonodromyFq → ResidualMatchAnyImage → SWw → DescCW → AutomorphyTowerDescentRegular → AutomorphyBiquadraticDescentRegular → QuadraticStepKeepsDisjoint → BigImageTwistStable → ResidueCardCongruentOne → InitialReductionRegularCaseOne → FontaineMazurRegularFirstCase
end DworkFamily.X
end
end
