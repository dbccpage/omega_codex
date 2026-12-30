import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.Q

def FontaineMazurRegularCaseTwo : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (a : ℕ), C < p → 0 < a →
  n * n < (Gal (cyc p)).relIndex (Gal F) →
  p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  IsRegularHodgeTate n μ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r μ) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfMu ι μ π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r

def InitialReductionRegularCaseTwo : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (a : ℕ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), n.Prime → n ≠ 2 → p ≠ 2 → p ≠ n → n < p → C < p →
  0 < a → p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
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
      PolarisedDeformation.CM (PolarisedDeformation.kp L) L ∧
      ResHc (e * e3) n u p f a l (Fm p (jOf ιp φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) L c
        (red (TensorProductLifting.tw (cj X r) ψp)) Y ∧
      PrimeSwitchDataRegular (e * e3) n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) (Cl (e * e3)) L c (cj X r)
        ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → n * n < (Gal (cyc p)).relIndex (Gal K')) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r


def FontaineMazurCaseTwoAssembly : Prop := DworkFamilyAndJacobiCharsExist → BigMonodromyGoursatFormFq → GoursatStructureCongruent → GeometricDetClassTrivial → ResidualRealisationCongruent → SWw → DescCW → AutomorphyTowerDescentRegular → AutomorphyBiquadraticDescentRegular → QuadraticStepKeepsDisjoint → BigImageTwistStable → ResidueCardCongruentOne →
  RationalRepDetClassTrivial → FamilyDetClassTrivial → InitialReductionRegularCaseTwo → FontaineMazurRegularCaseTwo
def FontaineMazurRegularOfCases : Prop := FontaineMazurRegularFirstCase → FontaineMazurRegularCaseTwo → ResidualTraceFiniteField → DworkFamily.FontaineMazurRegularWeights₂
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

theorem fontaineMazurRegularOfCases_holds : FontaineMazurRegularOfCases := by
  intro h1 h2 hfin n hn hn2
  obtain ⟨C1, hC1⟩ := h1 n hn hn2
  obtain ⟨C2, hC2⟩ := h2 n hn hn2
  refine ⟨max C1 C2, ?_⟩
  intro p _ F _ _ ι r μ hC hdeg hrep polarization_condition hun hreg hcr norms_le_uniformBound
  obtain ⟨a, ha, htr⟩ := hfin n p F r (inferInstance) hrep
  by_cases hm : p ^ a ≡ 1 [MOD n]
  · exact hC2 p F ι r μ a (lt_of_le_of_lt (le_max_right _ _) hC) ha hdeg hm htr hrep polarization_condition hun hreg hcr norms_le_uniformBound
  · exact hC1 p F ι r μ a (lt_of_le_of_lt (le_max_left _ _) hC) ha hdeg hm htr hrep polarization_condition hun hreg hcr norms_le_uniformBound
end DworkFamily.X

end
end
