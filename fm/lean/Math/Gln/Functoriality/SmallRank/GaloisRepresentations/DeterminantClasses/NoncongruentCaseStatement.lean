import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F

def ResidueCardCongruentOne : Prop := ∀ (N n u p f' : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (Xp : GL (Fin n) (kl p)), Par N n u → ¬ p ∣ N → ¬ n ∣ N → 0 < f' →
  (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
  (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * F.rhob g * Xp⁻¹))) →
  p ^ f' ≡ 1 [MOD N]

def ModulusChoiceIncongruent : Prop := ∀ n p a B : ℕ, n.Prime → n ≠ 2 → p.Prime → p ≠ n → p ≠ 2 → 0 < a → ¬ p ^ a ≡ 1 [MOD n] →
  ∃ e e3 u : ℕ, e.Prime ∧ e3.Prime ∧ B < e ∧ B < e3 ∧ e ≠ e3 ∧ e ≠ p ∧ e3 ≠ p ∧ Par (e * e3) n u ∧
    orderOf (u : ZMod e) = n ∧ ¬ n ∣ e * e3 ∧
    (∀ i j : ℕ, (p : ZMod e) ^ i * (u : ZMod e) ^ j ≠ -1) ∧
    (∀ i j : ℕ, (p : ZMod e) ^ i = (u : ZMod e) ^ j → (p : ZMod e) ^ i = 1) ∧
    (∀ i j : ℕ, (p : ZMod (e * e3)) ^ i = (u : ZMod (e * e3)) ^ j → (p : ZMod (e * e3)) ^ i = 1) ∧
    a ∣ orderOf (p : ZMod (e * e3)) ∧ ¬ p ^ orderOf (p : ZMod (e * e3)) ≡ 1 [MOD n]

def FontaineMazurIncongruentCase : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (a : ℕ), C < p → 0 < a →
  ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.W0 π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r

def InitialDataIncongruent : Prop := ∀ (n p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ιp : Ql p ≃+* ℂ)
  (r : Rep n (Ol p)) (a : ℕ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ) (Cl : ℕ → ℕ) (φ₀ : Qb →+* ℂ), n.Prime → n ≠ 2 → p ≠ 2 → p ≠ n → n < p → C < p →
  0 < a → ¬ p ^ a ≡ 1 [MOD n] → (∀ g ∈ Gal F, (red r g).val.trace ^ (p ^ a) = (red r g).val.trace) →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) →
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
      PrimeSwitchHypotheses (e * e3) n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) (Cl (e * e3)) L c (cj X r)
        ψp ψl D₀ e ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red (cj X r)) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      UnramifiedAtNonsplitPlaces Q.k p r

def FontaineMazurIncongruentReduction : Prop := DworkFamilyAndJacobiCharsExist → BigMonodromyGoursatFormFq → GoursatOfBigMonodromyFq → ResidualMatchAnyImage → SWc → GaloisAutomorphicDescent → DescTC → BiquadraticCMDescent → QuadraticStepKeepsDisjoint → BigImageTwistStable → ResidueCardCongruentOne → InitialDataIncongruent → FontaineMazurIncongruentCase
end DworkFamily.Q
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily

def ConjActsByNegSquarefree : Prop := ∀ (L : Fld) (N n u : ℕ), Fd L → Par N n u → Squarefree N → K0 N n u ≤ L →
  ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)

def CyclotomicTowerSquarefree : Prop := ∀ (k : Fld) (N n u : ℕ), Fd k → Par N n u → Squarefree N →
  (∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∈ P → Spl k P) → FieldTower₃ k (k ⊔ K0 N n u)

def PsiExS : Prop := ∀ (N n u : ℕ) (φ₀ : Qb →+* ℂ) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (L : Fld) [NumberField L] (c : Qb) (D : Set (Ideal Zb)) (hpar : Par N n u),
  Squarefree N → n ∣ N - 1 → Fd L → K0 N n u ≤ L → c ∈ kp L → c ≠ 0 → (∀ P ∈ D, P.IsMaximal ∧ Spl L P) →
  (∀ P ∈ D, (N : Zb) ∉ P) → (∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P) →
  ∃ (ψ : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → G → (Ol l)ˣ) (B : Finset ℕ),
    ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), ¬ l ∣ N → IsRep (Gal L) (c1 (ψ l ι)) ∧
      (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
        eps l g ^ (N - n - 1) * (((ψ l ι g : Ol l) : Ql l) * ((ψ l ι (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      (∀ P ∈ D, (l : Zb) ∉ P → Unram L P (c1 (ψ l ι))) ∧
      (∀ (l' : ℕ) [Fact l'.Prime] (ι' : Ql l' ≃+* ℂ), ¬ l' ∣ N → ∃ B' : Finset ℕ, ∀ P : Ideal Zb,
        P.IsMaximal → Off B' P → (l : Zb) ∉ P → (l' : Zb) ∉ P → Unram L P (c1 (ψ l ι)) ∧ ∀ φ, IsFrob L P φ →
          ι ((ψ l ι φ⁻¹ : Ol l) : Ql l) = ι' ((ψ l' ι' φ⁻¹ : Ol l') : Ql l')) ∧
      (l ∉ B → (hl : ¬ l ∣ N) → l ≡ 1 [MOD N] →
        (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L ∧ UnitAt P c) →
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l L P (c1 (ψ l ι)) ∧
          PadicHodge.D.dR n l L P (TensorProductLifting.tw ((Fm l (jOf ι φ₀) N u hpar hl).R c 0) fun g => (ψ l ι g)⁻¹) (eta l n))

def BigImageInducedPrimeDivisor : Prop := ∀ (N n u l e : ℕ) [Fact l.Prime] (jl : Qb →+* Ql l) (ιl : Ql l ≃+* ℂ) (Jl : Jac l jl)
  (Fl : Fam N n u l jl Jl) (K : Fld) [NumberField K] (c : Qb) (χ : G → (Ol l)ˣ) (D : Set (Ideal Zb)),
  Par N n u → e.Prime → e ∣ N → l ≡ 1 [MOD N] → 2 * n + 1 < l → Fd K → K0 N n u ≤ K → c ∈ kp K → c ≠ 0 →
  IsSplitPlaceSetAwayFromEll l K D → D.Nonempty → (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) χ) e) → IsRep (Gal K) (c1 χ) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) →
  Big K (red (TensorProductLifting.tw (Fl.R c 0) χ))

def NormMemPowersSquarefree : Prop := ∀ (K : Fld) (N n u : ℕ) (P : Ideal Zb), FiniteDimensional ℚ K → Par N n u → Squarefree N →
  K0 N n u ≤ K → P.IsMaximal → (N : Zb) ∉ P → MemPowersMod N n u (GaloisComparison.qq K P : ZMod N)
end DworkFamily.Q
end
end
