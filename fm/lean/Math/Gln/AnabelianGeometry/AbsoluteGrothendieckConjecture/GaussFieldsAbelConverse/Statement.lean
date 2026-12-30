import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.LogDerivativeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.TorsorsToCurve.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.TorsorsToCurve AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

def GaussFieldStable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC), isStableGaussField S

def GenOver {CC : Type} [NormedField CC] (K L : Subfield CC) (x : CC) (F : Polynomial CC) : Prop :=
  F.Monic ∧ (∀ n, F.coeff n ∈ K ∧ ‖F.coeff n‖ ≤ 1) ∧ F.eval x = 0 ∧
    (∀ q : Polynomial CC, q ≠ 0 → (∀ n, q.coeff n ∈ K) → q.eval x = 0 →
      F.natDegree ≤ q.natDegree) ∧
    L = Subfield.closure ((K : Set CC) ∪ {x})

def IntegralGeneratorDifferentBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (C L0 : Subfield CC) (x0 : CC),
    ‖(p : CC)‖ = (p : ℝ)⁻¹ → IsAlgClosed C → C ≤ L0 → IsClosed (L0 : Set CC) →
    closure {s : CC | isAlgebraicOverSubfield L0 s} = Set.univ → isAlgebraicOverSubfield L0 x0 →
    ∃ (x : CC) (F : Polynomial CC), GenOver L0 (Subfield.closure ((L0 : Set CC) ∪ {x0})) x F ∧
      (p : ℝ) ^ (-(3 * ((F.natDegree : ℝ) - 1))) ≤ ‖F.derivative.eval x‖

def HyConstantsDependOnDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), ∃ c : ℝ,
    ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
      [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC), S.F.natDegree = N →
      HyodoCocycleSplittingAt.{0, 0} S c ∧ HyodoKummerIndependenceAt S c ∧ HyodoKummerCupIndependenceAt S c

section Defs

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

def Hom (K : Subfield CC) (P : isometricAutFixing K → ℤ_[p]) : Prop :=
  (∀ σ τ : isometricAutFixing K, P (σ * τ) = P σ + P τ) ∧
    ∀ k : ℕ, factorsThroughFiniteQuotient K (fun σ => PadicInt.toZModPow k (P σ))

def Approx (S : gaussFieldSetting p CC) (ε : ℕ → CC) (P : isometricAutFixing S.FF → ℤ_[p]) (f : ℕ → CC) : Prop :=
  ∃ (rf : ℕ → ℕ → CC) (κf : ℕ → isometricAutFixing S.FF → ℤ_[p]), ∀ k : ℕ,
    f k ∈ S.FF ∧ f k ≠ 0 ∧ isCompatiblePowRoots p (f k) (rf k) ∧ isKummerMap S.FF ε (rf k) (κf k) ∧
      ∀ σ, PadicInt.toZModPow k (P σ) = PadicInt.toZModPow k (κf k σ)

def IsEta (S : gaussFieldSetting p CC) (ε : ℕ → CC) (D : Fin S.g → CC → CC)
    (P : isometricAutFixing S.FF → ℤ_[p]) (la : Fin S.g → CC) : Prop :=
  ∃ f : ℕ → CC, Approx S ε P f ∧ ∀ j, Tendsto (fun k => D j (f k) / f k) atTop (𝓝 (la j))

def eta (S : gaussFieldSetting p CC) (ε : ℕ → CC) (D : Fin S.g → CC → CC)
    (P : isometricAutFixing S.FF → ℤ_[p]) : Fin S.g → CC :=
  Classical.epsilon (IsEta S ε D P)

def zc (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

def fixSet (U : Subgroup (padicInertiaSubgroup p)) : Set ℂ_[p] := {z | ∀ u ∈ U, u • z = z}

structure GaussFieldArithmeticForm (S : gaussFieldSetting p CC) where
  io : ℂ_[p] →+* CC
  io_norm : ∀ z, ‖io z‖ = ‖z‖
  memIffMemRangeEmbedding : ∀ c : CC, c ∈ S.C' ↔ ∃ z, io z = c
  U : Subgroup (padicInertiaSubgroup p)
  U_open : IsOpen (U : Set (padicInertiaSubgroup p))
  H0 : Subfield CC
  H0_eq : (H0 : Set CC) = closure (Subfield.closure (io '' fixSet U ∪ Set.range S.y) : Set CC)
  x_alg : isAlgebraicOverSubfield H0 S.x
  H : Subfield CC
  H_eq : H = Subfield.closure ((H0 : Set CC) ∪ {S.x})
  H_le : H ≤ S.FF

variable {S : gaussFieldSetting p CC}

def inc (A : GaussFieldArithmeticForm S) (τ : isometricAutFixing S.FF) : isometricAutFixing A.H :=
  ⟨τ.1, τ.2.1, fun a ha => τ.2.2 a (A.H_le ha)⟩

def IsRes (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) : Prop :=
  ∀ (σ : isometricAutFixing A.H) (z : ℂ_[p]), σ.1 (A.io z) = A.io ((res σ : padicInertiaSubgroup p) • z)

def Inert (σ : RingAut CC) : Prop := ∀ w : CC, ‖w‖ ≤ 1 → ‖σ w - w‖ < 1

def Coords (A : GaussFieldArithmeticForm S) {I : Type} (b : I → CC) (co : I → CC → CC) (M : ℝ) : Prop :=
  (∀ i, b i ∈ A.H ∧ ‖b i‖ ≤ M) ∧
  (∀ f ∈ S.FF, (∀ i, co i f ∈ S.C' ∧ ‖co i f‖ ≤ M * ‖f‖) ∧ HasSum (fun i => co i f * b i) f ∧
    Tendsto (fun i => ‖co i f‖) cofinite (𝓝 0)) ∧
  ∀ (f : CC) (la : I → CC), (∀ i, la i ∈ S.C') → HasSum (fun i => la i * b i) f →
    ∀ i, la i = co i f

abbrev Rep (U : Subgroup (padicInertiaSubgroup p)) (h : ℕ) : Type :=
  U →* ((Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p]))

def LinearFormHasWeight {U : Subgroup (padicInertiaSubgroup p)} {h : ℕ} (ρ : Rep U h) (m : ℤ) (w : Fin h → ℂ_[p]) : Prop :=
  ∀ (u : U) (a : Fin h → ℤ_[p]), ∑ i, zc p (ρ u a i) * w i =
    zc p ((inertiaCyclotomicChar p (u : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]) *
      (u : padicInertiaSubgroup p) • ∑ i, zc p (a i) * w i

def Clean {U : Subgroup (padicInertiaSubgroup p)} {h : ℕ} (ρ : Rep U h) : Prop :=
  ∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) → ∀ a : Fin h → ℤ_[p],
    (∀ u : U, (u : padicInertiaSubgroup p) ∈ V → ρ u a = a) → a = 0

def Coc (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) {h : ℕ} (ρ : Rep A.U h)
    (P : isometricAutFixing A.H → Fin h → ℤ_[p]) : Prop :=
  (∀ σ τ : isometricAutFixing A.H, P (σ * τ) = P σ + ρ (res σ) (P τ)) ∧
    ∀ (i : Fin h) (k : ℕ), factorsThroughFiniteQuotient A.H (fun σ => PadicInt.toZModPow k (P σ i))

def geometricComponent (A : GaussFieldArithmeticForm S) {h : ℕ} (P : isometricAutFixing A.H → Fin h → ℤ_[p]) (i : Fin h) :
    isometricAutFixing S.FF → ℤ_[p] := fun τ => P (inc A τ) i

def weightedEtaCoeff (A : GaussFieldArithmeticForm S) (ε : ℕ → CC) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : isometricAutFixing A.H → Fin h → ℤ_[p]) (w : Fin h → ℂ_[p]) (k : Fin S.g) : CC :=
  ∑ i, A.io (w i) * eta S ε D (geometricComponent A P i) k

def EulerHyp (A : GaussFieldArithmeticForm S) {h : ℕ} (P : isometricAutFixing A.H → Fin h → ℤ_[p])
    (w : Fin S.g → Fin h → ℂ_[p]) : Prop :=
  ∃ x' : CC, ∀ τ : isometricAutFixing S.FF,
    ∑ i, (∑ a, S.y a * A.io (w a i)) * S.zp (geometricComponent A P i τ) = τ.1 x' - x'

def WedgeHyp (A : GaussFieldArithmeticForm S) {h : ℕ} (ρ : Rep A.U h) (P : isometricAutFixing A.H → Fin h → ℤ_[p]) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧
    ((∀ ψ : Fin h → Fin h → ℤ_[p], cupIsCoboundaryModPow S (geometricComponent A P) m ψ) ∨
      ∃ ω : Fin h → Fin h → ℤ_[p], ω ≠ 0 ∧ (∀ i l, ω i l = -ω l i) ∧
        (∀ (u : A.U) (i l : Fin h), ∑ i', ∑ l',
          ρ u (Pi.single i' 1) i * ρ u (Pi.single l' 1) l * ω i' l' =
            ((inertiaCyclotomicChar p (u : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * ω i l) ∧
        ∀ ψ : Fin h → Fin h → ℤ_[p], ∑ i, ∑ l, (if l < i then ψ i l * ω i l else 0) = 0 →
          cupIsCoboundaryModPow S (geometricComponent A P) m ψ)

def IsFixedFieldOf (U : Subgroup (padicInertiaSubgroup p)) {K : Type} [NormedField K] (iK : K →+* ℂ_[p]) : Prop :=
  (∀ c : K, ‖iK c‖ = ‖c‖) ∧ ∀ z : ℂ_[p], z ∈ fixSet U ↔ ∃ c : K, iK c = z

def IsFrame {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] (iK : K →+* ℂ_[p])
    (d : ℕ) {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH) (A : GaussFieldArithmeticForm S) (hg : S.g = d + 1)
    (D : Fin S.g → CC → CC) (j : HH →+* CC) : Prop :=
  isLogDerivations S D ∧ (∀ f : GaussCompletion K d, ‖j (algebraMap (GaussCompletion K d) HH f)‖ = ‖f‖) ∧
  (∀ c : K, j (extensionConstHom K d HH c) = A.io (iK c)) ∧
  (∀ a, j (extensionVar K d HH a) = S.y (Fin.cast hg.symm a)) ∧
  (∀ z : CC, z ∈ A.H ↔ ∃ a : HH, j a = z) ∧
  ∀ (k : Fin (d + 1)) (a : HH),
    j (D' k a) = (S.y (Fin.cast hg.symm k))⁻¹ * D (Fin.cast hg.symm k) (j a)

end Defs

def KummerStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (P : isometricAutFixing S.FF → ℤ_[p]), isCompatibleRootsOfUnity p ε → Hom S.FF P →
    ∃ f : ℕ → CC, Approx S ε P f

def EtaFormProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC), isKummerData S ε r κ → isLogDerivations S D →
    (∀ P : isometricAutFixing S.FF → ℤ_[p], Hom S.FF P →
      IsEta S ε D P (eta S ε D P) ∧
      (∀ f : ℕ → CC, Approx S ε P f →
        ∀ j, Tendsto (fun k => D j (f k) / f k) atTop (𝓝 (eta S ε D P j))) ∧
      (∀ j, eta S ε D P j ∈ S.FF) ∧
      (∃ u : CC, ∀ σ : isometricAutFixing S.FF,
        S.zp (P σ) - ∑ j, eta S ε D P j * S.zp (κ j σ) = σ.1 u - u) ∧
      (∀ j l, D l (eta S ε D P j) = D j (eta S ε D P l)) ∧
      (∀ k : ℕ, (∀ σ, PadicInt.toZModPow k (P σ) = 0) →
        ∀ j, ‖eta S ε D P j‖ ≤ (p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1) - k))) ∧
    (∀ (P Q : isometricAutFixing S.FF → ℤ_[p]) (a b : ℤ_[p]), Hom S.FF P → Hom S.FF Q →
      Hom S.FF (fun σ => a * P σ + b * Q σ) ∧
      ∀ j, eta S ε D (fun σ => a * P σ + b * Q σ) j =
        S.zp a * eta S ε D P j + S.zp b * eta S ε D Q j) ∧
    (∀ (f : CC) (rf : ℕ → CC) (κf : isometricAutFixing S.FF → ℤ_[p]), f ∈ S.FF → f ≠ 0 →
      isCompatiblePowRoots p f rf → isKummerMap S.FF ε rf κf →
      Hom S.FF κf ∧ ∀ j, eta S ε D κf j = D j f / f) ∧
    ∀ (a : ℤ_[p]ˣ) (P : isometricAutFixing S.FF → ℤ_[p]), Hom S.FF P → ∀ j,
      eta S (fun n => ε n ^ (PadicInt.toZModPow n (a : ℤ_[p])).val) D P j =
        S.zp a * eta S ε D P j

def NaturalityStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (CC' : Type) [NontriviallyNormedField CC']
    [IsUltrametricDist CC'] [CompleteSpace CC'] [CharZero CC'] [IsAlgClosed CC']
    (S : gaussFieldSetting p CC) (S' : gaussFieldSetting p CC') (φ : CC →+* CC'),
    (∀ a, ‖φ a‖ = ‖a‖) → (∀ c ∈ S.C', φ c ∈ S'.C') → (∀ a ∈ S.FF, φ a ∈ S'.FF) →
    (∃ π : isometricAutFixing S'.FF → isometricAutFixing S.FF, ∀ σ a, φ ((π σ).1 a) = σ.1 (φ a)) ∧
    ∀ π : isometricAutFixing S'.FF → isometricAutFixing S.FF, (∀ σ a, φ ((π σ).1 a) = σ.1 (φ a)) →
    ∀ (ε : ℕ → CC) (D : Fin S.g → CC → CC) (D' : Fin S'.g → CC' → CC')
      (P : isometricAutFixing S.FF → ℤ_[p]), isCompatibleRootsOfUnity p ε → isLogDerivations S D → isLogDerivations S' D' → Hom S.FF P →
      Hom S'.FF (fun σ => P (π σ)) ∧
      ∀ l, eta S' (fun n => φ (ε n)) D' (fun σ => P (π σ)) l =
        ∑ j, φ (eta S ε D P j) * (D' l (φ (S.y j)) / φ (S.y j))

def HiggsFieldZeroKillsInertia : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (D : Fin S.g → CC → CC) (P : isometricAutFixing S.FF → ℤ_[p]),
    isCompatibleRootsOfUnity p ε → isLogDerivations S D → Hom S.FF P → (∀ j, eta S ε D P j = 0) →
    ∀ γ : isometricAutFixing S.FF, Inert γ.1 → P γ = 0

def RestrictionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S),
    (∃ res : isometricAutFixing A.H →* A.U, IsRes A res) ∧ (∀ a : ℤ_[p], S.zp a = A.io (zc p a)) ∧
    IsClosed (A.H : Set CC) ∧ closure {s : CC | isAlgebraicOverSubfield A.H s} = Set.univ ∧
    ∀ res : isometricAutFixing A.H →* A.U, IsRes A res →
      (∀ σ : isometricAutFixing A.H, ∀ a ∈ S.FF, σ.1 a ∈ S.FF) ∧
      (∀ σ : isometricAutFixing A.H, res σ = 1 ↔ ∀ a ∈ S.FF, σ.1 a = a) ∧
      IsOpen (Set.range fun σ : isometricAutFixing A.H => (res σ : padicInertiaSubgroup p)) ∧
      ((∀ z : ℂ_[p], A.io z ∈ A.H → z ∈ fixSet A.U) → Function.Surjective res) ∧
      (∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) → ∃ T : Finset CC,
        finsetAlgebraicOver A.H T ∧ ∀ σ : isometricAutFixing A.H, (∀ s ∈ T, σ.1 s = s) → (res σ : padicInertiaSubgroup p) ∈ V) ∧
      ∃ W : Subgroup A.U, W.FiniteIndex ∧ ∀ u ∈ W, ∃ σ : isometricAutFixing A.H, Inert σ.1 ∧ res σ = u

def CompletedExtensionIsCZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S),
    ∃ (I : Type) (b : I → CC) (co : I → CC → CC) (M : ℝ), Coords A b co M

def AxFixedFieldsTwistedInvariants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U), 3 ≤ p → IsRes A res →
    (∀ c : CC, (∀ τ : isometricAutFixing S.FF, τ.1 c = c) → c ∈ S.FF) ∧
    (∀ c : CC, (∀ σ : isometricAutFixing A.H, σ.1 c = c) → c ∈ A.H) ∧
    ∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) →
      (∀ (m : ℤ) (c : CC), m ≠ 0 → (∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V →
        S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]) * σ.1 c = c) → c = 0) ∧
      ∀ (l : padicInertiaSubgroup p → ℤ_[p]) (c : CC), ContinuousOn l V →
        (∀ u ∈ V, ∀ u' ∈ V, l (u * u') = l u + l u') →
        (∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → σ.1 c - c = S.zp (l (res σ))) →
        ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → l (res σ) = 0

def OpenFixedFieldExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) →
    (∀ (K : Type) [NontriviallyNormedField K] (iK : K →+* ℂ_[p]), IsFixedFieldOf U iK → isDiscretelyValuedNorm K) ∧
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (_ : CharZero K) (iK : K →+* ℂ_[p]), IsFixedFieldOf U iK

def ArithmeticFormExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) →
    ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
      (iK : K →+* ℂ_[p]), IsFixedFieldOf U iK → ∀ (d : ℕ) (HH : Type) [Field HH]
      [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
      (D' : Fin (d + 1) → Derivation ℤ HH HH),
      (∀ k f, D' k (algebraMap (GaussCompletion K d) HH f) =
        algebraMap (GaussCompletion K d) HH (gaussCompletionPderiv K d k f)) →
      ∃ (CC : Type) (_ : NontriviallyNormedField CC) (_ : IsUltrametricDist CC)
        (_ : CompleteSpace CC) (_ : CharZero CC) (_ : IsAlgClosed CC) (S : gaussFieldSetting p CC)
        (A : GaussFieldArithmeticForm S) (hg : S.g = d + 1) (D : Fin S.g → CC → CC) (j : HH →+* CC),
        A.U = U ∧ IsFrame iK d D' A hg D j

def DescentTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U) (ε : ℕ → CC) (D : Fin S.g → CC → CC) (h : ℕ) (ρ : Rep A.U h)
    (P : isometricAutFixing A.H → Fin h → ℤ_[p]), 3 ≤ p → IsRes A res → isCompatibleRootsOfUnity p ε → isLogDerivations S D →
    Coc A res ρ P →
    (∀ i, Hom S.FF (geometricComponent A P i)) ∧
    (∀ (σ : isometricAutFixing A.H) (i : Fin h) (k : Fin S.g),
      ∑ i', S.zp (ρ (res σ) (Pi.single i' 1) i) * σ.1 (eta S ε D (geometricComponent A P i') k) =
        S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * eta S ε D (geometricComponent A P i) k) ∧
    (∀ w : Fin h → ℂ_[p], LinearFormHasWeight ρ 1 w → ∀ k, weightedEtaCoeff A ε D P w k ∈ A.H) ∧
    ∀ (m : ℤ) (w : Fin h → ℂ_[p]), m ≠ 1 → LinearFormHasWeight ρ m w → ∀ k, weightedEtaCoeff A ε D P w k = 0

def EigenvectorSumsEqKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (res : isometricAutFixing A.H →* A.U) (ε : ℕ → CC) (D : Fin S.g → CC → CC) (h : ℕ) (ρ : Rep A.U h)
    (P : isometricAutFixing A.H → Fin h → ℤ_[p]), 3 ≤ p → IsRes A res → isCompatibleRootsOfUnity p ε → isLogDerivations S D →
    (∀ a : Fin h → ℤ_[p], Continuous fun u : A.U => ρ u a) → Clean ρ → Coc A res ρ P →
    ((∀ i k, eta S ε D (geometricComponent A P i) k = 0) → ∀ τ : isometricAutFixing S.FF, P (inc A τ) = 0) ∧
    ∀ (n e : ℕ) (w : Fin n → Fin h → ℂ_[p]) (up : Fin e → Fin h → ℂ_[p]),
      (∀ a, LinearFormHasWeight ρ 1 (w a)) → (∀ l, LinearFormHasWeight ρ 0 (up l)) →
      (∀ v : Fin h → ℂ_[p], (∀ a, ∑ i, w a i * v i = 0) → (∀ l, ∑ i, up l i * v i = 0) →
        v = 0) →
      (∀ a k, weightedEtaCoeff A ε D P (w a) k = 0) → ∀ τ : isometricAutFixing S.FF, P (inc A τ) = 0

def AbelRelationGivesCurve : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (A : GaussFieldArithmeticForm S)
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (iK : K →+* ℂ_[p]) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH) (hg : S.g = d + 1) (D : Fin S.g → CC → CC)
    (j : HH →+* CC) (res : isometricAutFixing A.H →* A.U) (ε : ℕ → CC)
    (I : Type) [Fintype I] (h : I → ℕ) (ρ : ∀ i : I, Rep A.U (h i))
    (w : ∀ i : I, Fin S.g → Fin (h i) → ℂ_[p]) (P : ∀ i : I, isometricAutFixing A.H → Fin (h i) → ℤ_[p]),
    3 ≤ p → IsFixedFieldOf A.U iK →
    (∀ k f, D' k (algebraMap (GaussCompletion K d) HH f) =
      algebraMap (GaussCompletion K d) HH (gaussCompletionPderiv K d k f)) →
    IsFrame iK d D' A hg D j → IsRes A res → isCompatibleRootsOfUnity p ε →
    (∀ i, (∀ a, LinearFormHasWeight (ρ i) 1 (w i a)) ∧ Coc A res (ρ i) (P i) ∧ EulerHyp A (P i) (w i) ∧
      WedgeHyp A (ρ i) (P i)) →
    ∃ E : I → Fin (d + 1) → Fin (d + 1) → HH,
      (∀ i a k, j (E i a k) = weightedEtaCoeff A ε D (P i) (w i (Fin.cast hg.symm a)) (Fin.cast hg.symm k) /
        S.y (Fin.cast hg.symm k)) ∧
      ∀ (m : I → K) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K),
        (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm I,
          ∀ i, m (π i) = m i ∧ ∀ a k, σ (E i a k) = E (π i) a k) →
        (∀ c, x c ≠ 0) →
        (∀ a k, ∑ i, extensionConstHom K d HH (m i) * E i a k = algebraMap (GaussCompletion K d) HH
          (∑ c, gaussCompletionConst K d (x c a * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l)) →
        ∃ (yv : I → Fin (d + 1) → HH) (ρ' : I → HH),
          rawFormCoeffData K d HH D' m E yv ρ' x ∧ curveExistenceConclusion K d HH D' m E yv x

end AbsoluteGrothendieck.GaussFieldAbelConverse

end
