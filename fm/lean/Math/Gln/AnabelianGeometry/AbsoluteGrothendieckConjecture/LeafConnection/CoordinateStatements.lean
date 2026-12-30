import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormalGroupConnection

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

section Defs
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

def br (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (a : Fin h → ℤ_[p]) : PS m CC := ex fun i => β i a
def Lin (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : Prop :=
  (∀ x, ‖io x‖ = ‖x‖) ∧ ∀ i, β i ≠ 0 ∧ ∀ a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)
def pr (p : ℕ) (t : ℤ) (r : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := fun i => (p : ℝ) ^ t * r i
def GenericAtAllScales (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) : Prop := ∀ t : ℤ, Gen β (pr p t r)
def Gen1 (β : (Fin h → ℤ_[p]) → CC) (r : ℝ) : Prop := 0 < r ∧ (∃ t : CC, ‖t‖ = r) ∧ ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p
def DLe (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (A' : Set (Fin h → ℤ_[p])) (r : Fin (m + 1) → ℝ)
    (f : PS m CC) (K : ℝ) : Prop :=
  ∃ (T : Finset (Fin h → ℤ_[p])) (g : (Fin h → ℤ_[p]) → PS m CC),
    (∀ a ∈ T, a ∈ A') ∧ f = ∑ a ∈ T, br β a * g a ∧ ∀ a ∈ T, HasGaussNormLe r (g a) K
def CharacterSumFunctions (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (A' : Set (Fin h → ℤ_[p])) (r : Fin (m + 1) → ℝ) :
    Set (PS m CC) := {f | ∃ K, DLe β A' r f K}
def IsMultiplicativeSpectralNorm (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (ν : PS m CC → ℝ) : Prop :=
  (∀ f ∈ CharacterSumFunctions β Set.univ r, 0 ≤ ν f ∧ ∀ g ∈ CharacterSumFunctions β Set.univ r, ν (f * g) = ν f * ν g ∧ ν (f + g) ≤ max (ν f) (ν g)) ∧
  (∀ f K, 0 ≤ K → DLe β Set.univ r f K → ν f ≤ K) ∧
  ∃ C : ℝ, ∀ f ∈ CharacterSumFunctions β Set.univ r, DLe β Set.univ r f (C * ν f)
def GroupRingImage₂ (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (F : Set CC) (A' : Set (Fin h → ℤ_[p])) : Subring (PS m CC) :=
  Subring.closure ((fun c : CC => (MvPowerSeries.C c : PS m CC)) '' F ∪ br β '' A')
def pA (p : ℕ) [Fact p.Prime] (h k : ℕ) : Set (Fin h → ℤ_[p]) := {a | ∀ l, (p : ℤ_[p]) ^ k ∣ a l}
def sc (p k : ℕ) (f : PS m CC) : PS m CC := tw (RingHom.id CC) (fun _ => (p : CC) ^ k) f
def e1 [CharZero CC] (l : PowerSeries CC) (y : CC) : PowerSeries CC := PowerSeries.subst l (es y)

structure DiscCoordinates [CharZero CC] (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) where
  l : Fin (m + 1) → PowerSeries CC
  l_zero : ∀ i, PowerSeries.constantCoeff (l i) = 0
  l_one : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0
  l_conv : ∀ i (ρ : ℝ), 0 < ρ → ρ < 1 → ∃ K, BoundedOnClosedDisc ρ (l i) K
  l_big : ∀ i (B : ℝ), (∀ a, ‖β i a‖ ≤ B) → ‖PowerSeries.coeff 1 (l i)‖⁻¹ ≤ p * B
  dd : Fin (m + 1) → PowerSeries CC
  invDerivMul : ∀ i, dd i * PowerSeries.derivative (R := CC) (l i) = 1
  invDerivLe : ∀ i n, ‖PowerSeries.coeff n (dd i)‖ ≤ ‖PowerSeries.coeff 1 (l i)‖⁻¹
  coordSeriesIntegral : ∀ i a n, ‖PowerSeries.coeff n (e1 (l i) (β i a))‖ ≤ 1
  cl : ∀ i (z : PowerSeries CC), PowerSeries.constantCoeff z = 0 →
    (∀ a n, ‖PowerSeries.coeff n (PowerSeries.subst z (e1 (l i) (β i a)))‖ ≤ 1) → IsIntegralNoConstantTerm z
  pp : Fin (m + 1) → PowerSeries CC
  discMulBySeriesIntegral : ∀ i, IsIntegralNoConstantTerm (pp i)
  discMulBySeriesLog : ∀ i, PowerSeries.subst (pp i) (l i) = PowerSeries.C (p : CC) * l i
  ρ : Fin (m + 1) → ℝ → ℝ
  ρ_pos : ∀ i r, Gen1 (β i) r → 0 < ρ i r ∧ ρ i r < 1 ∧ ∃ t : CC, ‖t‖ = ρ i r
  ρ_mono : ∀ i r r', Gen1 (β i) r → Gen1 (β i) r' → r ≤ r' → ρ i r ≤ ρ i r'
  ρ_one : ∀ i (η : ℝ), η < 1 → ∃ r0, ∀ r, Gen1 (β i) r → r0 ≤ r → η ≤ ρ i r
  ρ_zero : ∀ i (η : ℝ), 0 < η → ∃ r0, 0 < r0 ∧ ∀ r, Gen1 (β i) r → r ≤ r0 → ρ i r ≤ η
  discMulBySeriesLe : ∀ i r, Gen1 (β i) r → Gen1 (β i) (p * r) → BoundedOnClosedDisc (ρ i (p * r)) (pp i) (ρ i r)
  up : ∀ r, Gen β r → ∀ f K, 0 ≤ K → HLe β r f K → HasGaussNormLe (fun i => ρ i (r i)) (sb l f) K
  down : ∀ r, Gen β r → ∃ C : ℝ, ∀ g K, HasGaussNormLe (fun i => ρ i (r i)) g K → ∃ f, sb l f = g ∧ HLe β r f (C * K)

def DiscCoordinates.nu [CharZero CC] {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (Q : DiscCoordinates β) (r : Fin (m + 1) → ℝ)
    (f : PS m CC) : ℝ := polyradiusGaussNorm (fun i => Q.ρ i (r i)) (sb Q.l f)
end Defs

variable (p : ℕ) [Fact p.Prime]

def IndependenceStatement : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (m : ℕ) (r : Fin (m + 1) → ℝ), ‖(p : CC)‖ = (p : ℝ)⁻¹ →
    (∀ i, 0 < r i ∧ ∃ t : CC, ‖t‖ = r i) →
    (∀ y : Fin (m + 1) → CC, (∀ i, r i * ‖y i‖ < expConvergenceRadius p) → HasGaussNormLe r (ex y) 1 ∧ ∃ θ, θ < 1 ∧ HasGaussNormLe r (ex y - 1) θ) ∧
    ∀ (ι : Type) (T : Finset ι) (y : ι → Fin (m + 1) → CC) (g : ι → PS m CC),
      (∀ a ∈ T, MvPowerSeries.IsRestricted r (g a)) →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ i, expConvergenceRadius p < r i * ‖y a i - y b i‖) →
      ∑ a ∈ T, ex (y a) * g a = 0 → ∀ a ∈ T, g a = 0

def OneVariableClosedDisc : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (r : Fin 1 → ℝ),
    Lin io β → Gen β r → ∃ (Z : Fin 1 → PowerSeries CC) (C θ : ℝ), PowerSeries.constantCoeff (Z 0) = 0 ∧
      PowerSeries.coeff 1 (Z 0) ≠ 0 ∧ θ < 1 ∧
      (∀ f K, 0 ≤ K → HLe β r f K → ∃ g, HasGaussNormLe (fun _ => 1) g K ∧ f = sb Z g) ∧
      (∀ g K, HasGaussNormLe (fun _ => 1) g K → HLe β r (sb Z g) (C * K)) ∧
      ∃ g, HasGaussNormLe (fun _ => 1) g θ ∧ sb Z g = sc p 1 (inV 0 (Z 0))

def LineCoordinatesExist : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : Fin 1 → (Fin h → ℤ_[p]) → CC),
    Lin io β → Nonempty (DiscCoordinates β)

def ProductCoordinatesExist : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC),
    Lin io β → Nonempty (DiscCoordinates β)

def CoordinateNormProperties : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (Q : DiscCoordinates β) (r : Fin (m + 1) → ℝ), Lin io β → Gen β r →
    (∀ f, MvPowerSeries.IsRestricted r f → Q.nu r f = polyradiusGaussNorm r f) ∧
    (Gen β (pr p 1 r) → ∀ f ∈ HolomorphicFunctions β r, sc p 1 f ∈ HolomorphicFunctions β (pr p 1 r) ∧ Q.nu (pr p 1 r) (sc p 1 f) = Q.nu r f ∧
      sb Q.l (sc p 1 f) = sb Q.pp (sb Q.l f)) ∧
    (∀ y y' : Fin (m + 1) → Fin h → ℤ_[p], ∀ i0, (∀ i, r i * ‖β i (y' i)‖ < r i0 * ‖β i0 (y i0)‖) →
      Q.nu r (ex (fun i => β i (y' i)) - 1) < Q.nu r (ex (Pi.single i0 (β i0 (y i0))) - 1)) ∧
    (∀ (y : Fin (m + 1) → Fin h → ℤ_[p]) (k : ℕ), (∀ i, r i * ‖β i (y i)‖ ≤ (p : ℝ) ^ k) →
      Q.nu r (ex (fun i => β i (y i)) - 1) ≤ AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius p (k + 1)) ∧
    ∀ (h' : ℕ) (β' : Fin (m + 1) → (Fin h' → ℤ_[p]) → CC),
      (∀ i x, ∃ a, β' i x = β i a) → (∀ i x, β' i x = ∑ l, io (GaussFieldAbelConverse.zc p (x l)) * β' i (Pi.single l 1)) →
      IsMultiplicativeSpectralNorm β' r (Q.nu r)

def IsNormProperties : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (r : Fin (m + 1) → ℝ) (ν : PS m CC → ℝ), Lin io β → Gen β r → IsMultiplicativeSpectralNorm β r ν →
    (∀ ν', IsMultiplicativeSpectralNorm β r ν' → ∀ f ∈ CharacterSumFunctions β Set.univ r, ν' f = ν f) ∧
    (∀ f, MvPowerSeries.IsRestricted r f → ν f = polyradiusGaussNorm r f) ∧ (∀ a, ν (br β a) = 1) ∧
    (∀ f ∈ CharacterSumFunctions β Set.univ r, ν f = 0 → f = 0) ∧
    (∀ (γ : CC ≃+* CC) (u : Fin (m + 1) → CC) (q : (Fin h → ℤ_[p]) ≃ (Fin h → ℤ_[p])), (∀ x, ‖γ x‖ = ‖x‖) →
      (∀ i, ‖u i‖ = 1) → (∀ i a, β i (q a) = u i * γ (β i a)) →
      ∀ f ∈ CharacterSumFunctions β Set.univ r, tw (γ : CC →+* CC) u f ∈ CharacterSumFunctions β Set.univ r ∧ ν (tw (γ : CC →+* CC) u f) = ν f) ∧
    (∀ (k : ℕ) (r' : Fin (m + 1) → ℝ), r = pr p k r' → Gen β r' → IsMultiplicativeSpectralNorm β r' fun f => ν (sc p k f)) ∧
    (LinearIndependent CC β → ∀ (A' : AddSubgroup (Fin h → ℤ_[p])) (k : ℕ), pA p h k ⊆ A' →
      ∀ f ∈ CharacterSumFunctions β A' r, ∀ η : ℝ, 0 < η → ∃ x ∈ GroupRingImage₂ β Set.univ A', ν (f - x) ≤ η)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent
