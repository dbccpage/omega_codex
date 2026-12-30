import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.WeightStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}
def res (f : PS 1 CC) : PS 1 CC := fun I => if I 0 = 0 then MvPowerSeries.coeff I f else 0
def MeromorphicLocalRing (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ) : Set (LeafSeriesFractionField 1 CC) :=
  {x | ∃ f ∈ HolomorphicFunctions β r, ∃ g ∈ HolomorphicFunctions β r, res g ≠ 0 ∧ x * ik g = ik f}
def FormalLocalRing (CC : Type) [NontriviallyNormedField CC] : Set (LeafSeriesFractionField 1 CC) :=
  {x | ∃ f g : PS 1 CC, res g ≠ 0 ∧ x * ik g = ik f}
def Adm (β' : (Fin h → ℤ_[p]) → CC) (γ : CC ≃+* CC) (u : CC) : Prop :=
  (∀ x, ‖γ x‖ = ‖x‖) ∧ ‖u‖ = 1 ∧ ∃ q : (Fin h → ℤ_[p]) ≃ (Fin h → ℤ_[p]), ∀ a, β' (q a) = u * γ (β' a)
def Lin (io : ℂ_[p] →+* CC) (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ) : Prop :=
  (∀ x, ‖io x‖ = ‖x‖) ∧ (∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) ∧ Gen β r

structure Rg (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ) (b : ℕ) where
  k : Type
  [iF : Field k]
  [iC : CharZero k]
  [iA : Algebra k (LeafSeriesFractionField 1 CC)]
  E : k → k
  der : Der E
  E_eq : ∀ a, EulerDerivationFractionField ![1, -(b : ℤ)] (algebraMap k (LeafSeriesFractionField 1 CC) a) = algebraMap k (LeafSeriesFractionField 1 CC) (E a)
  mem : ∀ x : LeafSeriesFractionField 1 CC, (∃ a, algebraMap k (LeafSeriesFractionField 1 CC) a = x) ↔
    ∃ f ∈ HolomorphicFunctions β r, ∃ g ∈ HolomorphicFunctions β r, res f = f ∧ res g = g ∧ g ≠ 0 ∧ x * ik g = ik f
  cst : CC →+* k
  cst_eq : ∀ c, algebraMap k (LeafSeriesFractionField 1 CC) (cst c) = ik (MvPowerSeries.C c)
  s1 : k
  s1_eq : algebraMap k (LeafSeriesFractionField 1 CC) s1 = ik (MvPowerSeries.X 1)
  const : ∀ a, E a = 0 ↔ ∃ c, a = cst c
  τ : (CC ≃+* CC) → CC → (k ≃+* k)
  τ_eq : ∀ γ u, Adm (β 1) γ u → ∀ (a : k) (f : PS 1 CC), algebraMap k (LeafSeriesFractionField 1 CC) a = ik f →
    algebraMap k (LeafSeriesFractionField 1 CC) (τ γ u a) = ik (tw (γ : CC →+* CC) ![1, u] f)
  τ_comm : ∀ γ u, Adm (β 1) γ u → Comm E (τ γ u)
  τ_mul : ∀ γ u γ' u', Adm (β 1) γ u → Adm (β 1) γ' u' → τ (γ'.trans γ) (u * γ u') = (τ γ' u').trans (τ γ u)
  co : k →+ (ℤ → CC)
  co_inj : Function.Injective co
  co_cst : ∀ c a i, co (cst c * a) i = c * co a i
  co_τ : ∀ γ, Adm (β 1) γ 1 → ∀ a i, co (τ γ 1 a) i = γ (co a i)
  expo : ∀ (f : k) (c : CC) (j : ℤ), f ≠ 0 → E f = (cst c * s1 + (j : k)) * f →
    ∃ a, ‖c + (b : CC) * β 1 a‖ * r 1 ≤ 1

attribute [instance] Rg.iF Rg.iC Rg.iA

variable {R f n : ℕ}
structure Nice (io : ℂ_[p] →+* CC) (L : LeafModule₂ p CC 1 h R f) (r : Fin 2 → ℝ) : Prop where
  T_hol : ∀ i j, L.T i j ∈ HolomorphicFunctions L.β r
  d_hol : ∀ i, L.d i ∈ HolomorphicFunctions L.β r
  ρ_hol : ∀ k i, L.ρ k i ∈ HolomorphicFunctions L.β r
  T_res : ∀ i j I, ∃ c, MvPowerSeries.coeff I (res (L.T i j)) = io c
  th_d : L.LeafThetaConnection L.dK = 0
  d_W1 : L.dK ∈ L.W1
  th_W1 : ∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1
  d_res : ∃ j, res (L.d j) ≠ 0
  d_uni : ∃ z : Fin R → PS 1 CC, (∀ i, z i ∈ HolomorphicFunctions L.β r) ∧ ∑ i, z i * L.d i = MvPowerSeries.X 0
  ρ_uni : ∀ (j : Fin R) (k : Fin f), ∃ u : Fin R → PS 1 CC, (∀ i, u i ∈ HolomorphicFunctions L.β r) ∧
    ∀ l, ∑ i, u i * L.ρ l i = if l = k then L.d j else 0

def ThK {m : ℕ} (w : Fin (m + 1) → ℤ) (wt : Fin n → ℤ) (g : Fin n → LeafSeriesFractionField m CC) : Fin n → LeafSeriesFractionField m CC :=
  fun k => EulerDerivationFractionField w (g k) + (wt k : LeafSeriesFractionField m CC) * g k
def Int {m : ℕ} (g : Fin n → LeafSeriesFractionField m CC) : Prop := ∀ k, ∃ a : PS m CC, g k = ik a
structure EigenbasisCoordinates (L : LeafModule₂ p CC 1 h R f) (wt : Fin n → ℤ) where
  co : (Fin R → LeafSeriesFractionField 1 CC) →ₗ[LeafSeriesFractionField 1 CC] (Fin n → LeafSeriesFractionField 1 CC)
  ker : ∀ ψ ∈ L.W1, co ψ = 0 ↔ ψ ∈ L.W0
  sur : L.W1.map co = ⊤
  th : ∀ ψ ∈ L.W1, co (L.LeafThetaConnection ψ) = ThK L.w wt (co ψ)
  int : ∀ ψ ∈ L.W1, ψ ∈ L.KernelPreservingRows Set.univ ↔ Int (co ψ)
def EigenbasisCoordinates.IsCoordinateMapOf {L : LeafModule₂ p CC 1 h R f} {wt : Fin n → ℤ} (c : EigenbasisCoordinates L wt) (j : L.Iso)
    (G : (Fin n → LeafSeriesFractionField 1 CC) ≃+ (Fin n → LeafSeriesFractionField 1 CC)) : Prop :=
  (∀ ψ ∈ L.W1, G (c.co ψ) = c.co fun i => ∑ l, j.γK (ψ l) * ik (j.J' l i)) ∧
  (∀ (a : LeafSeriesFractionField 1 CC) g, G (a • g) = j.γK a • G g) ∧ (∀ g, Int (G g) ↔ Int g) ∧
  ∀ g, ThK L.w wt (G g) = G (ThK L.w wt g) +
    (ik (∑ i, MvPowerSeries.C (j.a i) * MvPowerSeries.X i) : LeafSeriesFractionField 1 CC) • G g
def EigenbasisCoordinates.CoordinateLattice {L : LeafModule₂ p CC 1 h R f} {wt : Fin n → ℤ} (c : EigenbasisCoordinates L wt) (r : Fin 2 → ℝ) : Set (Fin n → LeafSeriesFractionField 1 CC) :=
  {g | ∃ ψ ∈ L.W1, (∀ i, ψ i ∈ MeromorphicLocalRing L.β r) ∧ c.co ψ = g}
def nu {m : ℕ} (wt : Fin n → ℤ) (b : ℤ) (W : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) : ℕ :=
  Module.finrank CC (Submodule.span CC {v : Fin n → CC | ∃ a : Fin n → PS m CC, (fun k => (ik (a k) : LeafSeriesFractionField m CC)) ∈ W ∧
    v = fun k => if wt k = b then MvPowerSeries.constantCoeff (a k) else 0})
def Spl {m : ℕ} (W W' : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) : Prop :=
  ∀ g, Int g → ∃ g1 ∈ W, Int g1 ∧ g - g1 ∈ W'
end

variable (p : ℕ) [Fact p.Prime]

def ResidueFieldExists : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ) (b : ℕ),
    Lin io β r → 1 ≤ b → Nonempty (Rg β r b)

def LocalRingsAtZero : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (r : Fin 2 → ℝ) (b : ℕ)
    (Q : Rg β r b), Lin io β r →
    (∃ H : Subring (PS 1 CC), (H : Set (PS 1 CC)) = HolomorphicFunctions β r) ∧ (∀ f ∈ HolomorphicFunctions β r, res f ∈ HolomorphicFunctions β r) ∧
    (∀ c : CC, MvPowerSeries.C c ∈ HolomorphicFunctions β r) ∧ (∀ i, MvPowerSeries.X i ∈ HolomorphicFunctions β r) ∧
    (∃ ρ : PS 1 CC →+* PS 1 CC, ∀ f, ρ f = res f) ∧
    (∀ f : PS 1 CC, res f = 0 ↔ MvPowerSeries.X 0 ∣ f) ∧
    (∃ O : Subring (LeafSeriesFractionField 1 CC), (O : Set (LeafSeriesFractionField 1 CC)) = MeromorphicLocalRing β r) ∧ (∃ O : Subring (LeafSeriesFractionField 1 CC), (O : Set (LeafSeriesFractionField 1 CC)) = FormalLocalRing CC) ∧
    MeromorphicLocalRing β r ⊆ FormalLocalRing CC ∧ (∀ a : Q.k, algebraMap Q.k (LeafSeriesFractionField 1 CC) a ∈ MeromorphicLocalRing β r) ∧
    (∀ x ∈ MeromorphicLocalRing β r, ∃ a : Q.k, ∃ y ∈ MeromorphicLocalRing β r, x = algebraMap Q.k (LeafSeriesFractionField 1 CC) a + sK 1 CC * y) ∧
    (∀ x ∈ MeromorphicLocalRing β r, ∀ y ∈ FormalLocalRing CC, x = sK 1 CC * y → y ∈ MeromorphicLocalRing β r) ∧
    (∀ a : Q.k, ∀ y ∈ FormalLocalRing CC, algebraMap Q.k (LeafSeriesFractionField 1 CC) a = sK 1 CC * y → a = 0) ∧
    (∀ x ∈ MeromorphicLocalRing β r, EulerDerivationFractionField ![1, -(b : ℤ)] x ∈ MeromorphicLocalRing β r ∧ ∀ a : Q.k, ∀ y ∈ MeromorphicLocalRing β r,
      x = algebraMap Q.k (LeafSeriesFractionField 1 CC) a + sK 1 CC * y →
      ∃ y' ∈ MeromorphicLocalRing β r, EulerDerivationFractionField ![1, -(b : ℤ)] x = algebraMap Q.k (LeafSeriesFractionField 1 CC) (Q.E a) + sK 1 CC * y') ∧
    (∀ x : LeafSeriesFractionField 1 CC, (∀ N : ℕ, ∃ y ∈ FormalLocalRing CC, x = sK 1 CC ^ N * y) → x = 0) ∧
    (∀ x : LeafSeriesFractionField 1 CC, x ≠ 0 → ∃ (e : ℤ) (y : LeafSeriesFractionField 1 CC), y ∈ FormalLocalRing CC ∧ y⁻¹ ∈ FormalLocalRing CC ∧ x = sK 1 CC ^ e * y) ∧
    (∀ x ∈ FormalLocalRing CC, ∀ (N : ℕ) (a : PS 1 CC), sK 1 CC ^ N * x = ik a → ∃ a', x = ik a') ∧
    ∀ (R f : ℕ) (L : LeafModule₂ p CC 1 h R f) (j : L.Iso), L.β = β → Adm (β 1) j.γ (j.u 1) ∧
      (∀ x, j.γK x ∈ MeromorphicLocalRing β r ↔ x ∈ MeromorphicLocalRing β r) ∧ j.γK (sK 1 CC) = ik (MvPowerSeries.C (j.u 0)) * sK 1 CC ∧
      ∀ a : Q.k, j.γK (algebraMap Q.k (LeafSeriesFractionField 1 CC) a) = algebraMap Q.k (LeafSeriesFractionField 1 CC) (Q.τ j.γ (j.u 1) a)

def PointsAreTangentData : Prop :=
    (∀ (M : Dat p) (g m : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])
      (w : Fin m → ℤ), M.IsPt c b w → M.Tan G.io (M.bt G c b) (Fin.cons 1 w)) ∧
    ∀ (M : Dat p) (g : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (ζ : Fin M.h → ℂ_[p]) (b : ℕ) (r : Fin 2 → ℝ),
      1 ≤ b → M.IsPt c ![ζ] ![-(b : ℤ)] → Gen (M.bt G c ![ζ]) r → Nice G.io (M.at' G c ![ζ] ![-(b : ℤ)]) r

def IsometryFixedField : Prop := ∀ (g : ℕ) (G : GaussField₂ p g) (x : G.CC),
    (∀ γ : G.CC ≃+* G.CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (G.io a) = G.io a) → γ x = x) → ∃ a, x = G.io a

def BlockCoordinatesExist : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (h R f n : ℕ) (L : LeafModule₂ p CC 1 h R f)
    (wt : Fin n → ℤ), L.LeafThetaConnection L.dK = 0 → L.dK ∈ L.W1 → L.Loc wt →
    ∃ c : EigenbasisCoordinates L wt, (∀ j : L.Iso, ∃ G, c.IsCoordinateMapOf j G) ∧
      ∀ (X : Type) [Fintype X] (W : X → Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)) (mu : X → ℕ),
        (∀ x, L.W0 ≤ W x ∧ W x ≤ L.W1 ∧ Module.finrank (LeafSeriesFractionField 1 CC) (W x) = mu x + 1) → ∑ x, mu x = n →
        L.W0 ⊔ iSup W = L.W1 → iSupIndep (fun x => (W x).map c.co) ∧ (⨆ x, (W x).map c.co) = ⊤ ∧
          ∀ x, Module.finrank (LeafSeriesFractionField 1 CC) ((W x).map c.co) = mu x

open Classical in
def WeightNumberNu : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (m n : ℕ) (w : Fin (m + 1) → ℤ)
    (wt : Fin n → ℤ) (b : ℤ),
    nu (CC := CC) (m := m) wt b ⊤ = (Finset.univ.filter fun k => wt k = b).card ∧ nu (CC := CC) (m := m) wt b ⊥ = 0 ∧
    (∀ W1 W2 W3 : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC), (∀ g ∈ W1, ThK w wt g ∈ W1) → (∀ g ∈ W2, ThK w wt g ∈ W2) →
      (∀ g ∈ W3, ThK w wt g ∈ W3) → IsCompl W1 (W2 ⊔ W3) → IsCompl W2 (W1 ⊔ W3) → Spl W1 (W2 ⊔ W3) →
      Spl W2 (W1 ⊔ W3) → nu wt b (W1 ⊔ W2) = nu wt b W1 + nu wt b W2) ∧
    ∀ (γ : CC ≃+* CC) (u : Fin (m + 1) → CC) (γK : LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC) (a : Fin (m + 1) → CC)
      (G : (Fin n → LeafSeriesFractionField m CC) ≃+ (Fin n → LeafSeriesFractionField m CC)) (W W' : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)),
      (∀ g, γK (ik g) = ik (tw (γ : CC →+* CC) u g)) → (∀ (x : LeafSeriesFractionField m CC) g, G (x • g) = γK x • G g) →
      (∀ g, Int (G g) ↔ Int g) → (∀ g, ThK w wt (G g) = G (ThK w wt g) +
        (ik (∑ i, MvPowerSeries.C (a i) * MvPowerSeries.X i) : LeafSeriesFractionField m CC) • G g) →
      (∀ g, G g ∈ W' ↔ g ∈ W) → nu wt b W' = nu wt b W

def BlockLatticeExists : Prop := LocalRingsAtZero p → SubquotientTransport → ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R f n b : ℕ) (L : LeafModule₂ p CC 1 h R f) (r : Fin 2 → ℝ)
    (Q : Rg L.β r b) (wt : Fin n → ℤ) (c : EigenbasisCoordinates L wt), Lin io L.β r → L.w = ![1, -(b : ℤ)] → Nice io L r →
    ∃ La : Submodule Q.k (Fin n → LeafSeriesFractionField 1 CC), (La : Set (Fin n → LeafSeriesFractionField 1 CC)) = c.CoordinateLattice r ∧
      IsStableSubmodule₈ (ThK L.w wt) La ∧ (∀ x ∈ MeromorphicLocalRing L.β r, ∀ g ∈ La, x • g ∈ La) ∧
      (∀ W : Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC),
        Bdd (sm (sK 1 CC) (cap La W)) (cap La W) (Module.finrank (LeafSeriesFractionField 1 CC) W)) ∧
      (∀ (j : L.Iso) G, c.IsCoordinateMapOf j G → ∀ g, G g ∈ La ↔ g ∈ La) ∧
      ∃ B : Matrix (Fin R) (Fin R) Q.k, (∀ i j, algebraMap Q.k (LeafSeriesFractionField 1 CC) (B i j) = -ik (res (L.T j i))) ∧
        ∀ (tn : Q.k → SimpleObjectsUpToShift Q.E → SimpleObjectsUpToShift Q.E) (ac : (Q.k ≃+* Q.k) → SimpleObjectsUpToShift Q.E → SimpleObjectsUpToShift Q.E), Acts Q.E tn ac →
          ∀ y, IsSubquotientOf Q.E (ThK L.w wt) y (sm (sK 1 CC) La) La → IsSubquotientOf Q.E (nb Q.E B) y ⊥ ⊤

def IntegralityStatement : Prop := LocalRingsAtZero p → ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R f n b : ℕ) (L : LeafModule₂ p CC 1 h R f) (r : Fin 2 → ℝ)
    (Q : Rg L.β r b) (wt : Fin n → ℤ) (c : EigenbasisCoordinates L wt) (La : Submodule Q.k (Fin n → LeafSeriesFractionField 1 CC))
    (X : Type) [Fintype X] (W : X → Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)) (l : ℕ),
    Lin io L.β r → Nice io L r → (La : Set (Fin n → LeafSeriesFractionField 1 CC)) = c.CoordinateLattice r → (∀ x, W x ≤ L.W1) →
    iSupIndep (fun x => (W x).map c.co) →
    (∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r), ∃ φ : X → Fin R → LeafSeriesFractionField 1 CC, (∀ x, φ x ∈ W x ∧ φ x ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) ∧
      sK 1 CC ^ l • ψ - ∑ x, φ x ∈ L.W0) →
    sm (sK 1 CC ^ l) La ≤ ⨆ x, cap La ((W x).map c.co) ∧
    (∀ x, (W x).map c.co ≠ ⊥ → ¬ cap La ((W x).map c.co) ≤ sm (sK 1 CC) (cap La ((W x).map c.co))) ∧
    ∀ S : Set X, La ≤ cap La (⨆ x ∈ S, (W x).map c.co) ⊔ cap La (⨆ x ∉ S, (W x).map c.co) →
      Spl (⨆ x ∈ S, (W x).map c.co) (⨆ x ∉ S, (W x).map c.co)

def BlockAssembly : Prop := TwistsAndConjugatesExist → SubquotientProperties → SubquotientTransport → SimpleFactorDescent → GenericPointBlockLemma → ResidueFieldExists p → LocalRingsAtZero p → PointsAreTangentData p →
    IsometryFixedField p → BlockCoordinatesExist p → WeightNumberNu → BlockLatticeExists p → IntegralityStatement p → T0.ClassesStatement p → T0.ThickLeafAuxiliaryLemma p → T0.SimpleObjectsUpToTwist p

end
end AbsoluteGrothendieck.HolonomyTower
