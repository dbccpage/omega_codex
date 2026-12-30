import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
open AbsoluteGrothendieck.TransportRankOne (IsPrimePowerTorsionPoint)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def lfW (M : Dat p) (lam ζ : Fin M.h → ℂ_[p]) {CC : Type} [NontriviallyNormedField CC] {m : ℕ}
    (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ) :
    LeafModule₂ p CC m M.h M.R M.f :=
  { M.lfF (shift p ζ) io β w with
    T := (M.lfF (shift p ζ) io β w).T + Matrix.diagonal fun _ => onL io β (OpenSubgroupModule.lg p lam) }

theorem leafModule_eq_lfW (M : Dat p) (lam ζ : Fin M.h → ℂ_[p]) {CC : Type} [NontriviallyNormedField CC] {m : ℕ}
    (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) :
    leafModule p M lam ζ io β = lfW M lam ζ io β (Fin.cons 1 0) := rfl

variable {m : ℕ} (Z : LeafData₂ p m) (lam ζ : Fin Z.M.h → ℂ_[p])

structure IsFixedTorsionPoint : Prop where
  tor : ∃ n : ℕ, n ≤ Z.j ∧ (∀ i, ζ i ^ p ^ n = 1) ∧ ∀ σ ∈ Z.B.H0, (∀ i, ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ζ i = ζ i) ∧
    ∀ a, acZ p Z.M.act σ a - a ∈ pA p Z.M.h n
  lam_N : Matrix.vecMul lam Z.M.N = 0
  lam_fix : ∀ σ ∈ Z.M.act.G, semilinearSeriesAction₂ p Z.M.act σ (OpenSubgroupModule.lg p lam) = OpenSubgroupModule.lg p lam

def LeafWithoutCorrection (a : Fin m → ℕ∞) : LeafModule₂ p Z.G.CC m Z.M.h Z.M.R Z.M.f := Z.M.lfF (shift p ζ) Z.G.io (zb a Z.β) Z.B.wt
def Lc (a : Fin m → ℕ∞) : LeafModule₂ p Z.G.CC m Z.M.h Z.M.R Z.M.f := lfW Z.M lam ζ Z.G.io (zb a Z.β) Z.B.wt
def IsLevelZeroQuotientModule (W : Z.M0) : Prop := W.Conn Z.B.wt Z.τK Z.v ∧
  (∀ a ψ, (W.In a ψ ↔ ψ ∈ (Lc Z lam ζ a).W1 ∧ ψ Z.r0 = 0) ∧ (W.In a ψ → W.In a (W.na Z.B.wt a ψ) ∧
    W.na Z.B.wt a ψ - (Lc Z lam ζ a).na ψ ∈ (Lc Z lam ζ a).W0)) ∧
  ∃ la : ℝ, ∀ n i j, Z.Q0.nu (rd p Z.R Z.δ n 0) (W.A i j) ≤ la * Z.Q0.nu (rd p Z.R Z.δ n 0) Z.q ^ W.N
def ActsAc (a : Fin m → ℕ∞) (n : ℕ) (Γ : Finset Z.G.CC) (μ : ℝ) : Prop :=
  ∃ K0 : ℝ, ∀ (P : Polynomial Z.G.CC) (B : ℝ) (ψ : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) (K : ℝ), PLe Γ μ P B →
    ψ ∈ (Lc Z lam ζ a).W1 → (∀ i, ∃ f g : PS m Z.G.CC, sp a f = f ∧ sp a g = g ∧ g ≠ 0 ∧ ψ i * ik g = ik f) →
    (Lc Z lam ζ a).Bd (rd p Z.R Z.δ n a) ψ K →
    (Lc Z lam ζ a).Bd (rd p Z.R Z.δ n a) ((Lc Z lam ζ a).pol P ψ) (K0 * B * K)
def Fin0 (μ : ℝ) : Prop := ∃ (Γ : Finset Z.G.CC) (a0 : Fin m → ℕ) (n2 : ℕ), ∀ (n : ℕ) (a : Fin m → ℕ∞),
  FiniteEntriesLe n a → (∀ i, (a0 i : ℕ∞) ≤ a i) → n2 ≤ n → ActsAc Z lam ζ a n Γ μ

variable (p)

def LatticeOnTorsionLine : Prop := ∀ (M : Dat p) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (w : Fin 1 → ℤ)
    (ζ : Fin M.h → ℂ_[p]) (L : LeafModule₂ p CC 0 M.h M.R M.f) (r : Fin 1 → ℝ), L = M.lfF (shift p ζ) io β w → IsPrimePowerTorsionPoint p ζ →
    M.L1 → M.Tan io β w → Gen β r →
    ∃ (a : ℕ) (v : Fin M.n → Fin M.R → PS 0 CC) (B : Matrix (Fin M.n) (Fin M.n) (PS 0 CC))
      (x : Fin M.n → Fin M.R → LeafSeriesFractionField 0 CC), (∀ k i, v k i ∈ HolomorphicFunctions β r ∧ sK 0 CC ^ a * x k i = ik (v k i)) ∧
      (∀ k l, B k l ∈ HolomorphicFunctions β r) ∧ (∀ k, x k ∈ L.W1) ∧
      LinearIndependent (LeafSeriesFractionField 0 CC) (Fin.cons L.dK x : Fin (M.n + 1) → Fin M.R → LeafSeriesFractionField 0 CC) ∧
      (∀ k, L.na (x k) - ∑ l, (ik (B l k) : LeafSeriesFractionField 0 CC) • x l ∈ L.W0) ∧
      ∀ ψ : Fin M.R → PS 0 CC, (∀ i, ψ i ∈ HolomorphicFunctions β r) → (fun i => (ik (ψ i) : LeafSeriesFractionField 0 CC)) ∈ L.W1 →
        ∃ y : Fin M.n → PS 0 CC, (∀ k, y k ∈ HolomorphicFunctions β r) ∧
          (sK 0 CC ^ a • fun i => (ik (ψ i) : LeafSeriesFractionField 0 CC)) - ∑ k, (ik (y k) : LeafSeriesFractionField 0 CC) • x k ∈ L.W0
def LevelZeroModuleExists : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (lam ζ : Fin Z.M.h → ℂ_[p]), IsFixedTorsionPoint Z lam ζ →
    ∃ W : Z.M0, IsLevelZeroQuotientModule Z lam ζ W
def DirectImageModuleExists : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (lam ζ : Fin Z.M.h → ℂ_[p]) (W : Z.M0), IsLevelZeroQuotientModule Z lam ζ W →
    ∃ W' : Z.M1, Z.IsDirectImageModule W W'
def DirectImageBound : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (lam ζ : Fin Z.M.h → ℂ_[p]) (W : Z.M0) (W' : Z.M1),
    IsLevelZeroQuotientModule Z lam ζ W → Z.IsDirectImageModule W W' → Z.HasBoundedDirectImageGrowth W'
def DirectImageBasisLattice : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (lam ζ : Fin Z.M.h → ℂ_[p]) (W : Z.M0) (W' : Z.M1),
    IsFixedTorsionPoint Z lam ζ → Z.M.L1 → IsLevelZeroQuotientModule Z lam ζ W → Z.IsDirectImageModule W W' → Z.Lat W'
def ReturnToLevelZero : Prop := ∀ (m : ℕ) (Z : LeafData₂ p m) (lam ζ : Fin Z.M.h → ℂ_[p]) (W : Z.M0) (W' : Z.M1) (μ : ℝ),
    IsFixedTorsionPoint Z lam ζ → IsLevelZeroQuotientModule Z lam ζ W → Z.IsDirectImageModule W W' → Z.Splits W' μ → Fin0 Z lam ζ μ
def LeafSplittingAssembly : Prop := ProductCoordinatesExist p → GaloisTheoryStatement p →
    (∀ (m : ℕ) (Z : LeafData₂ p m) (lam ζ : Fin Z.M.h → ℂ_[p]) (μ0 μ : ℝ), IsFixedTorsionPoint Z lam ζ → Z.M.L1 → 0 < μ0 → μ0 < μ →
      Z.Small μ0 → Fin0 Z lam ζ μ) → S_Cut p

theorem s_of (hA : LeafSplittingAssembly p) (hC : ProductCoordinatesExist p) (hG : GaloisTheoryStatement p) (h0 : LevelZeroModuleExists p) (h1 : DirectImageModuleExists p)
    (hB : DirectImageBound p) (hL : DirectImageBasisLattice p) (hI : LeafAlmostInvariantFromLowLevel p) (hT : CoordinateChangeSplitting p) (hK : ReturnToLevelZero p)
    (hGeo : ProductGroupConnectionSplitting p) : S_Cut p := hA hC hG fun m Z lam ζ μ0 μ hd hL1 hμ0 hμ hS => by
  obtain ⟨W, hW⟩ := h0 m Z lam ζ hd
  obtain ⟨W', hW'⟩ := h1 m Z lam ζ W hW
  exact hK m Z lam ζ W W' μ hd hW hW'
    (hT hGeo m Z W' μ0 μ hμ0 hμ hS hW'.1 (hB m Z lam ζ W W' hW hW') (hL m Z lam ζ W W' hd hL1 hW hW') (hI m Z))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.S
