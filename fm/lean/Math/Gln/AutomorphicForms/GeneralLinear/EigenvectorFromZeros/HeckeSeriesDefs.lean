import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def hp {X : Type} (e : ℕ → (X → ℂ) → X → ℂ) (m : ℕ) : ℕ → (X → ℂ) → X → ℂ
  | 0, F => F
  | j + 1, F => fun g => ∑ i : Fin (j + 1), if i.val < m then (-1) ^ i.val * e (i.val + 1) (hp e m (j - i.val) F) g else 0
termination_by j => j
decreasing_by omega

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
abbrev uh : G k m →* G k (m + 1) := up m.le_succ
def ep (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (i : ℕ) (F : G k (m + 1) → ℂ) (g : G k (m + 1)) : ℂ :=
  ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * hecke u (blockScalarDiagonal i ϖ)⁻¹ (fun h : G k m => F (g * uh h)) 1
def ep' (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (i : ℕ) (F : G k (m + 1) → ℂ) (g : G k (m + 1)) : ℂ :=
  ((√(q u) ^ i / √(q u) ^ (i * (m - i)) : ℝ) : ℂ) * hecke u (blockScalarDiagonal i ϖ) (fun h : G k m => F (g * uh h)) 1
def IsSmallerCompactInvariant (u : Pl k) (F : G k (m + 1) → ℂ) : Prop := ∀ κ ∈ KO u m, ∀ g, F (g * uh (finitePlaceEmbedding u κ)) = F g
def CentreMirabolicLocus (S : Finset (Pl k)) : Set (G k (m + 1)) := {g | HasLastRowZeroOffDiagonal (glInfiniteComponent g) ∧ ∀ u ∈ S, HasLastRowZeroOffDiagonal (gv u g)}
def SmallerGroupLocus (S : Finset (Pl k)) : Set (G k (m + 1)) := {g | ∀ u ∈ S, ∃ h, gv u g = up m.le_succ h}
def Y1 (S : Finset (Pl k)) : Set (G k (m + 1)) := {g | HasLastRowZeroOffDiagonal (glInfiniteComponent g) ∧ Ofs S g}
def bd [AdeleTopologyProperties k] (F : G k m → ℂ) (a b : ℝ) : ℂ := ∫ h in {h | lnd h ∈ Set.Icc a b}, F h ∂qm k m m

variable (k m) in
structure Dat where
  v : Pl k
  ϖ : (v.adicCompletion k)ˣ
  S : Finset (Pl k)
  M : (Ad k)ˣ
  α : ℂ
  Φ : G k (m + 1) → ℂ
namespace Dat
variable (X : Dat k m)
def A (g : G k (m + 1)) : ℂ := ∑' j : ℕ, X.α ^ j * hp (ep X.v X.ϖ) m j X.Φ g
def B (g : G k (m + 1)) : ℂ := ((-X.α) ^ m)⁻¹ * √(q X.v) ^ m * ∑' j : ℕ, X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (g * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)))
structure Bas : Prop where
  unif : Unif X.v X.ϖ
  mem : X.v ∈ X.S
  α0 : X.α ≠ 0
  md : IsModulus₂ X.S X.M
  deep : ∀ u ∈ X.S, ‖pv u X.M.val‖ < 1
  mg : ∃ r, HasModerateGrowthOfOrder r X.Φ
  inv : IsInvariantRationalUnipotentFromRow (m + 1) X.Φ
  cen : ∀ z, ∃ w : ℂ, ∀ g, X.Φ (blockScalarDiagonal (m + 1) z * g) = w * X.Φ g
  lev : Lev Set.univ X.M X.Φ
  kH : IsSmallerCompactInvariant X.v X.Φ
def Dec : Prop := ∀ g₀, Ofs X.S g₀ → ∀ (ν : ℕ) (b : ℝ), ∃ (C : ℝ) (r : ℕ), ∀ (y : GL (Fin (m + 1)) (EE k)) (h : G k m), lnd h ≤ b →
  ‖X.Φ (uh h * (jE y * g₀))‖ ≤ C * nm y ^ r * Real.exp (ν * lnd h)
def Van : Prop := ∀ g ∈ CentreMirabolicLocus X.S, ∃ b : ℝ, ∀ (h : G k m) (x : Fin m → Ad k), b < lnd h → X.Φ (uh h * (col m x * g)) = 0
def HasTypeAtAuxiliaryPlace (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) : Prop := u₀ ∈ X.S ∧ u₀ ≠ X.v ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀ ∧
  ∀ u x g, InJ u₀ δ u x → X.Φ (g * uh (finitePlaceEmbedding u₀ x)) = chi u₀ δ ϖ₀ u x * X.Φ g
def PairingVanishingAlternative [AdeleTopologyProperties k] (T : Finset (Pl k)) : Prop := ∀ g ∈ Y1 X.S, ∀ (h0 : 0 < m) φ hφ (β : Sys k), Pure ⟨m, h0, φ, hφ⟩ → (∀ u ∈ T, Sat u φ (β u)) →
  (∀ a b, bd (fun h => X.Φ (uh h * g) * φ h) a b = 0) ∨ ((β X.v).Nodup ∧ ∀ z ∈ β X.v, ∀ s : ℂ, X.α * z * qs X.v s = 1 →
    ∫ h, X.Φ (uh h * g) * φ h * exp ((s - 1 / 2) * lnd h) ∂qm k m m = 0)
end Dat

end GeneralLinearForms.EigenvectorFromZeros
