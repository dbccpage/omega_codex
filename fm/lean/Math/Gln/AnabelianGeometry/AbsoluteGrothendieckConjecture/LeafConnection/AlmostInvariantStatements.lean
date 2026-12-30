import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure Gal {g : ℕ} (G : GaussField₂ p g) (H0 : Subgroup (padicInertiaSubgroup p)) where
  Γ : Type
  [iG : Group Γ]
  [iT : TopologicalSpace Γ]
  [iTG : IsTopologicalGroup Γ]
  [iC : CompactSpace Γ]
  [iA : MulSemiringAction Γ G.CC]
  isom : ∀ (σ : Γ) (x : G.CC), ‖σ • x‖ = ‖x‖
  orbit : ∀ x : G.CC, Continuous fun σ : Γ => σ • x
  res : Γ →* padicInertiaSubgroup p
  res_cont : Continuous res
  res_mem : ∀ σ, res σ ∈ H0
  res_open : ∀ H : Subgroup Γ, IsOpen (H : Set Γ) → IsOpen ((H.map res : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p))
  galoisEmbeddingEquivariant : ∀ (σ : Γ) (x : ℂ_[p]), σ • G.io x = G.io (((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • x)
  θ_fix : ∀ (σ : Γ) k, σ • G.θ k = G.θ k
  val : ∀ t : G.CC, ∃ z : ℂ_[p], ‖z‖ = ‖t‖
  units : ∀ n : ℕ, ∃ T : Finset ℂ_[p], T.card = n ∧ ∀ x ∈ T, ‖x‖ = 1 ∧ (∀ u : padicInertiaSubgroup p, (u : padicAbsGaloisGroup p) • x = x) ∧
    ∀ y ∈ T, x ≠ y → ‖x - y‖ = 1
  ker_fix : ∀ σ : Γ, res σ = 1 ↔ ∀ x ∈ G.FF, σ • x = x
  gal : ∀ (L : IntermediateField G.FF G.CC), FiniteDimensional G.FF L → IsGalois G.FF L →
    ∀ e : L ≃ₐ[G.FF] L, ∃ σ : Γ, res σ = 1 ∧ ∀ y : L, σ • (y : G.CC) = (e y : G.CC)
  fin : ∀ H : Subgroup Γ, IsOpen (H : Set Γ) → ∃ (N M : ℕ) (o o' : Fin N → G.CC) (σ : Fin M → Γ),
    (∀ k, res (σ k) = 1) ∧ (∀ i, isAlgebraicOverSubfield G.FF (o i)) ∧
    (∀ i, ∀ τ ∈ H, res τ = 1 → τ • o i = o i ∧ τ • o' i = o' i) ∧
    (∀ i j, ∑ k, σ k • (o i * o' j) = if i = j then 1 else 0) ∧
    (∀ τ : Γ, res τ = 1 → (∀ i, τ • o i = o i) → τ ∈ H) ∧
    ∀ x : G.CC, (∀ τ ∈ H, res τ = 1 → τ • x = x) → ∃ c : Fin N → G.CC, (∀ i, c i ∈ G.FF) ∧ x = ∑ i, c i * o i
  tn : ∀ H : Subgroup Γ, IsOpen (H : Set Γ) → ∃ (A : ℝ) (l : Option (Fin g) → G.CC → ℂ_[p]),
    (∀ k k', l (some k) (G.θ k') = if k = k' then 1 else 0) ∧ l none 1 = 1 ∧
    ∀ k x, (∀ τ ∈ H, res τ = 1 → τ • x = x) → ‖l k x‖ ≤ A * ‖x‖ ∧
      (∀ c : ℂ_[p], l k (G.io c * x) = c * l k x) ∧
      (∀ y, (∀ τ ∈ H, res τ = 1 → τ • y = y) → l k (x + y) = l k x + l k y) ∧
      ∀ σ ∈ H, l k (σ • x) = ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • l k x

attribute [instance] Gal.iG Gal.iT Gal.iTG Gal.iC Gal.iA

namespace Gal
variable {g : ℕ} {G : GaussField₂ p g} {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0)
def RestrictionKernelFixedSet (H : Subgroup Y.Γ) : Set G.CC := {x | ∀ τ ∈ H, Y.res τ = 1 → τ • x = x}
def ch (σ : Y.Γ) (w : ℤ) : G.CC := G.io (chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w
def act {m : ℕ} (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (f : PS m G.CC) : PS m G.CC :=
  tw (MulSemiringAction.toRingHom Y.Γ G.CC σ) (fun i => Y.ch σ (w i)) f
end Gal

def consLinearForms {g h m : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin h → ℂ_[p]) (b : Fin m → Fin h → ℂ_[p]) :
    Fin (m + 1) → (Fin h → ℤ_[p]) → G.CC :=
  Fin.cons (fun a => ∑ k, G.θ k * G.io (form (c k) a)) fun i a => G.io (form (b i) a)

structure LatticeWithFormBasis {g : ℕ} (G : GaussField₂ p g) (m : ℕ) where
  H0 : Subgroup (padicInertiaSubgroup p)
  H0_open : IsOpen (H0 : Set (padicInertiaSubgroup p))
  h : ℕ
  ρ : H0 →* ((Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p]))
  ρ_cont : ∀ a, Continuous fun σ : H0 => ρ σ a
  c : Fin g → Fin h → ℂ_[p]
  b : Fin m → Fin h → ℂ_[p]
  w : Fin m → ℤ
  c_ne : c ≠ 0
  c_wt : ∀ (σ : H0) k a, form (c k) (ρ σ a) = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form (c k) a
  b_wt : ∀ (σ : H0) i a, form (b i) (ρ σ a) =
    chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w i * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form (b i) a
  ind : LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b)
  span : Submodule.span ℂ_[p] (Set.range c ∪ Set.range b) = ⊤
  sep : ∀ a, (∀ k, form (c k) a = 0) → (∀ i, w i ≠ 0 → form (b i) a = 0) → a = 0

namespace LatticeWithFormBasis
variable {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)
def β : Fin (m + 1) → (Fin B.h → ℤ_[p]) → G.CC := consLinearForms G B.c B.b
def wt : Fin (m + 1) → ℤ := Fin.cons 1 B.w
def ac (Y : Gal G B.H0) (σ : Y.Γ) (a : Fin B.h → ℤ_[p]) : Fin B.h → ℤ_[p] := B.ρ ⟨Y.res σ, Y.res_mem σ⟩ a
end LatticeWithFormBasis

variable (p)

def GaloisTheoryStatement : Prop := 3 ≤ p → ∀ (g : ℕ) (G : GaussField₂ p g) (H0 : Subgroup (padicInertiaSubgroup p)), 0 < g →
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → Nonempty (Gal G H0)

def ConstantIndependentOfOpenSubgroup : Prop := 3 ≤ p → ∀ (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) → ∀ (w : ℤ), w ≠ 0 →
    ∀ (r : ℕ) (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))), (∀ v, Continuous fun σ : H => ρ σ v) →
    ∃ cT : ℝ, ∀ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ (o : ℂ_[p]) (ε : ℝ), (∀ σ : H, (σ : padicInertiaSubgroup p) ∈ U → (∀ v, ρ σ v - v ∈ pA p r ν) →
        ‖chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

def CharacterTranslationIsometric : Prop := ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (k0 : Fin g), B.c k0 ≠ 0 →
    ∀ r, GenericAtAllScales B.β r → ∃ m' : ℕ, ∀ (k : ℕ) (ν : PS m G.CC → ℝ), IsMultiplicativeSpectralNorm B.β (pr p (m' + k : ℕ) r) ν →
    ∀ (T : Finset (Fin B.h → ℤ)) (x : (Fin B.h → ℤ) → G.CC) (y : Fin B.h → ℂ_[p]),
      (∀ a ∈ T, x a ∈ Subring.closure (Set.range G.io ∪ G.θ '' {k | k = k0 ∨ B.c k = 0})) →
      (∀ l, ‖y l - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) →
      ν (∑ a ∈ T, MvPowerSeries.C (G.io (∏ l, y l ^ a l) * x a) * br B.β fun l => (a l : ℤ_[p])) =
        ν (∑ a ∈ T, MvPowerSeries.C (x a) * br B.β fun l => (a l : ℤ_[p]))

def WeightZeroOneDecomposition : Prop := ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ),
    IsOpen (H : Set Y.Γ) → ∃ CF : ℝ, 1 ≤ CF ∧ ∀ r, GenericAtAllScales B.β r → ∃ m' : ℕ, ∀ (k : ℕ) (ν : PS m G.CC → ℝ),
    IsMultiplicativeSpectralNorm B.β (pr p (m' + k : ℕ) r) ν →
    (∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ i, ν (MvPowerSeries.pderiv (R := G.CC) i u) ≤ CF * ν u) ∧
    ∀ (T : Finset (Fin B.h → ℤ_[p])) (u : (Fin B.h → ℤ_[p]) → PS m G.CC),
      (∀ a ∈ T, u a ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k)) → (∀ a ∈ T, ∀ a' ∈ T, a - a' ∈ pA p B.h k → a = a') →
      ∀ a ∈ T, ν (u a) ≤ CF * ν (∑ a' ∈ T, br B.β a' * u a')

def AlmostInvariantLowLevelBound : Prop := 3 ≤ p → ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ) (C0 : ℝ),
    IsOpen (H : Set Y.Γ) → ∃ cR : ℝ, 1 ≤ cR ∧ ∀ (r : Fin (m + 1) → ℝ) (ν : PS m G.CC → ℝ), Gen B.β r → IsMultiplicativeSpectralNorm B.β r ν →
    (∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ i, ν (MvPowerSeries.pderiv (R := G.CC) i u) ≤ C0 * ν u) →
    ∃ ν1 : ℕ, ∀ (k j : ℕ) (a : Fin B.h → ℤ_[p]), j + ν1 ≤ k → a ∉ pA p B.h (j + 1) →
      ∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, v ≠ 0 → ∀ ε : ℝ,
      (∀ σ ∈ H, ∀ t, B.ac Y σ a - a = (p : ℤ_[p]) ^ k • t →
        ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) ≤ ε * ν v ^ 2) → ν u ≤ cR * ε * ν v

def AxDescentStatement : Prop := ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ),
    IsOpen (H : Set Y.Γ) → ∀ (r : Fin (m + 1) → ℝ) (ν : PS m G.CC → ℝ), Gen B.β r → IsMultiplicativeSpectralNorm B.β r ν →
    ∀ x ∈ GroupRingImage₂ B.β Set.univ Set.univ, ∀ y ∈ GroupRingImage₂ B.β Set.univ Set.univ, y ≠ 0 → ∀ δ η : ℝ, 0 < η →
      (∀ σ ∈ H, Y.res σ = 1 → ν (Y.act B.wt σ x * y - x * Y.act B.wt σ y) ≤ δ * ν y ^ 2) →
      ∃ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∃ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, v ≠ 0 ∧
        ν (x * v - y * u) ≤ max ((p : ℝ) ^ 2 * δ) η * ν y * ν v

def AlmostInvariantFromLowLevel : Prop := 3 ≤ p → ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ),
    IsOpen (H : Set Y.Γ) → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ e : ℕ, ∀ r, GenericAtAllScales B.β r → ∃ n1 : ℕ,
    ∀ (t t' : ℕ) (ν : PS m G.CC → ℝ) (κ : G.CC), t ≤ t' → IsMultiplicativeSpectralNorm B.β (pr p (n1 + t' : ℕ) r) ν → κ ≠ 0 →
    ∀ x ∈ CharacterSumFunctions B.β Set.univ (pr p (n1 + t' : ℕ) r), ∀ y ∈ CharacterSumFunctions B.β Set.univ (pr p (n1 + t' : ℕ) r), y ≠ 0 →
      ν x ≤ ‖κ‖ * ν y →
      (∀ σ ∈ H, ν (Y.act B.wt σ x * y - x * Y.act B.wt σ y) ≤ ε * ‖κ‖ * ν y ^ 2) →
      ∃ x0 ∈ GroupRingImage₂ B.β Set.univ Set.univ, ∃ y0 ∈ GroupRingImage₂ B.β Set.univ Set.univ, y0 ≠ 0 ∧
        ν (x ^ p ^ e * sc p t y0 - MvPowerSeries.C (κ ^ p ^ e) * y ^ p ^ e * sc p t x0) ≤
          (p : ℝ)⁻¹ * (‖κ‖ * ν y) ^ p ^ e * ν (sc p t y0)

def FractionFieldNormCompletion : Prop := ∀ (R : Type) [CommRing R] (ν : R → ℝ), (∀ f g, ν (f * g) = ν f * ν g) →
    (∀ f g, ν (f + g) ≤ max (ν f) (ν g)) → (∀ f, 0 ≤ ν f) → (∀ f, ν f = 0 ↔ f = 0) → (∃ f, ν f ≠ 0 ∧ ν f ≠ 1) →
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E) (j : R →+* E),
      (∀ f, ‖j f‖ = ν f) ∧ (∀ (z : E) (η : ℝ), 0 < η → ∃ f g : R, g ≠ 0 ∧ ‖z - j f / j g‖ < η) ∧
      ∀ φ : R →+* R, (∀ f, ν (φ f) = ν f) → ∃ ψ : E →+* E, (∀ z, ‖ψ z‖ = ‖z‖) ∧ ∀ f, ψ (j f) = j (φ f)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent
