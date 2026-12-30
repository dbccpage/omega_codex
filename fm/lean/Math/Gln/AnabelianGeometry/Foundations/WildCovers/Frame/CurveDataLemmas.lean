import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.SingleFormStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Statement


noncomputable section

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

def IsConstantExtensionAlong {E E' F F' : Type} [Field E] [Field E'] [Field F] [Field F'] [Algebra E F]
    [Algebra E' F'] (j : E →+* E') (ι : F →+* F') : Prop :=
  (∀ c : E, ι (algebraMap E F c) = algebraMap E' F' (j c)) ∧
    IntermediateField.adjoin E' (Set.range ι) = ⊤ ∧
    ∀ s : Finset F, LinearIndependent E (fun x : s => (x : F)) →
      LinearIndependent E' (fun x : s => ι x)

def OrbitNewForms {k FX FZ : Type} [Field k] [Field FX] [Algebra k FX] [Field FZ] [Algebra k FZ]
    [Algebra FX FZ] [IsScalarTower k FX FZ] (q N : ℕ) (c : CycCov (k := k) (F := FX) N FZ) :
    Submodule k (KaehlerDifferential k FZ) :=
  Submodule.span k {ω | ∃ j : ℕ, 0 < j ∧ j < N ∧
    (∃ i : ℕ, (j : ZMod N) = (q : ZMod N) ^ i ∨ (j : ZMod N) = -(q : ZMod N) ^ i) ∧
    ∃ η, FormIn ((j : ℤ) • c.D) η ∧ ω = c.y ^ j • pull FZ η}



variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

def CyclicCoverOrbitHypotheses (q : ℕ) (k FX FZ : Type) [Field k] [Field FX] [Algebra k FX] [Field FZ]
    [Algebra k FZ] [Algebra FX FZ] [IsScalarTower k FX FZ] (gX N h : ℕ) (JJ : Finset (ZMod N))
    (c : CycCov (k := k) (F := FX) N FZ) (σ : ConstantPreservingAut₃ k FZ) (ζ : k) : Prop :=
  IsAlgClosed k ∧ CharP k q ∧ q.Prime ∧ (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) ∧
    IsFunField k FX ∧ IsFunField k FZ ∧ IsGenus k FX (gX : ℤ) ∧ 20 ≤ gX ∧ 2 * gX + 1 < q ∧
    1 < N ∧ N.Coprime (2 * q) ∧
    (∀ j : ZMod N, j ∈ JJ ↔ ∃ i : ℕ, j = (q : ZMod N) ^ i ∨ j = -(q : ZMod N) ^ i) ∧
    h = JJ.card * (gX - 1) ∧ c.D.deg = 0 ∧ (∀ n : ℕ, 0 < n → n < N → n • c.D ∉ Prin k FX) ∧
    CartierInjectiveOnOrbit (k := k) q c.D ∧
    (∀ ι : ConstantPreservingAut₃ k FX, (∀ a : k, ι.σ (algebraMap k FX a) = algebraMap k FX a) →
      (∀ x : FX, ι.σ (ι.σ x) = x) → (∃ x : FX, ι.σ x ≠ x) → ¬ ∃ g : FX, ι.σ c.f = c.f * g ^ N) ∧
    (∀ κ : ℕ, 1 ≤ κ → κ ≤ 3 → ∀ β : ConstantPreservingAut₃ k FX,
      (∀ a : k, β.σ (algebraMap k FX a) = algebraMap k FX (a ^ (q ^ κ))) →
      ¬ ∃ g : FX, β.σ c.f = c.f ^ (q ^ κ) * g ^ N) ∧
    IsNonHyperelliptic k FX ∧ IsPrimitiveRoot ζ N ∧ (∀ a : k, σ.σ (algebraMap k FZ a) = algebraMap k FZ a) ∧
    (∀ a : FX, σ.σ (algebraMap FX FZ a) = algebraMap FX FZ a) ∧
    σ.σ c.y = algebraMap k FZ ζ * c.y

def OrbitFormsDimension (q : ℕ) : Prop :=
  ∀ (k FX FZ : Type) [Field k] [Field FX] [Algebra k FX] [Field FZ] [Algebra k FZ]
    [Algebra FX FZ] [IsScalarTower k FX FZ] (gX N h : ℕ) (JJ : Finset (ZMod N))
    (c : CycCov (k := k) (F := FX) N FZ) (σ : ConstantPreservingAut₃ k FZ) (ζ : k),
    CyclicCoverOrbitHypotheses q k FX FZ gX N h JJ c σ ζ →
    (∀ ω ∈ OrbitNewForms q N c, FormIn 0 ω) ∧ Module.finrank k (OrbitNewForms q N c) = h

def OrbitFormsCartierInjective (q : ℕ) : Prop :=
  ∀ (k FX FZ : Type) [Field k] [Field FX] [Algebra k FX] [Field FZ] [Algebra k FZ]
    [Algebra FX FZ] [IsScalarTower k FX FZ] (gX N h : ℕ) (JJ : Finset (ZMod N))
    (c : CycCov (k := k) (F := FX) N FZ) (σ : ConstantPreservingAut₃ k FZ) (ζ : k),
    CyclicCoverOrbitHypotheses q k FX FZ gX N h JJ c σ ζ →
    ∀ C : KaehlerDifferential k FZ →+ KaehlerDifferential k FZ, IsCartier q C →
      (∀ ω ∈ OrbitNewForms q N c, C ω ∈ OrbitNewForms q N c) ∧ ∀ ω ∈ OrbitNewForms q N c, C ω = 0 → ω = 0

def OrbitFormsBasePointFree (q : ℕ) : Prop :=
  ∀ (k FX FZ : Type) [Field k] [Field FX] [Algebra k FX] [Field FZ] [Algebra k FZ]
    [Algebra FX FZ] [IsScalarTower k FX FZ] (gX N h : ℕ) (JJ : Finset (ZMod N))
    (c : CycCov (k := k) (F := FX) N FZ) (σ : ConstantPreservingAut₃ k FZ) (ζ : k),
    CyclicCoverOrbitHypotheses q k FX FZ gX N h JJ c σ ζ →
    ∀ W : HPlace k FZ, ∃ ω ∈ OrbitNewForms q N c, ¬ FormIn (-(Finsupp.single W 1)) ω

def OrbitFormsRatiosGenerate (q : ℕ) : Prop :=
  ∀ (k FX FZ : Type) [Field k] [Field FX] [Algebra k FX] [Field FZ] [Algebra k FZ]
    [Algebra FX FZ] [IsScalarTower k FX FZ] (gX N h : ℕ) (JJ : Finset (ZMod N))
    (c : CycCov (k := k) (F := FX) N FZ) (σ : ConstantPreservingAut₃ k FZ) (ζ : k),
    CyclicCoverOrbitHypotheses q k FX FZ gX N h JJ c σ ζ →
    IntermediateField.adjoin k {a : FZ | ∃ ω ∈ OrbitNewForms q N c, ∃ ω' ∈ OrbitNewForms q N c,
      ω' ≠ 0 ∧ ω = a • ω'} = ⊤

def NoCommutingLowFrobeniusSemilinearAut (q : ℕ) : Prop :=
  ∀ (k FX FZ : Type) [Field k] [Field FX] [Algebra k FX] [Field FZ] [Algebra k FZ]
    [Algebra FX FZ] [IsScalarTower k FX FZ] (gX N h : ℕ) (JJ : Finset (ZMod N))
    (c : CycCov (k := k) (F := FX) N FZ) (σ : ConstantPreservingAut₃ k FZ) (ζ : k),
    CyclicCoverOrbitHypotheses q k FX FZ gX N h JJ c σ ζ →
    ∀ κ : ℕ, 1 ≤ κ → κ ≤ 3 → ∀ β : ConstantPreservingAut₃ k FZ,
      (∀ a : k, β.σ (algebraMap k FZ a) = algebraMap k FZ (a ^ (q ^ κ))) →
      ¬ ∀ x : FZ, β.σ (σ.σ x) = σ.σ (β.σ x)

def CoverNotHyperelliptic (q : ℕ) : Prop :=
  ∀ (k FX FZ : Type) [Field k] [Field FX] [Algebra k FX] [Field FZ] [Algebra k FZ]
    [Algebra FX FZ] [IsScalarTower k FX FZ] (gX N h : ℕ) (JJ : Finset (ZMod N))
    (c : CycCov (k := k) (F := FX) N FZ) (σ : ConstantPreservingAut₃ k FZ) (ζ : k),
    CyclicCoverOrbitHypotheses q k FX FZ gX N h JJ c σ ζ → IsNonHyperelliptic k FZ

end Y
end PadicSections

end
