import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.CyclotomicKernelCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def gaussNormTerm (m : ℕ) (c : ℤ → Qp p) (i : ℤ) : ℝ := ‖c i‖ * (p : ℝ) ^ (-(i : ℝ) / (p : ℝ) ^ m)

def IsTwoSidedSeries (m : ℕ) (c : ℤ → Qp p) : Prop :=
  (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ i, c i ∈ E) ∧ (∀ i, ‖c i‖ ≤ 1) ∧
    Tendsto (gaussNormTerm m c) cofinite (𝓝 0)

def mul (a b : ℤ → Qp p) (n : ℤ) : Qp p := ∑' i, a i * b (n - i)

def bin (x : ℤ_[p]) (k : ℤ) : Qp p :=
  if k < 0 then 0 else algebraMap ℚ_[p] (Qp p)
    ((∏ j ∈ Finset.range k.toNat, ((x : ℚ_[p]) - j)) / (k.toNat.factorial : ℚ_[p]))

def logCyclotomicInt₂ (g : Γ p) : ℤ_[p] := if h : ‖logEps g‖ ≤ 1 then ⟨logEps g, h⟩ else 0

variable {d : ℕ}

def act (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)) (u : ℤ) (g : Γ p) (x : Fin d → ℤ → Qp p) : Fin d → ℤ → Qp p :=
  fun k => mul (bin ((u : ℤ_[p]) * logCyclotomicInt₂ g)) fun i => ∑ l, ρ g k l * x l i

def IsTwoSidedSeriesCocycle (m : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)) (u : ℤ)
    (c : Γ p → Fin d → ℤ → Qp p) : Prop :=
  (∀ g ∈ H, ∀ k, IsTwoSidedSeries m (c g k)) ∧ (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + act ρ u a (c b)) ∧
    ∀ g₀ ∈ H, ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ k i, gaussNormTerm m (c g k - c g₀ k) i ≤ ε

def IsTwoSidedSeriesCoboundary (m : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)) (u : ℤ)
    (c : Γ p → Fin d → ℤ → Qp p) : Prop :=
  ∃ x : Fin d → ℤ → Qp p, (∀ k, IsTwoSidedSeries m (x k)) ∧ ∀ g ∈ H, c g = act ρ u g x - x

def spec (z : Roots p) (n : ℕ) (x : ℤ → Qp p) : Qp p := ∑' i, x i * (z.ζ n - 1) ^ i

def specializedCocycle (z : Roots p) (n : ℕ) (c : Γ p → Fin d → ℤ → Qp p) : Γ p → Fin d → Qp p := fun g k => spec z n (c g k)

def rep (z : Roots p) (n : ℕ) (u : ℤ) (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)) : Γ p → Module.End (Qp p) (Fin d → Qp p) :=
  fun g => (z.e (.ofAdd ((u : ℚ_[p]) * logEps g / (p : ℚ_[p]) ^ n)) : Qp p) • (ρ g).mulVecLin

def IsLat (H : Subgroup (Γ p)) (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)) : Prop :=
  (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ g k l, ρ g k l ∈ E) ∧
    (∀ g ∈ H, ∀ k l, ‖ρ g k l‖ ≤ 1) ∧ (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) ∧ ρ 1 = 1 ∧
    ∀ k l, ContinuousOn (fun g => ρ g k l) H

def IsO (f : ℕ) (a : Qp p) : Prop := ‖a‖ ≤ 1 ∧ ∀ g : Γ p, Over f g 0 → g a = a

def dual (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)) : Γ p → Matrix (Fin d) (Fin d) (Qp p) :=
  fun g => (epsL g : Qp p) • (ρ g)⁻¹.transpose

def cup (z : Roots p) (n : ℕ) (u : ℤ) (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)) (c c' : Γ p → Fin d → Qp p)
    (g h : Γ p) : Qp p :=
  ∑ k, c g k * rep z n (-u) (dual ρ) g (c' h) k

def TwoSidedCocycleOperation : Prop :=
  ∀ (f : ℕ) (z : Roots p), 7 ≤ p → 0 < f →
  ∃ (star : Subgroup (Γ p) → ℕ → (d : ℕ) → (Γ p → Matrix (Fin d) (Fin d) (Qp p)) → ℤ → Qp p →
      (Γ p → Fin d → ℤ → Qp p) → Γ p → Fin d → ℤ → Qp p)
    (m₀ : Subgroup (Γ p) → (d : ℕ) → (Γ p → Matrix (Fin d) (Fin d) (Qp p)) → ℕ),
  ∀ (H : Subgroup (Γ p)) (d : ℕ) (ρ : Γ p → Matrix (Fin d) (Fin d) (Qp p)), IsExt f H → IsLat H ρ →
  ∀ m ≥ m₀ H d ρ, ∀ u : ℤ, (u = 1 ∨ u = -1) →
    (∀ a c, IsO f a → IsTwoSidedSeriesCocycle m H ρ u c → IsTwoSidedSeriesCocycle m H ρ u (star H m d ρ u a c)) ∧
    (∀ a c, IsO f a → IsTwoSidedSeriesCoboundary m H ρ u c → IsTwoSidedSeriesCoboundary m H ρ u (star H m d ρ u a c)) ∧
    (∀ a c c', IsO f a → IsTwoSidedSeriesCocycle m H ρ u c → IsTwoSidedSeriesCocycle m H ρ u c' →
      IsTwoSidedSeriesCoboundary m H ρ u (star H m d ρ u a (c + c') - star H m d ρ u a c - star H m d ρ u a c')) ∧
    (∀ a c (r : ℤ → Qp p), IsO f a → IsTwoSidedSeriesCocycle m H ρ u c → IsTwoSidedSeries m r →
      IsTwoSidedSeriesCoboundary m H ρ u (star H m d ρ u a (fun g k => mul r (c g k)) - fun g k => mul r (star H m d ρ u a c g k))) ∧
    (∀ a b c, IsO f a → IsO f b → IsTwoSidedSeriesCocycle m H ρ u c →
      IsTwoSidedSeriesCoboundary m H ρ u (star H m d ρ u (a + b) c - star H m d ρ u a c - star H m d ρ u b c)) ∧
    (∀ (a : ℤ_[p]) c, IsTwoSidedSeriesCocycle m H ρ u c → IsTwoSidedSeriesCoboundary m H ρ u (star H m d ρ u (a : Qp p) c - (a : Qp p) • c)) ∧
    (∀ a b c, IsO f a → IsO f b → IsTwoSidedSeriesCocycle m H ρ u c →
      IsTwoSidedSeriesCoboundary m H ρ u (star H m d ρ u (a * b) c - star H m d ρ u a (star H m d ρ u b c))) ∧
    (∀ a c, IsO f a → IsTwoSidedSeriesCocycle m H ρ u c → IsTwoSidedSeriesCoboundary (m + 1) H ρ u (star H (m + 1) d ρ u a c - star H m d ρ u a c)) ∧
    (∀ (d' : ℕ) (ρ' : Γ p → Matrix (Fin d') (Fin d') (Qp p)) (T : Matrix (Fin d') (Fin d) (Qp p)),
      IsLat H ρ' → (∀ k l, ‖T k l‖ ≤ 1) → (∀ g ∈ H, T * ρ g = ρ' g * T) → ∀ a c, IsO f a → IsTwoSidedSeriesCocycle m H ρ u c →
        ∀ m' ≥ max m (m₀ H d' ρ'), IsTwoSidedSeriesCoboundary m' H ρ' u (star H m' d' ρ' u a (fun g k i => ∑ l, T k l * c g l i) -
          fun g k i => ∑ l, T k l * star H m d ρ u a c g l i)) ∧
    (∀ a c, IsO f a → IsTwoSidedSeriesCocycle m H ρ u c → ∀ n > m, ∀ (τ : ZMod f) (s : Γ p), Over f s (τ - n) →
      KerExpStar H (rep z n u ρ) (idem p f τ) (specializedCocycle z n (star H m d ρ u a c) - s a • specializedCocycle z n c)) ∧
    (∀ a c c', IsO f a → IsTwoSidedSeriesCocycle m H ρ u c → IsTwoSidedSeriesCocycle m H (dual ρ) (-u) c' → ∀ n > m,
      ∃ w : Γ p → Qp p, ContinuousOn w H ∧ ∀ g ∈ H, ∀ h ∈ H,
        cup z n u ρ (specializedCocycle z n (star H m d ρ u a c)) (specializedCocycle z n c') g h -
          cup z n u ρ (specializedCocycle z n c) (specializedCocycle z n (star H m d (dual ρ) (-u) a c')) g h =
            (epsL g : Qp p) * w h - w (g * h) + w g)

end
end ArtinGalois.CyclotomicKernelCohomology
