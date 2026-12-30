import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Implications
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberPointsTangent
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies

def logDirectionalDerivative {σ K : Type} [CommRing K] (lam : σ → K) (a : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun m => ∑ᶠ i, lam i * (((m i + 1 : ℕ) : K) * a (m + Finsupp.single i 1) + ((m i : ℕ) : K) * a m)

def lamHom {σ : Type} [Fintype σ] (π : Γ p → σ → ℤ_[p]) (lam : σ → Qp p) (g : Γ p) : Qp p :=
  ∑ i, lam i * ((π g i : ℚ_[p]) : Qp p)

def Tangent {f : ℕ} {σ : Type} [Fintype σ] (L : Layer p f σ) (τ : ZMod f) (lam : σ → Qp p) : Prop :=
  ∀ w s, Over f s τ → wtHom (lamHom (L.π w) lam) s = 0

def dn {U : Type} [AddCommGroup U] [Module (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (μ : Γ p → (Qp p)ˣ)
    (l : Γ p → Qp p) : Γ p → Module.End (Qp p) (U × U) :=
  fun g => (μ g : Qp p) • LinearMap.prod ((ρ g).comp (LinearMap.fst _ _ _))
    ((ρ g).comp (LinearMap.snd _ _ _) + l g • (ρ g).comp (LinearMap.fst _ _ _))

def DerFam {U : Type} [AddCommGroup U] [Module (Qp p) U] {σ : Type} (H : Subgroup (Γ p)) (lam : σ → Qp p)
    (c : Chars p σ → Γ p → U) (χ : Chars p σ) (c' : Γ p → U) : Prop :=
  ∀ g ∈ H, ∀ (φ : Module.Dual (Qp p) U) (a : MvPowerSeries σ (Qp p)), (∀ χ', φ (c χ' g) = ev a χ') →
    φ (c' g) = ev (logDirectionalDerivative lam a) χ

def FamFibreD : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ)
    (χ : Chars p σ) (lam : σ → Qp p), 0 < f → IsRep L.H ρ → Tri L.H ρ η →
    (∀ i, ∃ g ∈ L.H, (η i * L.μ χ) g ≠ epsL g) →
      ∀ b ∈ Z1 L.H (dn ρ (L.μ χ) (lamHom (L.π L.w₀) lam)), ∃ (k : ℕ) (cs : Fin k → Chars p σ → Γ p → U)
        (cs' : Fin k → Γ p → U) (s s' : Fin k → Qp p),
        (∀ j, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs j)) ∧ (∀ j, DerFam L.H lam (cs j) χ (cs' j)) ∧
        b - (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) ∈
          B1 L.H (dn ρ (L.μ χ) (lamHom (L.π L.w₀) lam))

def Hol93D : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (τ : ZMod f) (χ₀ : Chars p σ) (r : ℝ)
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ), 0 < f → IsRep L.H ρ → Tri L.H ρ η → 0 < r → r < 1 →
    ∃ (M : ℕ) (q : Chars p σ → (Γ p → U) →ₗ[Qp p] Fin M → Qp p),
      (∀ χ ∈ L.coset {τ} χ₀ ∩ ball r, ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)),
        (q χ c = 0 ↔ KerExpStar L.H (twist ρ (L.μ χ)) (idem p f τ) c)) ∧
      ∀ χ ∈ L.coset {τ} χ₀ ∩ ball r, ∀ lam, Tangent L τ lam → ∀ (k : ℕ) (cs : Fin k → Chars p σ → Γ p → U)
        (cs' : Fin k → Γ p → U) (s s' : Fin k → Qp p) (a : Fin k → Fin M → MvPowerSeries σ (Qp p)),
        (∀ j, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs j)) → (∀ j, DerFam L.H lam (cs j) χ (cs' j)) →
        (∀ j i, ConvOn r (a j i) ∧ ∀ χ' ∈ L.coset {τ} χ₀ ∩ ball r, q χ' (cs j χ') i = ev (a j i) χ') →
        (KerExpStar L.H (dn ρ (L.μ χ) (lamHom (L.π L.w₀) lam)) (idem p f τ)
            (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) ↔
          (∑ j, s j • q χ (cs j χ) = 0 ∧ ∀ i, ∑ j, (s' j * q χ (cs j χ) i + s j * ev (logDirectionalDerivative lam (a j i)) χ) = 0))
end
end ArtinGalois.DualNumberPointsTangent
