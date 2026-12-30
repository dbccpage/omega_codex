import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.FrobeniusAnnulusCircle
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def IsZeta (z : Fl p) : Prop := ∀ n : ℕ, (((iterateFrobeniusEquiv (Fl p) p n).symm z).untilt : ℂ_[p]) ^ p ^ n = 1 ∧
  ∀ m < n, (((iterateFrobeniusEquiv (Fl p) p n).symm z).untilt : ℂ_[p]) ^ p ^ m ≠ 1

def varpi (z : Fl p) : Fl p := ((iterateFrobeniusEquiv (Fl p) p 1).symm (z - 1)) ^ (p - 1)

def ratio (z : Fl p) (g : Γ p) : (Fl p)ˣ := Classical.epsilon fun v : (Fl p)ˣ => varpi z = σF g (varpi z) * v

abbrev Circ (p : ℕ) [Fact p.Prime] : Type := ℤ →₀ Fl p

def untwistedCircleAction (z : Fl p) (g : Γ p) (x : Circ p) : Circ p :=
  Finsupp.sum x fun n a => Finsupp.single n (σF g a * (((ratio z g) ^ n : (Fl p)ˣ) : Fl p))

def circleMulXPow (z : Fl p) (k : ℕ) (x : Circ p) : Circ p := Finsupp.mapDomain (· + (k : ℤ)) (varpi z ^ k • x)

def act (z : Fl p) (c : ℕ) (g : Γ p) (x : Circ p) : Circ p :=
  ∑ k ∈ Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c + 1),
    (((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c).choose k : Fl p) • circleMulXPow z k (untwistedCircleAction z g x)

def Cong (z : Fl p) (c : ℕ) (x y : Circ p) : Prop := ∀ n : ℤ, varpi z ^ c ∣ (x - y) n

def Circ178 : Prop :=
  ∀ z : Fl p, IsZeta z → ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) →
    ∃ G'' : Subgroup (Γ p), G'' ≤ G' ∧ G''.Normal ∧ IsOpen (G'' : Set (Γ p)) ∧ ∃ a : ℕ, ∀ c : ℕ,
      (∀ x, (∀ g ∈ G'', Cong z c (act z c g x) x) → Cong z c (circleMulXPow z a x) 0) ∧
      ∀ y : Γ p → Circ p,
        (∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, Cong z c (y g) (y g₀)) →
        (∀ g ∈ G'', ∀ h ∈ G'', Cong z c (y (g * h)) (y g + act z c g (y h))) →
          ∃ w, ∀ g ∈ G'', Cong z c (circleMulXPow z a (y g)) (act z c g w - w)

def Open178 : Prop :=
  ∀ (R : Type) [CommRing R] (x : R) (M : Type) [AddCommGroup M] [Module R M] [IsAdicComplete (Ideal.span {x}) M]
    (G : Subgroup (Γ p)) (ρ : Γ p → M →ₗ[R] M) (a : ℕ),
    (∀ m : M, x • m = 0 → m = 0) →
    (∀ g ∈ G, ∀ h ∈ G, ρ (g * h) = ρ g ∘ₗ ρ h) → ρ 1 = LinearMap.id →
    (∀ m : M, ∀ k : ℕ, ∀ g₀ ∈ G, ∀ᶠ g in 𝓝[(G : Set (Γ p))] g₀, ρ g m - ρ g₀ m ∈ (Ideal.span {x} ^ k) • (⊤ : Submodule R M)) →
    let Mod := fun (k : ℕ) (m m' : M) => m - m' ∈ (Ideal.span {x} ^ k) • (⊤ : Submodule R M)
    ((∀ m, (∀ g ∈ G, Mod (a + 1) (ρ g m) m) → Mod (a + 1) (x ^ a • m) 0) →
        ∀ m, (∀ g ∈ G, ρ g m = m) → x ^ a • m = 0) ∧
    ((∀ y : Γ p → M, (∀ k, ∀ g₀ ∈ G, ∀ᶠ g in 𝓝[(G : Set (Γ p))] g₀, Mod k (y g) (y g₀)) →
        (∀ g ∈ G, ∀ h ∈ G, Mod (a + 1) (y (g * h)) (y g + ρ g (y h))) →
          ∃ w, ∀ g ∈ G, Mod (a + 1) (x ^ a • y g) (ρ g w - w)) →
      ∀ y : Γ p → M, (∀ k, ∀ g₀ ∈ G, ∀ᶠ g in 𝓝[(G : Set (Γ p))] g₀, Mod k (y g) (y g₀)) →
        (∀ g ∈ G, ∀ h ∈ G, y (g * h) = y g + ρ g (y h)) → ∃ w, ∀ g ∈ G, x ^ a • y g = ρ g w - w)
end
end ArtinGalois.FrobeniusAnnulusCircle
