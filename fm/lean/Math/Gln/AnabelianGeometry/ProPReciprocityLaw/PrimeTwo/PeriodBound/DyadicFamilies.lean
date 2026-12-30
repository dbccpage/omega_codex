import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.DiscSteps
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two

open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (pd partialDerivAt)

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ}

namespace Dyadic

theorem localizedIntegers_le_two_mul (K : IntermediateField ℚ ℂ) (b : ℕ) : IntegersAwayFrom₂ K b ≤ IntegersAwayFrom₂ K (2 * b) := by
  refine Subring.closure_le.2 (Set.insert_subset ?_ fun _ h => Subring.subset_closure (.inr h))
  have e : (b : ℂ)⁻¹ = 2 * ((2 * b : ℕ) : ℂ)⁻¹ := by push_cast; ring
  exact e ▸ (IntegersAwayFrom₂ K (2 * b)).mul_mem (ofNat_mem _ 2) (Subring.subset_closure (.inl rfl))

variable (Φ : Raw K₀ n g)

abbrev invertTwo : Raw K₀ n g :=
  { Φ with b := 2 * Φ.b, d := Φ.d.map (Subring.inclusion (localizedIntegers_le_two_mul K₀ Φ.b)) }

def hasse (β : Fin n →₀ ℕ) (f : BaseFunction Φ) : BaseFunction Φ := fun τ => MvPowerSeries.coeff β (Φ.ser τ (MumfordTateTateForms.LG.ext Φ f))

def cover (K : IntermediateField ℚ ℂ) (N : ℕ) : Subring (BaseFunction Φ) :=
  LevelRing (invertTwo Φ) K N ⊓ (integralClosure (RegK Φ K) (BaseFunction Φ)).toSubring

structure IsModel (l : ℕ) : Prop where
  fam : (invertTwo Φ).Fam l
  odd : Odd Φ.b
  etale : ∃ A u w : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)), A.Monic ∧
    u * A + w * A.derivative = Polynomial.C Φ.d ∧
    ∀ y ∈ Φ.T, A.eval₂ (MvPolynomial.aeval (Φ.y y)).toRingHom (Φ.a y) = 0
  wr : ∀ k i j, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z,
    pd k (Φ.θ i y) z * Φ.θ j y z - Φ.θ i y z * pd k (Φ.θ j y) z =
      ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)
  hs : ∀ k k' i, ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ z,
    Φ.θ i y z * pd k (pd k' (Φ.θ i y)) z - pd k (Φ.θ i y) z * pd k' (Φ.θ i y) z =
      ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)
  conn : ∀ ν, ∃ c : Mx g Φ.Reg, ∀ y ∈ Φ.T, ∀ i j,
    partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (c i s).1 y * Φ.per y s j

def ActsFreely (K : IntermediateField ℚ ℂ) (N : ℕ) : Prop :=
  ∀ σ : LevelRing (invertTwo Φ) K N ≃+* LevelRing (invertTwo Φ) K N, MumfordTateTateForms.LG.Over (invertTwo Φ) K σ →
    ∀ (F : Type) [Field F] (φ : cover Φ K N →+* F), (2 : F) = 0 →
      (∀ f : cover Φ K N, f.1 = (fun τ : Φ.T => Φ.a τ) → φ f = 0) →
      (∀ f f' : cover Φ K N, f'.1 = (σ ⟨f.1, f.2.1⟩).1 → φ f' = φ f) → σ = 1

end Dyadic

open Two.Dyadic

structure IsDyadicFamily (Φ : Raw K₀ n g) (l : ℕ) : Prop extends IsModel Φ l where
  jets : ∀ K ≥ K₀, FiniteDimensional ℚ K → ∀ ν m i α, dz Φ (l ^ ν) m i α ∈ cover Φ K (l ^ ν)
  hasse_mem : ∀ K ≥ K₀, FiniteDimensional ℚ K → ∀ ν β, ∀ f ∈ cover Φ K (l ^ ν),
    hasse Φ β f ∈ cover Φ K (l ^ ν)
  actsFreely : ∀ K ≥ K₀, FiniteDimensional ℚ K → ∀ ν, ActsFreely Φ K (l ^ ν)

def DyadicPeriodBound : Prop :=
  ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), IsDyadicFamily Φ l →
    0 < g → ∀ (io : ℂ →+* ℂ_[2]) (z : Fin n → ℂ) (x : Fin n → ℂ_[2])
      (A : ProP.Bound.Approximation x) (d Θ : ℕ), Φ.Good io z → ‖io (Φ.a z)‖ < 1 → Φ.Near io z x →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d →
      ∃ C : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (δ ρ : ℕ) (e : TensorCoordinates₂ g δ ℤ)
        (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x)))
        (q : TensorCoordinates₂ g δ ℤ_[l] →ₗ[ℤ_[l]] Fin ρ → ℤ_[l]),
        MumfordTateTateForms.ee (1 / (16 * l)) ∈ K → (∀ i, x i ∈ closure (io '' K)) → (invertTwo Φ).Seeded l K z e →
        (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[2]
          ((fun w s => (w s : ℂ_[2])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x)))) →
        (∀ᶠ j in A.filter, ∃ c : ℕ, l ^ c ≤ A.scale j ^ (Θ * (δ + 1)) ∧ ∀ v : Fin ρ → ℤ_[l],
          (l : ℤ_[l]) ^ c • v ∈ Submodule.span ℤ_[l]
            ((fun γ : Mx g ℤ_[l] => q (act γ e)) '' Φ.Gal io K z (A.point j))) →
        ρ ≤ C * (δ + 1) ^ d * Module.finrank (Φ.Kx io K z x) U

def DyadicSpecialisations : Prop :=
  ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), IsDyadicFamily Φ l →
    ∀ (ι : ℂ ≃+* ℂ_[2]) (z : Fin n → ℂ) (x : Fin n → ℂ_[2]) (A : ProP.Bound.Approximation x),
      z ∈ Φ.T → FiniteDimensional ℚ (Φ.fld z) → Φ.Good ι.toRingHom z → ‖ι (Φ.a z)‖ < 1 →
      Φ.Near ι.toRingHom z x → (∀ i, IsAlgebraic ℚ_[2] (x i)) →
      ∃ (Ψ : Index.Specialisations ι (Set.range (ι.symm ∘ x))) (G : Finset ℂ), Ψ.filter = A.filter ∧
        Ψ.scale = A.scale ∧ ↑G ⊆ ProP.Count.algebraicOver (Set.range (ι.symm ∘ x)) ∧ ∀ᶠ j in A.filter,
        ∀ σ ∈ Index.decompositionSet G (Ψ.map j), ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K →
          (∀ c ∈ K, σ c = c) → ∀ γ : Mx g ℤ_[l],
          Φ.Sends (fun F => ι (σ (ι.symm (Φ.val ι.toRingHom z x F)))) (Φ.val ι.toRingHom z x) γ →
          γ ∈ Φ.Gal ι.toRingHom K z (A.point j)

end MainClauses.AnabelianReciprocity.ProP.Two
