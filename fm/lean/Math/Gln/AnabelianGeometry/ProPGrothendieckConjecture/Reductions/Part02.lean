import Mathlib

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open Matrix TensorProduct
open scoped PadicComplex
section
variable (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
abbrev Gp := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
abbrev Ai := WittVector p (PreTilt 𝓞_ℂ_[p] p)
variable {p}
def te (x : Perfection 𝓞_ℂ_[p] p) : Ai p := .teichmuller p (Perfection.mapMonoidHom p (Ideal.Quotient.mk _).toMonoidHom x)
variable (p) in
structure Pd (R : Type) [NormedCommRing R] [Algebra ℚ_[p] R] where
  ω : Ai p →+* R
  ac : Gp p →* R →ₐ[ℚ_[p]] R
  φ : R →ₐ[ℚ_[p]] R
  cp : CompleteSpace R ∧ IsUltrametricDist R ∧ (∀ (c : ℚ_[p]) (y : R), ‖c • y‖ = ‖c‖ * ‖y‖) ∧ Dense (Submodule.span ℚ_[p] (Set.range ω) : Set R)
  nm : ∀ a (n : ℕ) (I : Ideal (Ai p)), I = Ideal.span {w | PreTilt.coeff 0 (w.coeff 0) = 0} → (a ∈ I ^ n → ‖ω a‖ ≤ (p : ℝ)⁻¹ ^ n) ∧ (‖ω a‖ ≤ (p : ℝ)⁻¹ ^ n → a ∈ I ^ n)
  ga : ∀ g, Isometry (ac g) ∧ ∀ x y, (∀ n, UniformSpace.Completion.map g (x.1 n : ℂ_[p]) = (y.1 n : ℂ_[p])) → ac g (ω (te x)) = ω (te y)
  fr : Continuous φ ∧ ∀ x, φ (ω (te x)) = ω (te x) ^ p ^ 2
def ch (g : PadicAlgCl p ≃+* PadicAlgCl p) : ℚ_[p] := (cyclotomicCharacter _ p g : ℤ_[p])
variable {K : Subfield (PadicAlgCl p)} (r : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* Matrix (Fin 2) (Fin 2) (PadicAlgCl p))
def Nb (T : Gp p → (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) → Prop) : Prop := ∃ c : Finset (PadicAlgCl p), ∀ g σ, (∀ y ∈ c, g y = y) → (∀ y, σ y = g y) → T g σ
def Nl {G : Type} (a : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) (U : Set G) : Prop := ∀ v ≠ 0, ∃ σ ∈ U, ∀ c : PadicAlgCl p, a σ *ᵥ v ≠ c • v
def Pc : Prop := ∃ (R : Type) (_ : NormedCommRing R) (_ : Algebra ℚ_[p] R) (P : Pd p R) (W : Matrix (Fin 2) (Fin 2) (PadicAlgCl p ⊗[ℚ_[p]] R)) (a : _) (I : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)),
  (∀ t ≠ 0, (∀ g, P.ac g t = ch g.toRingEquiv • t) → P.φ t = p ^ 2 • t → W.det ∣ 1 ⊗ₜ t) ∧ (∃ c ≠ (0 : PadicAlgCl p), W.map (Algebra.TensorProduct.map (.id ℚ_[p] _) P.φ) = c • W) ∧ I = {σ | ∀ y, ‖y‖ ≤ 1 → ‖σ y - y‖ < 1} ∧ Nl a I ∧
  ∀ T : _ → _ → _ → Prop, (T = fun g σ b => W * (r σ).map (algebraMap _ _) = Matrix.map b (algebraMap (PadicAlgCl p) _) * W.map (Algebra.TensorProduct.map (.id ℚ_[p] _) (P.ac g))) →
    Nb (fun g σ => T g σ 1) ∧ ∀ g, ∀ σ ∈ I, (∀ y, σ y = g y) → T g σ (a σ)
def Ht : Prop := ∀ h : Gp p, ∃ A : Matrix (Fin 2) (Fin 2) ℂ_[p], IsUnit A ∧ Nb fun g σ => (r σ).map (algebraMap _ _ ∘ h) * A.map (UniformSpace.Completion.map g) = A * diagonal ![1, algebraMap _ _ (ch g.toRingEquiv)]
def Rq : Prop := (∀ δ > 0, ∃ c : Finset (PadicAlgCl p), ∀ σ, (∀ y ∈ c, σ y = y) → ∀ i j, ‖(r σ - 1) i j‖ < δ) ∧
  (∃ N : ℕ, N ≠ 0 ∧ ∀ (O : ValuationSubring (PadicAlgCl p)) σ, (N : PadicAlgCl p)⁻¹ ∈ O → (∀ y ∈ O, IsAlgebraic K y → O.valuation (σ y - y) < 1) → r σ = 1) ∧
  (∀ σ, (r σ).det = algebraMap _ _ (ch σ.toRingEquiv)) ∧ ∀ c : Finset (PadicAlgCl p), Nl r {σ | ∀ y ∈ c, σ y = y}
end
def LG0 : Prop := ∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (K : Subfield (PadicAlgCl p)) [NumberField K] [NumberField.IsTotallyReal K] r r', p ≠ 2 → Odd (Module.finrank ℚ K) → 1 < Module.finrank ℚ K →
  (∀ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ y ∈ K, ‖g y‖ = ‖y‖) → Rq (K := K) r → Rq (K := K) r' → (∀ σ, (∀ y, ‖σ y‖ = ‖y‖) → r' σ = r σ) → Pc r → Ht r →
  ∃ (c : Finset (PadicAlgCl p)) (X : Matrix (Fin 2) (Fin 2) ℂ_[p]), IsUnit X ∧ ∀ σ, (∀ y ∈ c, σ y = y) → (r' σ).map (algebraMap _ _) * X = X * (r σ).map (algebraMap _ _)
end ProPGrothendieck.GrothendieckReductions
