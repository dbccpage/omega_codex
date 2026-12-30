module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.JetSections
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.TransversalProductsRadical
public import Gln.AbcConjecture.NumberFields.ThetaHeights.JetSections.SmoothFamilies

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

def BaseField (g : ℕ) : Type := FractionRing (BaseRing g)

instance BaseField.instField : Field (BaseField g) := inferInstanceAs (Field (FractionRing (BaseRing g)))

instance BaseField.instAlgebra : Algebra (BaseRing g) (BaseField g) :=
  inferInstanceAs (Algebra (BaseRing g) (FractionRing (BaseRing g)))

instance BaseField.instIsFractionRing : IsFractionRing (BaseRing g) (BaseField g) :=
  inferInstanceAs (IsFractionRing (BaseRing g) (FractionRing (BaseRing g)))

instance BaseField.instAlgebraComplex : Algebra ℂ (BaseField g) :=
  ((algebraMap (BaseRing g) (BaseField g)).comp (algebraMap ℂ (BaseRing g))).toAlgebra

instance BaseField.instIsScalarTowerComplex : IsScalarTower ℂ (BaseRing g) (BaseField g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance BaseField.instAlgebraRat : Algebra ℚ (BaseField g) :=
  ((algebraMap (BaseRing g) (BaseField g)).comp (algebraMap ℚ (BaseRing g))).toAlgebra

instance BaseField.instIsScalarTowerRat : IsScalarTower ℚ (BaseRing g) (BaseField g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def IsFractionOfDegree (d : ℕ) (x : BaseField g) : Prop :=
  ∃ (e : ℕ) (P Q : BaseRing g), Q ≠ 0 ∧ IsFormOfDegree (d + e) P ∧ IsFormOfDegree e Q ∧
    x * algebraMap (BaseRing g) (BaseField g) Q = algebraMap (BaseRing g) (BaseField g) P

namespace Cone

variable (𝒞 : Cone)

abbrev coordRing : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev classOf (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.coordRing := Ideal.Quotient.mk 𝒞.I G

abbrev Away (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.classOf u)

def fibreIdeal {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev pointAt {M : ℕ} (eθ : 𝒞.θ ≃ Characteristic g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.thetaPoint eθ (fun y => value y τ) τ

end Cone

structure ThetaCone (g M : ℕ) where
  cone : Cone
  eθ : cone.θ ≃ Characteristic g M
  eΦ : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  c_pos : 0 < c
  k₁_eq : cone.k₁ = frameDegree g
  realised : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    (∀ G ∈ cone.I, aeval (cone.pointAt eθ value τ) G = 0) ∧
    (∃ α, aeval (cone.pointAt eθ value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.pointAt eθ value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.pointAt eθ value τ) (cone.W f) = c * frameJacobian M τ (eΦ f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* BaseField g
  ker_ρ : RingHom.ker ρ = cone.I
  ρ_θ : ∀ a, ρ (X (Sum.inl a)) = algebraMap (BaseRing g) (BaseField g) (thetaNull M (eθ a))
  ρ_W : ∀ f, ρ (cone.W f) = c * algebraMap (BaseRing g) (BaseField g) (frameForm M (eΦ f))
  D : (Fin g → Characteristic g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  D_homogeneous : ∀ E, (D E).IsWeightedHomogeneous cone.weight (g + 2)
  ρ_D : ∀ E, ρ (D E) = c * algebraMap (BaseRing g) (BaseField g) (gradientForm M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  root_homogeneous : root.IsWeightedHomogeneous cone.weight 0
  ρ_root : ρ root = algebraMap ℂ (BaseField g) (levelRoot M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  familyHomogeneous : ∀ k, (ch k).IsWeightedHomogeneous cone.weight (4 ^ g)
  existsIntegerCombination : ∀ k, ∃ n : (Characteristic g 2 → Characteristic g M) → ℤ,
    (∀ σ, n σ ≠ 0 → IsParityTransversal σ) ∧
      ρ (ch k) = ∑ σ, (n σ : BaseField g) *
        algebraMap (BaseRing g) (BaseField g) (transversalElement M σ).1
  familyNotMemRelations : ∀ k, ch k ∉ cone.I
  exists_ρ_eq : ∀ F ∈ modularRing g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (BaseRing g) (BaseField g) F
  exists_mul_pow_mem : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : BaseRing g),
    F ∈ modularRing g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (BaseRing g) (BaseField g) F
  isFractionOfDegree : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.weight d → IsFractionOfDegree d (ρ G)
  N₀ : ℕ
  N₀_pos : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.Away (C (N : ℤ) * ch k))
  span_W : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.coordRing (cone.Away (C (N : ℤ) * ch k)) (cone.classOf (cone.W f))) = ⊤
  span_D : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.coordRing (cone.Away (C (N : ℤ) * ch k)) (cone.classOf (D E))) = ⊤
  weakFrame : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    Section.WeakFrame ℤ (fun s => algebraMap cone.coordRing (cone.Away (C (N : ℤ) * ch k))
      (cone.classOf (X (Sum.inl (eθ.symm (eΦ f s))))))
      (algebraMap cone.coordRing (cone.Away (C (N : ℤ) * ch k)) (cone.classOf (cone.W f)))
  Φ : Polynomial ℤ
  Φ_monic : Φ.Monic
  Φ_root : Polynomial.aeval root Φ ∈ cone.I
  Φ_separable : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.fibreIdeal root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.fibreIdeal root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.fibreIdeal root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.fibreIdeal root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.fibreIdeal root ω)
      [Ideal.Quotient.mk (cone.fibreIdeal root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.fibreIdeal root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  Δ_dvd : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  mem_radical : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def ThetaConeExists : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (ThetaCone g M)

theorem ThetaCone.isTheta {M : ℕ} (T : ThetaCone g M) : T.cone.IsTheta g M :=
  ⟨T.k₁_eq, T.eθ, T.eΦ, T.value, T.c, by exact_mod_cast T.c_pos.ne', T.realised⟩

end AbcNumberFields.ThetaHeights
