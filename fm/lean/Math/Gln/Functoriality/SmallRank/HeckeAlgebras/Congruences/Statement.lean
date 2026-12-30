import Mathlib

namespace CellEstimates.HeckeCongruences

open scoped ComplexConjugate

abbrev cyc (ζ : ℂ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {ζ}

def ShortSum : Prop :=
  ∀ (t₁ t₂ : ℕ), t₁.Prime → t₂.Prime → t₁ ≠ t₂ →
  ∀ (J : Type) (s : Finset J) (ξ : J → ℂ), (∀ j ∈ s, ξ j ^ (t₁ * t₂) = 1) →
    0 < s.card → s.card < min t₁ t₂ → ∑ j ∈ s, ξ j ≠ 0

def HeckeAlgebraConnectedMatrixForm : Prop :=
  ∀ (t₁ t₂ : ℕ), t₁.Prime → t₂.Prime → t₁ ≠ t₂ → ∀ (ζ : ℂ), IsPrimitiveRoot ζ (t₁ * t₂) →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ), (∀ a, 0 < w a) →
  ∀ (S : Set (Matrix ι ι (cyc ζ))), (∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X) →
    (∀ X ∈ S, ∃ Y ∈ Algebra.adjoin (cyc ζ) S,
      ∀ a b, (w a : ℂ) * (Y b a : ℂ) = (w b : ℂ) * conj (X a b : ℂ)) →
  ∀ (W : Type) (T : W → Matrix ι ι (cyc ζ)) (n : W → ι → ι → ℕ), (∀ k, T k ∈ S) →
    (∀ k a b, n k a b < min t₁ t₂ ∧ ∃ ξ : Fin (n k a b) → ℂ,
      (∀ j, ξ j ^ (t₁ * t₂) = 1) ∧ (T k a b : ℂ) = ∑ j, ξ j) →
    (∀ a b, Relation.EqvGen (fun a b => ∃ k, 0 < n k a b) a b) →
  (∀ e ∈ Algebra.adjoin (cyc ζ) S, e * e = e → e = 0 ∨ e = 1) ∧
  (∀ x ∈ Algebra.adjoin (cyc ζ) S, IsNilpotent x → x = 0)

section Group
variable {G : Type} [Group G] {O : Type} [CommRing O]

def forms (Γ K : Subgroup G) (θ : K →* O) : Submodule O (G → O) where
  carrier := {f | (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) ∧ ∀ x (k : K), f (x * k) = θ k * f x}
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun γ hγ x => by simp [h1 γ hγ, h3 γ hγ], fun x k => by simp [h2, h4, mul_add]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨h1, h2⟩
    exact ⟨fun γ hγ x => by simp [h1 γ hγ], fun x k => by simp [h2, mul_left_comm]⟩

structure Place (K : Subgroup G) (θ : K →* O) where
  loc : Subgroup G
  away : Subgroup G
  away_le : away ≤ K
  comm : ∀ g ∈ loc, ∀ c ∈ away, g * c = c * g
  split : ∀ k ∈ K, ∃ u ∈ loc, ∃ c ∈ away, k = u * c
  triv : ∀ k : K, (k : G) ∈ loc → θ k = 1

def IsHecke {Γ K : Subgroup G} {θ : K →* O} (p : Place K θ) (g : G) (J : Finset G)
    (T : Module.End O (forms Γ K θ)) : Prop :=
  g ∈ p.loc ∧ (∀ j ∈ J, ∃ u ∈ K ⊓ p.loc, ∃ v ∈ K ⊓ p.loc, j = u * g * v) ∧
  (∀ u ∈ K ⊓ p.loc, ∀ v ∈ K ⊓ p.loc, ∃! j, j ∈ J ∧ j⁻¹ * (u * g * v) ∈ K ⊓ p.loc) ∧
  ∀ (f : forms Γ K θ) (x : G), (T f : G → O) x = ∑ j ∈ J, (f : G → O) (x * j)

end Group

structure Datum (t₁ t₂ : ℕ) (ζ : ℂ) (G : Type) [Group G] where
  Γ : Subgroup G
  K : Subgroup G
  θ : K →* cyc ζ
  θ_pow : ∀ k, θ k ^ (t₁ * t₂) = 1
  finite_cosets : ∃ X : Finset G, ∀ x, ∃ γ ∈ Γ, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k
  finite_stab : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite
  no_order : ∀ γ ∈ Γ, orderOf γ ≠ t₁ ∧ orderOf γ ≠ t₂
  I : Type
  p : I → Place K θ
  g : I → G
  J : I → Finset G
  T : I → Module.End (cyc ζ) (forms Γ K θ)
  hecke : ∀ i, IsHecke (p i) (g i) (J i) (T i)
  comm : ∀ i i', T i * T i' = T i' * T i
  inv_mem : ∀ i, ∃ J' S, IsHecke (p i) (g i)⁻¹ J' S ∧ S ∈ Algebra.adjoin (cyc ζ) (Set.range T)
  W : Set I
  card_lt : ∀ i ∈ W, (J i).card < min t₁ t₂
  gen : ∀ x : G, ∃ γ ∈ Γ, ∃ h ∈ Subgroup.closure ((K : Set G) ∪ g '' W), x = γ * h

abbrev Datum.alg {t₁ t₂ : ℕ} {ζ : ℂ} {G : Type} [Group G] (D : Datum t₁ t₂ ζ G) :
    Subalgebra (cyc ζ) (Module.End (cyc ζ) (forms D.Γ D.K D.θ)) :=
  Algebra.adjoin (cyc ζ) (Set.range D.T)

def HeckeAlgebraConnectedGroupForm : Prop :=
  ∀ (t₁ t₂ : ℕ), t₁.Prime → t₂.Prime → t₁ ≠ t₂ → ∀ (ζ : ℂ), IsPrimitiveRoot ζ (t₁ * t₂) →
  ∀ (G : Type) [Group G] (D : Datum t₁ t₂ ζ G),
    Nontrivial (forms D.Γ D.K D.θ) ∧ Module.Free (cyc ζ) (forms D.Γ D.K D.θ) ∧
    Module.Finite (cyc ζ) (forms D.Γ D.K D.θ) ∧
    (∀ e ∈ D.alg, e * e = e → e = 0 ∨ e = 1) ∧ (∀ x ∈ D.alg, IsNilpotent x → x = 0)

def GLGeneratedByIntegralAndUniformizer : Prop :=
  ∀ (R E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field E] [Algebra R E]
    [IsFractionRing R E] (ϖ : R), Irreducible ϖ → ∀ (m : ℕ) (g : GL (Fin (m + 1)) E),
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) E) =
      Matrix.diagonal (fun i => if i = 0 then algebraMap R E ϖ else 1) →
    Subgroup.closure (Set.range (Matrix.GeneralLinearGroup.map (n := Fin (m + 1))
      (algebraMap R E)) ∪ {g}) = ⊤

def Congr {O 𝕋 : Type} [CommSemiring O] [Semiring 𝕋] [Algebra O 𝕋] [Algebra O ℂ]
    (φ φ' : 𝕋 →ₐ[O] ℂ) : Prop :=
  ∃ l : Ideal (integralClosure ℤ ℂ), l.IsMaximal ∧ ∀ t, ∃ z ∈ l, (z : ℂ) = φ t - φ' t

def AllOrNone (O 𝕋 : Type) [CommSemiring O] [Semiring 𝕋] [Algebra O 𝕋] [Algebra O ℂ] : Prop :=
  ∀ P : (𝕋 →ₐ[O] ℂ) → Prop,
    (∀ (σ : ℂ ≃ₐ[O] ℂ) φ, P φ → P ((σ : ℂ →ₐ[O] ℂ).comp φ)) →
    (∀ φ φ', Congr φ φ' → P φ' → P φ) → (∀ φ, P φ) ∨ (∀ φ, ¬ P φ)

def MinimalPrimesChainConnected : Prop :=
  ∀ (N : ℕ), N ≠ 0 → ∀ (ζ : ℂ), IsPrimitiveRoot ζ N →
  ∀ (𝕋 : Type) [CommRing 𝕋] [Algebra (cyc ζ) 𝕋] [Module.Finite ℤ 𝕋] [Module.Free ℤ 𝕋],
    (∀ e : 𝕋, e * e = e → e = 0 ∨ e = 1) → AllOrNone (cyc ζ) 𝕋

def HeckeAlgebraMinimalPrimesConnected : Prop :=
  ∀ (t₁ t₂ : ℕ), t₁.Prime → t₂.Prime → t₁ ≠ t₂ → ∀ (ζ : ℂ), IsPrimitiveRoot ζ (t₁ * t₂) →
  ∀ (G : Type) [Group G] (D : Datum t₁ t₂ ζ G), AllOrNone (cyc ζ) D.alg

def IotaInduces : Prop :=
  ∀ l : Ideal (integralClosure ℤ ℂ), l.IsMaximal →
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : PadicAlgCl ℓ ≃+* ℂ), ∀ z, z ∈ l ↔ ‖ι.symm (z : ℂ)‖ < 1

def IsUpperUnitriangularMatrix {𝔸 : Type} [CommRing 𝔸] {n : ℕ} (υ : Matrix (Fin n) (Fin n) 𝔸) : Prop :=
  (∀ i, υ i i = 1) ∧ ∀ i j, j < i → υ i j = 0

def RelevantDoubleCosetMirabolic : Prop :=
  ∀ (F 𝔸 : Type) [Field F] [CommRing 𝔸] [Algebra F 𝔸] (ψ₀ : AddChar 𝔸 ℂ), ψ₀ ≠ 1 →
  ∀ (n : ℕ) (w : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1) → F), (∀ i, t i ≠ 0) →
  ∀ a : Matrix (Fin (n + 1)) (Fin (n + 1)) F, a = w.permMatrix F * Matrix.diagonal t →
    (∀ j, a (Fin.last n) j = if j = Fin.last n then 1 else 0) →
    (∀ υ υ' : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔸, IsUpperUnitriangularMatrix υ → IsUpperUnitriangularMatrix υ' →
      a.map (algebraMap F 𝔸) * υ = υ' * a.map (algebraMap F 𝔸) →
      ψ₀ (∑ i : Fin n, υ' i.castSucc i.succ) = ψ₀ (∑ i : Fin n, υ i.castSucc i.succ)) →
    a = 1

def TwistedSatakeNonvanishing : Prop :=
  ∀ (n ℓ : ℕ), ℓ.Prime → n ^ 4 < ℓ → ℓ ≠ 2 → ∀ (V : Type) [Infinite V] (z ε : V → ℂ)
    (α : V → Fin n → ℂ), (∀ v, z v ^ ℓ = 1 ∧ z v ≠ 1 ∧ ε v ^ 2 = 1) →
    ∃ r : ℕ, {v | ∀ i j, i ≤ j → (ε v * z v ^ r * α v i) * (ε v * z v ^ r * α v j) ≠ 1}.Infinite

def TwistedSatakeCounterexampleTwo : Prop :=
  ∃ (z ε : ℕ → ℂ) (α : ℕ → Fin 1 → ℂ), (∀ v, z v ^ 2 = 1 ∧ z v ≠ 1 ∧ ε v ^ 2 = 1) ∧ ∀ r : ℕ,
    {v | ∀ i j, i ≤ j → (ε v * z v ^ r * α v i) * (ε v * z v ^ r * α v j) ≠ 1} = ∅

def ConjugateInertiaRestrictions : Prop :=
  ∀ (R E L : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field E] [Algebra R E]
    [IsFractionRing R E] [Field L] [Algebra E L] [IsGalois E L] (ϖ : R), Prime ϖ → ϖ ∣ 2 →
    (∀ (y : R) (u : E), u ^ 2 = algebraMap R E (1 + ϖ * y) → ϖ ∣ y) ∧
    ∀ (x x' : R) (α β : L), α ^ 2 = algebraMap E L (algebraMap R E (1 + ϖ * x)) →
      β ^ 2 = algebraMap E L (algebraMap R E (1 + ϖ * x')) →
      (∀ g : L ≃ₐ[E] L, g α / α = g β / β) → ϖ ∣ x - x'

end CellEstimates.HeckeCongruences
