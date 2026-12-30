import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting

def forms {l d : ℕ} [Fact l.Prime] {A B : Type} [Group A] [Group B] (Δ : Subgroup (A × B))
    (U : Subgroup A) (K : Subgroup B) (ρ : K →* GL (Fin d) (Ol l)) :
    Submodule (Ol l) (A × B → Fin d → Ol l) where
  carrier := {f | ∀ γ ∈ Δ, ∀ x, ∀ u ∈ U, ∀ k : K, f (γ * x * (u, (k : B))) = (ρ k)⁻¹.val *ᵥ f x}
  add_mem' := fun a b γ h x u h' k => by simp [a γ h x u h' k, b γ h x u h' k, Matrix.mulVec_add]
  zero_mem' := fun _ _ _ _ _ _ => by simp
  smul_mem' := fun c f a γ h x u h' k => by simp [a γ h x u h' k, Matrix.mulVec_smul]

structure DefiniteUnitaryFormData (m l : ℕ) [Fact l.Prime] (A B : Type) [Group A] [Group B] where
  Δ : Subgroup (A × B)
  U : Subgroup A
  K : Subgroup B
  fin_cosets : ∃ X : Finset (A × B), ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ u ∈ U, ∃ k ∈ K, x = γ * a * (u, k)
  fin_stab : ∀ x : A × B, {y : A × B | y.1 ∈ U ∧ y.2 ∈ K ∧ x * y * x⁻¹ ∈ Δ}.Finite
  e : B →* GL (Fin m) (Ql l)
  e_inj : ∀ γ ∈ Δ, e γ.2 = 1 → γ = 1
  small : ∀ k ∈ K, ∃ x : Matrix (Fin m) (Fin m) (Ol l),
    (e k).val = (1 + (2 * l : Ol l) • x).map (algebraMap (Ol l) (Ql l))
  d : ℕ
  d_pos : 0 < d
  μ : K →* GL (Fin d) (Ol l)
  μ_red : ∀ k, Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) (μ k) = 1
  χ : K →* (Ol l)ˣ
  χ_pow : ∀ k, ∃ n : ℕ, χ k ^ l ^ n = 1
  ρ : K →* GL (Fin d) (Ol l)
  ρ_eq : ∀ k, (ρ k).val = ((χ k)⁻¹ : (Ol l)ˣ) • (μ k).val
  I : Type
  J : I → Finset A
  T : I → Module.End (Ol l) (forms Δ U K ρ)
  T_eq : ∀ i f x, (T i f).1 x = ∑ y ∈ J i, f.1 (x * (y, 1))
  comm : ∀ i i', T i * T i' = T i' * T i

noncomputable abbrev DefiniteUnitaryFormData.alg {m l : ℕ} [Fact l.Prime] {A B : Type} [Group A] [Group B] (D : DefiniteUnitaryFormData m l A B) :
    Subalgebra (Ol l) (Module.End (Ol l) (forms D.Δ D.U D.K D.ρ)) :=
  Algebra.adjoin (Ol l) (Set.range D.T)

variable {m : ℕ} (W : World m) (X : Ext W)

structure AlgebraicModularFormInputs (spread n0 : W.Cusp → Ideal Zb → Prop) : Prop where
  w1 : ∀ π P, spread π P → n0 π P
  pcr : ∀ F E₀ π (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), W.RC F E₀ π → P.IsMaximal → (l : Zb) ∈ P →
    n0 π P → IsPotentiallyCrystalline W l (F ⊔ E₀) P (W.r π l ι)
  clozel_harris_taylor : ∀ (F E₀ : Fld) π (l : ℕ) [Fact l.Prime] ι (lam : Fin m → ℤ), m.Prime → W.RC F E₀ π → l ≠ m →
    (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀) →
    (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (m : Zb) ∈ P ∨ ¬ UnramAt P F) → SplitAt P F E₀) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m ≤ qq F P) → W.w0 π →
    (∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → W.st π P) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P → W.unr π P) →
    Antitone lam → (∀ j, lam j + lam j.rev = 0) →
    ∃ (A B : Type) (_ : Group A) (_ : Group B) (D : DefiniteUnitaryFormData m l A B) (f : A × B → Ql l) (a : D.I → Ql l)
      (B₀ : Finset ℕ) (idx : Ideal Zb → D.I),
      f ≠ 0 ∧ (∀ γ ∈ D.Δ, ∀ x, ∀ u ∈ D.U, ∀ k ∈ D.K, f (γ * x * (u, k)) = f x) ∧
      (∀ i x, ∑ y ∈ D.J i, f (x * (y, 1)) = a i * f x) ∧
      (∀ (P : Ideal Zb) φ, P.IsMaximal → Off B₀ P → IsFrob F P φ → φ ∈ Gal E₀ →
        (gen (W.r π l ι) φ⁻¹).val.trace = a (idx P)) ∧
      ∀ ψ : D.alg →ₐ[Ol l] Ql l, ∃ R : Rep m (Ol l),
        (∀ (P : Ideal Zb) φ, P.IsMaximal → Off B₀ P → IsFrob F P φ → φ ∈ Gal E₀ →
          (gen R φ⁻¹).val.trace = ψ ⟨D.T (idx P), Algebra.subset_adjoin ⟨_, rfl⟩⟩) ∧
        ((∃ π₁, R = W.r π₁ l ι ∧ W.RC F E₀ π₁ ∧ X.wl π₁ lam ∧
          (∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → W.st π₁ P) ∧
          (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P → W.unr π₁ P) ∧
          ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → spread π₁ P) ∨
        ∃ χ, R = dg χ ∧ IsRep (Gal (F ⊔ E₀)) R)

def AlgebraicModularFormConclusion : Prop := ∀ (m : ℕ) (W : World m) (X : Ext W) spread n0, m.Prime → Chebotarev → W.GaloisRepCompatibility →
  AlgebraicModularFormInputs W X spread n0 → W2 W X

end TensorProductLifting
