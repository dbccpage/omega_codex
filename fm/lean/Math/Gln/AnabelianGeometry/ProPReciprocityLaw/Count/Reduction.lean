import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count
open Filter Matrix Family

variable {g a r l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {A : Mat a ℂ}

lemma map_intCast_mul {k m n o : Type} [Ring k] [Fintype n] (φ : Matrix m n ℤ) (ψ : Matrix n o ℤ) :
    (φ * ψ).map (Int.cast : ℤ → k) = φ.map (Int.cast : ℤ → k) * ψ.map (Int.cast : ℤ → k) :=
  Matrix.map_mul (f := Int.castRingHom k)

lemma isHom_mul {b : ℕ} {B : Mat b ℂ} {φ ψ} (hφ : IsHom A B φ) (hψ : IsHom Ω A ψ) :
    IsHom Ω B (φ * ψ) := by
  obtain ⟨L, hL⟩ := hφ
  obtain ⟨L', hL'⟩ := hψ
  exact ⟨L * L', by rw [map_intCast_mul, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, hL', Matrix.mul_assoc]⟩

namespace Summand

@[simps] def conj (R : Summand Ω r) (c : ℂ ≃+* ℂ) : Summand Ω r where
  incl := R.incl.map c
  proj := R.proj.map c
  proj_mul_incl := by
    rw [← Matrix.map_mul, R.proj_mul_incl]
    simp
  mem_span := by
    rw [← Matrix.map_mul]
    refine Submodule.span_induction (p := fun (X : Mat (g + g) ℂ) _ => X.map c ∈ Submodule.span ℂ _)
      ?_ (by simp) (fun X Y _ _ hX hY => ?_) (fun z X _ hX => ?_) R.mem_span
    · rintro _ ⟨φ, hφ, rfl⟩
      exact Submodule.subset_span ⟨φ, hφ, by ext; simp⟩
    · convert add_mem hX hY using 1
      ext; simp
    · convert Submodule.smul_mem _ (c z) hX using 1
      ext; simp
  isAlgebraic_incl x y := (R.isAlgebraic_incl x y).algHom (c : ℂ →+* ℂ).toRatAlgHom
  isAlgebraic_proj x y := (R.isAlgebraic_proj x y).algHom (c : ℂ →+* ℂ).toRatAlgHom

@[simps] def push (R : Summand A r) {φ ψ} (hφ : IsHom A Ω φ) (hψ : IsHom Ω A ψ) (h : ψ * φ = 1) :
    Summand Ω r where
  incl := φ.map (Int.cast : ℤ → ℂ) * R.incl
  proj := R.proj * ψ.map (Int.cast : ℤ → ℂ)
  proj_mul_incl := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ψ.map _), ← map_intCast_mul, h]
    simp [R.proj_mul_incl]
  mem_span := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (φ.map _)]
    refine Submodule.span_induction (p := fun (X : Mat (a + a) ℂ) _ =>
        φ.map (Int.cast : ℤ → ℂ) * X * ψ.map (Int.cast : ℤ → ℂ) ∈ Submodule.span ℂ _)
      ?_ (by simp) (fun X Y _ _ hX hY => ?_) (fun z X _ hX => ?_) R.mem_span
    · rintro _ ⟨χ, hχ, rfl⟩
      exact Submodule.subset_span ⟨φ * χ * ψ, isHom_mul (isHom_mul hφ hχ) hψ, by
        simp only [map_intCast_mul]⟩
    · simpa only [Matrix.mul_add, Matrix.add_mul] using add_mem hX hY
    · simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ z hX
  isAlgebraic_incl x y := (IsIntegral.sum (s := .univ) _ fun z _ =>
    (isAlgebraic_intCast (R := ℚ) (φ x z)).isIntegral.mul (R.isAlgebraic_incl z y).isIntegral).isAlgebraic
  isAlgebraic_proj x y := (IsIntegral.sum (s := .univ) _ fun z _ =>
    (R.isAlgebraic_proj x z).isIntegral.mul (isAlgebraic_intCast (R := ℚ) (ψ z y)).isIntegral).isAlgebraic

end Summand

abbrev Product.left {b : ℕ} {B : Mat b ℂ} (P : Product Ω A B) (R : Summand A r) : Summand Ω r :=
  R.push P.isHom_inl P.isHom_fst P.fst_mul_inl

abbrev Product.right {b : ℕ} {B : Mat b ℂ} (P : Product Ω A B) (R : Summand B r) : Summand Ω r :=
  R.push P.isHom_inr P.isHom_snd P.snd_mul_inr

def TateFacts : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (g : ℕ) (Ω : Mat g ℂ) (S : Set ℂ), l ≠ 2 → IsVarietyOver S Ω →
    (∃ U ∈ fixing (algebraicOver S), ∀ σ ∈ U, (∀ γ, IsTateMatrix σ Ω Ω γ ↔ γ = tate l Ω σ) ∧
      ∀ σ' ∈ U, tate l Ω (σ * σ') = tate l Ω σ * tate l Ω σ') ∧
    Tendsto (tate l Ω) (fixing (algebraicOver S)) (nhds 1) ∧
    ∀ (a : ℕ) (A : Mat a ℂ) φ, IsVarietyOver S A → IsHom A Ω φ → ∀ᶠ σ in fixing (algebraicOver S),
      tate l Ω σ * φ.map (Int.cast : ℤ → ℤ_[l]) = φ.map (Int.cast : ℤ → ℤ_[l]) * tate l A σ

def ProductsExist {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) : Prop :=
  ∀ (a b : ℕ) (A : Mat a ℂ) (B : Mat b ℂ), IsVarietyOver ∅ A → IsVarietyOver ∅ B →
    HasGoodReduction ι A → HasGoodReduction ι B →
    ∃ (g : ℕ) (Ω : Mat g ℂ), Nonempty (Product Ω A B) ∧ IsVarietyOver ∅ Ω ∧ HasGoodReduction ι Ω

def Monodromy.IsDenseOn {n : ℕ} (M : Monodromy l Ω n) (κ : ℂ ≃+* ℂ_[l]) {V : Type}
    (R : V → Summand Ω r) (i : V → Fin (n + 1)) : Prop :=
  ∃ Θ : ℕ, ∀ (N m : ℕ) (D : V → ℕ), 0 < m → (∀ v, D v ≤ N) → ∀ᶠ j in M.filter,
    ∀ Q : MvPolynomial (V × Fin r × Fin r) ℂ_[l], (∀ μ ∈ Q.support, ∀ v, ∑ x, μ (v, x) = D v) →
      ∀ μ, ∃ γ ∈ M.powers m j, ‖Q.coeff μ‖ ≤ M.scale j ^ (Θ * (N + 1)) *
        ‖MvPolynomial.eval (fun w => (R w.1).block κ (γ (i w.1)).val w.2.1 w.2.2) Q‖

def AreIndependent (κ : ℂ ≃+* ℂ_[l]) (τ : ℂ ≃+* ℂ) {V : Type} (R : V → Summand A r) (i : V → ℕ) : Prop :=
  (∀ v, IsFull numberGalois (shift τ (i v) ((R v).rep κ))) ∧ Pairwise fun v w =>
    ¬IsLinked numberGalois (shift τ (i v) ((R v).rep κ)) (shift τ (i w) ((R w).rep κ))

def DenseOfConstant : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]) (g r n : ℕ) (Ω : Mat g ℂ) (M : Monodromy l Ω n)
    (τ : ℂ ≃+* ℂ) (V : Type) [Finite V] (R : V → Summand Ω r) (i : V → Fin (n + 1)), l ≠ 2 → 2 ≤ r →
    IsVarietyOver ∅ Ω → M.IsConstantOn τ Ω 1 → AreIndependent κ τ R (fun v => i v) → M.IsDenseOn κ R i

def DenseOfLarge : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]) (g a b r n d e : ℕ) (Ω : Mat g ℂ) (A : Mat a ℂ)
    (B : Mat b ℂ) (P : Product Ω A B) (M : Monodromy l Ω n) (τ : ℂ ≃+* ℂ) (V : Type) [Finite V]
    (W : V → Summand A r) (i : V → Fin (n + 1)) (R : Summand B r), l ≠ 2 → 2 ≤ r → IsVarietyOver ∅ A →
    M.IsConstantOn τ A P.inl → AreIndependent κ τ W (fun v => i v) → M.IsLargeOn P R κ d e →
    ∃ I : Finset (Fin (n + 1)), (∀ k, k + d ≤ e → ∃ x ∈ I, k ≤ x.val ∧ x.val ≤ k + d) ∧
      M.IsDenseOn κ (Sum.elim (fun v => P.left (W v)) fun _ : I => P.right R) (Sum.elim i Subtype.val)

def EdgesHaveDegree {V : Type} (R : V → Summand Ω r) (f : V → Mat (g + g) ℂ) (centre : V → V) (t : ℕ) :
    Prop :=
  ∃ T : Finset ℂ, T.card ≤ t ∧ ∀ v, centre v ≠ v → ∃ z : ℂ, z ≠ 0 ∧
    ∀ x y, z * (f v * ((R v).incl * (R v).proj) * (f (centre v))⁻¹) x y ∈ algebraicOver T

def EdgesAreIndependent : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]) (g r n d : ℕ) (Ω : Mat g ℂ) (M : Monodromy l Ω n)
    (f : ℕ → Mat (g + g) ℂ) (V : Type) [Finite V] (R : V → Summand Ω r) (i : V → Fin (n + 1))
    (centre : V → V), 2 ≤ r → (∀ v, centre (centre v) = centre v) → (∀ v, R (centre v) = R v) →
    M.Bounds f d → M.IsDenseOn κ R i → ∃ c : ℂ ≃+* ℂ, ∀ t,
      EdgesHaveDegree (fun v => (R v).conj c) (fun v => f (i v)) centre t →
      Nat.card {v // centre v ≠ v} * (r ^ 2 - 1) ≤ t + d

def LinksGiveRelations : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℕ, ∀ (g n k : ℕ) (S : Finset ℂ) (Ω : Mat g ℂ) (τ : ℂ ≃+* ℂ)
    (f : ℕ → Mat (g + g) ℂ) (V : Type) [Finite V] (R : V → Summand Ω r) (i : V → Fin (n + 1))
    (centre : V → V) (u : Mat r ℂ ≃ₗ[ℂ] Mat r ℂ) (v w : Fin k → V),
    (∀ v, centre (centre v) = centre v) → (∀ v, R (centre v) = R v) → AreFrames S Ω τ n f →
    Function.Injective w →
    (∀ x y, v x ≠ w y ∧ centre (v x) = centre (v y) ∧ centre (w x) = centre (w y)) →
    (∀ x X, (R (v x)).Keeps (f (i (v x))) X → (R (w x)).Keeps (f (i (w x))) (u X)) →
    (∀ x, ∃ X, ¬(R (w x)).Keeps (f (i (w x))) X) →
    ∃ t, EdgesHaveDegree R (fun v => f (i v)) centre t ∧
      t + k ≤ Nat.card {v // centre v ≠ v} * (r ^ 2 - 1) + S.card + C

def FiltrationsAreProper : Prop :=
  ∀ (g r n : ℕ) (S : Set ℂ) (Ω : Mat g ℂ) (τ : ℂ ≃+* ℂ) (f : ℕ → Mat (g + g) ℂ) (R : Summand Ω r),
    IsPeriodMatrix Ω → AreFrames S Ω τ n f → R.HasBothWeights → ∀ i ≤ n, ∃ X, ¬R.Keeps (f i) X

def ConjugatesAreLocal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (g r : ℕ) (Ω : Mat g ℂ) (R : Summand Ω r),
    R.IsCyclotomic p → ∀ c : ℂ ≃+* ℂ, ∃ c' : ℂ ≃+* ℂ,
      (∀ x : ℚ_[p], c' (ι.symm (algebraMap ℚ_[p] ℂ_[p] x)) = ι.symm (algebraMap ℚ_[p] ℂ_[p] x)) ∧
      (R.conj c').incl * (R.conj c').proj = (R.conj c).incl * (R.conj c).proj

end MainClauses.AnabelianReciprocity.ProP.Count
