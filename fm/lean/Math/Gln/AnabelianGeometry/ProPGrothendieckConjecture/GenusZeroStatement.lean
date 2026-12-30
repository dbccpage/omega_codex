import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} (x : Fin n → Q)
def IsProPPuncturedSphereGroup : Prop := 3 ≤ n ∧ (List.ofFn x).prod = 1 ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin n → P, (List.ofFn ξ).prod = 1 →
  ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ x = ξ
def IsPuncturedLineAction [IsTopologicalGroup Q] {k κ : Type} [Field k] [Field κ] [Algebra k κ] (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) (a : Fin n → k) : Prop := Function.Injective a ∧
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M : IntermediateField k Ω) (z : M) (θ : κ →ₐ[k] Ω) (h : Ge M →* Q),
    k⟮z.1⟯ = M ∧ Transcendental k z ∧ Algebra.IsAlgebraic M Ω ∧
    Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel M {W | ∃ i, W.valuation (z - algebraMap k M (a i)) < 1} p ∧
    (∀ i, ∃ V, IsPlaceTrivialOnConstants k V ∧ V.valuation (z - algebraMap k Ω (a i)) < 1 ∧ h '' {s | ∀ y ∈ V, V.valuation (s.1 y - y) < 1} = (Subgroup.zpowers (x i)).topologicalClosure) ∧
    ∀ (s : Ω ≃ₐ[M] Ω) σ c, (∀ y, θ (σ y) = s (θ y)) → R σ c → ∃ q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = q * c (h u) * q⁻¹
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω)
def LiesOverRationalPointOutside (D : Set (ValuationSubring F)) (V : ValuationSubring Ω) : Prop :=
  IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap F Ω) ∉ D ∧ ∀ f ∈ F, f ∈ V → ∃ c, V.valuation (f - algebraMap K Ω c) < 1
end
def ForallGenusZeroExtension (T : ∀ (_ _ : ℕ) (Q E : Type) [Group Q] [Group E], (Q →* E) → Subgroup E → Prop → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (n : ℕ) (x : Fin n → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (V : ℕ → ValuationSubring Ω) (W : ValuationSubring Ω),
    Cv F D → IsProPPuncturedSphereGroup p x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ i, ∃ u : Multiplicative ℤ_[p] →* Q, Continuous u ∧ u (.ofAdd 1) = x i ∧
      ∀ e, ∃ q, e * j (x i) * e⁻¹ = j (q * u (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) →
    (∀ U, IsPlaceTrivialOnConstants K U → U.comap (algebraMap F Ω) ∉ D → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    (∀ m, LiesOverRationalPointOutside F D (V m)) → LiesOverRationalPointOutside F D W → Function.Injective (fun m => (V m).comap (algebraMap F Ω)) →
    (∀ f ∈ F, W.valuation f < 1 → ∀ ε > 0, ∀ᶠ m in Filter.atTop, ∃ c : K, ‖c‖ < ε ∧ (V m).valuation (f - algebraMap K Ω c) < 1) →
    T p n Q E j ((Ge F).comap π) (∀ m, ∃ b, IsPuncturedLineAction p x (fun (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) c => ∃ e, (∀ y, π e y ∈ V m ↔ y ∈ V m) ∧ (∀ y, (σ y : Ω) = π e y) ∧
        ∀ q, j (c q) = e * j q * e⁻¹) b)
      (∃ a : Fin n → F, IsPuncturedLineAction p x (fun σ c => ∃ e, π e = σ ∧ ∀ q, j (c q) = e * j q * e⁻¹) a ∧ ∀ U, IsPlaceTrivialOnConstants K U → U.comap (algebraMap F Ω) ∉ D → ∀ i k l m, i ≠ l → i ≠ m → k ≠ l → k ≠ m →
        U.valuation (((a i : Ω) - a l) * (a k - a m)) = U.valuation (((a i : Ω) - a m) * (a k - a l)))
def FZ : Prop := ForallGenusZeroExtension fun p _ _ _ _ _ _ _ A B => p ≠ 2 → A → B
def GenusZeroConverse : Prop := ForallGenusZeroExtension fun _ _ _ _ _ _ _ _ A B => B → A
def GenusZeroExample : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 4 ≤ r → ¬ ForallGenusZeroExtension fun p n _ _ _ _ j G A _ => p = q → n = r → A → ∀ e ∈ G, ∃ u, ∀ y, e * j y * e⁻¹ = j (u * y * u⁻¹)
end ProPGrothendieck
