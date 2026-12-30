import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open scoped commutatorElement
section
variable {p : ℕ} [Fact p.Prime] {P G A I J : Type} [Group P] [TopologicalSpace P] [Group G] [Group A]
def IntertwinesModSubgroup {L : Subgroup G} (φ : P → G ⧸ L) (e : P → P) (α : G → G) : Prop := ∀ y (z : G), φ y = z → φ (e y) = α z
def AreDualBases₂ (N₀ : Subgroup P) (Λ : Submodule ℤ_[p] (P → ℤ_[p])) (M : Set P) (x : I ⊕ J → P) (E : I ⊕ J → P → ℤ_[p]) : Prop := M = {d ∈ N₀ | ∀ F ∈ Λ, F d = 0} ∧ Submodule.span ℤ_[p] (Set.range E) = Λ ∧ (∀ i, E i (x i) = 1 ∧ ∀ j ≠ i, E i (x j) = 0) ∧
  (∀ j, x (.inr j) ∈ N₀) ∧ (∀ i, ∀ d ∈ N₀, E (.inl i) d = 0) ∧ ∀ (H : Type) [Group H] [Finite H], IsPGroup p H → (∀ α, ∃! t : P →* H, IsLocallyConstant t ∧ N₀ ≤ t.ker ∧ t ∘ x ∘ .inl = α) ∧
    ∀ t t' : P →* H, IsLocallyConstant t → IsLocallyConstant t' → M ⊆ t.ker → M ⊆ t'.ker → t ∘ x = t' ∘ x → t = t'
end
def Q1 : Prop := ∀ (G : Type) [Group G] (K : Subgroup G) g (α β k k' : Fin g → G), ⁅(⊤ : Subgroup G), K⁆ ≤ Subgroup.center G → (∀ i, k i ∈ K ∧ k' i ∈ K) →
  rel (α * k) (β * k') = rel α β * (List.ofFn fun i => ⁅α i, k' i⁆ * ⁅k i, β i⁆ * ⁅k i, k' i⁆).prod
def Q2 : Prop := ∀ (G : Type) [Group G] (L M : Subgroup G) g (α β : Fin g → G), M = ⁅(⊤ : Subgroup G), L⁆ → M ≤ Subgroup.center G → ⁅L, L⁆ = ⊥ → Subgroup.closure (Set.range α ∪ Set.range β) ⊔ L = ⊤ → rel α β ∈ M →
  ∃ k k' : Fin g → G, (∀ i, k i ∈ L ∧ k' i ∈ L) ∧ rel (α * k) (β * k') = 1
def Q3 : Prop := ∀ (P G A : Type) [Group P] [TopologicalSpace P] [Group G] [Group A] [Finite A] (ρ : A →* MulAut P) (σ : A →* MulAut G) (L : Subgroup G) [Finite L] (ψ : P →* G), L.Normal → ⁅L, L⁆ = ⊥ → (Nat.card A).Coprime (Nat.card L) →
  IsLocallyConstant ψ → (∀ a, Continuous (ρ a) ∧ (∀ z ∈ L, σ a z ∈ L) ∧ ∀ y, (ψ (ρ a y))⁻¹ * σ a (ψ y) ∈ L) → ∃ ψ' : P →* G, IsLocallyConstant ψ' ∧ ∀ y, (ψ y)⁻¹ * ψ' y ∈ L ∧ ∀ a, ψ' (ρ a y) = σ a (ψ' y)
def Q4 : Prop := ForallSurfaceGroupGenerators fun p _ P _ _ g a b => ∀ (G A : Type) [Group G] [Finite G] [Group A] (ρ : A →* MulAut P) (σ : A →* MulAut G) (L : Subgroup G) [L.Normal] (φ : P →* G ⧸ L) (α β : Fin g → G), IsPGroup p G → ¬ p ∣ Nat.card A → L ≤ commutator G →
  IsLocallyConstant φ → Function.Surjective φ → (∀ e, Continuous (ρ e) ∧ IntertwinesModSubgroup φ (ρ e) (σ e)) → (∀ i, φ (a i) = α i ∧ φ (b i) = β i) → rel α β ∈ ⁅(⊤ : Subgroup G), L⁆ →
  ∃ ψ : P →* G, IsLocallyConstant ψ ∧ ∀ y, φ y = ψ y ∧ ∀ e, ψ (ρ e y) = σ e (ψ y)
def Q5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G → (∀ H : Subgroup G, H ⊔ commutator G = ⊤ → H = ⊤) ∧ ∀ (P A : Type) [Group P] [Group A] (ρ : A →* MulAut P) (L : Subgroup G) [L.Normal] (φ : P →* G ⧸ L),
  ¬ p ∣ Nat.card A → L ≤ commutator G → Function.Surjective φ → (∀ e, ∃ α : G →* G, IntertwinesModSubgroup φ (ρ e) α) → ∃ σ : A →* MulAut G, ∀ e, IntertwinesModSubgroup φ (ρ e) (σ e)
def Q6 : Prop := ForallSurfaceGroupGenerators fun p _ P _ _ _ _ _ => ProPQuotientKernel p (⊤ : Subgroup P) = ⊥ → ∀ (N₀ : Subgroup P) (Λ₀ Λ : Submodule ℤ_[p] (P → ℤ_[p])), QuotientIsFreeProP p N₀ → IsClassesKilling N₀ Λ₀ → Λ₀ ≤ Λ → IsSaturatedIsotropic Λ → ∃ (m n : ℕ) (M : _) (x : Fin m ⊕ Fin n → P) (E : _), AreDualBases₂ N₀ Λ M x E
def ForallGroupWithNormalSubgroupData (R : ∀ (p : ℕ) [Fact p.Prime] (P G I : Type) [Group P] [TopologicalSpace P] [Group G] (g : ℕ), (_ _ : Fin g → P) → Subgroup P → Set P → (I → P) → (I → G) → Subgroup G → ∀ (L : Subgroup G) [L.Normal], Prop) : Prop :=
  ForallSurfaceGroupGenerators fun p _ P _ _ g a b => ∀ (N₀ : Subgroup P) (Λ : Submodule ℤ_[p] (P → ℤ_[p])) M m n (x : Fin m ⊕ Fin n → P) E (G : Type) [Group G] [Finite G] (z : _ → G) (K L : Subgroup G) [L.Normal], IsSaturatedIsotropic Λ → AreDualBases₂ N₀ Λ M x E → IsPGroup p G →
    Subgroup.closure (Set.range z) = ⊤ → K = Subgroup.normalClosure (Set.range (z ∘ .inr)) → L = ⁅(⊤ : Subgroup G), K⁆ → R p P G _ g a b N₀ M x z K L
def Q7 : Prop := ForallGroupWithNormalSubgroupData fun _ _ P G _ _ _ _ g a b N₀ M x z K L _ => ∃ (φ : P →* G ⧸ L) (α β : Fin g → G), IsLocallyConstant φ ∧ (∀ i, φ (x i) = z i) ∧ M ⊆ φ.ker ∧ (∀ d ∈ N₀, ∃ k ∈ K, φ d = k) ∧
  (∀ i, φ (a i) = α i ∧ φ (b i) = β i) ∧ rel α β ∈ ⁅(⊤ : Subgroup G), L⁆
def Q8 : Prop := ForallGroupWithNormalSubgroupData fun p _ P G _ _ _ _ _ _ _ N₀ M x z _ L _ => ∀ A : Subgroup (MulAut P), ¬ p ∣ Nat.card A → (∀ e ∈ A, Continuous e ∧ (∀ d ∈ N₀, e d ∈ N₀) ∧ ∀ d ∈ M, e d ∈ M) → (∀ w, ∃ α : G →* G, α ∘ z = w) →
  ∃ ψ : P →* G, IsLocallyConstant ψ ∧ (∀ i, (z i)⁻¹ * ψ (x i) ∈ L) ∧ (∀ d ∈ M, ψ d ∈ L) ∧ ∀ e ∈ A, ∃ α : G →* G, ∀ y, ψ (e y) = α (ψ y)
def Q9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Finite I], ∃ U : ℕ → Subgroup (FreeGroup I), Antitone U ∧ (∀ j, (U j).Normal ∧ (∃ e, (U j).index = p ^ e) ∧ ∀ f : FreeGroup I →* FreeGroup I, ∀ u ∈ U j, f u ∈ U j) ∧
  ∀ (H : Type) [Group H] [Finite H], IsPGroup p H → ∃ j, ∀ f : FreeGroup I →* H, U j ≤ f.ker
def OfG1 : Prop := (Q1 → Q2 ∧ (ClassesAndPairing → Q7)) ∧ (Q2 → Q3 → Q5 → Q4) ∧ (ClassesAndPairing → Q6) ∧ (Q4 → Q5 → Q7 → Q8) ∧ (Q5 → Q6 → Q8 → Q9 → G1)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
