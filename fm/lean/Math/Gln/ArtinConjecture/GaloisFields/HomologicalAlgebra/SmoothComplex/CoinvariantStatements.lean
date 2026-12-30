import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.Charts
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.T

def DFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (l : ℕ) (𝕏 : Submodule k (n → k)), ¬ p ∣ l → Isotropic W 𝕏 →
  (D W l 𝕏).Good ∧ (D W l 𝕏).HasTorsionFreeTerms ∧ (D W l 𝕏).OnlyIn W.index ∧ (D W l 𝕏).CohomologyTorsionFree W.index ∧
  (D W l 𝕏).IsQuasiIso₂ (TranslationCoinvariantsComplex W l 𝕏 ⊤) (LinearMap.fst _ _ _) ∧ (TranslationCoinvariantsComplex W l 𝕏 ⊤).Good ∧
  (∀ a : (D W l 𝕏).T 0, (evO W l 𝕏 (Submodule.Quotient.mk a) : ℂ) = evD n X a) ∧
  (C W ⊤).IsHom (D W l 𝕏) (LinearMap.id.prod LinearMap.id)

def CoinvariantCovariance : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n' : Type) [Fintype n'] [DecidableEq n'] (W' : Herm n' X) (l : ℕ) (M : Matrix n n' k) (𝕏 : Submodule k (n → k)) (𝕏' : Submodule k (n' → k)),
  ¬ p ∣ l → IsIsom W W' M → Isotropic W 𝕏 → Isotropic W' 𝕏' → 𝕏.comap M.mulVecLin ≤ 𝕏' →
  W'.index = W.index ∧ (D W l 𝕏).IsHom (D W' l 𝕏') (pullbackOnPairs X M) ∧ (TranslationCoinvariantsComplex W l 𝕏 ⊤).IsHom (TranslationCoinvariantsComplex W' l 𝕏' ⊤) (pull X M) ∧
  Subquotient₄.Induces (pull X M) (trω W W' l M 𝕏 𝕏') ∧ evO W' l 𝕏' ∘ₗ trD W W' l M 𝕏 𝕏' 0 = evO W l 𝕏

def Coinv : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (l : ℕ) (𝕏 : Submodule k (n → k)), ¬ p ∣ l → Isotropic W 𝕏 →
  Function.Surjective (toXω W l 𝕏) ∧ LinearMap.ker (toXω W l 𝕏) = coinv W l 𝕏 ∧ Module.Flat (O X) (ωX W l 𝕏) ∧
  coinv W l ⊥ = ⊥ ∧ (∀ 𝕏', Isotropic W 𝕏' → 𝕏 ≤ 𝕏' → trω W W l 1 𝕏 𝕏' ∘ₗ toXω W l 𝕏 = toXω W l 𝕏') ∧
  ∀ g : W.U, trω W W l (g⁻¹).1.1 𝕏 (𝕏.map g.1.1.mulVecLin) ∘ₗ toXω W l 𝕏 = toXω W l (𝕏.map g.1.1.mulVecLin) ∘ₗ W.geometricActionOnOmega g

def CoinvariantProduct : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k)
  (l : ℕ) (𝕏₁ : Submodule k (n₁ → k)) (𝕏₂ : Submodule k (n₂ → k)) (𝕏 : Submodule k (n → k)), ¬ p ∣ l → IsSum W W₁ W₂ P₁ P₂ →
  Isotropic W₁ 𝕏₁ → Isotropic W₂ 𝕏₂ → Isotropic W 𝕏 → sumSub P₁ P₂ 𝕏₁ 𝕏₂ ≤ 𝕏 →
  (D W₁ l 𝕏₁).IsMul (D W₂ l 𝕏₂) (D W l 𝕏) (exteriorProductOnPairs P₁ P₂) ∧
  (TranslationCoinvariantsComplex W₁ l 𝕏₁ ⊤).IsMul (TranslationCoinvariantsComplex W₂ l 𝕏₂ ⊤) (TranslationCoinvariantsComplex W l 𝕏 ⊤) (box P₁ P₂) ∧
  Subquotient₄.Induces₂ (box P₁ P₂ W₁.index W₂.index) (omegaCoinvariantMul W W₁ W₂ P₁ P₂ l 𝕏₁ 𝕏₂ 𝕏)

def MulBij : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k), IsSum W W₁ W₂ P₁ P₂ →
  Function.Bijective (TensorProduct.lift (mulω W W₁ W₂ P₁ P₂)) ∧
  (∀ x φ₁ φ₂, W.rhoOnOmega x (mulω W W₁ W₂ P₁ P₂ φ₁ φ₂) = mulω W W₁ W₂ P₁ P₂ (W₁.rhoOnOmega (P₁ *ᵥ x) φ₁) (W₂.rhoOnOmega (P₂ *ᵥ x) φ₂)) ∧
  ∀ (l : ℕ) (𝕏₁ : Submodule k (n₁ → k)) (𝕏₂ : Submodule k (n₂ → k)), ¬ p ∣ l → Isotropic W₁ 𝕏₁ → Isotropic W₂ 𝕏₂ →
    Isotropic W (sumSub P₁ P₂ 𝕏₁ 𝕏₂) ∧
    Function.Bijective (TensorProduct.lift (omegaCoinvariantMul W W₁ W₂ P₁ P₂ l 𝕏₁ 𝕏₂ (sumSub P₁ P₂ 𝕏₁ 𝕏₂))) ∧
    ∀ φ₁ φ₂, toXω W l (sumSub P₁ P₂ 𝕏₁ 𝕏₂) (mulω W W₁ W₂ P₁ P₂ φ₁ φ₂) =
      omegaCoinvariantMul W W₁ W₂ P₁ P₂ l 𝕏₁ 𝕏₂ _ (toXω W₁ l 𝕏₁ φ₁) (toXω W₂ l 𝕏₂ φ₂)

def RelExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A) (d : ℕ) (φ : E.Cω),
  E.IsEquivariantIsotropicSystem → E.𝔹.Free G → E.IsOmegaCocycle d φ → ∃ β, E.IsRelTheta d φ β

def RelativeEquivariantCocycle : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A) (d : ℕ) (φ : E.Cω) (β : S → A),
  E.IsEquivariantIsotropicSystem → E.IsRelTheta d φ β → E.IsOmegaCocycle d φ ∧ E.𝔹.IsRel G E.ρ E.Off (d + W.index) β ∧
    (∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + W.index + 1 → E.𝔹.δ β σ = 0) ∧
    ∀ (c : O X) φ' β', E.IsRelTheta d φ' β' → E.IsRelTheta d (φ + c • φ') (β + c • β')

def RelCob : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A] (E : Setup W S G A) (d : ℕ) (φ χ : E.Cω) (β : S → A),
  E.IsEquivariantIsotropicSystem → E.𝔹.Free G → E.IsRelω (d - 1) χ → (∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d → φ σ = E.δω χ σ) → E.IsRelTheta d φ β →
  ∃ η, E.𝔹.IsRel G E.ρ E.Off (d + W.index - 1) η ∧ ∀ σ ∈ E.𝔹.ok, E.𝔹.dim σ = d + W.index → β σ = E.𝔹.δ η σ

def RelPull : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n' : Type) [Fintype n'] [DecidableEq n'] (W' : Herm n' X) (l : ℕ) (M : Matrix n n' k)
  (S G A : Type) [Group G] [MulAction G S] [AddCommGroup A] [Module (O X) A]
  (S' G' A' : Type) [Group G'] [MulAction G' S'] [AddCommGroup A'] [Module (O X) A']
  (𝔹 : Base S) (u : G →* W.U) (ρ : Representation (O X) G A) (𝕏 : S → Submodule k (n → k)) (Off : Set S)
  (𝔹' : Base S') (u' : G' →* W'.U) (ρ' : Representation (O X) G' A') (𝕏' : S' → Submodule k (n' → k)) (Off' : Set S')
  (f : G' →* G) (F : S' → S →₀ ℤ) (α : A →ₗ[O X] A'),
  let E : Setup W S G A := ⟨𝔹, u, ρ, l, 𝕏, Off⟩
  let E' : Setup W' S' G' A' := ⟨𝔹', u', ρ', l, 𝕏', Off'⟩
  E.IsEquivariantIsotropicSystem → E'.IsEquivariantIsotropicSystem → IsIsom W W' M → 𝔹.IsChain 𝔹' F → (∀ g, M * (u' g).1.1 = (u (f g)).1.1 * M) →
  (∀ g, α ∘ₗ ρ (f g) = ρ' g ∘ₗ α) → (∀ g : G', ∀ σ ∈ 𝔹'.ok, F (g • σ) = (F σ).mapDomain (f g • ·)) →
  (∀ σ ∈ 𝔹'.ok, ∀ τ, F σ τ ≠ 0 → (𝕏 τ).comap M.mulVecLin ≤ 𝕏' σ ∧ (σ ∈ Off' → τ ∈ Off)) →
  ∀ (d : ℕ) (φ : E.Cω) (β : S → A), E.IsRelTheta d φ β →
    E'.IsRelTheta d (fun σ => (F σ).sum fun τ e => e • TensorProduct.map (trω W W' l M (𝕏 τ) (𝕏' σ)) α (φ τ))
      (fun σ => (F σ).sum fun τ e => e • α (β τ))

def RelExt : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) (l : ℕ)
  (G S₁ S₂ A₁ A₂ A : Type) [Group G] [MulAction G S₁] [MulAction G S₂] [AddCommGroup A₁] [Module (O X) A₁]
  [AddCommGroup A₂] [Module (O X) A₂] [AddCommGroup A] [Module (O X) A]
  (𝔹₁ : Base S₁) (u₁ : G →* W₁.U) (ρ₁ : Representation (O X) G A₁) (𝕏₁ : S₁ → Submodule k (n₁ → k)) (Off₁ : Set S₁)
  (𝔹₂ : Base S₂) (u₂ : G →* W₂.U) (ρ₂ : Representation (O X) G A₂) (𝕏₂ : S₂ → Submodule k (n₂ → k)) (Off₂ : Set S₂)
  (u : G →* W.U) (ρ : Representation (O X) G A) (m : A₁ →ₗ[O X] A₂ →ₗ[O X] A),
  let E₁ : Setup W₁ S₁ G A₁ := ⟨𝔹₁, u₁, ρ₁, l, 𝕏₁, Off₁⟩
  let E₂ : Setup W₂ S₂ G A₂ := ⟨𝔹₂, u₂, ρ₂, l, 𝕏₂, Off₂⟩
  let E : Setup W (S₁ × S₂) G A := ⟨𝔹₁.prod 𝔹₂, u, ρ, l, fun σ => sumSub P₁ P₂ (𝕏₁ σ.1) (𝕏₂ σ.2), {σ | σ.1 ∈ Off₁ ∨ σ.2 ∈ Off₂}⟩
  E₁.IsEquivariantIsotropicSystem → E₂.IsEquivariantIsotropicSystem → IsSum W W₁ W₂ P₁ P₂ → (∀ g, P₁ * (u g).1.1 = (u₁ g).1.1 * P₁ ∧ P₂ * (u g).1.1 = (u₂ g).1.1 * P₂) →
  (∀ g a b, m (ρ₁ g a) (ρ₂ g b) = ρ g (m a b)) → E.IsEquivariantIsotropicSystem ∧
  ∀ (d₁ d₂ : ℕ) (φ₁ : E₁.Cω) (β₁ : S₁ → A₁) (φ₂ : E₂.Cω) (β₂ : S₂ → A₂), E₁.IsRelTheta d₁ φ₁ β₁ → E₂.IsRelTheta d₂ φ₂ β₂ →
    E.IsRelTheta (d₁ + d₂)
      (fun σ => if 𝔹₁.dim σ.1 = d₁ then (-1 : ℤ) ^ (W₁.index * d₂) • TensorProduct.map
        (TensorProduct.lift (omegaCoinvariantMul W W₁ W₂ P₁ P₂ l (𝕏₁ σ.1) (𝕏₂ σ.2) (sumSub P₁ P₂ (𝕏₁ σ.1) (𝕏₂ σ.2)))) (TensorProduct.lift m)
        (TensorProduct.tensorTensorTensorComm (O X) _ _ _ _ (φ₁ σ.1 ⊗ₜ φ₂ σ.2)) else 0)
      (fun σ => if 𝔹₁.dim σ.1 = d₁ + W₁.index then m (β₁ σ.1) (β₂ σ.2) else 0)

def ListBase : Prop := ∀ (G V : Type) [Group G] [MulAction G V] (Small : List V → Prop),
  (∀ s t, Small s → t.Sublist s → Small t) → (∀ (g : G) s, Small s → Small (s.map (g • ·))) →
  (listBase Small).IsEquivariantBasedComplex G ∧ ((∀ (g : G) (v : V), g • v = v → g = 1) → (listBase Small).Free G) ∧
  ((listBase Small).prod (listBase Small)).IsChain (listBase Small) alexanderWhitneyChain ∧
  (∀ (g : G) (s : VertexList V), alexanderWhitneyChain (g • s) = (alexanderWhitneyChain s).mapDomain (g • ·)) ∧
  ∀ (V' : Type) (Small' : List V' → Prop) (τ : V' → V), (∀ s, Small' s → Small (s.map τ)) →
    (listBase Small).IsChain (listBase Small') fun s => Finsupp.single (s.map τ) 1

def Theta0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (l : ℕ) (G A : Type) [Group G] [AddCommGroup A] [Module (O X) A] (u : G →* W.U)
  (ρ : Representation (O X) G A) (i₀ : TChart n X) (c : W.Z W.index ⊗[O X] A) (act : G → W.Z W.index →ₗ[O X] W.Z W.index)
  (th : (Fin (W.index + 1) → G) → W.Z W.index →ₗ[O X] O X),
  let E : Setup W (VertexList G) G A := ⟨listBase fun _ => True, u, ρ, l, fun _ => ⊥, ∅⟩
  ¬ p ∣ l → AtZero i₀ → (∀ g f, (act g f).1 = W.geoCut (u g) f.1) → (∀ γ f, (th γ f : ℂ) = W.theta i₀ f.1 fun t => u (γ t)) →
  (∀ g, TensorProduct.map (act g) (ρ g) c = c) →
  ∃ β η : VertexList G → A, E.IsRelTheta 0 (E.ofω fun _ => (Submodule.mkQ _).rTensor A c) β ∧ E.𝔹.IsRel G ρ ∅ (W.index - 1) η ∧
    ∀ γ, β (List.ofFn γ) = TensorProduct.lid (O X) A ((th γ).rTensor A c) + E.𝔹.δ η (List.ofFn γ)

section Local
variable (O F R : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F] [CommRing R] (N N' : ℕ)

def HomSchwartzFunctions : Submodule R (Matrix (Fin N') (Fin N) F → R) := Submodule.span R {φ | ∃ a : O, a ≠ 0 ∧
  (∀ y, φ y ≠ 0 → ∃ y₀ : Matrix (Fin N') (Fin N) O, y₀.map (algebraMap O F) = algebraMap O F a • y) ∧
  ∀ y (y₀ : Matrix (Fin N') (Fin N) O), φ (y + algebraMap O F a • y₀.map (algebraMap O F)) = φ y}

def phiMax : Matrix (Fin N') (Fin N) F → R := fun y =>
  if ∃ y₀ : Matrix (Fin N') (Fin N) O, y₀.map (algebraMap O F) = y ∧ (y₀.map (IsLocalRing.residue O)).rank = min N N' then 1 else 0

def locRel (ψ : AddChar F R) (A B : Submodule F (Fin N → F)) : Submodule R (Matrix (Fin N') (Fin N) F → R) :=
  Submodule.span R {u | ∃ φ ∈ HomSchwartzFunctions O F R N N',
    (∃ y : Matrix (Fin N') (Fin N) F, B ≤ LinearMap.ker y.mulVecLin ∧ u = φ - fun l => φ (l + y)) ∨
    ∃ y' : Matrix (Fin N) (Fin N') F, LinearMap.range y'.mulVecLin ≤ A ∧ u = φ - fun l => ψ (l * y').trace * φ l}
end Local

def LocalModelCoinvariantLemma : Prop := ∀ (O F R : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
  [Field F] [Algebra O F] [IsFractionRing O F] [CommRing R] [IsDomain R] (N N' : ℕ) (ψ : AddChar F R)
  (A B : Submodule F (Fin N → F)), IsUnit ((Nat.card (IsLocalRing.ResidueField O) : ℕ) : R) → ψ ≠ 1 →
  (∃ a : O, a ≠ 0 ∧ ∀ x : O, ψ (algebraMap O F (a * x)) = 1) → A ≤ B → Module.finrank F A + Module.finrank F B = N → A ≠ ⊥ →
  phiMax O F R N N' ∈ HomSchwartzFunctions O F R N N' ∧ (N ≤ N' → phiMax O F R N N' ∈ locRel O F R N N' ψ A B) ∧
  (N = N' + 1 → phiMax O F R N N' ∈ locRel O F R N N' ψ A B ⊔
    Ideal.span {((Nat.card (IsLocalRing.ResidueField O) : ℕ) : R) - 1} • HomSchwartzFunctions O F R N N')

def HomIso : Prop := ∀ (K : Type) [Field K] (c : K ≃+* K) (N N' : ℕ) (H : Matrix (Fin N) (Fin N) K) (H' : Matrix (Fin N') (Fin N') K)
  (X : Submodule K (Fin N → K)) (x y : Matrix (Fin N') (Fin N) K) (z : Matrix (Fin N) (Fin N') K),
  (∀ a, c (c a) = a) → (∀ i j, c (H j i) = H i j) → H.det ≠ 0 →
  (∀ v v', (y *ᵥ v) ⬝ᵥ (H' *ᵥ (c ∘ v')) = v ⬝ᵥ (H *ᵥ (c ∘ (z *ᵥ v')))) →
  (∀ v, (∀ a ∈ X, v ⬝ᵥ (H *ᵥ (c ∘ a)) = 0) → y *ᵥ v = 0) →
  ((∀ a ∈ X, x *ᵥ a = 0) → (x * z).trace = 0) ∧
  ((∀ a ∈ X, ∀ b ∈ X, a ⬝ᵥ (H *ᵥ (c ∘ b)) = 0) → (∀ v, (∀ a ∈ X, v ⬝ᵥ (H *ᵥ (c ∘ a)) = 0) → x *ᵥ v = 0) → (x * z).trace = 0)

def N_DFacts : Prop := SubquotientMapSpec → Fib → ChartCoversSpan → ChartComplexTorsionFree → Vanish → Triv → Exact → DFacts
def CoinvariantCovarianceOfPullback : Prop := SubquotientMapSpec → ChartCoversSpan → PullC → DFacts → CoinvariantCovariance
def N_Coinv : Prop := SubquotientMapSpec → IntegersValuationRing → T1_heis → ChartCoversSpan → Rho → PullC → Exact → Vanish → Bridge → BridgeAct → CoinvariantCovariance → Coinv
def CoinvariantProductOfExterior : Prop := SubquotientMulSpec → ChartCoversSpan → ChartComplexTorsionFree → Exact → ChartExteriorProduct → CoinvariantProduct
def N_MulBij : Prop := SubquotientMapSpec → SubquotientMulSpec → IntegersValuationRing → AlgOne → T1_smooth → T1_heis → ChartCoversSpan → ChartComplexTorsionFree → Rho → ChartExteriorProduct → Vanish → Kunneth →
  Bridge → BridgeAct → Coinv → CoinvariantProduct → MulBij
def N_RelExists : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → PullC → DFacts → CoinvariantCovariance → RelExists
def RelativeCocycleOfCoefficients : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → PullC → DFacts → CoinvariantCovariance → RelativeEquivariantCocycle
def N_RelCob : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → PullC → DFacts → CoinvariantCovariance → RelCob
def N_RelPull : Prop := SubquotientMapSpec → PullC → DFacts → CoinvariantCovariance → RelPull
def N_RelExt : Prop := SubquotientMapSpec → SubquotientMulSpec → PullC → ChartExteriorProduct → DFacts → CoinvariantCovariance → CoinvariantProduct → RelExt
def N_Theta0 : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → T1_moveChart → T1_geoZ → ChartCoversSpan → ChartComplexTorsionFree → PullC → FinCov → Indep → CoverComputesComplexAtLevel → Vanish →
  Bridge → BridgeAct → DFacts → CoinvariantCovariance → ListBase → RelExists → RelCob → Theta0

def Head : Prop := T1_cover → T1_vanish → T1_rank → T1_rhoMul → T1_pairIm → T1_rhoZ → T1_geoZ → T1_moveChart → T1_smooth →
  T1_heis → Unity → FinCov → ProdSec → Const →
  DFacts ∧ CoinvariantCovariance ∧ Coinv ∧ MulBij ∧ RelExists ∧ RelativeEquivariantCocycle ∧ RelCob ∧ RelPull ∧ RelExt ∧ ListBase ∧ Theta0 ∧ LocalModelCoinvariantLemma ∧ HomIso

end ArtinGalois.SmoothComplexQuotients
