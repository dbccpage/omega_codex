import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.ThetaOnClasses
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.SubquotientComplexes
import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.ActionAndPairing
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.T

section Defs
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n n₁ n₂ : Type} [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {X : CMTypeData k p} (W : Herm n X)

def CAt (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) : Cx (O X) (AmbientModule₄ n X) where
  T d := Submodule.span _ {f | IsAt W Y Λ d f}
  B d := (C W Y).B d
  δ := ambientCoboundary n X

def Charts (Λ : Submodule (𝓞 k) (n → k)) (c : List (TChart n X)) : Prop := ∀ i ∈ c, IsChart i ∧ Λ ≤ i.Λ

def InTube (c : List (TChart n X)) (x : n → k) : Prop := ∀ i ∈ c, ‖X.ι (normalisedValue i.H₀ i.θ (emb X.Φ x))‖ = 1

def IsCov (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) {I : Type} (V : I → List (TChart n X)) : Prop :=
  (∀ i, V i ≠ [] ∧ Charts Λ (V i)) ∧ ∀ x ∈ Y, ∃ i, InTube (V i) x

def IsCovT (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (𝓛 : Set (Submodule (𝓞 k) (n → k))) {I : Type}
    (V : I → List (TChart n X)) : Prop :=
  (∀ i, V i ≠ [] ∧ ∃ Λ' ∈ 𝓛, Charts Λ' (V i)) ∧ ∀ x ∈ Y, ∃ i, Charts Λ (V i) ∧ InTube (V i) x

def listCoboundary (I : Type) : (List I → (n × X.Φ → ℂ) → ℂ) →ₗ[O X] List I → (n × X.Φ → ℂ) → ℂ where
  toFun f := cob f
  map_add' f g := funext fun s => cob_add s f g
  map_smul' c f := funext fun s => cob_smul c s f

def Cv (Y : Submodule k (n → k)) (𝓛 : Set (Submodule (𝓞 k) (n → k))) (c : List (TChart n X)) {I : Type}
    (V : I → List (TChart n X)) : Cx (O X) (List I → (n × X.Φ → ℂ) → ℂ) where
  T d := Submodule.span _ {f | ∀ s : List I, s.length = d + 1 → ∃ Λ ∈ 𝓛, Charts Λ (c ++ s.flatMap V) ∧
    IsSecOn W Y Λ (c ++ s.flatMap V) (f s)}
  B d := Submodule.span _ {f | ∀ s : List I, s.length = d + 1 → ∀ z ∈ inf X Y, z ∈ gen (c ++ s.flatMap V) → f s z = 0}
  δ := listCoboundary I

def Levels (Λ : Submodule (𝓞 k) (n → k)) (𝓛 : Set (Submodule (𝓞 k) (n → k))) : Prop :=
  IsLattice n Λ ∧ W.IsEven Λ ∧ (𝓛 = {Λ} ∨ 𝓛 = {Λ' | IsLattice n Λ' ∧ Λ' ≤ Λ})

def reidx {I I' : Type} (τ : I' → I) : (List I → (n × X.Φ → ℂ) → ℂ) →ₗ[O X] List I' → (n × X.Φ → ℂ) → ℂ :=
  LinearMap.funLeft _ _ (List.map τ)

def Reps (𝕏 : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (N : ℕ) (R : Finset (n → k)) : Prop :=
  (∀ x ∈ R, x ∈ 𝕏 ∧ N • x ∈ Λ) ∧ ∀ y ∈ 𝕏, N • y ∈ Λ → ∃! x, x ∈ R ∧ y - x ∈ Λ

def sumLat (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) (Λ₁ : Submodule (𝓞 k) (n₁ → k)) (Λ₂ : Submodule (𝓞 k) (n₂ → k)) :
    Submodule (𝓞 k) (n → k) := Λ₁.comap (P₁.mulVecLin.restrictScalars _) ⊓ Λ₂.comap (P₂.mulVecLin.restrictScalars _)

def Sec (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (c : List (TChart n X)) :
    Submodule (O X) ((n × X.Φ → ℂ) → ℂ) := Submodule.span _ {f | IsSecOn W Y Λ c f}
def ChartNullFunctions (Y : Submodule k (n → k)) (c : List (TChart n X)) : Submodule (O X) ((n × X.Φ → ℂ) → ℂ) :=
  Submodule.span _ {f | ∀ z ∈ inf X Y, z ∈ gen c → f z = 0}

def exteriorProductFun (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) :
    ((n₁ × X.Φ → ℂ) → ℂ) →ₗ[O X] ((n₂ × X.Φ → ℂ) → ℂ) →ₗ[O X] (n × X.Φ → ℂ) → ℂ :=
  LinearMap.mk₂ _ (fun f g z => f (matInf X P₁ z) * g (matInf X P₂ z))
    (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [Subring.smul_def, mul_assoc])
    (fun _ _ _ => by ext; simp [mul_add]) (fun _ _ _ => by ext; simp [Subring.smul_def, mul_left_comm])

def IsProdChart (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) (c₁ : List (TChart n₁ X)) (c₂ : List (TChart n₂ X))
    (i : TChart n X) : Prop :=
  (∀ z, i.θ z = (c₁.map fun a => a.θ (matInf X P₁ z)).prod * (c₂.map fun a => a.θ (matInf X P₂ z)).prod) ∧
  ∀ z w, herm i.H₀ z w = herm (c₁.map TChart.H₀).sum (matInf X P₁ z) (matInf X P₁ w) +
    herm (c₂.map TChart.H₀).sum (matInf X P₂ z) (matInf X P₂ w)
end Defs

def Unity : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (I : Type) (V : I → List (TChart n X)) (c : List (TChart n X)),
  IsLattice n Λ → W.IsEven Λ → IsCov Y Λ V → c ≠ [] → Charts Λ c →
  ∃ (F : Finset I) (M : ℕ) (g : I → (n × X.Φ → ℂ) → ℂ),
    (∀ i ∈ F, IsIntOn X Y Λ (M • (c.map TChart.H₀).sum - ((V i).map TChart.H₀).sum) (g i)) ∧
    ∀ z ∈ inf X Y, ∑ i ∈ F, g i z * ((V i).map fun a => a.θ z).prod = (c.map fun a => a.θ z).prod ^ M

def FinCov : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Λ : Submodule (𝓞 k) (n → k)), IsLattice n Λ → W.IsEven Λ →
  ∃ (m : ℕ) (V : Fin m → List (TChart n X)), IsCov ⊤ Λ V

def ProdSec : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k)
  (Y₁ : Submodule k (n₁ → k)) (Y₂ : Submodule k (n₂ → k)) (Λ₁ : Submodule (𝓞 k) (n₁ → k)) (Λ₂ : Submodule (𝓞 k) (n₂ → k))
  (c₁ : List (TChart n₁ X)) (c₂ : List (TChart n₂ X)) (i : TChart n X), IsSum W W₁ W₂ P₁ P₂ →
  IsLattice n₁ Λ₁ → W₁.IsEven Λ₁ → IsLattice n₂ Λ₂ → W₂.IsEven Λ₂ → c₁ ≠ [] → c₂ ≠ [] → Charts Λ₁ c₁ → Charts Λ₂ c₂ →
  IsProdChart P₁ P₂ c₁ c₂ i → Function.Bijective (TensorProduct.lift (Subquotient₄.mul (exteriorProductFun P₁ P₂) (Sec W₁ Y₁ Λ₁ c₁) (ChartNullFunctions Y₁ c₁)
    (Sec W₂ Y₂ Λ₂ c₂) (ChartNullFunctions Y₂ c₂) (Sec W (sumSub P₁ P₂ Y₁ Y₂) (sumLat P₁ P₂ Λ₁ Λ₂) [i]) (ChartNullFunctions (sumSub P₁ P₂ Y₁ Y₂) [i])))

def Const : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (𝕏 : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (r : O X) (b : AmbientModule₄ n X), Isotropic W 𝕏 → IsAt W 𝕏 Λ 0 b →
  (∃ f, IsAt W 𝕏 Λ 1 f ∧ IsNull W 𝕏 1 (cob b - r • f)) →
  ∃ (c : O X) (b' : AmbientModule₄ n X), IsAt W 𝕏 Λ 0 b' ∧ IsNull W 𝕏 0 (b - (fun _ _ => (c : ℂ)) - r • b')

def ChartCoversSpan : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X),
  (∃ Λ, IsLattice n Λ ∧ W.IsEven Λ) ∧ (∀ Λ, IsLattice n Λ → W.IsEven Λ → ∃ U, IsCover W Λ U) ∧
  ∀ (Y : Submodule k (n → k)) (d : ℕ) (f : AmbientModule₄ n X), (f ∈ (C W Y).T d ↔ ∃ Λ, IsAt W Y Λ d f) ∧ (f ∈ (C W Y).B d ↔ IsNull W Y d f) ∧
    ∀ Λ, IsLattice n Λ → W.IsEven Λ → (f ∈ (CAt W Y Λ).T d ↔ IsAt W Y Λ d f) ∧ (IsNull W Y d f → IsAt W Y Λ d f) ∧
      ∀ Λ', IsLattice n Λ' → Λ' ≤ Λ → IsAt W Y Λ d f → IsAt W Y Λ' d f

def ChartComplexTorsionFree : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)),
  (C W Y).Good ∧ (C W Y).HasTorsionFreeTerms ∧ (∀ Λ, IsLattice n Λ → W.IsEven Λ → (CAt W Y Λ).Good ∧ (CAt W Y Λ).HasTorsionFreeTerms) ∧
  (∀ Y' ≤ Y, (C W Y).IsHom (C W Y') LinearMap.id) ∧
  (∀ f ∈ (C W Y).T 0, ev n X f ∈ complexPadicIntegers X.ι) ∧ ∀ f ∈ (C W Y).B 0, ev n X f = 0

def Rho : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)) (x : n → k), x ∈ Y →
  (C W Y).IsHom (C W Y) (rho W x) ∧ ambientCoboundary n X ∘ₗ rho W x = rho W x ∘ₗ ambientCoboundary n X ∧ rho W 0 = LinearMap.id ∧
  (∀ y, W.h x y = 0 → rho W x ∘ₗ rho W y = rho W (x + y)) ∧
  ∀ Λ d f, IsAt W Y Λ d f → (x ∈ Λ → IsNull W Y d (f - rho W x f)) ∧
    (∀ N : ℕ, 0 < N → N • x ∈ Λ → IsAt W Y (Λ.map ((N : 𝓞 k) • LinearMap.id)) d (rho W x f)) ∧
    ((∀ y ∈ Y, W.h x y = 0) → IsAt W Y Λ d (rho W x f))

def PullC : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n' : Type) [Fintype n'] [DecidableEq n'] (W' : Herm n' X) (M : Matrix n n' k) (Y : Submodule k (n → k)) (Y' : Submodule k (n' → k)), W'.β = W.β →
  (∀ x ∈ Y', M *ᵥ x ∈ Y) → (∀ x ∈ Y', ∀ y ∈ Y', W'.h x y = W.h (M *ᵥ x) (M *ᵥ y)) →
  (C W Y).IsHom (C W' Y') (pull X M) ∧ ev n' X ∘ₗ pull X M = ev n X ∧
  (∀ Λ Λ' d f, IsLattice n' Λ' → W'.IsEven Λ' → (∀ x ∈ Λ', M *ᵥ x ∈ Λ) → IsAt W Y Λ d f → IsAt W' Y' Λ' d (pull X M f)) ∧
  (∀ x ∈ Y', ∀ d f, IsNull W' Y' d (pull X M (rho W (M *ᵥ x) f) - rho W' x (pull X M f))) ∧
  pull X (1 : Matrix n n k) = LinearMap.id ∧
  ∀ (n'' : Type) [Fintype n''] [DecidableEq n''] (M' : Matrix n' n'' k), pull X (M * M') = pull X M' ∘ₗ pull X M

def ChartExteriorProduct : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k)
  (Y₁ : Submodule k (n₁ → k)) (Y₂ : Submodule k (n₂ → k)), IsSum W W₁ W₂ P₁ P₂ → W.index = W₁.index + W₂.index ∧
  (C W₁ Y₁).IsMul (C W₂ Y₂) (C W (sumSub P₁ P₂ Y₁ Y₂)) (box P₁ P₂) ∧
  (∀ f g, ev n X (box P₁ P₂ 0 0 f g) = ev n₁ X f * ev n₂ X g) ∧
  (∀ x a b f g, rho W x (box P₁ P₂ a b f g) = box P₁ P₂ a b (rho W₁ (P₁ *ᵥ x) f) (rho W₂ (P₂ *ᵥ x) g)) ∧
  ∀ Λ₁ Λ₂, IsLattice n₁ Λ₁ → W₁.IsEven Λ₁ → IsLattice n₂ Λ₂ → W₂.IsEven Λ₂ →
    IsLattice n (sumLat P₁ P₂ Λ₁ Λ₂) ∧ W.IsEven (sumLat P₁ P₂ Λ₁ Λ₂) ∧
    (CAt W₁ Y₁ Λ₁).IsMul (CAt W₂ Y₂ Λ₂) (CAt W (sumSub P₁ P₂ Y₁ Y₂) (sumLat P₁ P₂ Λ₁ Λ₂)) (box P₁ P₂)

def Affine : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (𝓛 : Set (Submodule (𝓞 k) (n → k))) (I : Type) (V : I → List (TChart n X))
  (c : List (TChart n X)), Levels W Λ 𝓛 → IsCovT Y Λ 𝓛 V → c ≠ [] → (∃ Λ' ∈ 𝓛, Charts Λ' c) →
  (Cv W Y 𝓛 c V).Good ∧ (Cv W Y 𝓛 c V).OnlyIn 0 ∧
  ∀ f ∈ (Cv W Y 𝓛 c V).Z 0, ∃ Λ' ∈ 𝓛, ∃ g, IsSecOn W Y Λ' c g ∧ f - (fun _ => g) ∈ (Cv W Y 𝓛 c V).B 0

def Indep : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (𝓛 : Set (Submodule (𝓞 k) (n → k))) (I I' : Type) (V : I → List (TChart n X))
  (V' : I' → List (TChart n X)) (τ : I' → I), Levels W Λ 𝓛 → IsCovT Y Λ 𝓛 V → IsCovT Y Λ 𝓛 V' →
  (∀ i, V (τ i) ⊆ V' i) →
  (Cv W Y 𝓛 [] V).Good ∧ (Cv W Y 𝓛 [] V).IsQuasiIso₂ (Cv W Y 𝓛 [] V') (reidx τ)

def CoverComputesComplexAtLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (I : Type) (V : I → List (TChart n X)) (τ : (n → k) → I),
  IsLattice n Λ → W.IsEven Λ → IsCov Y Λ V → (∀ x ∈ Y, InTube (V (τ x)) x ∧ ∀ a ∈ Λ, a ∈ Y → τ (x + a) = τ x) →
  (Cv W Y {Λ} [] V).IsQuasiIso₂ (CAt W Y Λ) (reidx τ)

def Vanish : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X), (∀ Λ, IsLattice n Λ → W.IsEven Λ → (CAt W ⊤ Λ).OnlyIn W.index ∧ (CAt W ⊤ Λ).CohomologyTorsionFree W.index) ∧
  (C W ⊤).OnlyIn W.index ∧ (C W ⊤).CohomologyTorsionFree W.index

def Bridge : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X), RespectsMatch W (br W) ∧ Function.Bijective (br W) ∧
  ∀ c : W.Z W.index, ∃ f : (C W ⊤).Z W.index, Match W W.index c f

def BridgeAct : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X),
  (∀ x, br W ∘ₗ W.rhoOnOmega x = (C W ⊤).hmap (C W ⊤) (rho W x) _ ∘ₗ br W) ∧
  (∀ g : W.U, br W ∘ₗ W.geometricActionOnOmega g = (C W ⊤).hmap (C W ⊤) (pull X (g⁻¹).1.1) _ ∘ₗ br W)

def Kunneth : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k)
  (Y₁ : Submodule k (n₁ → k)) (Y₂ : Submodule k (n₂ → k)) (Λ₁ : Submodule (𝓞 k) (n₁ → k)) (Λ₂ : Submodule (𝓞 k) (n₂ → k)),
  IsSum W W₁ W₂ P₁ P₂ → IsLattice n₁ Λ₁ → W₁.IsEven Λ₁ → IsLattice n₂ Λ₂ → W₂.IsEven Λ₂ →
  ((CAt W₁ Y₁ Λ₁).tens (CAt W₂ Y₂ Λ₂)).IsQuasiIso₂ (CAt W (sumSub P₁ P₂ Y₁ Y₂) (sumLat P₁ P₂ Λ₁ Λ₂)) (tot (box P₁ P₂))

def NontrivialCharacterAcyclic : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (𝕏 : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (N : ℕ) (χ : (n → k) → O X), Isotropic W 𝕏 →
  IsLattice n Λ → W.IsEven Λ → ¬ p ∣ N → (∃ x ∈ 𝕏, N • x ∈ Λ ∧ χ x ≠ 1) → (∀ x, χ x ^ N = 1) → ∀ d,
  ((CAt W 𝕏 Λ).eig (fun x : {x // x ∈ 𝕏 ∧ N • x ∈ Λ} => rho W x) (fun x => χ x)).Z d ≤
    ((CAt W 𝕏 Λ).eig (fun x : {x // x ∈ 𝕏 ∧ N • x ∈ Λ} => rho W x) (fun x => χ x)).Bd d

def Triv : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (𝕏 : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (N d : ℕ) (f : AmbientModule₄ n X) (x : n → k), Isotropic W 𝕏 → ¬ p ∣ N →
  IsAt W (perp W 𝕏) Λ d f → f ∈ (C W (perp W 𝕏)).Z d → x ∈ 𝕏 → N • x ∈ Λ → f - rho W x f ∈ (C W (perp W 𝕏)).Bd d

def Avg : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (l : ℕ) (𝕏 Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (d : ℕ), ¬ p ∣ l → Isotropic W 𝕏 → 𝕏 ≤ Y →
  IsLattice n Λ → (∀ a, ∃ R, Reps 𝕏 Λ (l ^ a) R ∧ ¬ p ∣ R.card) ∧ ∀ f, IsAt W Y Λ d f →
    (f ∈ (TranslationCoinvariantsComplex W l 𝕏 Y).B d ↔ ∃ a₀, ∀ a ≥ a₀, ∀ R, Reps 𝕏 Λ (l ^ a) R → IsNull W Y d (∑ x ∈ R, rho W x f))

def Exact : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (l : ℕ) (𝕏 Y : Submodule k (n → k)), ¬ p ∣ l → Isotropic W 𝕏 → 𝕏 ≤ Y →
  (TranslationCoinvariantsComplex W l 𝕏 Y).Good ∧ (TranslationCoinvariantsComplex W l 𝕏 Y).HasTorsionFreeTerms ∧ (C W Y).IsHom (TranslationCoinvariantsComplex W l 𝕏 Y) LinearMap.id ∧ ∀ d,
    (TranslationCoinvariantsComplex W l 𝕏 Y).Z d ≤ (C W Y).Z d ⊔ (TranslationCoinvariantsComplex W l 𝕏 Y).B d ∧
    (C W Y).Z d ⊓ (TranslationCoinvariantsComplex W l 𝕏 Y).Bd d = (C W Y).Bd d ⊔ rel W l 𝕏 Y d ((C W Y).Z d) ∧
    ((C W Y).CohomologyTorsionFree d → (TranslationCoinvariantsComplex W l 𝕏 Y).CohomologyTorsionFree d)

def ChartCoversSpanOfCover : Prop := T1_cover → ChartCoversSpan
def ChartTorsionFreeOfSpan : Prop := ChartCoversSpan → ChartComplexTorsionFree
def N_Rho : Prop := IntegersValuationRing → T1_rhoMul → T1_pairIm → ChartCoversSpan → Rho
def ChartPullbackOfCover : Prop := T1_cover → ChartCoversSpan → PullC
def ChartExteriorProductOfSpan : Prop := ChartCoversSpan → ChartExteriorProduct
def N_Affine : Prop := Unity → Affine
def N_Indep : Prop := Affine → Indep
def CoverComputesComplexAtLevelOfCover : Prop := T1_cover → ChartCoversSpan → ChartComplexTorsionFree → Indep → CoverComputesComplexAtLevel
def N_Vanish : Prop := T1_cover → T1_vanish → T1_rank → ChartCoversSpan → ChartComplexTorsionFree → CoverComputesComplexAtLevel → Vanish
def N_Bridge : Prop := T1_cover → SubquotientMapSpec → ChartCoversSpan → ChartComplexTorsionFree → FinCov → Indep → CoverComputesComplexAtLevel → Bridge
def N_BridgeAct : Prop := T1_cover → T1_rhoMul → T1_pairIm → T1_rhoZ → T1_geoZ → T1_moveChart → SubquotientMapSpec → IntegersValuationRing → ChartCoversSpan → ChartComplexTorsionFree →
  Rho → PullC → FinCov → Indep → CoverComputesComplexAtLevel → Bridge → BridgeAct
def N_Kunneth : Prop := T1_cover → IntegersValuationRing → ChartCoversSpan → ChartComplexTorsionFree → ChartExteriorProduct → FinCov → ProdSec → Affine → Indep → CoverComputesComplexAtLevel → Kunneth
def CharacterAcyclicOfKunneth : Prop := IntegersValuationRing → AlgVan → ChartCoversSpan → ChartComplexTorsionFree → Rho → PullC → ChartExteriorProduct → Kunneth → Const → NontrivialCharacterAcyclic
def N_Triv : Prop := IntegersValuationRing → AlgVan → ChartCoversSpan → ChartComplexTorsionFree → Rho → PullC → ChartExteriorProduct → Kunneth → NontrivialCharacterAcyclic → Triv
def N_Avg : Prop := IntegersValuationRing → ChartCoversSpan → Rho → Avg
def N_Exact : Prop := IntegersValuationRing → ChartCoversSpan → ChartComplexTorsionFree → Rho → Avg → Exact

end ArtinGalois.SmoothComplexQuotients
