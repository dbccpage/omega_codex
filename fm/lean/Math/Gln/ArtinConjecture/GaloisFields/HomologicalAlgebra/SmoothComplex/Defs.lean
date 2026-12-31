import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.Defs
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients

section Algebra
variable {R : Type} [CommRing R] {A A' A'' : Type} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup A''] [Module R A'']

abbrev Subquotient₄ (T B : Submodule R A) : Type := T ⧸ B.comap T.subtype

def Subquotient₄.Induces (φ : A →ₗ[R] A') {T B : Submodule R A} {T' B' : Submodule R A'} (m : Subquotient₄ T B →ₗ[R] Subquotient₄ T' B') : Prop :=
  ∀ a : T, ∃ h : φ a ∈ T', m (Submodule.Quotient.mk a) = Submodule.Quotient.mk ⟨φ a, h⟩

def Subquotient₄.map (φ : A →ₗ[R] A') (T B : Submodule R A) (T' B' : Submodule R A') : Subquotient₄ T B →ₗ[R] Subquotient₄ T' B' :=
  Classical.epsilon (Subquotient₄.Induces φ)

def Subquotient₄.Induces₂ (μ : A →ₗ[R] A' →ₗ[R] A'') {T B : Submodule R A} {T' B' : Submodule R A'} {T'' B'' : Submodule R A''}
    (m : Subquotient₄ T B →ₗ[R] Subquotient₄ T' B' →ₗ[R] Subquotient₄ T'' B'') : Prop :=
  ∀ (a : T) (b : T'), ∃ h : μ a b ∈ T'',
    m (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = Submodule.Quotient.mk ⟨μ a b, h⟩

def Subquotient₄.mul (μ : A →ₗ[R] A' →ₗ[R] A'') (T B : Submodule R A) (T' B' : Submodule R A') (T'' B'' : Submodule R A'') :
    Subquotient₄ T B →ₗ[R] Subquotient₄ T' B' →ₗ[R] Subquotient₄ T'' B'' := Classical.epsilon (Subquotient₄.Induces₂ μ)

variable (R A) in
structure Cx where
  T : ℕ → Submodule R A
  B : ℕ → Submodule R A
  δ : A →ₗ[R] A

namespace Cx
variable (C : Cx R A) (C' : Cx R A') (C'' : Cx R A'')

abbrev X (d : ℕ) : Type := Subquotient₄ (C.T d) (C.B d)
def d (i : ℕ) : C.X i →ₗ[R] C.X (i + 1) := Subquotient₄.map C.δ _ _ _ _
def Good : Prop := ∀ i, C.B i ≤ C.T i ∧ C.T i ≤ (C.T (i + 1)).comap C.δ ∧ C.B i ≤ (C.B (i + 1)).comap C.δ ∧
  C.T i ≤ (C.B (i + 2)).comap (C.δ ∘ₗ C.δ)
def Z (i : ℕ) : Submodule R A := C.T i ⊓ (C.B (i + 1)).comap C.δ
def Bd : ℕ → Submodule R A
  | 0 => C.B 0
  | i + 1 => C.B (i + 1) ⊔ (C.T i).map C.δ
abbrev H (i : ℕ) : Type := Subquotient₄ (C.Z i) (C.Bd i)
def IsHom (φ : A →ₗ[R] A') : Prop := ∀ i, C.T i ≤ (C'.T i).comap φ ∧ C.B i ≤ (C'.B i).comap φ ∧
  C.T i ≤ (C'.B (i + 1)).comap (φ ∘ₗ C.δ - C'.δ ∘ₗ φ)
def map (φ : A →ₗ[R] A') (i : ℕ) : C.X i →ₗ[R] C'.X i := Subquotient₄.map φ _ _ _ _
def hmap (φ : A →ₗ[R] A') (i : ℕ) : C.H i →ₗ[R] C'.H i := Subquotient₄.map φ _ _ _ _
def IsQuasiIso₂ (φ : A →ₗ[R] A') : Prop := C.IsHom C' φ ∧ ∀ i, Function.Bijective (C.hmap C' φ i)
def OnlyIn (j : ℕ) : Prop := ∀ i ≠ j, C.Z i ≤ C.Bd i
def Flat : Prop := ∀ i, Module.Flat R (C.X i)
def IsMul (μ : ℕ → ℕ → A →ₗ[R] A' →ₗ[R] A'') : Prop := ∀ a b, ∀ x ∈ C.T a, ∀ y ∈ C'.T b,
  μ a b x y ∈ C''.T (a + b) ∧ ((x ∈ C.B a ∨ y ∈ C'.B b) → μ a b x y ∈ C''.B (a + b)) ∧
  C''.δ (μ a b x y) - (μ (a + 1) b (C.δ x) y + (-1 : R) ^ a • μ a (b + 1) x (C'.δ y)) ∈ C''.B (a + b + 1)
def mul (μ : ℕ → ℕ → A →ₗ[R] A' →ₗ[R] A'') (a b : ℕ) : C.X a →ₗ[R] C'.X b →ₗ[R] C''.X (a + b) := Subquotient₄.mul (μ a b) _ _ _ _ _ _
def hmul (μ : ℕ → ℕ → A →ₗ[R] A' →ₗ[R] A'') (a b : ℕ) : C.H a →ₗ[R] C'.H b →ₗ[R] C''.H (a + b) := Subquotient₄.mul (μ a b) _ _ _ _ _ _

def fib (C₁ C₂ C₃ : Cx R A) : Cx R (A × A) where
  T i := (C₁.T i).prod (C₃.T i) ⊓ (C₂.B i).comap (LinearMap.fst R A A - LinearMap.snd R A A)
  B i := (C₁.B i).prod (C₃.B i)
  δ := C₁.δ.prodMap C₃.δ
end Cx
end Algebra

open ArtinGalois.T
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n n' n₁ n₂ : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {X : CMTypeData k p}

variable (X) in
abbrev O : Type := complexPadicIntegers X.ι

variable (n X) in
abbrev AmbientModule₄ : Type := List (n → k) → (n × X.Φ → ℂ) → ℂ

lemma cob_add {I A : Type} [AddCommGroup A] (s : List I) : ∀ f g : List I → A, cob (f + g) s = cob f s + cob g s := by
  induction s with
  | nil => intro f g; simp [cob]
  | cons x s ih =>
    intro f g
    have := ih (fun t => f (x :: t)) (fun t => g (x :: t))
    simp only [cob, Pi.add_apply]
    rw [show (fun t => f (x :: t) + g (x :: t)) = (fun t => f (x :: t)) + (fun t => g (x :: t)) from rfl, this]; abel

lemma cob_smul {I A R : Type} [CommRing R] [AddCommGroup A] [Module R A] (c : R) (s : List I) :
    ∀ f : List I → A, cob (c • f) s = c • cob f s := by
  induction s with
  | nil => intro f; simp [cob]
  | cons x s ih =>
    intro f
    have := ih (fun t => f (x :: t))
    simp only [cob, Pi.smul_apply, smul_sub]
    rw [show (fun t => c • f (x :: t)) = c • (fun t => f (x :: t)) from rfl, this]

variable (n X) in
def ambientCoboundary : AmbientModule₄ n X →ₗ[O X] AmbientModule₄ n X where
  toFun f := cob f
  map_add' f g := funext fun s => cob_add s f g
  map_smul' c f := funext fun s => cob_smul c s f

variable (X) in
def inf (Y : Submodule k (n → k)) : Submodule ℂ (n × X.Φ → ℂ) := Submodule.span ℂ (emb X.Φ '' (Y : Set (n → k)))

variable (X) in
def matInf (M : Matrix n n' k) (z : n' × X.Φ → ℂ) : n × X.Φ → ℂ := fun a => ∑ j, a.2.1 (M a.1 j) * z (j, a.2)

variable (X) in
def pull (M : Matrix n n' k) : AmbientModule₄ n X →ₗ[O X] AmbientModule₄ n' X where
  toFun f s z := f (s.map (M *ᵥ ·)) (matInf X M z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def aw (a : ℕ) : AmbientModule₄ n X →ₗ[O X] AmbientModule₄ n X →ₗ[O X] AmbientModule₄ n X :=
  LinearMap.mk₂ _ (fun f g s z => f (s.take (a + 1)) z * g (s.drop a) z)
    (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [Subring.smul_def, mul_assoc])
    (fun _ _ _ => by ext; simp [mul_add]) (fun _ _ _ => by ext; simp [Subring.smul_def, mul_left_comm])

def box (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) (a _b : ℕ) : AmbientModule₄ n₁ X →ₗ[O X] AmbientModule₄ n₂ X →ₗ[O X] AmbientModule₄ n X :=
  (aw a).compl₁₂ (pull X P₁) (pull X P₂)

variable (n X) in
def ev : AmbientModule₄ n X →ₗ[O X] ℂ where
  toFun f := f [0] 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (W : Herm n X)

def rho (x : n → k) : AmbientModule₄ n X →ₗ[O X] AmbientModule₄ n X where
  toFun f s := W.rho x (f (s.map (· - x)))
  map_add' _ _ := by ext; simp
  map_smul' c f := by ext s z; simp [Subring.smul_def]

structure IsCover (Λ : Submodule (𝓞 k) (n → k)) (U : (n → k) → List (TChart n X)) : Prop where
  lat : IsLattice n Λ
  even : W.IsEven Λ
  ne : ∀ x, U x ≠ []
  chart : ∀ x, ∀ i ∈ U x, IsChart i ∧ Λ ≤ i.Λ ∧ ‖X.ι (normalisedValue i.H₀ i.θ (emb X.Φ x))‖ = 1
  per : ∀ x, ∀ a ∈ Λ, U (x + a) = U x

variable (X) in
structure IsIntOn (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (H : Matrix (n × X.Φ) (n × X.Φ) ℂ)
    (g : (n × X.Φ → ℂ) → ℂ) : Prop where
  an : ∀ z, AnalyticAt ℂ g z
  fix : ∀ a ∈ Λ, a ∈ Y → ∀ z ∈ inf X Y, shift H (emb X.Φ a) g z = g z
  le : ∀ x ∈ Y, ‖X.ι (normalisedValue H g (emb X.Φ x))‖ ≤ 1

def IsSecOn (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (c : List (TChart n X))
    (f : (n × X.Φ → ℂ) → ℂ) : Prop :=
  ∃ (m : ℕ) (g : (n × X.Φ → ℂ) → ℂ), IsIntOn X Y Λ (W.H + m • (c.map TChart.H₀).sum) g ∧
    ∀ z ∈ inf X Y, z ∈ gen c → f z = g z / (c.map fun i => i.θ z).prod ^ m

def IsAt (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (d : ℕ) (f : AmbientModule₄ n X) : Prop :=
  ∃ U, IsCover W Λ U ∧ ∀ s : List (n → k), s.length = d + 1 → (∀ x ∈ s, x ∈ Y) →
    IsSecOn W Y Λ (s.flatMap U) (f s) ∧
    ∀ s' : List (n → k), (∀ x ∈ s', x ∈ Y) → List.Forall₂ (fun x x' => x' - x ∈ Λ) s s' →
      ∀ z ∈ inf X Y, z ∈ gen (s.flatMap U) → f s' z = f s z

def IsNull (Y : Submodule k (n → k)) (d : ℕ) (f : AmbientModule₄ n X) : Prop :=
  ∃ Λ U, IsCover W Λ U ∧ ∀ s : List (n → k), s.length = d + 1 → (∀ x ∈ s, x ∈ Y) →
    ∀ z ∈ inf X Y, z ∈ gen (s.flatMap U) → f s z = 0

def C (Y : Submodule k (n → k)) : Cx (O X) (AmbientModule₄ n X) where
  T d := Submodule.span _ {f | ∃ Λ, IsAt W Y Λ d f}
  B d := Submodule.span _ {f | IsNull W Y d f}
  δ := ambientCoboundary n X

abbrev ω : Type := (C W ⊤).H W.index

def rel (l : ℕ) (𝕏 Y : Submodule k (n → k)) (d : ℕ) (F : Set (AmbientModule₄ n X)) : Submodule (O X) (AmbientModule₄ n X) :=
  Submodule.span _ {u | ∃ f ∈ F, ∃ Λ x, IsAt W Y Λ d f ∧ x ∈ 𝕏 ∧ (∃ a : ℕ, l ^ a • x ∈ Λ) ∧ u = f - rho W x f}

def TranslationCoinvariantsComplex (l : ℕ) (𝕏 Y : Submodule k (n → k)) : Cx (O X) (AmbientModule₄ n X) where
  T := (C W Y).T
  B d := (C W Y).B d ⊔ rel W l 𝕏 Y d Set.univ
  δ := ambientCoboundary n X

def Isotropic (𝕏 : Submodule k (n → k)) : Prop := ∀ x ∈ 𝕏, ∀ y ∈ 𝕏, W.h x y = 0

def perp (𝕏 : Submodule k (n → k)) : Submodule k (n → k) where
  carrier := {y | ∀ x ∈ 𝕏, W.h y x = 0}
  zero_mem' x _ := by simp [Herm.h]
  add_mem' {a b} ha hb x hx := by
    have h1 := ha x hx; have h2 := hb x hx
    simp only [Herm.h, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *; rw [h1, h2, add_zero]
  smul_mem' c a ha x hx := by
    have h1 := ha x hx
    simp only [Herm.h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *; rw [h1, mul_zero]

abbrev ωX (l : ℕ) (𝕏 : Submodule k (n → k)) : Type := (TranslationCoinvariantsComplex W l 𝕏 ⊤).H W.index

def toX (l : ℕ) (𝕏 : Submodule k (n → k)) : ω W →ₗ[O X] ωX W l 𝕏 := (C W ⊤).hmap (TranslationCoinvariantsComplex W l 𝕏 ⊤) LinearMap.id _

def D (l : ℕ) (𝕏 : Submodule k (n → k)) : Cx (O X) (AmbientModule₄ n X × AmbientModule₄ n X) :=
  Cx.fib (TranslationCoinvariantsComplex W l 𝕏 ⊤) (TranslationCoinvariantsComplex W l 𝕏 (perp W 𝕏)) (C W (perp W 𝕏))

def cls (l : ℕ) (𝕏 : Submodule k (n → k)) : (D W l 𝕏).H W.index →ₗ[O X] ωX W l 𝕏 :=
  (D W l 𝕏).hmap (TranslationCoinvariantsComplex W l 𝕏 ⊤) (LinearMap.fst _ _ _) _

variable (n X) in
def evD : AmbientModule₄ n X × AmbientModule₄ n X →ₗ[O X] ℂ := ev n X ∘ₗ LinearMap.snd _ _ _

def evX (l : ℕ) (𝕏 : Submodule k (n → k)) : (D W l 𝕏).X 0 →ₗ[O X] Subquotient₄ (Submodule.span (O X) {(1 : ℂ)}) ⊥ :=
  Subquotient₄.map (evD n X) _ _ _ _

variable (X) in
def pullbackOnPairs (M : Matrix n n' k) : AmbientModule₄ n X × AmbientModule₄ n X →ₗ[O X] AmbientModule₄ n' X × AmbientModule₄ n' X := (pull X M).prodMap (pull X M)
def exteriorProductOnPairs (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) (a b : ℕ) :
    AmbientModule₄ n₁ X × AmbientModule₄ n₁ X →ₗ[O X] AmbientModule₄ n₂ X × AmbientModule₄ n₂ X →ₗ[O X] AmbientModule₄ n X × AmbientModule₄ n X :=
  LinearMap.mk₂ _ (fun u v => (box P₁ P₂ a b u.1 v.1, box P₁ P₂ a b u.2 v.2))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

structure IsIsom (W' : Herm n' X) (M : Matrix n n' k) : Prop where
  β : W'.β = W.β
  h : ∀ x y, W'.h x y = W.h (M *ᵥ x) (M *ᵥ y)
  bij : Function.Bijective (M *ᵥ · : (n' → k) → n → k)

structure IsSum (W₁ : Herm n₁ X) (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) : Prop where
  β₁ : W₁.β = W.β
  β₂ : W₂.β = W.β
  h : ∀ x y, W.h x y = W₁.h (P₁ *ᵥ x) (P₁ *ᵥ y) + W₂.h (P₂ *ᵥ x) (P₂ *ᵥ y)
  bij : Function.Bijective fun x : n → k => (P₁ *ᵥ x, P₂ *ᵥ x)

def sumSub (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k) (𝕏₁ : Submodule k (n₁ → k)) (𝕏₂ : Submodule k (n₂ → k)) :
    Submodule k (n → k) := 𝕏₁.comap P₁.mulVecLin ⊓ 𝕏₂.comap P₂.mulVecLin

end ArtinGalois.SmoothComplexQuotients
