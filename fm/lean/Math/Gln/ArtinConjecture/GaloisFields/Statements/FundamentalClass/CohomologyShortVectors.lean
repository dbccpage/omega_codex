import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.InertLattices
import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.TwoGroups
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped ComplexOrder Classical
namespace ArtinGalois.HermitianSpaceCohomology
open ArtinGalois.MiddleSpace (CMConjugation Inert Unram)

abbrev PlaceOfField (K : Type) [Field K] [NumberField K] : Type := HeightOneSpectrum (𝓞 K)
variable {K : Type} [Field K] [NumberField K]

def OverReal (X : CMConjugation K) (τ : K →+* ℂ) : Prop := ∀ x, τ (X.c x) = star (τ x)
def IsConj (X : CMConjugation K) (w w' : PlaceOfField K) : Prop := ∀ x : K, w'.valuation K (X.c x) = w.valuation K x
def IsSameRealPlace (X : CMConjugation K) (σ τ : K →+* ℂ) : Prop := (∀ x, X.c x = x → τ x = σ x) ∨ ∀ x, X.c x = x → τ x = star (σ x)

structure Base (K : Type) [Field K] [NumberField K] (p : ℕ) where
  X : CMConjugation K
  unram : Unram X
  real : ∀ τ : K →+* ℂ, (∀ x, X.c x = x → star (τ x) = τ x) → OverReal X τ
  Cx : Finset (K →+* ℂ)
  cx : ∀ σ ∈ Cx, ¬ OverReal X σ
  cover : ∀ τ, ¬ OverReal X τ → ∃! σ, σ ∈ Cx ∧ IsSameRealPlace X σ τ
  S : Finset (PlaceOfField K)
  split : ∀ w ∈ S, ∀ w' ∈ S, ¬ IsConj X w w'
  above : ∀ w : PlaceOfField K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ S ∨ ∃ w' ∈ S, IsConj X w w'

section Form
variable (X : CMConjugation K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
def h (x y : Fin n → K) : K := ∑ i, ∑ j, x i * A i j * X.c (y j)
structure Positive : Prop where
  herm : ∀ i j, X.c (A j i) = A i j
  nondeg : A.det ≠ 0
  pos : ∀ τ, OverReal X τ → ∀ x, x ≠ 0 → 0 < (τ (h X A x x)).re
def U : Subgroup (GL (Fin n) K) where
  carrier := {g | ∀ x y, h X A (g.1 *ᵥ x) (g.1 *ᵥ y) = h X A x y}
  one_mem' := by simp
  mul_mem' {a b} ha hb x y := by simp only [Units.val_mul, ← mulVec_mulVec]; rw [ha, hb]
  inv_mem' {a} ha x y := by
    have := ha (a⁻¹.1 *ᵥ x) (a⁻¹.1 *ᵥ y)
    simp only [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at this
    exact this.symm
abbrev Lat (K : Type) [Field K] [NumberField K] (n : ℕ) : Type := Submodule (𝓞 K) (Fin n → K)
def dual (Λ : Lat K n) : Set (Fin n → K) := {x | ∀ y ∈ Λ, IsIntegral ℤ (h X A x y)}
def LocMem (w : PlaceOfField K) (L : Set (Fin n → K)) (x : Fin n → K) : Prop := ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ L
def IsVLat (Λ : Lat K n) : Prop := Λ.FG ∧ Submodule.span K (Λ : Set (Fin n → K)) = ⊤ ∧ ∀ w : PlaceOfField K,
  (∀ x, LocMem w Λ x ↔ LocMem w (dual X A Λ) x) ∨
    ∃ q : Inert X, q.v = w ∧ ∀ x, LocMem w Λ (q.ϖ • x) ↔ LocMem w (dual X A Λ) x
def OddAt (q : Inert X) (a : K) : Prop := ∃ k : ℤ, q.v.valuation K a = WithZero.exp (2 * k + 1)
end Form

variable {p : ℕ} (B : Base K p) (n : ℕ)
abbrev LocalGeneralLinearProduct₂ : Type := ∀ w : B.S, GL (Fin n) (w.1.adicCompletion K)
structure IsLevel (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) : Prop where
  prod : ∀ g, g ∈ 𝒰 ↔ ∀ w, Pi.mulSingle w (g w) ∈ 𝒰
  opn : IsOpen (𝒰 : Set (LocalGeneralLinearProduct₂ B n))
  cong : ∀ g ∈ 𝒰, ∀ w i j, Valued.v ((g w).1 i j) ≤ 1 ∧ Valued.v (((g w).1 - 1) i j) ≤ Valued.v (p : w.1.adicCompletion K)
abbrev Fr : Type := Lat K n × LocalGeneralLinearProduct₂ B n
abbrev RealMajorant : Type := B.Cx → Fin n → Fin n → ℝ
def dimY : ℕ := n ^ 2 * B.Cx.card
variable {B n}
def hm (x : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => ((x a b + x b a) / 2 : ℝ) + Complex.I * ((x a b - x b a) / 2 : ℝ)
def un (m : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℝ := fun a b => (m a b).re + (m a b).im
def cone : Set (RealMajorant B n) := {x | ∀ σ, (hm (x σ)).PosDef}
def majorantAction₂ (γ : GL (Fin n) K) (x : RealMajorant B n) : RealMajorant B n := fun σ => un ((γ⁻¹.1.map σ.1)ᴴ * hm (x σ) * γ⁻¹.1.map σ.1)
def actF (γ : GL (Fin n) K) (u : LocalGeneralLinearProduct₂ B n) (a : Fr B n) : Fr B n :=
  (a.1.map ((Matrix.toLin' γ.1).restrictScalars (𝓞 K)),
    fun w => Matrix.GeneralLinearGroup.map (algebraMap K (w.1.adicCompletion K)) γ * a.2 w * (u w)⁻¹)
variable (A : Matrix (Fin n) (Fin n) K)
def Valid (a : Fr B n) : Prop := IsVLat B.X A a.1 ∧ ∀ (w : B.S) (x : Fin n → K), LocMem w.1 a.1 x ↔
  ∀ i, Valued.v (((a.2 w)⁻¹.1 *ᵥ fun j => algebraMap K (w.1.adicCompletion K) (x j)) i) ≤ 1
def len2 (x : RealMajorant B n) (v : Fin n → K) : ℝ :=
  ∑ σ : B.Cx, ((star (σ.1 ∘ v) ⬝ᵥ hm (x σ) *ᵥ (σ.1 ∘ v)).re +
    ((σ.1 ∘ (A *ᵥ (B.X.c ∘ v))) ⬝ᵥ (hm (x σ))⁻¹ *ᵥ star (σ.1 ∘ (A *ᵥ (B.X.c ∘ v)))).re) +
  ∑ τ : K →+* ℂ with OverReal B.X τ, (τ (h B.X A v v)).re
def EpsilonShortVectorSpan (ε : ℝ) (Λ : Lat K n) (x : RealMajorant B n) : Submodule K (Fin n → K) := Submodule.span K {v | v ∈ Λ ∧ len2 A x v < ε ^ 2}
def Bd (ε : ℝ) (Λ : Lat K n) (s : Set (RealMajorant B n)) : Prop := ∃ v ∈ Λ, v ≠ 0 ∧ ∀ x ∈ s, len2 A x v < ε ^ 2

section Coh
variable {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
variable (B n M) in
abbrev DegreeComponent (i : ℕ) : Type := Fr B n → (Fin (i + 1) → RealMajorant B n) → M
def co (i : ℕ) : Submodule R (DegreeComponent B n M i) where
  carrier := {F | (∀ a t, ¬ (Valid A a ∧ ∀ k, t k ∈ cone) → F a t = 0) ∧
    ∀ γ ∈ U B.X A, ∀ (u : 𝒰) a t, F (actF γ u a) (majorantAction₂ γ ∘ t) = ρ u (F a t)}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  add_mem' a b := ⟨fun x t h => by simp [a.1 x t h, b.1 x t h], fun γ hγ u x t => by simp [a.2 γ hγ, b.2 γ hγ]⟩
  smul_mem' c _ a := ⟨fun x t h => by simp [a.1 x t h], fun γ hγ u x t => by simp [a.2 γ hγ]⟩
variable (R) in
def δ (i : ℕ) : DegreeComponent B n M i →ₗ[R] DegreeComponent B n M (i + 1) where
  toFun F a t := if ∀ k, t k ∈ cone then ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary (F a) t else 0
  map_add' F G := by funext a t; simp only [Pi.add_apply]; split_ifs <;> simp [ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary, Finset.sum_add_distrib]
  map_smul' c F := by
    funext a t; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs
    · simp only [ArtinGalois.RelativeCocycleSlantOperator.homogeneousCoboundary, Finset.smul_sum, Pi.smul_apply]; exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    · simp
def CocycleSubmodule₂ (i : ℕ) : Submodule R (DegreeComponent B n M i) := co A ρ i ⊓ LinearMap.ker (δ R i)
def BB : ∀ i : ℕ, Submodule R (DegreeComponent B n M i)
  | 0 => ⊥
  | i + 1 => (co A ρ i).map (δ R i)
abbrev SpaceCohomology (i : ℕ) : Type := CocycleSubmodule₂ A ρ i ⧸ (BB A ρ i).comap (CocycleSubmodule₂ A ρ i).subtype
end Coh

def orient (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (t : Fin (dimY B n + 1) → RealMajorant B n) : ℤ :=
  (SignType.sign (Matrix.of fun i j : Fin (dimY B n) => (t j.succ - t 0) (o i).1 (o i).2.1 (o i).2.2).det : SignType)
abbrev Chain (B : Base K p) (n : ℕ) : Type := (Fr B n × (Fin (dimY B n + 1) → RealMajorant B n)) →₀ ℤ
structure IsFund (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)) (o : Fin (dimY B n) ≃ B.Cx × Fin n × Fin n) (ε : ℝ) (ch : Chain B n) : Prop where
  valid : ∀ σ ∈ ch.support, Valid A σ.1 ∧ ∀ k, σ.2 k ∈ cone
  cycle : 0 < dimY B n → ∀ f : Fr B n → (Fin (dimY B n) → RealMajorant B n) → ℤ,
    (∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, ∀ a t, f (actF γ u a) (majorantAction₂ γ ∘ t) = f a t) → (∀ a t, Bd A ε a.1 (Set.range t) → f a t = 0) →
    ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (dimY B n + 1), (-1) ^ k.val * f σ.1 (σ.2 ∘ k.succAbove) = 0
  once : ∀ a x₀, Valid A a → x₀ ∈ cone → EpsilonShortVectorSpan A ε a.1 x₀ = ⊥ → ∀ᶠ x in nhds x₀,
    (∀ σ ∈ ch.support, ∀ γ ∈ U B.X A, ∀ u ∈ 𝒰, actF γ u a = σ.1 → ∀ k : Fin (dimY B n + 1),
      majorantAction₂ γ x ∉ convexHull ℝ (Set.range (σ.2 ∘ k.succAbove))) →
    ∑ σ ∈ ch.support, ch σ * orient o σ.2 *
      (Nat.card {γ : U B.X A // (∃ u ∈ 𝒰, actF γ.1 u a = σ.1) ∧ majorantAction₂ γ.1 x ∈ convexHull ℝ (Set.range σ.2)} : ℤ) = 1

section Op
variable {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B n)} {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
variable (B n R M M') in
abbrev Ker : Type := Fr B n → Fr B n → List (RealMajorant B n × RealMajorant B n) → M →ₗ[R] M'
variable (A' : Matrix (Fin n) (Fin n) K) (ρ : Representation R 𝒰 M) (ρ' : Representation R 𝒰 M')
structure IsKer (ε : ℝ) (β : Ker B n R M M') : Prop where
  equiv : ∀ γ ∈ U B.X A, ∀ γ' ∈ U B.X A', ∀ (u u' : 𝒰) a a' s,
    β (actF γ u a) (actF γ' u' a') (s.map fun x => (majorantAction₂ γ x.1, majorantAction₂ γ' x.2)) = ρ' u' ∘ₗ β a a' s ∘ₗ ρ u⁻¹
  cocycle : ∀ a a' s, Valid A a → Valid A' a' → (∀ x ∈ s, x.1 ∈ cone ∧ x.2 ∈ cone) → s.length = dimY B n + 2 →
    ArtinSoluble.Z.K.cob (β a a') s = 0
  rel : ∀ a a' s, Valid A a → (∀ x ∈ s, x.1 ∈ cone) → Bd A ε a.1 {x | x ∈ s.map Prod.fst} → β a a' s = 0
def opC (ch : Chain B n) (β : Ker B n R M M') (i : ℕ) (F : DegreeComponent B n M i) : DegreeComponent B n M' i := fun a' τ =>
  if hi : i ≤ dimY B n ∧ Valid A' a' ∧ ∀ k, τ k ∈ cone then
    ∑ σ ∈ ch.support, ch σ • ∑ P ∈ ArtinGalois.RelativeCocycleSlantOperator.paths (dimY B n - i) i, ArtinGalois.RelativeCocycleSlantOperator.sgn P •
      β σ.1 a' (List.ofFn fun k => (σ.2 ⟨i + (P k).1.val, by have := (P k).1.isLt; omega⟩, τ (P k).2))
        (F σ.1 fun k => σ.2 ⟨k.val, by have := k.isLt; omega⟩)
  else 0
def IsOp (ch : Chain B n) (β : Ker B n R M M') (i : ℕ) (T : SpaceCohomology A ρ i →ₗ[R] SpaceCohomology A' ρ' i) : Prop :=
  ∀ F : CocycleSubmodule₂ A ρ i, ∃ hF : opC A' ch β i F.1 ∈ CocycleSubmodule₂ A' ρ' i, T (Submodule.Quotient.mk F) = Submodule.Quotient.mk ⟨_, hF⟩
def RelCob (ε : ℝ) (β β' : Ker B n R M M') : Prop := ∃ e : Ker B n R M M',
  (∀ γ ∈ U B.X A, ∀ γ' ∈ U B.X A', ∀ (u u' : 𝒰) a a' s,
    e (actF γ u a) (actF γ' u' a') (s.map fun x => (majorantAction₂ γ x.1, majorantAction₂ γ' x.2)) = ρ' u' ∘ₗ e a a' s ∘ₗ ρ u⁻¹) ∧
  (∀ a a' s, Valid A a → (∀ x ∈ s, x.1 ∈ cone) → (s = [] ∨ Bd A ε a.1 {x | x ∈ s.map Prod.fst}) → e a a' s = 0) ∧
  ∀ a a' s, Valid A a → Valid A' a' → (∀ x ∈ s, x.1 ∈ cone ∧ x.2 ∈ cone) → s.length = dimY B n + 1 →
    β a a' s - β' a a' s = ArtinSoluble.Z.K.cob (e a a') s
end Op

structure IsScale (X : CMConjugation K) (a : K) : Prop where
  ne : a ≠ 0
  real : X.c a = a
  pos : ∀ τ, OverReal X τ → 0 < (τ a).re

end ArtinGalois.HermitianSpaceCohomology
