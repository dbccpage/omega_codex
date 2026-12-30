import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
noncomputable section
namespace ArtinAllFields.Kron
open Matrix
open ArtinSoluble.Z.K (Af Pl idem cob)

structure Site (V X A : Type) where
  allowed : List V → Prop
  dom : Set X
  supp : List V → Set X
  sym : Set ((V → V) × (X → X) × A)

section
variable {V X V' X' V'' X'' A : Type} [TopologicalSpace X] [TopologicalSpace X'] [CommRing A]

structure IsTest (O U : Set X) : Prop where
  compact : IsCompact U
  isOpen : IsOpen U
  sub : U ⊆ O

def IsDist {M : Type} [AddCommGroup M] (O : Set X) (m : Set X → M) : Prop :=
  ∀ U U', IsTest O U → IsTest O U' → Disjoint U U' → m (U ∪ U') = m U + m U'

def kuhn {M : Type} [AddCommGroup M] {n : ℕ} (c : List V → M) (v : Finset (Fin n) → V) : M :=
  ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) • c (.ofFn fun i : Fin (n + 1) => v {j | (π.symm j).1 < i.1})

namespace Site
variable (S : Site V X A) (S' : Site V' X' A)

structure IsCochain (c : List V → Set X → A) : Prop where
  nil : c [] = 0
  dist : ∀ s, S.allowed s → IsDist S.dom (c s)
  supp : ∀ s U, S.allowed s → IsTest S.dom U → Disjoint U (S.supp s) → c s U = 0
  sym : ∀ g ∈ S.sym, ∀ s U, S.allowed s → IsTest S.dom U → g.2.2 * c (s.map g.1) (g.2.1 '' U) = c s U

structure IsCocycle (n : ℕ) (c : List V → Set X → A) : Prop extends S.IsCochain c where
  deg : ∀ s, s.length ≠ n + 1 → c s = 0
  closed : ∀ s U, S.allowed s → IsTest S.dom U → cob (c · U) s = 0

def IsExact (c : List V → Set X → A) : Prop :=
  ∃ h, S.IsCochain h ∧ ∀ s U, S.allowed s → IsTest S.dom U → c s U = cob (h · U) s

def prod : Site (V × V') (X × X') A where
  allowed s := S.allowed (s.map Prod.fst) ∧ S'.allowed (s.map Prod.snd)
  dom := S.dom ×ˢ S'.dom
  supp s := S.supp (s.map Prod.fst) ×ˢ S'.supp (s.map Prod.snd)
  sym := (fun g => (Prod.map g.1 id, Prod.map g.2.1 id, g.2.2)) '' S.sym ∪
    (fun g => (Prod.map id g.1, Prod.map id g.2.1, g.2.2)) '' S'.sym

def IsProd (n : ℕ) (c : List V → Set X → A) (c' : List V' → Set X' → A) (c'' : List V'' → Set X'' → A)
    (f : V × V' → V'') (g : X × X' → X'') : Prop :=
  ∃ (u : ℤˣ) (h : _), (S.prod S').IsCochain h ∧ ∀ s U U', (S.prod S').allowed s → IsTest S.dom U → IsTest S'.dom U' →
    c'' (s.map f) (g '' U ×ˢ U') =
      (u : ℤ) * c ((s.take (n + 1)).map Prod.fst) U * c' ((s.drop n).map Prod.snd) U' + cob (h · (U ×ˢ U')) s

end Site
end

variable (K : Type) [Field K] [NumberField K] (J : Type) [Fintype J] [DecidableEq J]

abbrev LVx : Type := GL J K × Submodule K (J → K)

abbrev Rat : Type := (J → K) × (J → K)

abbrev Vx : Type := LVx K J × Rat K J

variable {K J} {J₁ J₂ A : Type} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [CommRing A] (P : Set (Pl K)) (χ : Kˣ →* A)

def pt (t : Rat K J) : J → Af K := fun i => idem P * algebraMap K _ (t.1 i) + idem Pᶜ * algebraMap K _ (t.2 i)

def act (γ : GL J K) (y : J → Af K) : J → Af K :=
  idem P • (y ᵥ* γ⁻¹.val.map (algebraMap K (Af K))) + idem Pᶜ • (γ.val.map (algebraMap K (Af K)) *ᵥ y)

def actRat (γ : GL J K) (t : Rat K J) : Rat K J := (t.1 ᵥ* γ⁻¹.val, γ.val *ᵥ t.2)

def actVx (γ : GL J K) (v : LVx K J) : LVx K J := (γ * v.1, v.2.map γ.val.mulVecLin)

def pair (f : J → K) (y : J → Af K) : Af K := ∑ i, algebraMap K _ (f i) * y i

def stable (𝓕 : List (Submodule K (J → K))) : Set (J → Af K) :=
  {y | (∀ f, (∀ F ∈ 𝓕, f ∈ F) → idem P * pair f y = 0) ∧ ∀ ξ, (∀ F ∈ 𝓕, ∀ f ∈ F, ξ ⬝ᵥ f = 0) → idem Pᶜ * pair ξ y = 0}

def along (F : Submodule K (J → K)) : Set (Rat K J) := {t | (∀ f ∈ F, t.1 ⬝ᵥ f = 0) ∧ t.2 ∈ F}

def punct {M : Type} [Zero M] [SMul (Af K) M] : Set M := {y | idem P • y ≠ 0 ∧ idem Pᶜ • y ≠ 0}

variable (J) in
def lin : Site (LVx K J) (J → Af K) A where
  allowed _ := True
  dom := punct P
  supp s := stable P (s.map Prod.snd)
  sym := Set.range fun γ : GL J K => (actVx γ, act P γ, χ γ.det)

variable (J) in
def aff : Site (Vx K J) (J → Af K) A where
  allowed s := ∀ u ∈ s, ∀ v ∈ s, u.2 - v.2 ∈ along v.1.2
  dom := .univ
  supp s := {y | ∀ v ∈ s, y - pt P v.2 ∈ stable P (s.map (·.1.2))}
  sym := (Set.range fun γ : GL J K => (Prod.map (actVx γ) (actRat γ), act P γ, χ γ.det)) ∪
    Set.range fun t : Rat K J => (Prod.map id (t + ·), (pt P t + ·), 1)

def sumVec {R : Type} (e : J₁ ⊕ J₂ ≃ J) (y : (J₁ → R) × (J₂ → R)) : J → R := Sum.elim y.1 y.2 ∘ e.symm

def directSumGL (e : J₁ ⊕ J₂ ≃ J) (γ : GL J₁ K) (δ : GL J₂ K) : GL J K :=
  Units.map (reindexAlgEquiv K K e).toMonoidHom
    ⟨fromBlocks γ.val 0 0 δ.val, fromBlocks γ⁻¹.val 0 0 δ⁻¹.val, by simp [fromBlocks_multiply, -coe_units_inv],
      by simp [fromBlocks_multiply, -coe_units_inv]⟩

def sumLinearVertex (e : J₁ ⊕ J₂ ≃ J) (v : LVx K J₁ × LVx K J₂) : LVx K J :=
  (directSumGL e v.1.1 v.2.1, v.1.2.comap (LinearMap.funLeft K K (e ∘ .inl)) ⊓ v.2.2.comap (LinearMap.funLeft K K (e ∘ .inr)))

def sumVertex (e : J₁ ⊕ J₂ ≃ J) (v : Vx K J₁ × Vx K J₂) : Vx K J :=
  (sumLinearVertex e (v.1.1, v.2.1), sumVec e (v.1.2.1, v.2.2.1), sumVec e (v.1.2.2, v.2.2.2))

def IsMonic (p n : ℕ) (c : List (Vx K J) → Set (J → Af K) → A) (F : Submodule K (J → K)) : Prop :=
  ∃ (t : Fin n → Rat K J) (U : _), IsTest .univ U ∧ (∀ i, t i ∈ along F ∧ (pt P (t i) + ·) '' U = U) ∧
    (p : A) ∣ kuhn (c · U) (fun T => ((1, F), ∑ i ∈ T, t i)) - 1

end Kron

open Kron in
structure Kron {K A : Type} [Field K] [NumberField K] [CommRing A] (p d : ℕ) (P : Set (ArtinSoluble.Z.K.Pl K)) (χ : Kˣ →* A) where
  c : ∀ (J : Type) [Fintype J] [DecidableEq J], List (Vx K J) → Set (J → ArtinSoluble.Z.K.Af K) → A
  cocycle : ∀ (J : Type) [Fintype J] [DecidableEq J], (aff J P χ).IsCocycle (Fintype.card J * d) (c J)
  prod : ∀ (J₁ J₂ J : Type) [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J] [DecidableEq J] (e : J₁ ⊕ J₂ ≃ J),
    (aff J₁ P χ).IsProd (aff J₂ P χ) (Fintype.card J₁ * d) (c J₁) (c J₂) (c J) (sumVertex e) (sumVec e)
  monic : ∀ (J : Type) [Fintype J] [DecidableEq J], IsMonic P p (Fintype.card J * d) (c J) ⊥

end ArtinAllFields
