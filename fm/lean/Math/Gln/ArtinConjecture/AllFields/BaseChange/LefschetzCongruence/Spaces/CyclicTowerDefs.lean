import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Opposite

section
variable {A R Λ : Type} [CommGroup A] [CommRing R] [CommGroup Λ] (χ : A →* R) {X : Space A}

def Hmg (i : ℕ) : Space A ⥤ ModuleCat.{0} R := chains χ ⋙ HomologicalComplex.homologyFunctor _ _ i

def homologyRep (ρ : Λ →* End X) (i : ℕ) : Representation R Λ ((Hmg χ i).obj X) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp (((Hmg χ i).mapEnd X).comp ρ)

def fixAct {g : Aut X} (ρ : Λ →* Aut X) (h : ∀ t, Commute g (ρ t)) : Λ →* End (fix g) where
  toFun t := fixMap (h t)
  map_one' := Action.Hom.ext (by ext m x; exact Subtype.ext (congrArg (fun u : Aut X => u.hom.hom.app m x.1) (map_one ρ)))
  map_mul' s t := Action.Hom.ext (by ext m x; exact Subtype.ext (congrArg (fun u : Aut X => u.hom.hom.app m x.1) (map_mul ρ s t)))
end

variable (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] (n : ℕ) {Λ : Type} [CommGroup Λ] (σ : MulAut Λ)

structure Tower where
  X : Space κˣ
  finDim : FinDim X
  g : Aut X
  ρ : Λ →* Aut X
  g_pow : g ^ p ^ n = 1
  σ_pow : σ ^ p ^ n = 1
  conj : ∀ t, g * ρ t = ρ (σ t) * g

def layerNorm (k : ℕ) : Λ →* Λ := ∏ j ∈ Finset.range (p ^ (n - k)), ((σ ^ p ^ k) ^ j).toMonoidHom

def teichRoot (j : ℕ) : κˣ →* WittVector p κ :=
  (((WittVector.frobeniusEquiv p κ).symm ^ j : WittVector p κ ≃+* WittVector p κ) : WittVector p κ →* WittVector p κ).comp (teich p κ)

namespace Tower
variable {p κ n σ} (T : Tower p κ n σ)

omit [Fact p.Prime] [CharP κ p] [PerfectRing κ p] in
theorem conj_pow (j : ℕ) (t : Λ) : T.g ^ j * T.ρ t = T.ρ ((σ ^ j) t) * T.g ^ j := by
  induction j with
  | zero => simp
  | succ j h => rw [pow_succ', mul_assoc, h, ← mul_assoc, T.conj, mul_assoc, pow_succ' σ]; rfl

omit [Fact p.Prime] [CharP κ p] [PerfectRing κ p] in
theorem commute (k : ℕ) (t : Λ) : Commute (T.g ^ p ^ k) (T.ρ (layerNorm p n σ k t)) := by
  have h : (σ ^ p ^ k) ^ p ^ (n - k) = 1 := by
    rw [← pow_mul, ← pow_add, show k + (n - k) = n + (k - n) by omega, pow_add, pow_mul, T.σ_pow, one_pow]
  have := Finset.prod_range_succ' (fun j => ((σ ^ p ^ k) ^ j) t) (p ^ (n - k))
  rw [Finset.prod_range_succ, h] at this
  refine (T.conj_pow _ _).trans (congrArg (T.ρ · * _) ?_)
  simpa [layerNorm, pow_succ'] using this.symm

def act (k : ℕ) : Λ →* End (fix (T.g ^ p ^ k)) := fixAct (T.ρ.comp (layerNorm p n σ k)) (T.commute k)

variable {R : Type} [CommRing R] (φ : WittVector p κ →+* R)

def rep (k i : ℕ) :
    Representation R Λ ((Hmg ((φ : WittVector p κ →* R).comp (teichRoot p κ (n - k))) i).obj (fix (T.g ^ p ^ k))) := homologyRep _ (T.act k) i

abbrev H (k i : ℕ) : ModuleCat.{0} (MonoidAlgebra R Λ) := ModuleCat.of _ (T.rep φ k i).asModule

end Tower

variable {S : Type} [CommRing S]

def IsCone (f : S) (E E' : ℕ → ModuleCat.{0} S) : Prop :=
  Subsingleton (E' 0) ∧ ∃ (α : ∀ i, E i →ₗ[S] E' (i + 1)) (β : ∀ i, E' (i + 2) →ₗ[S] E i), Function.Surjective (α 0) ∧
    ∀ i, Function.Exact (α (i + 1)) (β i) ∧ Function.Exact (β i) (f • · : E i → E i) ∧ Function.Exact (f • · : E i → E i) (α i)

def IsKoszul : List S → (ℕ → ModuleCat.{0} S) → (ℕ → ModuleCat.{0} S) → Prop
  | [], E, E' => ∀ i, Nonempty (E i ≅ E' i)
  | f :: l, E, E' => ∃ E₁, IsCone f E E₁ ∧ IsKoszul l E₁ E'

def Kills (J : ℕ → Ideal S) (E : ModuleCat.{0} S) : Prop := ∀ x : E, ∃ m, ∀ h ∈ J m, h • x = 0

def Coregular : List S → ModuleCat.{0} S → ModuleCat.{0} S → Prop
  | [], E, N => Nonempty (E ≃ₗ[S] N)
  | f :: l, E, N => Function.Surjective (f • · : E → E) ∧
    ∃ (E₁ : ModuleCat.{0} S) (u : E₁ →ₗ[S] E), Function.Injective u ∧ Function.Exact u (f • · : E → E) ∧ Coregular l E₁ N

end ArtinAllFields.Tr
