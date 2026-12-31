import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open BigOperators Matrix

def KolchinRankTwoFixedVector : Prop :=
  ∀ (E : Type) [Field E] (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) E)),
    (∀ h ∈ H, Matrix.trace (h : Matrix (Fin 2) (Fin 2) E) = 2) →
    ∃ v : Fin 2 → E, v ≠ 0 ∧ ∀ h ∈ H, (h : Matrix (Fin 2) (Fin 2) E) *ᵥ v = v

def KolchinFixedLineStable : Prop :=
  ∀ (E : Type) [Field E] (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) E)),
    (∀ h ∈ H, Matrix.trace (h : Matrix (Fin 2) (Fin 2) E) = 2) → H ≠ ⊥ →
    ∃ v : Fin 2 → E, v ≠ 0 ∧ (∀ h ∈ H, (h : Matrix (Fin 2) (Fin 2) E) *ᵥ v = v) ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) E, (∀ h ∈ H, g * h * g⁻¹ ∈ H) →
        ∃ b : E, (g : Matrix (Fin 2) (Fin 2) E) *ᵥ v = b • v

def TrLine : Prop :=
  ∀ (E : Type) [Field E] (g : Matrix.SpecialLinearGroup (Fin 2) E) (v : Fin 2 → E) (b : E),
    v ≠ 0 → (g : Matrix (Fin 2) (Fin 2) E) *ᵥ v = b • v →
    b ≠ 0 ∧ ∀ n : ℕ, Matrix.trace ((g : Matrix (Fin 2) (Fin 2) E) ^ n) = b ^ n + b⁻¹ ^ n

def TrPow : Prop :=
  ∀ (E : Type) [Field E] [IsAlgClosed E] (g : Matrix.SpecialLinearGroup (Fin 2) E),
    ∃ b : E, b ≠ 0 ∧ ∀ n : ℕ, Matrix.trace ((g : Matrix (Fin 2) (Fin 2) E) ^ n) = b ^ n + b⁻¹ ^ n

def Ghost : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (R : Type) [CommRing R]
    (a b : X → R) (l n M : ℕ), l.Prime → 1 ≤ n → (∀ x, a (σ x) = a x) →
    (∀ x, (σ ^ (l ^ (n - 1) * M)) x = x → a x = b x) →
    ∃ u : R, (∑ x ∈ Finset.univ.filter (fun x => (σ ^ (l ^ n * M)) x = x), a x) -
      (∑ x ∈ Finset.univ.filter (fun x => (σ ^ (l ^ (n - 1) * M)) x = x), b x) = (l : R) ^ n * u

def iterDiff {A R : Type} [AddCommGroup A] [CommRing R] : (r : ℕ) → (Fin r → A) → (A → R) → A → R
  | 0, _, f => f
  | r + 1, h, f => fun x =>
      iterDiff r (fun i => h i.succ) f (x + h 0) - iterDiff r (fun i => h i.succ) f x

def DiffSum : Prop :=
  ∀ (A R : Type) [AddCommGroup A] [CommRing R] (r : ℕ) (h : Fin r → A) (f : A → R) (x : A),
    iterDiff r h f x = ∑ S : Finset (Fin r), (-1 : R) ^ (r - S.card) * f (x + ∑ i ∈ S, h i)

def DiffChar : Prop :=
  ∀ (A R : Type) [AddCommGroup A] [CommRing R] (r : ℕ) (h : Fin r → A) (ψ : AddChar A R) (x : A),
    iterDiff r h (fun y => ψ y) x = ψ x * ∏ i, (ψ (h i) - 1)

def DiffLin : Prop :=
  ∀ (A R ι : Type) [AddCommGroup A] [CommRing R] (r : ℕ) (h : Fin r → A) (s : Finset ι)
    (c : ι → R) (f : ι → A → R) (x : A),
    iterDiff r h (fun y => ∑ j ∈ s, c j * f j y) x = ∑ j ∈ s, c j * iterDiff r h (f j) x

def HasseDavenportLifting₃ : Prop :=
  ∀ (F F' R : Type) [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F'] [CommRing R]
    [IsDomain R] (χ : MulChar F R) (ψ : AddChar F R), ψ ≠ 1 →
    -gaussSum (MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm F : F' →* F))))
        (ψ.compAddMonoidHom (Algebra.trace F F').toAddMonoidHom) =
      (-gaussSum χ ψ) ^ Module.finrank F F'

end FunctionFieldLFunctionRoots
end G
end PadicSections
