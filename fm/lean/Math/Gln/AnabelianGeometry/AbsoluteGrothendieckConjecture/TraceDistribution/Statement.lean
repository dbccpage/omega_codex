import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsExp (E : ℤ_[p] → ℤ_[p]) : Prop :=
  Continuous E ∧ (∀ s t, E (s + t) = E s * E t) ∧ (∀ t, E t ∈ U2 p) ∧ E 1 ≠ 1

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def Triv (T : F → F) (N : Subgroup F) : Prop := ∀ x, x⁻¹ * T x ∈ N

def ContinuousPadicHoms (N : Subgroup F) : Submodule ℚ_[p] (N → ℚ_[p]) where
  carrier := {lam | Continuous lam ∧ ∀ x y, lam (x * y) = lam x + lam y}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun x y => ?_⟩
    simp only [Pi.add_apply, hf', hg']
    ring
  zero_mem' := ⟨continuous_const, fun x y => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨hf.const_smul c, fun x y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf']
    ring

def Pro (φ : MulAut F) : Prop :=
  ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ j : ℕ, Triv (φ ^ p ^ j : MulAut F) N

def Kills (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (V : Subgroup F) (j : ℕ) (W : Finset ℤ_[p]) :
    Prop :=
  Keeps (φ ^ p ^ j : MulAut F) V ∧ ∀ lam, IsHom p V lam → ∀ x ∈ V,
    (aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (φ ^ p ^ j : MulAut F) :
      Module.End ℤ_[p] (F → ℤ_[p])) (∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ j * w))))) lam x = 0

def om {V : Subgroup F} {g : ℕ} (a b : Fin g → V) (l l' : F → ℤ_[p]) : ℤ_[p] :=
  ∑ i, (l (a i) * l' (b i) - l (b i) * l' (a i))

def SurfH2 (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (V : Subgroup F) : Prop :=
  ∃ (g : ℕ) (a b : Fin g → V), SurfSys p V g a b ∧ ∀ j : ℕ, Keeps (φ ^ p ^ j : MulAut F) V →
    ∀ l l', IsHom p V l → IsHom p V l' →
      om p a b (fun x => l ((φ ^ p ^ j : MulAut F) x)) (fun x => l' ((φ ^ p ^ j : MulAut F) x)) =
        E ((p : ℤ_[p]) ^ j * m) * om p a b l l'

def Core (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) : Prop :=
  Continuous φ ∧ ProP p F ∧ IsExp p E ∧ Pro p φ ∧
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ (j : ℕ) (W : Finset ℤ_[p]), Kills p φ E V j W

def IsWeightEndomorphism (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (N : Subgroup F) (j : ℕ)
    (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)) : Prop :=
  ∀ (w : ℤ_[p]) (lam : ContinuousPadicHoms p N),
    (∀ x y : N, (y : F) = (φ ^ p ^ j : MulAut F) (x : F) →
      (lam : N → ℚ_[p]) y = ((E ((p : ℤ_[p]) ^ j * w) : ℤ_[p]) : ℚ_[p]) * (lam : N → ℚ_[p]) x) →
    D lam = (w : ℚ_[p]) • lam

def IsConjugationEndomorphism (N : Subgroup F) (d : F) (c : Module.End ℚ_[p] (ContinuousPadicHoms p N)) : Prop :=
  ∀ (lam : ContinuousPadicHoms p N) (x y : N), (y : F) = d * x * d⁻¹ → (c lam : N → ℚ_[p]) x = (lam : N → ℚ_[p]) y

end Group

def ProPTraceVanishing : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    Core p φ E → (∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V ∨ IsFreeProP p V) →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (j : ℕ) (W : Finset ℤ_[p]) (d : F),
      Triv (φ ^ p ^ j : MulAut F) N → Kills p φ E N j W →
      ∀ D c : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D → IsConjugationEndomorphism p N d c →
        (∀ n ∈ N, d * n ∉ EigenclassElements p φ) →
        FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N) ∧
          LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c) = 0

def FreeOpenSubgroupsTraceVanishing : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    Core p φ E → (∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V) →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (j : ℕ) (W : Finset ℤ_[p]) (d : F),
      Triv (φ ^ p ^ j : MulAut F) N → Kills p φ E N j W →
      ∀ D c : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D → IsConjugationEndomorphism p N d c →
        (∀ n ∈ N, d * n ∉ EigenclassElements p φ) →
        FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N) ∧
          LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c) = 0

def TraceOperatorsExist : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    Core p φ E → (∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V ∨ IsFreeProP p V) →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ d : F,
      ∃ (j : ℕ) (W : Finset ℤ_[p]) (D c : Module.End ℚ_[p] (ContinuousPadicHoms p N)),
        Triv (φ ^ p ^ j : MulAut F) N ∧ Kills p φ E N j W ∧ IsWeightEndomorphism p φ E N j D ∧ IsConjugationEndomorphism p N d c

end
end AbsoluteGrothendieck.SecondMomentModules
