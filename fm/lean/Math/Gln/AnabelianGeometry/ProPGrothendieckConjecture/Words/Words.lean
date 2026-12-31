import Mathlib

noncomputable section
namespace ProPGrothendieck.FW
section
variable (k F : Type) [Field k] [Field F] [Algebra k F]
def Pl : Type := {V : ValuationSubring F // (∀ c, algebraMap k F c ∈ V) ∧ V ≠ ⊤}
def Fn : Prop := (⊤ : IntermediateField k F).FG ∧ Algebra.trdeg k F = 1
variable {k F}
def Un (V : Pl k F) (t : F) : Prop := V.1.valuation t < 1 ∧ ∀ a, V.1.valuation a < 1 → V.1.valuation a ≤ V.1.valuation t
variable (k F)
abbrev Pic : Type := (Pl k F →₀ ℤ) ⧸ AddSubgroup.closure {D : Pl k F →₀ ℤ | ∃ f ≠ 0, ∀ V t, Un V t → V.1.valuation f = V.1.valuation t ^ D V}
abbrev To : Type := AddCommGroup.torsion (Pic k F)
variable {k F} {F' L : Type} [Field F'] [Algebra k F'] [Field L] [Algebra k L]
def Ph (e : F →+* L) (y : To k L) (x : To k F) : Prop := ∃ (E : Pl k L →₀ ℤ) (r : Pl k L → Pl k F), (∀ W, (r W).1 = W.1.comap e) ∧ y.1 = E ∧ x.1 = E.mapDomain r
def Co (φ : To k F →+ To k F') : Prop := ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (n : ℕ) (a : F →ₐ[k] L) (c : Fin n → F' →ₐ[k] L) (m : Fin n → ℤ), Fn k L ∧
  ∀ y x (z : Fin n → To k F'), Ph a.toRingHom y x → (∀ i, Ph (c i).toRingHom y (z i)) → φ x = ∑ i, m i • z i
end
structure Fam (k : Type) [Field k] where
  r : ℕ
  F : Fin r → Type
  [f : ∀ i, Field (F i)] [a : ∀ i, Algebra k (F i)]
  J : ∀ i, Finset (F i)
  A : Finset k
  gen : ∀ i, IntermediateField.adjoin k (J i : Set (F i)) = ⊤ ∧ Algebra.trdeg k (F i) = 1
attribute [instance] Fam.f Fam.a
namespace Fam
variable {k : Type} [Field k] (X : Fam k)
abbrev T : Type := ∀ i, To k (X.F i)
def Ga (g : RingAut k) (u : X.T →+ X.T) : Prop := (∀ c ∈ X.A, g c = c) ∧ ∀ i, ∃ s : RingAut (X.F i), (∀ c, s (algebraMap k _ c) = algebraMap k _ (g c)) ∧ (∀ z ∈ X.J i, s z = z) ∧ ∀ x, Ph s.symm.toRingHom (x i) (u x i)
variable {X} {Y : Fam k}
def Mx (φ : X.T →+ Y.T) : Prop := ∃ ψ : ∀ i j, To k (X.F i) →+ To k (Y.F j), (∀ i j, Co (ψ i j)) ∧ ∀ x j, φ x j = ∑ i, ψ i j (x i)
def Eq (φ : X.T →+ Y.T) : Prop := ∀ g u u', X.Ga g u → Y.Ga g u' → φ.comp u = u'.comp φ
variable {l : ℕ} [Fact l.Prime] {w w' : ℕ}
def Bs (b : (Fin w → ℚ_[l]) →+ X.T) : Prop := (∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧ ∀ x (n : ℕ), l ^ n • x = 0 → x ∈ b.range
def On (b : (Fin w → ℚ_[l]) →+ X.T) (b' : (Fin w' → ℚ_[l]) →+ Y.T) (φ : X.T →+ Y.T) (M : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Fin w' → ℚ_[l]) : Prop := ∀ v, b' (M v) = φ (b v)
end Fam
open Fam
def Al (R : ∀ (l : ℕ) [Fact l.Prime] (w w' : ℕ), Set (Module.End ℚ_[l] (Fin w → ℚ_[l]) × Module.End ℚ_[l] (Fin w' → ℚ_[l])) → Set ((Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Fin w' → ℚ_[l]) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] (X Y : Fam k) (l : ℕ) [Fact l.Prime] (w w' : ℕ) (b : (Fin w → ℚ_[l]) →+ X.T) (b' : (Fin w' → ℚ_[l]) →+ Y.T), Bs b → Bs b' →
    R l w w' {M | ∃ g u u', X.Ga g u ∧ Y.Ga g u' ∧ On b b u M.1 ∧ On b' b' u' M.2} {M | ∃ φ, Mx φ ∧ Fam.Eq φ ∧ On b b' φ M}
def F1 : Prop := Al fun l _ _ _ G _ => ∀ W : Submodule ℚ_[l] _, (∀ M ∈ G, W.map M.1 ≤ W) → ∃ W', (∀ M ∈ G, W'.map M.1 ≤ W') ∧ IsCompl W W'
def F2 : Prop := Al fun l _ _ _ G C => ∀ N, (∀ M ∈ G, N ∘ₗ M.1 = M.2 ∘ₗ N) → N ∈ Submodule.span ℚ_[l] C
def F4 : Prop := Al fun _ _ _ _ G C => (∀ M ∈ G, M.1.trace _ _ = M.2.trace _ _) → ∃ N ∈ C, Function.Bijective N
def F3 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] (X : Fam k), ∃ S : Finset (AddSubgroup X.T), ∀ H : AddSubgroup X.T, Finite H → (∀ g u, X.Ga g u → H.map u ≤ H) →
  ∃ H' ∈ S, ∃ φ : X.T →+ X.T, ∃ n ≠ (0 : ℕ), Finite H' ∧ (∀ g u, X.Ga g u → H'.map u ≤ H') ∧ Mx φ ∧ Fam.Eq φ ∧ ∀ x, φ x ∈ H' ↔ n • x ∈ H
def F5 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] (A : Finset k) (l w N : ℕ) [Fact l.Prime] (X : ℕ → Fam k) (b : ∀ n, (Fin w → ℚ_[l]) →+ (X n).T), N ≠ 0 → (∀ n, Bs (b n) ∧ (X n).A = A ∧ ∀ g : RingAut k, (∀ c ∈ A, g c = c) →
  ∃ u, (X n).Ga g u ∧ ∀ V : ValuationSubring k, V.valuation N = 1 → (∀ c ∈ V, V.valuation (g c - c) < 1) → u.comp (b n) = b n) → ∃ m n, m ≠ n ∧ ∃ φ : (X m).T →+ (X n).T, Mx φ ∧ Fam.Eq φ ∧ Function.Bijective φ
def Fam.Ov {k : Type} [Field k] (X : Fam k) (i) (g : RingAut k) (s : RingAut (X.F i)) : Prop := (∀ c, s (algebraMap k _ c) = algebraMap k _ (g c)) ∧ ∀ z ∈ X.J i, s z = z
def F6 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] (A : Finset k) (l w N : ℕ) [Fact l.Prime] (X : ℕ → Fam k) (i : ∀ n, Fin (X n).r), N ≠ 0 → 4 ≤ w → (∀ n, (X n).r = 1 ∧ (∃ b : (Fin w → ℚ_[l]) →+ (X n).T, Bs b) ∧
  (∀ g : RingAut k, (∀ c ∈ A, g c = c) → ∃ s, (X n).Ov (i n) g s) ∧ ∀ V : ValuationSubring k, V.valuation (l * N) = 1 → ∃ (W : ValuationSubring ((X n).F (i n))) (κ : Type) (_ : Field κ) (Y : Fam κ) (j : Fin Y.r) (ρ : W →+* Y.F j) (b : (Fin w → ℚ_[l]) →+ Y.T),
    W.comap (algebraMap k _) = V ∧ Y.r = 1 ∧ Bs b ∧ Function.Surjective ρ ∧ IsLocalHom ρ ∧ ρ '' {z | z.1 ∈ Set.range (algebraMap k _)} = Set.range (algebraMap κ _) ∧
      ∀ g s, (∀ c ∈ A, g c = c) → (X n).Ov (i n) g s → (∀ c ∈ V, V.valuation (g c - c) < 1) → ∀ z ∈ W, W.valuation (s z - z) < 1) →
  ∃ m n, m ≠ n ∧ ∃ e : (X m).F (i m) ≃ₐ[k] (X n).F (i n), ∀ g s s', (∀ c ∈ A, g c = c) → (X m).Ov (i m) g s → (X n).Ov (i n) g s' → ∀ z, e (s z) = s' (e z)
def All : Prop := F1 ∧ F2 ∧ F3 ∧ F4
end ProPGrothendieck.FW
