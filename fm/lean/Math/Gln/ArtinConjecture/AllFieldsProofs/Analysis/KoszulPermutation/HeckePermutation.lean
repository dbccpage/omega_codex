import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.BernsteinRelations
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.TestOperators
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.LocalIntertwiners
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation
open CategoryTheory _root_.ArtinAllFields.EF.An _root_.ArtinAllFields.EF.An.IwahoriModuleEnd ArtinSoluble ArtinSoluble.L

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K)
  {R : Type} [CommRing R]

def hX (M : ∀ u, LocalMonoidModule N R (V.𝒦 u)) (a : V.ι × Fin N) : V.ind M ⟶ V.ind M := V.hecke M a.1 (IwahoriModuleEnd.X (V.ϖ a.1) (V.q a.1) a.2)

variable {V} {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (h : V.Good M) (hA : ∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g)
include h hA

theorem hX_comp_comm (a b : V.ι × Fin N) : hX V M a ≫ hX V M b = hX V M b ≫ hX V M a := PermOps.X_comm h hA a.1 b.1 a.2 b.2

theorem op_succ (e : ℕ) (x : V.ι → Fin N → R) (u : V.ι) (j j' : Fin N) (hj : j.1 + 1 = j'.1) :
    V.op M e x (u, j) = (p ^ e • hX V M (u, j)) ≫ V.op M e x (u, j') +
      (∏ i ∈ Finset.Ioi j, x u i) • (p ^ e • hX V M (u, j) - x u j • 𝟙 _) := PermOps.op_succ h hA e x u j j' hj

theorem op_last (e : ℕ) (x : V.ι → Fin N → R) (u : V.ι) (j : Fin N) (hj : j.1 + 1 = N) :
    V.op M e x (u, j) = p ^ e • hX V M (u, j) - x u j • 𝟙 _ := PermOps.op_last h hA e x u j hj

omit h hA in
theorem exists_intertwine (π : V.ι → Equiv.Perm (Fin N)) : ∃ m : ℕ, ∀ (R : Type) [CommRing R] (M : ∀ u, LocalMonoidModule N R (V.𝒦 u)),
    V.Good M → (∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g) →
    ∃ T T' : V.ind M ⟶ V.ind M, (∀ u k, T ≫ hX V M (u, k) = hX V M (u, π u k) ≫ T ∧ T' ≫ hX V M (u, π u k) = hX V M (u, k) ≫ T') ∧
      T ≫ T' = T' ≫ T ∧ ∀ (e b : ℕ) (y : V.ι → Fin N → R), (∀ u i i', i ≠ i' → (V.q u : R) * y u i - y u i' ∣ (p : R) ^ b) →
      ∃ (l : R) (s : V.ι × Fin N → (V.ind M ⟶ V.ind M)), l ∣ (p : R) ^ (m * b) ∧
        (∀ a a', s a ≫ hX V M a' = hX V M a' ≫ s a) ∧
        p ^ (m * e) • (T ≫ T') = l • 𝟙 _ + ∑ a, s a ≫ (p ^ e • hX V M a - y a.1 a.2 • 𝟙 _) :=
  PermTw.main V π

end ArtinAllFieldsProofs.KoszulPermutation
