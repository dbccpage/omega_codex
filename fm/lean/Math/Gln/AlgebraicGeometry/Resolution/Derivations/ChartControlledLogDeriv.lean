import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoordinates
import Gln.AlgebraicGeometry.Resolution.Derivations.ChartLogDerivRules
import Gln.AlgebraicGeometry.Resolution.Derivations.CoordLogDeriv
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdeal
import Gln.AlgebraicGeometry.Resolution.Derivations.LogDerivativeIdeal

namespace Hironaka
namespace EtaleCoordinates

section Lattice

variable (k : Type*) [CommRing k] (ι : Type*)
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem dirDerivIdeal_iSup_le {κ : Sort*} (h : ι) (F : κ → Ideal S) :
    dirDerivIdeal k ι S h (⨆ j, F j) ≤ ⨆ j, dirDerivIdeal k ι S h (F j) := by
  refine dirDerivIdeal_le k ι S h (iSup_mono fun j => le_dirDerivIdeal k ι S h (F j)) ?_
  intro g hg
  refine Submodule.iSup_induction (motive := fun x =>
      partialDeriv k ι S h x ∈ ⨆ j, dirDerivIdeal k ι S h (F j)) (fun j => F j) hg ?_ ?_ ?_
  · intro j x hx
    exact le_iSup (fun j => dirDerivIdeal k ι S h (F j)) j
      (partialDeriv_mem_dirDerivIdeal k ι S h (F j) hx)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

theorem dirDerivIdeal_biSup_le (h : ι) (n : ℕ) (F : ℕ → Ideal S) :
    dirDerivIdeal k ι S h (⨆ i, ⨆ _ : i ≤ n, F i) ≤
      ⨆ i, ⨆ _ : i ≤ n, dirDerivIdeal k ι S h (F i) :=
  (dirDerivIdeal_iSup_le k ι S h (fun i => ⨆ _ : i ≤ n, F i)).trans
    (iSup_mono fun i => dirDerivIdeal_iSup_le k ι S h (fun _ : i ≤ n => F i))

end Lattice

section Chart

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s h : ι)

theorem dirDerivIdeal_controlledTransform_le_sup
    (_hsT : s ∈ T)
    (hin : ∀ i ∈ T, i ≠ s → φ (coord k ι S i) = coord k ι S₁ i * coord k ι S₁ s)
    (hs : φ (coord k ι S s) = coord k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord k ι S i) = coord k ι S₁ i)
    (hnzd : coord k ι S₁ s ∈ nonZeroDivisors S₁)
    (hhT : h ∈ T) (hhs : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {coord k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (derivIdealIter k i J))
    (i : ℕ) (hi : i < m) :
    dirDerivIdeal k ι S₁ h (L i) ≤ L i ⊔ L (i + 1) := by
  refine dirDerivIdeal_le k ι S₁ h le_sup_left ?_
  intro g hg
  have hc : m - i = (m - i - 1) + 1 := by omega
  have hJ : Ideal.span {coord k ι S₁ s ^ ((m - i - 1) + 1)} * L i
      = Ideal.map φ (derivIdealIter k i J) := by
    rw [← hc]
    exact hL i (le_of_lt hi)
  have hD : Ideal.map φ (derivIdeal k (derivIdealIter k i J)) ≤
      Ideal.span {coord k ι S₁ s ^ (m - i - 1)} * L (i + 1) := by
    have h2 := hL (i + 1) (by omega)
    have h3 : m - (i + 1) = m - i - 1 := by omega
    rw [h3] at h2
    rw [← derivIdealIter_succ]
    exact le_of_eq h2.symm
  exact partialDeriv_mem_sup_chart k ι S S₁ φ T s hin hs hout hnzd h hhT hhs
    (derivIdealIter k i J) (L i) (L (i + 1)) (m - i - 1) hJ hD g hg

theorem dirDerivIdealIter_controlledTransform_le_biSup
    (hsT : s ∈ T)
    (hin : ∀ i ∈ T, i ≠ s → φ (coord k ι S i) = coord k ι S₁ i * coord k ι S₁ s)
    (hs : φ (coord k ι S s) = coord k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord k ι S i) = coord k ι S₁ i)
    (hnzd : coord k ι S₁ s ∈ nonZeroDivisors S₁)
    (hhT : h ∈ T) (hhs : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {coord k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (derivIdealIter k i J))
    (l : ℕ) (hl : l ≤ m) :
    dirDerivIdealIter k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i := by
  revert hl
  induction l with
  | zero =>
      intro _
      rw [dirDerivIdealIter_zero]
      exact le_iSup₂ (f := fun i (_ : i ≤ 0) => L i) 0 le_rfl
  | succ l ih =>
      intro hl
      rw [dirDerivIdealIter_succ]
      have hlm : l ≤ m := Nat.le_of_succ_le hl
      have h1 := ih hlm
      refine le_trans (dirDerivIdeal_mono k ι S₁ h h1) ?_
      refine le_trans (dirDerivIdeal_biSup_le k ι S₁ h l L) ?_
      refine iSup_le fun i => iSup_le fun hi => ?_
      have him : i < m := lt_of_le_of_lt hi (by omega)
      have hstep := dirDerivIdeal_controlledTransform_le_sup k ι S S₁ φ T s h
        hsT hin hs hout hnzd hhT hhs J L m hL i him
      refine hstep.trans (sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) i (by omega)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) (i + 1) (by omega)

theorem derivIdealIter_le_biSup_logDerivIdealIter_controlledTransform [Fintype ι]
    (hsT : s ∈ T)
    (hin : ∀ i ∈ T, i ≠ s → φ (coord k ι S i) = coord k ι S₁ i * coord k ι S₁ s)
    (hs : φ (coord k ι S s) = coord k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord k ι S i) = coord k ι S₁ i)
    (hnzd : coord k ι S₁ s ∈ nonZeroDivisors S₁)
    (hhT : h ∈ T) (hhs : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {coord k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (derivIdealIter k i J))
    (n : ℕ) (hn : n ≤ m) :
    derivIdealIter k n (L 0) ≤
      ⨆ i, ⨆ _ : i ≤ n,
        logDerivIdealIter k (Ideal.span ({coord k ι S₁ h} : Set S₁)) (n - i) (L i) := by
  refine (derivIdealIter_le_iSup_logDerivIdealIter_dirDerivIdealIter k ι S₁ h n (L 0)).trans ?_
  refine iSup_le fun l => iSup_le fun hln => ?_
  have hlm : l ≤ m := hln.trans hn
  have h1 : dirDerivIdealIter k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i :=
    dirDerivIdealIter_controlledTransform_le_biSup k ι S S₁ φ T s h
      hsT hin hs hout hnzd hhT hhs J L m hL l hlm
  refine (logDerivIdealIter_mono k (Ideal.span ({coord k ι S₁ h} : Set S₁)) (n - l) h1).trans ?_
  refine (logDerivIdealIter_iSup_le k (Ideal.span ({coord k ι S₁ h} : Set S₁)) (n - l)
    (fun i => ⨆ _ : i ≤ l, L i)).trans ?_
  refine iSup_le fun i => ?_
  refine (logDerivIdealIter_iSup_le k (Ideal.span ({coord k ι S₁ h} : Set S₁)) (n - l)
    (fun _ : i ≤ l => L i)).trans ?_
  refine iSup_le fun hi => ?_
  have h2 : logDerivIdealIter k (Ideal.span ({coord k ι S₁ h} : Set S₁)) (n - l) (L i) ≤
      logDerivIdealIter k (Ideal.span ({coord k ι S₁ h} : Set S₁)) (n - i) (L i) :=
    logDerivIdealIter_le_of_le k (Ideal.span ({coord k ι S₁ h} : Set S₁))
      (by omega : n - l ≤ n - i) (L i)
  exact h2.trans (le_iSup₂
    (f := fun j (_ : j ≤ n) =>
      logDerivIdealIter k (Ideal.span ({coord k ι S₁ h} : Set S₁)) (n - j) (L j))
    i (hi.trans hln))

end Chart

end EtaleCoordinates
end Hironaka
