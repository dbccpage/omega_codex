import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.RootCongruence
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Invariants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.ResidueFieldCardinality
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements

noncomputable section

namespace PadicSections
namespace G
namespace FiniteConstantFieldExtension

open Polynomial

def cS (K : Type) [Field K] (Q : ℕ) : Set (HE.Cl K) := {c | c ^ Q = c}

theorem mem_cS {K : Type} [Field K] {Q : ℕ} (_hQ : 2 ≤ Q) (c : HE.Cl K) :
    c ∈ cS K Q ↔ c ^ Q = c := Iff.rfl

theorem cS_fin {K : Type} [Field K] {Q : ℕ} (hQ : 2 ≤ Q) : (cS K Q).Finite := by
  classical
  have hP : (X ^ Q - X : (HE.Cl K)[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl K) (by omega)
  refine (Multiset.toFinset (X ^ Q - X : (HE.Cl K)[X]).roots).finite_toSet.subset fun c hc => ?_
  have hc' : c ^ Q = c := hc
  simp [mem_roots hP, IsRoot, sub_eq_zero, hc']

def cM (K : Type) [Field K] (Q : ℕ) : IntermediateField K (HE.Cl K) :=
  IntermediateField.adjoin K (cS K Q)

theorem cM_fd {K : Type} [Field K] {Q : ℕ} (hQ : 2 ≤ Q) : FiniteDimensional K (cM K Q) := by
  unfold cM
  haveI : Finite (cS K Q) := (cS_fin hQ).to_subtype
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  rw [mem_cS hQ] at hx
  refine ⟨X ^ Q - X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast (by omega : 1 < Q)
  · simp [eval₂_sub, eval₂_pow, eval₂_X, hx]

theorem cM_fix {K : Type} [Field K] {Q : ℕ} (hQ : 2 ≤ Q) (g : HE.GK K)
    (hg : ∀ c : HE.Cl K, c ^ Q = c → g c = c) : ∀ x ∈ cM K Q, g x = x := by
  intro x hx
  unfold cM at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hg x ((mem_cS hQ x).1 hx)
  | algebraMap x => exact g.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end FiniteConstantFieldExtension
end G
end PadicSections
