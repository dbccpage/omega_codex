import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

def OrderComapOffExceptional : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), IsBlowup π Z →
      ∀ x' : ↥X', x' ∉ (exceptionalIdeal π Z).support →
        ∀ A : T.scheme.IdealSheafData, orderAt (A.comap π) x' = orderAt A (π x')

theorem orderComapOffExceptional_of_monomialGeomInputs (h : MonomialGeomInputs.{u}) :
    OrderComapOffExceptional.{u} :=
  h.orderAt_comap_off_exceptional

theorem coSupport_subset_preimage_of_isBlowup (hgeom : OrderComapOffExceptional.{u})
    (T : MarkedTriple.{u}) (hT : T.Valid) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : IsBlowup π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (hZ : (↑Z.support : Set ↥T.scheme) ⊆ coSupport J μ)
    (J' : X'.IdealSheafData)
    (hJ' : exceptionalIdeal π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    coSupport J' c ⊆ ⇑π ⁻¹' coSupport J c := by
  intro x' hx'
  rw [Set.mem_preimage, mem_coSupport_iff]
  by_cases hE : x' ∈ (exceptionalIdeal π Z).support
  · have hmem : x' ∈ (↑(Z.comap π).support : Set ↥X') := by
      rw [← exceptionalIdeal_eq π Z]
      exact hE
    have hπx : π x' ∈ (↑Z.support : Set ↥T.scheme) := by
      simpa [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap] using hmem
    have h2 : (μ : ℕ∞) ≤ orderAt J (π x') := (mem_coSupport_iff J μ (π x')).1 (hZ hπx)
    exact le_trans (by exact_mod_cast hc) h2
  · have h1 : orderAt (J.comap π) x' = orderAt J (π x') := hgeom T hT X' π Z hπ x' hE J
    have h2 := add_orderAt_le_orderAt_mul (exceptionalIdeal π Z ^ μ) J' x'
    rw [hJ', h1] at h2
    have h3 : (c : ℕ∞) ≤ orderAt J' x' := (mem_coSupport_iff J' c x').1 hx'
    exact le_trans h3 (le_trans le_add_self h2)

private theorem down_refl_apply {X : Scheme.{u}} (s : BlowupSeq X) {i : ℕ} (h : i ≤ i)
    (x : ↥(s.obj i)) : s.down h x = x :=
  congrFun (congrArg (fun f : s.obj i ⟶ s.obj i => (f : ↥(s.obj i) → ↥(s.obj i)))
    (s.down_self h)) x

private theorem down_comp_apply {X : Scheme.{u}} (s : BlowupSeq X) {i j l : ℕ} (hij : i ≤ j)
    (hjl : j ≤ l) (x : ↥(s.obj l)) :
    s.down hij (s.down hjl x) = s.down (hij.trans hjl) x := by
  have h := s.down_trans hij hjl
  calc s.down hij (s.down hjl x) = (s.down hjl ≫ s.down hij) x := rfl
    _ = s.down (hij.trans hjl) x := by rw [h]

namespace MarkedBlowupSeq

theorem coSupport_succ_subset_preimage_blowupMap (hgeom : OrderComapOffExceptional.{u})
    (T : MarkedTriple.{u}) (s : T.Seq)
    (hval : ∀ i ≤ s.toBlowupSeq.length, (T.level s i).Valid)
    (i : ℕ) (hi : i < s.toBlowupSeq.length) (c : ℕ) (hc : c ≤ T.mult) :
    coSupport (s.ideal (i + 1)) c ⊆
      ⇑(s.toBlowupSeq.blowupMap i) ⁻¹' coSupport (s.ideal i) c := by
  have hvi := hval i (le_of_lt hi)
  exact coSupport_subset_preimage_of_isBlowup hgeom (T.level s i) hvi
    (s.toBlowupSeq.center i) (s.toBlowupSeq.obj (i + 1)) (s.toBlowupSeq.blowupMap i)
    (s.toBlowupSeq.isBlowup_blowupMap i hi) (s.ideal i) T.mult (s.center_order i hi)
    (s.ideal (i + 1)) (s.ideal_succ i hi) c hc

theorem coSupport_subset_preimage_down (hgeom : OrderComapOffExceptional.{u})
    (T : MarkedTriple.{u}) (s : T.Seq)
    (hval : ∀ i ≤ s.toBlowupSeq.length, (T.level s i).Valid)
    (c : ℕ) (hc : c ≤ T.mult) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.toBlowupSeq.length) :
    coSupport (s.ideal j) c ⊆ ⇑(s.toBlowupSeq.down hij) ⁻¹' coSupport (s.ideal i) c := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro _ x hx
      rw [Set.mem_preimage, down_refl_apply]
      exact hx
  | succ j hij ih =>
      intro hj1
      have hjlt : j < s.toBlowupSeq.length := Nat.lt_of_succ_le hj1
      have hstep := coSupport_succ_subset_preimage_blowupMap hgeom T s hval j hjlt c hc
      have hih := ih (le_of_lt hjlt)
      intro x hx
      rw [Set.mem_preimage]
      have h1 : s.toBlowupSeq.blowupMap j x ∈ coSupport (s.ideal j) c := hstep hx
      have h2 : s.toBlowupSeq.down hij (s.toBlowupSeq.blowupMap j x) ∈
          coSupport (s.ideal i) c := hih h1
      rw [s.toBlowupSeq.blowupMap_eq_down j, down_comp_apply] at h2
      exact h2

end MarkedBlowupSeq

end Hironaka
