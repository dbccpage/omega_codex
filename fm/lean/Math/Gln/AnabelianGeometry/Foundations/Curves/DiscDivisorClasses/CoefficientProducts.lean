import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem class_unit_eq_mk {K : Type} [NormedCommRing K] (C : Ce K) (v : Kˣ) : C.cl (v : K) = QuotientAddGroup.mk (Additive.ofMul v) := by
  unfold Ce.cl
  rw [dif_pos v.isUnit]
  congr
  exact Units.ext rfl
theorem class_eq_zero_of_principalUnit_mem_B {K : Type} [NormedCommRing K] (C : Ce K) (v : Kˣ) (h1 : U1 (v : K)) (hB : (v : K) ∈ C.B) : C.cl (v : K) = 0 := by
  rw [class_unit_eq_mk, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨h1, Or.inr hB⟩
theorem boundedLaurent_coeff_injective {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) : Function.Injective L.co := by
  intro x y h
  have h0 : L.co (x - y) = 0 := by rw [map_sub, h, sub_self]
  have : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by rw [h0]; simp)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem coeff_mul_congr_on_disc {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) {x x' y y' : K}
    (hx : L.co x j = L.co x' j) (hy : L.co y j = L.co y' j) : L.co (x * y) j = L.co (x' * y') j := by
  haveI : T2Space S := inferInstance
  funext n
  have h1 := L.mu x y j n
  have h2 := L.mu x' y' j n
  rw [hx, hy] at h1
  exact h1.unique h2
end PadicSections.G.LocalCurveModels.Q
