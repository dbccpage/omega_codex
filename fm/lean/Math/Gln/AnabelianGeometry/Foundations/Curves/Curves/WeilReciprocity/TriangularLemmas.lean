import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.NonspecialDivisor
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

namespace PadicSections
namespace K

open B V

section TriA

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inL_mono_divisor₃ {X Y : HDiv k F} {a : F} (h : X ≤ Y) (ha : InL X a) : InL Y a :=
  (mem_riemannRochSpace_iff_inL₇ Y a).1 (LSp_mono_of_le h ((mem_riemannRochSpace_iff_inL₇ X a).2 ha))

noncomputable def RiemannRochSpaceMulEquiv₂ {γ : F} (hγ : γ ≠ 0) {E : HDiv k F} (hE : IsDivOf k F γ E)
    (X Y : HDiv k F) (hY : X - E = Y) : LSp X ≃ₗ[k] LSp Y where
  toFun a := ⟨γ * a, (mem_riemannRochSpace_iff_inL₇ _ _).2
    (hY ▸ (inL_sub_mul_iff_of_isDivOf γ E X a hE).2 ((mem_riemannRochSpace_iff_inL₇ _ _).1 a.2))⟩
  invFun b := ⟨γ⁻¹ * b, (mem_riemannRochSpace_iff_inL₇ _ _).2 ((inL_sub_mul_iff_of_isDivOf γ E X _ hE).1
    (by rw [mul_inv_cancel_left₀ hγ, hY]; exact (mem_riemannRochSpace_iff_inL₇ _ _).1 b.2))⟩
  map_add' a b := by ext; simp [mul_add]
  map_smul' c a := by ext; simp
  left_inv a := by ext; simp [inv_mul_cancel_left₀ hγ]
  right_inv b := by ext; simp [mul_inv_cancel_left₀ hγ]

theorem finrank_LSp_eq_of_sub_isDivOf {γ : F} (hγ : γ ≠ 0) {E : HDiv k F} (hE : IsDivOf k F γ E)
    (X Y : HDiv k F) (hY : X - E = Y) :
    Module.finrank k (LSp X) = Module.finrank k (LSp Y) :=
  (RiemannRochSpaceMulEquiv₂ hγ hE X Y hY).finrank_eq

def ProdTopEquiv {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (p : Submodule k M) : ↥(p.prod (⊤ : Submodule k N)) ≃ₗ[k] p × N where
  toFun x := (⟨x.1.1, x.2.1⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), y.1.2, Submodule.mem_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_eq_sum_single_of_nonneg₂ (P0 : HPlace k F) :
    ∀ Z : HDiv k F, 0 ≤ Z →
      ∃ (n : ℕ) (p : ℕ → HPlace k F), Z = ∑ j ∈ Finset.range n, Finsupp.single (p j) 1 := by
  classical
  intro Z
  refine Finsupp.induction Z ?_ ?_
  · intro _
    exact ⟨0, fun _ => P0, by simp⟩
  · intro a b f haf _ ih hZ
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 haf
    have hb0 : 0 ≤ b := by
      have := hZ a
      simpa [hfa] using this
    have hf0 : 0 ≤ f := fun V => by
      by_cases hV : V = a
      · subst hV; rw [hfa]; exact le_rfl
      · have := hZ V
        simpa [Finsupp.single_apply, Ne.symm hV] using this
    obtain ⟨n, p, hp⟩ := ih hf0
    refine ⟨n + b.toNat, fun j => if j < n then p j else a, ?_⟩
    rw [Finset.sum_range_add]
    have h1 : (∑ j ∈ Finset.range n, Finsupp.single (if j < n then p j else a) (1 : ℤ)) = f := by
      rw [hp]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos (Finset.mem_range.1 hj)]
    have h2 : (∑ x ∈ Finset.range b.toNat,
        Finsupp.single (if n + x < n then p (n + x) else a) (1 : ℤ)) = Finsupp.single a b := by
      have e : ∀ x : ℕ, ¬ (n + x < n) := fun x => by omega
      simp only [e, if_false, Finset.sum_const, Finset.card_range]
      rw [Finsupp.smul_single, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg hb0]
    rw [h1, h2, add_comm]

end TriA

section TriB

variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def PlacePartialSum (p : ℕ → HPlace k F) (i : ℕ) : HDiv k F :=
  ∑ j ∈ Finset.range i, Finsupp.single (p j) (1 : ℤ)

theorem placePartialSum_zero (p : ℕ → HPlace k F) : PlacePartialSum p 0 = 0 := by
  simp [PlacePartialSum]

theorem placePartialSum_succ (p : ℕ → HPlace k F) (i : ℕ) :
    PlacePartialSum p (i + 1) = PlacePartialSum p i + Finsupp.single (p i) 1 :=
  Finset.sum_range_succ _ _

theorem placePartialSum_mono (p : ℕ → HPlace k F) {i j : ℕ} (h : i ≤ j) :
    PlacePartialSum p i ≤ PlacePartialSum p j := fun V => by
  classical
  simp only [PlacePartialSum, Finsupp.finsetSum_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun x _ _ => ?_
  show 0 ≤ (Finsupp.single (p x) (1 : ℤ)) V
  rw [Finsupp.single_apply]
  split_ifs <;> omega

theorem placePartialSum_nonneg (p : ℕ → HPlace k F) (i : ℕ) : 0 ≤ PlacePartialSum p i := by
  have := placePartialSum_mono p (Nat.zero_le i)
  rwa [placePartialSum_zero] at this

theorem placePartialSum_deg (hD1 : ∀ V : HPlace k F, V.deg = 1) (p : ℕ → HPlace k F) (i : ℕ) :
    (PlacePartialSum p i).deg = i := by
  induction i with
  | zero => rw [placePartialSum_zero, CPMove_deg_zero]; rfl
  | succ i ih => rw [placePartialSum_succ, CPMove_deg_add, CPMove_deg_single, ih, hD1]; push_cast; ring

theorem mem_support_placePartialSum (p : ℕ → HPlace k F) {j n : ℕ} (hj : j < n) :
    p j ∈ (PlacePartialSum p n).support := by
  classical
  rw [Finsupp.mem_support_iff]
  have h1 : 1 ≤ PlacePartialSum p n (p j) := by
    have e := placePartialSum_mono p (Nat.succ_le_of_lt hj) (p j)
    rw [placePartialSum_succ, Finsupp.add_apply, Finsupp.single_eq_same] at e
    have e2 := placePartialSum_nonneg p j (p j)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
    omega
  omega

theorem valueOnDivisor_placePartialSum {f : F} (p : ℕ → HPlace k F) (c : ℕ → k) (n : ℕ)
    (h : ∀ j < n, IsValueAtPlace (p j) f (c j) ∧ c j ≠ 0) :
    IsValueOnDivisor f (PlacePartialSum p n) (∏ j ∈ Finset.range n, c j) := by
  induction n with
  | zero =>
    rw [placePartialSum_zero, Finset.prod_range_zero]
    exact ⟨fun _ => 1, fun V hV => by simp at hV, by simp⟩
  | succ n ih =>
    rw [placePartialSum_succ, Finset.prod_range_succ]
    refine valueOnDivisor_add (ih fun j hj => h j (by omega)) ?_
    refine ⟨fun _ => c n, fun V hV => ?_, ?_⟩
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hV
      subst hV; exact h n (by omega)
    · rw [Finsupp.prod_single_index (by simp), zpow_one]

theorem inL_add_function {X : HDiv k F} {a b : F} (ha : InL X a) (hb : InL X b) :
    InL X (a + b) :=
  (mem_riemannRochSpace_iff_inL₇ X _).1 (Submodule.add_mem _ ((mem_riemannRochSpace_iff_inL₇ X a).2 ha) ((mem_riemannRochSpace_iff_inL₇ X b).2 hb))

theorem inL_sub_function {X : HDiv k F} {a b : F} (ha : InL X a) (hb : InL X b) :
    InL X (a - b) :=
  (mem_riemannRochSpace_iff_inL₇ X _).1 (Submodule.sub_mem _ ((mem_riemannRochSpace_iff_inL₇ X a).2 ha) ((mem_riemannRochSpace_iff_inL₇ X b).2 hb))

theorem inL_smul_function {X : HDiv k F} {a : F} (c : k) (ha : InL X a) : InL X (c • a) :=
  (mem_riemannRochSpace_iff_inL₇ X _).1 (Submodule.smul_mem _ c ((mem_riemannRochSpace_iff_inL₇ X a).2 ha))

end TriB

end K
end PadicSections
