import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Tangent.Quartic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Tangent
open Matrix Finset Module

variable {g n d : ℕ} {k : Type} [Field k] {ζ : k} {θ X : Level g n → k} {u X' : Level g (2 * n) → k}
  {u' : Level g (2 * (2 * n)) → k}

structure IsNullPair (θ : Level g n → k) (u : Level g (2 * n) → k) : Prop where
  dvd : 16 ∣ n
  cast_ne_zero : (n : k) ≠ 0
  nondegenerate : IsNondegenerate θ
  isNull : IsNull u
  lifts : Lifts u θ u

theorem IsNullPair.two_ne_zero (h : IsNullPair θ u) : (2 : k) ≠ 0 :=
  ne_zero_of_dvd_ne_zero h.cast_ne_zero (Nat.cast_dvd_cast (m := 2) (by have := h.dvd; omega))

theorem IsNullPair.exists_next [IsAlgClosed k] [NeZero n] (h : IsNullPair θ u) :
    ∃ u', IsNullPair u u' := by
  have := h.dvd
  obtain ⟨u', h₁, h₂⟩ := nullsLift g (2 * n) k u (NeZero.ne _) (by omega) h.two_ne_zero h.isNull
  exact ⟨u', by omega, by simp [h.two_ne_zero, h.cast_ne_zero],
    h.nondegenerate.ascend (by omega) h.lifts, h₁, h₂⟩

@[simps] def productMap (u : Level g (2 * n) → k) :
    (Level g (2 * n) → k) →ₗ[k] (Fin g → ℤ) → (Fin g → ℤ) → k where
  toFun v a b := productSum n v u a b
  map_add' _ _ := by ext; simp [productSum, add_mul, sum_add_distrib]
  map_smul' _ _ := by ext; simp [productSum, mul_sum, mul_assoc]

@[simps] def polarMap (X : Level g n → k) : (Level g n → k) →ₗ[k] (Fin g → ℤ) → (Fin g → ℤ) → k where
  toFun v a b := v (toLevel n a) * X (toLevel n b) + X (toLevel n a) * v (toLevel n b)
  map_add' _ _ := by ext; dsimp; ring
  map_smul' _ _ := by ext; dsimp; ring

def tangentSpace (u : Level g (2 * n) → k) (X : Level g n → k) : Submodule k (Level g n → k) :=
  (LinearMap.range (productMap u)).comap (polarMap X)

theorem mem_tangentSpace {v : Level g n → k} : v ∈ tangentSpace u X ↔ ∃ v', ∀ a b,
    v (toLevel n a) * X (toLevel n b) + X (toLevel n a) * v (toLevel n b) = productSum n v' u a b := by
  simp [tangentSpace, funext_iff, eq_comm]

def points (u : Level g (2 * n) → k) (d : ℕ) : Set (Level g n → k) :=
  {X | X ≠ 0 ∧ (∃ X', Lifts u X X') ∧ d ≤ finrank k (tangentSpace u X)}

theorem exists_toLevel_ne_zero (h : X ≠ 0) : ∃ a, X (toLevel n a) ≠ 0 :=
  (toLevel_surjective n).exists.1 (Function.ne_iff.1 h)

theorem IsNullPair.productMap_injective (h : IsNullPair θ u) : Function.Injective (productMap u) :=
  have := h.dvd
  (h.nondegenerate.ascend (by omega) h.lifts).productSum_injective (by omega) h.two_ne_zero.isUnit

theorem polarMap_injective (h2 : (2 : k) ≠ 0) (hX : X ≠ 0) : Function.Injective (polarMap X) := by
  obtain ⟨a, ha⟩ := exists_toLevel_ne_zero hX
  refine (injective_iff_map_eq_zero _).2 fun v hv => funext ((toLevel_surjective n).forall.2 fun b => ?_)
  have : v (toLevel n a) = 0 := by
    simpa [mul_comm (X _), ← two_mul, h2, ha] using congrFun₂ hv a a
  simpa [this, ha] using congrFun₂ hv a b

variable [NeZero n]

section
variable [IsAlgClosed k] (h : IsNullPair θ u) (hu : Lifts u' u u')
include h hu

theorem IsNullPair.tangentSpace_eq (hX : Lifts u X X') (h0 : X ≠ 0) :
    tangentSpace u' X' = (LinearMap.range (polarMap X)).comap (productMap u) := by
  ext v'
  rw [mem_tangentSpace, exists_productSum_iff_quartic (Y := fun s t => v' s * X' t + X' s * v' t)
    h.two_ne_zero h.dvd h.nondegenerate h.lifts hu]
  simp only [quartic_add, quartic_mul, ← hX _ _, Submodule.mem_comap, LinearMap.mem_range, funext_iff,
    productMap_apply, polarMap_apply]
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := exists_toLevel_ne_zero h0
    have h2 := h.two_ne_zero
    refine ⟨fun c => productSum n v' u a (rep c) / X (toLevel n a) -
      productSum n v' u a a * X c / (2 * X (toLevel n a) ^ 2), fun b c => ?_⟩
    simp only [productSum_congr rfl (toLevel_rep (toLevel n _))]
    field_simp
    linear_combination -2 * hv a a b c
  · rintro ⟨v, hv⟩ a b c d
    simp only [← hv]
    ring

theorem IsNullPair.finrank_tangentSpace (hX : Lifts u X X') (h0 : X ≠ 0) :
    finrank k (tangentSpace u' X') = finrank k (tangentSpace u X) := by
  rw [(Submodule.equivMapOfInjective _ h.productMap_injective _).finrank_eq,
    (Submodule.equivMapOfInjective _ (polarMap_injective h.two_ne_zero h0) _).finrank_eq,
    h.tangentSpace_eq hu hX h0, tangentSpace, Submodule.map_comap_eq, Submodule.map_comap_eq, inf_comm]

omit [NeZero n] in
theorem IsNullPair.exists_lifts_iff : (∃ w, Lifts u' X' w) ↔ ∀ a b c d,
    productSum n X' u a b * productSum n X' u c d = productSum n X' u a c * productSum n X' u b d := by
  simp only [← quartic_mul]
  exact exists_productSum_iff_quartic (Y := fun s t => X' s * X' t) h.two_ne_zero h.dvd
    h.nondegenerate h.lifts hu

theorem IsNullPair.ascend (hX : X ∈ points u d) : ∃ X' ∈ points u' d, Lifts u X X' := by
  obtain ⟨h0, ⟨X', hX⟩, hd⟩ := hX
  refine ⟨X', ⟨?_, (h.exists_lifts_iff hu).2 fun a b c d => ?_,
    h.finrank_tangentSpace hu hX h0 ▸ hd⟩, hX⟩
  · rintro rfl
    obtain ⟨a, ha⟩ := exists_toLevel_ne_zero h0
    simpa [productSum, ha] using hX a a
  · simp only [← hX _ _]
    ring

theorem IsNullPair.descend (hX : X' ∈ points u' d) : ∃ X ∈ points u d, Lifts u X X' := by
  obtain ⟨h0, hX, hd⟩ := hX
  rw [h.exists_lifts_iff hu] at hX
  obtain ⟨a, ha⟩ : ∃ a, productSum n X' u a a ≠ 0 := by
    by_contra! ha
    refine h0 ((map_eq_zero_iff _ h.productMap_injective).1 (funext₂ fun a b => ?_))
    simpa [ha] using hX a a b b
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (productSum n X' u a a)
  obtain ⟨X, hl⟩ : ∃ X, Lifts u X X' := ⟨fun c => productSum n X' u a (rep c) / r, fun b c => by
    simp only [productSum_congr rfl (toLevel_rep (toLevel n _))]
    rw [div_mul_div_comm, ← hr, hX, mul_div_cancel_left₀ _ ha]⟩
  have h0 : X ≠ 0 := fun h0 => ha (by simp [← hl a a, h0])
  exact ⟨X, ⟨h0, ⟨X', hl⟩, h.finrank_tangentSpace hu hl h0 ▸ hd⟩, hl⟩

end

def weylOperator {N : ℕ} (ζ : k) (β s : Fin g → ℤ) : Module.End k (Level g N → k) :=
  .pi fun a => ζ ^ (β ⬝ᵥ rep a) • .proj (a + toLevel N s)

theorem weylOperator_toLevel {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ n) (hN : n ∣ N)
    (β s a : Fin g → ℤ) (X : Level g N → k) :
    weylOperator ζ β s X (toLevel N a) = ζ ^ (β ⬝ᵥ a) * X (toLevel N (a + s)) := by
  obtain ⟨m, hm⟩ := exists_rep_toLevel N a
  obtain ⟨q, rfl⟩ := hN
  rw [← zpow_dotProduct_add_nsmul hζ β a (q • m), smul_smul, ← hm, toLevel_add]
  rfl

theorem productSum_weylOperator (hζ : IsPrimitiveRoot ζ n) (β s a b : Fin g → ℤ) :
    productSum n (weylOperator ζ β (2 • s) X') u a b =
      ζ ^ (β ⬝ᵥ a) * ζ ^ (β ⬝ᵥ b) * productSum n X' u (a + s) (b + s) := by
  simp only [productSum, mul_sum, toLevel_add_shift_eq, weylOperator_toLevel hζ (dvd_mul_left ..),
    zpow_dotProduct_add_nsmul hζ, ← zpow_dotProduct_add hζ, add_sub_add_right_eq_sub, ← mul_assoc]
  refine sum_congr rfl fun η _ => ?_
  congr 4
  module

theorem weylOperator_mem_points (hζ : IsPrimitiveRoot ζ n) (hX : X ∈ points u d) (β s : Fin g → ℤ) :
    weylOperator ζ β s X ∈ points u d := by
  obtain ⟨h0, ⟨X', hX⟩, hd⟩ := hX
  have hinj : Function.Injective (weylOperator (N := n) ζ β s) := fun v w hvw => funext fun a => by
    simpa [weylOperator, zpow_ne_zero _ (hζ.ne_zero (NeZero.ne n))] using congrFun hvw (a - toLevel n s)
  refine ⟨(map_ne_zero_iff _ hinj).2 h0, ⟨weylOperator ζ β (2 • s) X', fun a b => ?_⟩, hd.trans ?_⟩
  · simp only [productSum_weylOperator hζ, weylOperator_toLevel hζ dvd_rfl, ← hX _ _]
    ring
  rw [(Submodule.equivMapOfInjective _ hinj _).finrank_eq]
  refine Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun v hv => ?_)
  obtain ⟨v', hv⟩ := mem_tangentSpace.1 hv
  refine Submodule.mem_comap.2 (mem_tangentSpace.2 ⟨weylOperator ζ β (2 • s) v', fun a b => ?_⟩)
  simp only [productSum_weylOperator hζ, weylOperator_toLevel hζ dvd_rfl, ← hv]
  ring

theorem eq_zero_of_forall_points [IsAlgClosed k] (hn : (n : k) ≠ 0) (hX : X ∈ points u d)
    {c : Level g n → k} (h : ∀ Y ∈ points u d, ∑ a, c a * Y a = 0) (a : Level g n) : c a = 0 := by
  have := NeZero.mk hn
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  obtain ⟨b, hb⟩ : ∃ b, X b ≠ 0 := Function.ne_iff.1 hX.1
  simpa [hb] using eq_zero_of_fourier hζ (f := fun x => c x * X (x + (b - a))) (fun β => by
    simpa [weylOperator, mul_left_comm] using h _ (weylOperator_mem_points hζ hX β (rep (b - a)))) a

end MainClauses.AnabelianReciprocity.ProP.Family.Tangent
