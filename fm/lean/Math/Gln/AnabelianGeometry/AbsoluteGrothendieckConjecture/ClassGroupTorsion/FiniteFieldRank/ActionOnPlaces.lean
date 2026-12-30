import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def placeComapOfConstantPreserving (σ : F ≃+* F) (h : ∀ c : k, ∃ d : k, σ (algebraMap k F c) = algebraMap k F d) (V : Place k F) : Place k F :=
  ⟨V.1.comap (σ : F →+* F), fun c => by
    obtain ⟨d, hd⟩ := h c
    change σ _ ∈ V.1
    rw [hd]; exact V.2.1 d, fun e => V.2.2 (eq_top_iff.2 fun y _ => by
      have : σ.symm y ∈ V.1.comap (σ : F →+* F) := by rw [e]; trivial
      change σ (σ.symm y) ∈ V.1 at this
      rwa [RingEquiv.apply_symm_apply] at this)⟩

theorem ord_apply_eq_of_mem_iff (σ : F ≃+* F) (V W : Place k F) (h : ∀ y : F, σ y ∈ W.1 ↔ y ∈ V.1) (y : F) :
    ord W (σ y) = ord V y := by
  obtain ⟨t, ht0, ht⟩ := C.exists_ord_eq V 1
  have hσ : ∀ {z : F}, z ≠ 0 → σ z ≠ 0 := fun hz => (map_ne_zero σ).2 hz
  have key : ∀ z : F, z ≠ 0 → ord W (σ z) = ord V z * ord W (σ t) := fun z hz => by
    have hp : t ^ ord V z ≠ 0 := zpow_ne_zero _ ht0
    have h0 : ord V (z / t ^ ord V z) = 0 := by rw [C.ord_div V hz hp, C.ord_zpow, ht, mul_one, sub_self]
    have h1 := (C.mem_iff_ord W _).1 ((h _).2 ((C.mem_iff_ord V _).2 h0.ge))
    have h2 := (C.mem_iff_ord W _).1 ((h (z / t ^ ord V z)⁻¹).2 ((C.mem_iff_ord V _).2 (by
      rw [C.ord_inv, h0, neg_zero])))
    rw [map_inv₀, C.ord_inv] at h2
    rw [map_div₀, C.ord_div W (hσ hz) (hσ hp), map_zpow₀, C.ord_zpow] at h1 h2
    omega
  have h1 : ord W (σ t) = 1 := by
    obtain ⟨s, hs0, hs⟩ := C.exists_ord_eq W 1
    have h2 := key (σ.symm s) ((map_ne_zero σ.symm).2 hs0)
    rw [RingEquiv.apply_symm_apply, hs, mul_comm] at h2
    exact Int.eq_one_of_mul_eq_one_right
      ((C.mem_iff_ord W _).1 ((h t).2 ((C.mem_iff_ord V t).2 (by omega)))) h2.symm
  by_cases hy : y = 0
  · rw [hy, map_zero, C.ord_zero, C.ord_zero]
  · rw [key y hy, h1, mul_one]

theorem exists_perm_place_ord_eq (σ : F ≃+* F) (h : ∀ c : k, ∃ d : k, σ (algebraMap k F c) = algebraMap k F d)
    (h' : ∀ c : k, ∃ d : k, σ.symm (algebraMap k F c) = algebraMap k F d) :
    ∃ τ : Equiv.Perm (Place k F), ∀ (V : Place k F) (y : F), ord (τ V) (σ y) = ord V y := by
  refine ⟨⟨placeComapOfConstantPreserving σ.symm h', placeComapOfConstantPreserving σ h, fun V => ?_, fun V => ?_⟩, fun V y => ord_apply_eq_of_mem_iff σ V _ (fun z => ?_) y⟩
  · apply Subtype.ext
    ext y
    change σ.symm (σ y) ∈ V.1 ↔ _
    rw [RingEquiv.symm_apply_apply]
  · apply Subtype.ext
    ext y
    change σ (σ.symm y) ∈ V.1 ↔ _
    rw [RingEquiv.apply_symm_apply]
  · change σ.symm (σ z) ∈ V.1 ↔ _
    rw [RingEquiv.symm_apply_apply]

theorem ord_pow_apply_pow_apply_eq {σ : F ≃+* F} {τ : Equiv.Perm (Place k F)}
    (h : ∀ (V : Place k F) (y : F), ord (τ V) (σ y) = ord V y) (r : ℕ) (V : Place k F) (y : F) :
    ord ((τ ^ r) V) ((σ ^ r) y) = ord V y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', pow_succ', ← ih]; exact h _ _

theorem ringEquiv_pow_apply_of_fixed₂ {σ : F ≃+* F} {y : F} (h : σ y = y) (r : ℕ) : (σ ^ r) y = y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ']; change σ ((σ ^ r) y) = y; rw [ih, h]

theorem pow_apply_algebraMap_const {σ : F ≃+* F} {Q : ℕ} (h : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (c ^ Q)) (r : ℕ)
    (c : k) : (σ ^ r) (algebraMap k F c) = algebraMap k F (c ^ Q ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ' σ]; change σ ((σ ^ r) _) = _; rw [ih, h, ← pow_mul, pow_succ]

theorem principalDivisor_mul_eq_add {y z : F} (hy : y ≠ 0) (hz : z ≠ 0) : C.dv k (y * z) = C.dv k y + C.dv k z :=
  Finsupp.ext fun V => C.ord_mul V hy hz

def principalDivisorSubgroup (k : Type) [Field k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] : AddSubgroup (Dv k F) where
  carrier := {E | ∃ y : F, y ≠ 0 ∧ E = C.dv k y}
  zero_mem' := ⟨1, one_ne_zero, Finsupp.ext fun V => (C.ord_one V).symm⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y * z, mul_ne_zero hy hz, (principalDivisor_mul_eq_add hy hz).symm⟩
  neg_mem' := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y⁻¹, inv_ne_zero hy, Finsupp.ext fun V => (C.ord_inv V y).symm⟩

theorem ord_prod_pow_fin {r : ℕ} (f : Fin r → F) (hf : ∀ i : Fin r, f i ≠ 0) (a : Fin r → ℕ) (V : Place k F)
    (s : Finset (Fin r)) : ord V (∏ i ∈ s, f i ^ a i) = ∑ i ∈ s, a i * ord V (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [C.ord_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, C.ord_mul V (pow_ne_zero _ (hf i))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hf j)), ih, C.ord_pow]

end
end AbsoluteGrothendieck.ClassGroupPTorsion
