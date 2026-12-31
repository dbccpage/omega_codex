import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.WeightedFreeAlgebra

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions TensorProduct
noncomputable section
variable (l : ℕ) [Fact l.Prime] {Y : Type} (wt : Y → ℕ)

def tensorHomogeneous (n : ℕ) : Submodule (ZMod l) (T l Y ⊗[ZMod l] T l Y) :=
  Submodule.span (ZMod l) {t : T l Y ⊗[ZMod l] T l Y |
    ∃ w w' : FreeMonoid Y, deg wt w + deg wt w' = n ∧ t = word l w ⊗ₜ[ZMod l] word l w'}

theorem word_tmul_mem_tensorHomogeneous {n : ℕ} {w w' : FreeMonoid Y} (h : deg wt w + deg wt w' = n) :
    word l w ⊗ₜ[ZMod l] word l w' ∈ tensorHomogeneous l wt n :=
  Submodule.subset_span ⟨w, w', h, rfl⟩

theorem mul_mem_tensorHomogeneous {m n : ℕ} {s t : T l Y ⊗[ZMod l] T l Y} (hs : s ∈ tensorHomogeneous l wt m)
    (ht : t ∈ tensorHomogeneous l wt n) : s * t ∈ tensorHomogeneous l wt (m + n) := by
  refine mul_mem_of_mem_span_of_mem_span l ?_ hs ht
  rintro _ ⟨w, v, hw, rfl⟩ _ ⟨w', v', hw', rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← freeWord_mul, ← freeWord_mul]
  exact word_tmul_mem_tensorHomogeneous l wt (by rw [weightedDeg_mul, weightedDeg_mul]; omega)

theorem tmul_mem_tensorHomogeneous {m n : ℕ} {s t : T l Y} (hs : s ∈ HomogeneousSubmodule₂ l wt m) (ht : t ∈ HomogeneousSubmodule₂ l wt n) :
    s ⊗ₜ[ZMod l] t ∈ tensorHomogeneous l wt (m + n) := by
  have h1 : HomogeneousSubmodule₂ l wt m ≤ (tensorHomogeneous l wt (m + n)).comap ((TensorProduct.mk (ZMod l) _ _).flip t) := by
    refine homogeneous_le_of_word_mem l wt fun w hw => ?_
    have h2 : HomogeneousSubmodule₂ l wt n ≤ (tensorHomogeneous l wt (m + n)).comap
        (TensorProduct.mk (ZMod l) _ _ (word l w)) :=
      homogeneous_le_of_word_mem l wt fun w' hw' => word_tmul_mem_tensorHomogeneous l wt (by rw [hw, hw'])
    exact h2 ht
  exact h1 hs

theorem tmul_one_add_one_tmul_mem_tensorHomogeneous {n : ℕ} {e : T l Y} (he : e ∈ HomogeneousSubmodule₂ l wt n) :
    e ⊗ₜ[ZMod l] (1 : T l Y) + (1 : T l Y) ⊗ₜ[ZMod l] e ∈ tensorHomogeneous l wt n := by
  refine add_mem (tmul_mem_tensorHomogeneous l wt he (one_mem_homogeneous_zero l wt) :) ?_
  simpa using tmul_mem_tensorHomogeneous l wt (one_mem_homogeneous_zero l wt) he

theorem coproduct_mem_tensorHomogeneous {n : ℕ} {e : T l Y} (he : e ∈ HomogeneousSubmodule₂ l wt n) : cop l Y e ∈ tensorHomogeneous l wt n := by
  have hw : ∀ w : FreeMonoid Y, cop l Y (word l w) ∈ tensorHomogeneous l wt (deg wt w) := by
    intro w
    refine FreeMonoid.inductionOn' w ?_ ?_
    · rw [freeWord_one, map_one]
      exact (tmul_mem_tensorHomogeneous l wt (one_mem_homogeneous_zero l wt) (one_mem_homogeneous_zero l wt) :)
    · intro y v ih
      rw [freeWord_mul, freeWord_of, weightedDeg_mul, weightedDeg_of, map_mul, coproduct_generator]
      exact mul_mem_tensorHomogeneous l wt (tmul_one_add_one_tmul_mem_tensorHomogeneous l wt (generator_mem_homogeneous l wt y)) ih
  have hle : HomogeneousSubmodule₂ l wt n ≤ (tensorHomogeneous l wt n).comap (cop l Y).toLinearMap :=
    homogeneous_le_of_word_mem l wt fun w h => h ▸ hw w
  exact hle he

theorem eq_zero_of_tensorHomogeneous_of_tensorFiltration {n : ℕ} {t : T l Y ⊗[ZMod l] T l Y} (h1 : t ∈ tensorHomogeneous l wt n)
    (h2 : t ∈ J2 l wt (n + 1)) : t = 0 := by
  let b := (FreeAlgebra.basisFreeMonoid (ZMod l) Y).tensorProduct
    (FreeAlgebra.basisFreeMonoid (ZMod l) Y)
  let f : FreeMonoid Y × FreeMonoid Y → T l Y ⊗[ZMod l] T l Y := fun p =>
    if deg wt p.1 + deg wt p.2 = n then word l p.1 ⊗ₜ[ZMod l] word l p.2 else 0
  have hb : ∀ w w' : FreeMonoid Y, b.constr (ZMod l) f (word l w ⊗ₜ[ZMod l] word l w') =
      if deg wt w + deg wt w' = n then word l w ⊗ₜ[ZMod l] word l w' else 0 := by
    intro w w'
    have h := b.constr_basis (ZMod l) f (w, w')
    rw [Module.Basis.tensorProduct_apply, ← word_eq_basisFreeMonoid, ← word_eq_basisFreeMonoid] at h
    exact h
  have a1 : tensorHomogeneous l wt n ≤ LinearMap.eqLocus (b.constr (ZMod l) f) LinearMap.id := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, w', h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, hb, if_pos h]; rfl
  have a2 : J2 l wt (n + 1) ≤ LinearMap.ker (b.constr (ZMod l) f) := by
    refine tensorFiltration_le_of_word_mem l wt fun w w' h => ?_
    rw [LinearMap.mem_ker, hb, if_neg (by omega)]
  exact (show b.constr (ZMod l) f t = t from a1 h1).symm.trans (a2 h2)

theorem primitive_leadingForm_of_groupLike {n : ℕ} (hn : 1 ≤ n) (Δ : T l Y →ₐ[ZMod l] T l Y ⊗[ZMod l] T l Y)
    (hΔ : ∀ y : Y, Δ (FreeAlgebra.ι (ZMod l) y) - cop l Y (FreeAlgebra.ι (ZMod l) y) ∈
      J2 l wt (wt y + 1)) {u e : T l Y} (hu : Δ u = u ⊗ₜ[ZMod l] u) (he : e ∈ HomogeneousSubmodule₂ l wt n)
    (hr : u - 1 - e ∈ J l wt (n + 1)) : Prim l e := by
  obtain ⟨r, rfl⟩ : ∃ r : T l Y, u = 1 + (e + r) := ⟨u - 1 - e, by abel⟩
  have hr' : r ∈ J l wt (n + 1) := by simpa using hr
  have ha : e + r ∈ J l wt n :=
    add_mem (homogeneous_le_orderFiltration l wt n he) (orderFiltration_antitone₂ l wt (Nat.le_succ n) hr')
  have h1 := algHom_sub_orderFiltration_mem_succ l wt (J2 l wt) (mem_tensorFiltration_zero l wt 1)
    (fun k => tensorFiltration_antitone l wt (Nat.le_succ k)) (fun _ _ _ hs _ ht => mul_mem_tensorFiltration l wt hs ht)
    (cop l Y) Δ (coproduct_generator_mem_tensorFiltration l wt) hΔ n _ ha
  have h2 := coproduct_mem_tensorFiltration l wt _ _ hr'
  have h3 := tensorFiltration_antitone l wt (show n + 1 ≤ n + n by omega) (tmul_mem_tensorFiltration l wt ha ha)
  have h4 : r ⊗ₜ[ZMod l] (1 : T l Y) ∈ J2 l wt (n + 1) :=
    (tmul_mem_tensorFiltration l wt hr' (mem_orderFiltration_zero l wt 1) :)
  have h5 : (1 : T l Y) ⊗ₜ[ZMod l] r ∈ J2 l wt (n + 1) := by
    simpa using tmul_mem_tensorFiltration l wt (mem_orderFiltration_zero l wt 1) hr'
  have h6 : Δ (e + r) = (e ⊗ₜ[ZMod l] (1 : T l Y) + r ⊗ₜ[ZMod l] (1 : T l Y)) +
      ((1 : T l Y) ⊗ₜ[ZMod l] e + (1 : T l Y) ⊗ₜ[ZMod l] r) + (e + r) ⊗ₜ[ZMod l] (e + r) := by
    rw [← add_tmul, ← tmul_add]
    generalize e + r = a at hu
    rw [map_add, map_one, add_tmul, tmul_add, tmul_add, ← Algebra.TensorProduct.one_def,
      add_assoc] at hu
    rw [add_left_cancel hu]
    abel
  rw [h6, map_add] at h1
  refine sub_eq_zero.1 (eq_zero_of_tensorHomogeneous_of_tensorFiltration l wt
    (sub_mem (coproduct_mem_tensorHomogeneous l wt he) (tmul_one_add_one_tmul_mem_tensorHomogeneous l wt he)) ?_)
  have h7 := sub_mem (sub_mem (add_mem (add_mem h4 h5) h3) h2) h1
  convert h7 using 1
  abel

theorem mem_orderFiltration_of_unipotent_mul {u : T l Y} (hu : u - 1 ∈ J l wt 1) {n : ℕ} {t : T l Y}
    (h : u * t ∈ J l wt n) : t ∈ J l wt n := by
  induction n with
  | zero => exact mem_orderFiltration_zero l wt t
  | succ n ih =>
    have h1 := mul_mem_orderFiltration₂ l wt hu (ih (orderFiltration_antitone₂ l wt (Nat.le_succ n) h))
    rw [Nat.add_comm] at h1
    have h2 := sub_mem h h1
    rwa [sub_mul, one_mul, sub_sub_cancel] at h2

theorem mem_orderFiltration_of_mul_unipotent {u : T l Y} (hu : u - 1 ∈ J l wt 1) {n : ℕ} {t : T l Y}
    (h : t * u ∈ J l wt n) : t ∈ J l wt n := by
  induction n with
  | zero => exact mem_orderFiltration_zero l wt t
  | succ n ih =>
    have h1 := mul_mem_orderFiltration₂ l wt (ih (orderFiltration_antitone₂ l wt (Nat.le_succ n) h)) hu
    have h2 := sub_mem h h1
    rwa [mul_sub, mul_one, sub_sub_cancel] at h2

theorem pow_sub_pow_mem_orderFiltration {n : ℕ} {a e : T l Y} (he : e ∈ J l wt n) (h : a - e ∈ J l wt (n + 1))
    (k : ℕ) : a ^ k - e ^ k ∈ J l wt (n * k + 1) := by
  have ha : a ∈ J l wt n := by simpa using add_mem (orderFiltration_antitone₂ l wt (Nat.le_succ n) h) he
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_mem_orderFiltration₂ l wt ih ha
    have h2 := mul_mem_orderFiltration₂ l wt (pow_mem_orderFiltration l wt he k) h
    rw [Nat.add_right_comm] at h1
    rw [← Nat.add_assoc] at h2
    have h3 := add_mem h1 h2
    rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← pow_succ, ← pow_succ, ← Nat.mul_succ] at h3

theorem pow_char_sub_one_eq_sub_one_pow (u : T l Y) : u ^ l - 1 = (u - 1) ^ l := by
  have : CharP (T l Y) l :=
    charP_of_injective_algebraMap (R := ZMod l) (algebraMap (ZMod l) (T l Y)).injective l
  rw [sub_pow_char_of_commute l (Commute.one_right u), one_pow]

theorem bracket_sub_bracket_mem_orderFiltration {m n : ℕ} {a b e f : T l Y} (he : e ∈ J l wt m) (hf : f ∈ J l wt n)
    (h1 : a - e ∈ J l wt (m + 1)) (h2 : b - f ∈ J l wt (n + 1)) :
    br a b - br e f ∈ J l wt (m + n + 1) := by
  have ha : a ∈ J l wt m := by simpa using add_mem (orderFiltration_antitone₂ l wt (Nat.le_succ m) h1) he
  have k1 := orderFiltration_antitone₂ l wt (show m + n + 1 ≤ _ by omega) (mul_mem_orderFiltration₂ l wt ha h2)
  have k2 := orderFiltration_antitone₂ l wt (show m + n + 1 ≤ _ by omega) (mul_mem_orderFiltration₂ l wt h1 hf)
  have k3 := orderFiltration_antitone₂ l wt (show m + n + 1 ≤ _ by omega) (mul_mem_orderFiltration₂ l wt h2 ha)
  have k4 := orderFiltration_antitone₂ l wt (show m + n + 1 ≤ _ by omega) (mul_mem_orderFiltration₂ l wt hf h1)
  have k := sub_mem (add_mem k1 k2) (add_mem k3 k4)
  convert k using 1
  simp only [br]
  noncomm_ring

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
