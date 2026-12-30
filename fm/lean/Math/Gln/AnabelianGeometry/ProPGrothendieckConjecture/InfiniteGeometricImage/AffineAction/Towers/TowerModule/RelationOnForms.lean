import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.Conjugation

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open MulAut (conj)
open Multiplicative
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem form_map_inv {A : Type} [AddGroup A] [TopologicalSpace A] {W : Subgroup Y.Q} {l : Y.Q → A} (h : IsZeroExtendedHom W l) {w : Y.Q} (m : w ∈ W) : l w⁻¹ = -l w := by
  have h1 : l 1 = 0 := by simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
  exact eq_neg_of_add_eq_zero_left (by rw [← h.2.2 _ (inv_mem m) _ m, inv_mul_cancel, h1])
def differenceMap (κ : MulAut Y.Q) (w : Y.Q) : Y.Q := κ w * w⁻¹
theorem differenceMap_iterate_mem {W : Subgroup Y.Q} {κ : MulAut Y.Q} (e : IsOpenInvariant κ W) (r : ℕ) {y : Y.Q} (h : y ∈ W) : (differenceMap κ)^[r] y ∈ W := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact mul_mem ((e.2 _).2 ih) (inv_mem ih)
theorem form_differenceMap_iterate {W : Subgroup Y.Q} {κ : MulAut Y.Q} (c : Continuous κ) (e : IsOpenInvariant κ W) (r : ℕ) :
    ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom W l → ∀ y ∈ W, l ((differenceMap κ)^[r] y) = ((pb κ - 1) ^ r) l y := by
  induction r with
  | zero => intro l _ y _; rfl
  | succ r ih =>
    intro l hl y hy
    have hl' : IsZeroExtendedHom W ((pb κ - 1) l) := (SO.U.formsOnSubgroup W).sub_mem (SO.U.t1_st c e l hl) hl
    rw [pow_succ, Module.End.mul_apply, ← ih _ hl' y hy, Function.iterate_succ_apply']
    have hw := differenceMap_iterate_mem e r hy
    show l (κ _ * _⁻¹) = l (κ _) - l _
    rw [hl.2.2 _ ((e.2 _).2 hw) _ (inv_mem hw), form_map_inv hl hw, sub_eq_add_neg]
theorem pullback_pow_sub_one_pow_eq_smul {W : Subgroup Y.Q} {u : MulAut Y.Q} {k : ℕ} (nu : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom W l → ((pb u - 1) ^ (k + 1)) l = 0) (n : ℕ) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom W l) :
    ((pb (u ^ n) - 1) ^ k) l = (n : ℂ_[p]) ^ k • ((pb u - 1) ^ k) l := by
  have cm : Commute (∑ i ∈ Finset.range n, pb u ^ i) (pb u - 1) :=
    Commute.sum_left _ _ _ fun i _ => ((Commute.refl (pb u)).sub_right (Commute.one_right _)).pow_left i
  rw [SO.U.pullback_pow₂, ← geom_sum_mul, cm.mul_pow, Module.End.mul_apply]
  have Tw : pb u (((pb u - 1) ^ k) l) = ((pb u - 1) ^ k) l := by
    have := nu l hl
    rw [pow_succ', Module.End.mul_apply] at this
    exact sub_eq_zero.1 this
  generalize ((pb u - 1) ^ k) l = w at Tw
  have Ti : ∀ i : ℕ, (pb u ^ i) w = w := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, Module.End.mul_apply, Tw, ih]
  have G : (∑ i ∈ Finset.range n, pb u ^ i) w = (n : ℂ_[p]) • w := by
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => Ti i, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have Gr : ∀ r : ℕ, ((∑ i ∈ Finset.range n, pb u ^ i) ^ r) w = (n : ℂ_[p]) ^ r • w := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, Module.End.mul_apply, G, map_smul, ih, smul_smul, pow_succ']
  exact Gr k
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {u S : MulAut Y.Q} {υ : Multiplicative ℤ_[p] →* MulAut Y.Q} {η : Y.Q} {q μ : ℤ_[p]ˣ} {k : ℕ}
structure mdD (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (u S : MulAut Y.Q) (υ : Multiplicative ℤ_[p] →* MulAut Y.Q) (η : Y.Q) (q μ : ℤ_[p]ˣ) (k : ℕ) : Prop
    extends mdB X O I where
  mo : ∀ i j, i ≤ j → FrattiniTowerStep X O j ≤ FrattiniTowerStep X O i
  hu : HasMultiplier₂ u 1
  eu : ∀ i, IsOpenInvariant u (FrattiniTowerStep X O i)
  nu : ∀ i (l : Y.Q → ℂ_[p]), IsZeroExtendedHom (FrattiniTowerStep X O i) l → ((pb u - 1) ^ (k + 1)) l = 0
  hS : HasMultiplier₂ S μ
  eS : ∀ i, IsOpenInvariant S (FrattiniTowerStep X O i)
  cυ : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => υ z.1 z.2
  υ1 : υ (ofAdd 1) = u
  kυ : ∀ z, ∀ w ∈ O, υ z w * w⁻¹ ∈ FrattiniTowerIntersection X O
  eυ : ∀ z i, IsOpenInvariant (υ z) (FrattiniTowerStep X O i)
  rel : S * u = conj η * υ (ofAdd q.1) * S
  ηH : η ∈ FrattiniTowerIntersection X O
namespace mdD
variable (D : mdD X O I u S υ η q μ k)
include D
theorem cz (z : Multiplicative ℤ_[p]) : Continuous (υ z) := D.cυ.comp (.prodMk_right z)
theorem υn (n : ℕ) : υ (ofAdd (n : ℤ_[p])) = u ^ n := by rw [← D.υ1, ← map_pow, ← ofAdd_nsmul, nsmul_one]
theorem c2 (i : ℕ) (z : ℤ_[p]) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom (FrattiniTowerStep X O i) l) {y : Y.Q} (hy : y ∈ FrattiniTowerStep X O i) :
    l ((differenceMap (υ (ofAdd z)))^[k] y) = zC p z ^ k * l ((differenceMap u)^[k] y) := by
  have cG : Continuous fun a : Multiplicative ℤ_[p] × Y.Q => (a.1, υ a.1 a.2 * a.2⁻¹) := continuous_fst.prodMk (D.cυ.mul continuous_snd.inv)
  have it : ∀ (r : ℕ) (z : Multiplicative ℤ_[p]), (fun a : Multiplicative ℤ_[p] × Y.Q => (a.1, υ a.1 a.2 * a.2⁻¹))^[r] (z, y) = (z, (differenceMap (υ z))^[r] y) := fun r z => by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  refine PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => l ((differenceMap (υ (ofAdd z)))^[k] y) = zC p z ^ k * l ((differenceMap u)^[k] y)) z (isClosed_eq ?_ ?_) fun n => ?_
  · have : (fun z : ℤ_[p] => l ((differenceMap (υ (ofAdd z)))^[k] y)) = fun z : ℤ_[p] => l (((fun a : Multiplicative ℤ_[p] × Y.Q => (a.1, υ a.1 a.2 * a.2⁻¹))^[k] (ofAdd z, y)).2) :=
      funext fun z => by rw [it]
    rw [this]
    exact hl.1.comp (continuous_snd.comp ((cG.iterate k).comp (continuous_ofAdd.prodMk continuous_const)))
  · exact (SurfaceActionWeightCriterion.continuous_zC.pow k).mul continuous_const
  · rw [D.υn, form_differenceMap_iterate (C.continuous_coe_pow D.hu.1 n) ((D.eu i).pow n) k l hl y hy, pullback_pow_sub_one_pow_eq_smul (D.nu i) n hl, form_differenceMap_iterate D.hu.1 (D.eu i) k l hl y hy]
    simp
theorem c1 (i : ℕ) (r : ℕ) : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom (FrattiniTowerStep X O i) l → ((pb u - 1) ^ r) (pb S l) = pb S (((pb (υ (ofAdd q.1)) - 1) ^ r) l) := by
  induction r with
  | zero => intro l _; rfl
  | succ r ih =>
    intro l hl
    have hl' : IsZeroExtendedHom (FrattiniTowerStep X O i) ((pb (υ (ofAdd q.1)) - 1) l) := (SO.U.formsOnSubgroup _).sub_mem (SO.U.t1_st (D.cz _) (D.eυ _ i) l hl) hl
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih _ hl']
    congr 1
    funext y
    have a := congrArg (fun κ : MulAut Y.Q => l (κ y)) D.rel
    have b := congrFun (C.form_comp_conj hl (towerTop_le_floor i D.ηH)) (υ (ofAdd q.1) (S y))
    simp only [MulAut.mul_apply, Function.comp_apply] at a b
    show l (S (u y)) - l (S y) = l (υ (ofAdd q.1) (S y)) - l (S y)
    rw [a, b]
end mdD
end ProPGrothendieck.SO.A.B
