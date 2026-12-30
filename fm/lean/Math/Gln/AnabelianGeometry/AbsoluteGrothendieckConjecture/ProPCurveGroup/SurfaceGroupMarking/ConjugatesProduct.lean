import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.HeisenbergValue

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement

section
variable {P : Type} [Group P]

theorem mk_conj_prod {n : ℕ} (u x : Fin n → P) :
    (((List.ofFn fun c => u c * x c * (u c)⁻¹).prod : P) : P ⧸ mk_L P 2) =
      ((∏ c, mk_lam (Abelianization.of (u c)) (Abelianization.of (x c)) : Subgroup.center (P ⧸ mk_L P 2)) :
        P ⧸ mk_L P 2) * (((List.ofFn x).prod : P) : P ⧸ mk_L P 2) := by
  have hm : ∀ (f : Fin n → P), ((List.ofFn f).prod : P ⧸ mk_L P 2) =
      (List.ofFn fun i => (f i : P ⧸ mk_L P 2)).prod := fun f => mk_map_prod (QuotientGroup.mk' _) f
  rw [hm, hm, mk_cen_prod, ← mk_prod_central _ _ (fun c => (mk_lam (Abelianization.of (u c))
    (Abelianization.of (x c))).2)]
  refine congrArg List.prod (congrArg List.ofFn (funext fun c => ?_))
  rw [mk_conj_x, mk_lam_of]

theorem mk_l1 (Y : Abelianization P) : mk_lam (1 : Abelianization P) Y = 1 := by
  rw [map_one]; rfl
theorem mk_l2 (Y : Abelianization P) : mk_lam (Abelianization.of (1 : P)) Y = 1 := by
  rw [map_one]; exact mk_l1 Y
theorem mk_z0 (X Y : Abelianization P) : mk_lam X Y ^ (0 : ℤ) = 1 := zpow_zero _
theorem mk_z1 (X Y : Abelianization P) : mk_lam X Y ^ (1 : ℤ) = mk_lam X Y := zpow_one _

def mk_T {n d : ℕ} (x : Fin n → P) (y : Fin d → P) : Subgroup (Subgroup.center (P ⧸ mk_L P 2)) where
  carrier := {z | ∃ (U : Fin n → P) (A : Fin d → Fin d → ℤ),
    z = (∏ c, mk_lam (Abelianization.of (U c)) (Abelianization.of (x c))) *
      ∏ i, ∏ k, mk_lam (Abelianization.of (y i)) (Abelianization.of (y k)) ^ A i k}
  one_mem' := ⟨fun _ => 1, fun _ _ => 0, by
    rw [Finset.prod_eq_one fun c _ => mk_l2 _, Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => mk_z0 _ _,
      mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨U, A, rfl⟩ ⟨U', A', rfl⟩
    refine ⟨fun c => U c * U' c, fun i k => A i k + A' i k, ?_⟩
    simp only [map_mul, MonoidHom.mul_apply, zpow_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    rintro _ ⟨U, A, rfl⟩
    refine ⟨fun c => (U c)⁻¹, fun i k => -A i k, ?_⟩
    simp only [map_inv, MonoidHom.inv_apply, zpow_neg, Finset.prod_inv_distrib]
    exact mul_inv _ _

theorem mk_T_x {n d : ℕ} (x : Fin n → P) (y : Fin d → P) (a : P) (c : Fin n) :
    mk_lam (Abelianization.of a) (Abelianization.of (x c)) ∈ mk_T x y := by
  refine ⟨fun c' => if c' = c then a else 1, fun _ _ => 0, ?_⟩
  beta_reduce
  rw [Finset.prod_eq_single c (fun c' _ h => by rw [if_neg h]; exact mk_l2 _) (fun h => absurd (Finset.mem_univ c) h),
    if_pos rfl, Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => mk_z0 _ _, mul_one]

theorem mk_T_y {n d : ℕ} (x : Fin n → P) (y : Fin d → P) (j l : Fin d) :
    mk_lam (Abelianization.of (y j)) (Abelianization.of (y l)) ∈ mk_T x y := by
  refine ⟨fun _ => 1, fun i k => if i = j ∧ k = l then 1 else 0, ?_⟩
  beta_reduce
  rw [Finset.prod_eq_one fun c _ => mk_l2 _, one_mul, Finset.prod_eq_single j (fun i _ h =>
      Finset.prod_eq_one fun k _ => by rw [if_neg (fun h' => h h'.1)]; exact mk_z0 _ _)
      (fun h => absurd (Finset.mem_univ j) h),
    Finset.prod_eq_single l (fun i _ h => by rw [if_neg (fun h' => h h'.2)]; exact mk_z0 _ _)
      (fun h => absurd (Finset.mem_univ l) h), if_pos ⟨rfl, rfl⟩, mk_z1]

theorem mk_T_all {n d : ℕ} (x : Fin n → P) (y : Fin d → P)
    (hf : Subgroup.closure (Set.range x ∪ Set.range y) = ⊤) (a b : P) :
    mk_lam (Abelianization.of a) (Abelianization.of b) ∈ mk_T x y := by
  have key : ∀ a : P, (∀ j, mk_lam (Abelianization.of a) (Abelianization.of (y j)) ∈ mk_T x y) →
      ∀ b : P, mk_lam (Abelianization.of a) (Abelianization.of b) ∈ mk_T x y := by
    intro a ha b
    have h : Subgroup.closure (Set.range x ∪ Set.range y) ≤
        (mk_T x y).comap ((mk_lam (Abelianization.of a)).comp Abelianization.of) := by
      rw [Subgroup.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact mk_T_x x y a c
      · exact ha j
    exact h (hf ▸ Subgroup.mem_top b)
  refine key a (fun j => ?_) b
  rw [mk_lam_swap]
  exact inv_mem (key (y j) (mk_T_y x y j) a)

theorem mk_step1 {n d : ℕ} (x : Fin n → P) (y : Fin d → P)
    (hf : Subgroup.closure (Set.range x ∪ Set.range y) = ⊤) (hx : (List.ofFn x).prod ∈ mk_L P 1) :
    ∃ (u : Fin n → P) (A : Fin d → Fin d → ℤ),
      (((List.ofFn fun c => u c * x c * (u c)⁻¹).prod : P) : P ⧸ mk_L P 2) =
      ((∏ i, ∏ k, mk_lam (Abelianization.of (y i)) (Abelianization.of (y k)) ^ A i k :
        Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2) := by
  let R : Subgroup P := ((mk_T x y).map (Subgroup.center _).subtype).comap (QuotientGroup.mk' (mk_L P 2))
  have key : ⁅(⊤ : Subgroup P), ⊤⁆ ≤ R := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap, Subgroup.mem_map]
    exact ⟨_, mk_T_all x y hf a b, by rw [Subgroup.subtype_apply, mk_lam_of]; rfl⟩
  obtain ⟨s, ⟨U, A, rfl⟩, hsz⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 (key hx))
  refine ⟨fun c => (U c)⁻¹, A, ?_⟩
  rw [Subgroup.subtype_apply, QuotientGroup.mk'_apply] at hsz
  rw [mk_conj_prod, ← hsz, ← Subgroup.coe_mul]
  congr 1
  simp only [map_inv, MonoidHom.inv_apply, Finset.prod_inv_distrib]
  exact inv_mul_cancel_left _ _

end
end AbsoluteGrothendieck.CurveSurfaceGroup
