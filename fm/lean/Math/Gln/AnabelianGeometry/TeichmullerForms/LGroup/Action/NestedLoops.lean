import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Action.DrinfeldEquations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Action
open Function SurfaceGroup

variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R]
  [TotallyDisconnectedSpace R] {f f' : Tripod} {l l' m : Completion (Multiplicative ℤ)}
  {φ φ' : Aut Tripod} {h : ℕ → Q} {F : Type} [FunLike F Q R] [MonoidHomClass F Q R]
  [ContinuousMapClass F Q R]

def path (f : Tripod) (h : ℕ → Q) : ℕ → Q
  | 0 => 1
  | k + 1 => path f h k * (word (h k) (h (k + 1))⁻¹ f)⁻¹

def act (l : Completion (Multiplicative ℤ)) (f : Tripod) (h : ℕ → Q) (k : ℕ) : Q :=
  inn (path f h k) (power (h k) l)

theorem map_path (q : F) (k) : q (path f h k) = path f (fun j => q (h j)) k := by
  induction k <;> simp [path, *]

theorem map_act (q : F) (k) : q (act l f h k) = act l f (fun j => q (h j)) k := by simp [act, map_path]

@[fun_prop] theorem continuous_path (k) : Continuous fun f => path f h k := by
  induction k <;> unfold path <;> fun_prop

theorem commute_path {z : Q} : ∀ {k}, (∀ j ≤ k, Commute z (h j)) → Commute z (path f h k)
  | 0, _ => .one_right z
  | k + 1, H => (commute_path fun j _ => H j (by omega)).mul_right
      (commute_word (H k (by omega)) (H _ le_rfl).inv_right).inv_right

theorem commute_act {z : Q} {k} (H : ∀ j ≤ k, Commute z (h j)) : Commute z (act l f h k) :=
  ((commute_path H).mul_right (commute_power (H k le_rfl))).mul_right (commute_path H).inv_right

@[mk_iff] structure IsNormalised (l : Completion (Multiplicative ℤ)) (f : Tripod) (φ : Aut Tripod) : Prop where
  commutator : f ∈ (commutator Tripod).topologicalClosure
  apply_x : φ (η (c 0)) = power (η (c 0)) l
  apply_y : φ (η (c 1)) = f⁻¹ * power (η (c 1)) l * f

theorem isNormalised (H : IsDrinfeldPair m f φ) : IsNormalised (exponent m) f φ :=
  ⟨H.commutator, by rw [H.apply_x, power_exponent], by rw [H.apply_y, power_exponent]⟩

theorem IsNormalised.mul (H : IsNormalised l f φ) (H' : IsNormalised l' f' φ') :
    IsNormalised (power l l') (f * φ f') (φ * φ') where
  commutator := mul_mem H.commutator <| map_mem_closure (map_continuous φ) H'.commutator fun _ hx =>
    map_derivedSeries_le_derivedSeries φ.hom.1 1 ⟨_, hx, rfl⟩
  apply_x := by simp [H.apply_x, H'.apply_x]
  apply_y := by
    simp only [Aut.mul_apply, H'.apply_y, map_mul, map_inv, map_power, H.apply_y]
    rw [← innerAut_inv_apply f, ← map_power]
    simp only [innerAut_inv_apply, mul_inv_rev, mul_assoc]

theorem word_act (H : IsNormalised l f φ) (k w) : word (act l f h k) (act l f h (k + 1))⁻¹ w =
    inn (path f h k) (word (h k) (h (k + 1))⁻¹ (φ w)) := by
  conv_rhs => rw [← word_self w, map_word φ, map_word (word _ _), innerAut_apply, ← word_conj]
  simp [H.apply_x, H.apply_y, act, path, inv_power, mul_assoc, ↓innerAut_apply]

theorem act_act (H : IsNormalised l f φ) (k) :
    act l' f' (act l f h) k = act (power l l') (f * φ f') h k := by
  have : path (f * φ f') h k = path f' (act l f h) k * path f h k := by
    induction k with
    | zero => simp [path]
    | succ k ih => simp only [path, ih, word_act H, innerAut_apply, map_mul]; group
  simp only [act, this, map_mul, Aut.mul_apply, map_power]

theorem mem_of_act_mem (H : IsNormalised l f φ) {S : Subgroup Q} (hS : IsClosed (S : Set Q))
    (ha : ∀ k, act l f h k ∈ S) (k) : h k ∈ S := by
  have key {k} (hk : path f h k ∈ S) (w) : word (h k) (h (k + 1))⁻¹ w ∈ S := by
    have := word_mem (w := φ⁻¹ w) hS (ha k) (inv_mem (ha (k + 1)))
    rwa [word_act H, Aut.apply_inv_self, innerAut_apply, S.mul_mem_cancel_right (inv_mem hk),
      S.mul_mem_cancel_left hk] at this
  have : path f h k ∈ S := k.rec S.one_mem fun _ ih => mul_mem ih (inv_mem (key ih f))
  simpa using key this (η (c 0))

variable (H : IsDrinfeldPair m f φ)
include H

theorem act_succ {k} {y : Q} (e : h (k + 1) = h k * y) : act (exponent m) f h (k + 1) =
    act (exponent m) f h k *
      inn (path f h k * ((power (h k) m)⁻¹ * word y (h k) f)) (power y (exponent m)) := by
  rw [act, path, inv_word H, e, map_mul, Aut.mul_apply, third_cusp H]
  simp only [act, map_mul, Aut.mul_apply]

theorem two_cusps {s y z : Q} (hy : SemiconjBy s y z) (he : Commute s (y * z))
    (hz : Commute (y * z * s ^ 2) z) :
    SemiconjBy (power s (exponent m)) (inn (word y (y * z)⁻¹ f) (power y (exponent m)))
      ((inn (word y (y * z)⁻¹ f) (power y (exponent m)))⁻¹ * power (y * z) (exponent m)) := by
  have third := third_cusp H (y * z)⁻¹ y
  rw [show (y * z)⁻¹ * y = z⁻¹ by group] at third
  generalize y * z = e at *
  have transport {r u v : Q} (hu : SemiconjBy r u v) (hr : Commute r e) : SemiconjBy r
      (inn (word u e⁻¹ f) (power u (exponent m))) (inn (word v e⁻¹ f) (power v (exponent m))) :=
    have := semiconj_word (w := f) hu hr.inv_right
    (this.mul_right (semiconj_power hu)).mul_right this.inv_right
  rw [show power s (exponent m) = (power e m)⁻¹ * power (e * s ^ 2) m * s by
    rw [mul_power (he.pow_left 2).symm, power_exponent, sq, sq, mul_power (.refl s), inv_mul_cancel_left]]
  refine .mul_left (.mul_left ?_ (power_commute (transport hz (.mul_left (.refl e) (he.pow_left 2)))))
    (transport hy he)
  simp only [inv_power, inv_inv, map_inv, inv_eq_iff_eq_inv] at third
  rw [third, SemiconjBy]
  simp only [innerAut_apply, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
    (power_commute (m := m) (commute_power (.refl e))).inv_left.eq]

structure IsHalfTwist (h : ℕ → Q) (i : ℕ) (s : Q) : Prop where
  commute : ∀ k, k ≠ i + 1 → Commute s (h k)
  semiconj : SemiconjBy s ((h i)⁻¹ * h (i + 1)) ((h (i + 1))⁻¹ * h (i + 2))

theorem IsHalfTwist.act {i} {s S : Q} (hs : IsHalfTwist h i s)
    (head : ∀ k ≤ i + 1, Commute (h (i + 1) * S) (h k)) (tail : ∀ k, i + 1 ≤ k → Commute S (h k)) :
    IsHalfTwist (act (exponent m) f h) i
      (inn (word (h (i + 1) * S) (s ^ 2) f)⁻¹ (power s (exponent m))) := by
  obtain ⟨y, hy⟩ : ∃ y, h (i + 1) = h i * y := ⟨_, (mul_inv_cancel_left ..).symm⟩
  obtain ⟨z, hz⟩ : ∃ z, h (i + 2) = h (i + 1) * z := ⟨_, (mul_inv_cancel_left ..).symm⟩
  have he : h (i + 2) = h i * (y * z) := by rw [hz, hy, mul_assoc]
  have cancel {r u v : Q} (hu : Commute r u) (huv : Commute r (u * v)) : Commute r v := by
    simpa using hu.inv_right.mul_right huv
  have sx := hs.commute i (by omega)
  have st := hs.commute (i + 2) (by omega)
  have se : Commute s (y * z) := cancel sx (he ▸ st)
  have sy : SemiconjBy s y z := by simpa [hz, hy, mul_assoc] using hs.semiconj
  have Ty : Commute (y * z * s ^ 2) y := calc
    _ = y * (z * s) * (s * y) := by simp only [sq, mul_assoc]
    _ = y * (s * y) * (z * s) := by rw [sy.eq]
    _ = y * (s * (y * z)) * s := by group
    _ = _ := by rw [se.eq]; simp only [sq, mul_assoc]
  have Tz := cancel Ty (.mul_left (.refl _) (se.pow_left 2))
  have Sx := head i (by omega)
  have Sy := cancel Sx (v := y) (hy ▸ head _ le_rfl)
  have St := tail (i + 2) (by omega)
  have Sz := cancel (tail _ le_rfl) (hz ▸ St)
  have hS : z * (h (i + 2))⁻¹ * (h (i + 1) * S) = S := by rw [hz]; group
  have P₁ := pentagon H (x := h i) (y := y) ⟨by rw [he]; group, hy ▸ Sx, hy ▸ Sy, Sz, St.inv_right,
    sx.pow_left 2, Ty, Tz, st.inv_right.pow_left 2⟩
  have P₂ := pentagon H ⟨by rw [he]; group, Ty, Tz, st.inv_right.pow_left 2, sx.pow_left 2, Sy,
    by rwa [hS], by rw [hS]; exact St.inv_right, Sx⟩
  rw [← hy] at P₁
  rw [← inv_word H _ (s ^ 2)] at P₂
  have hΦ (k) (hk : k ≤ i) := word_commute (w := f) (head k (by omega)) ((hs.commute k (by omega)).pow_left 2)
  have hΨ (k) (hk : i + 2 ≤ k) := word_commute (w := f) (tail k (by omega)) ((hs.commute k (by omega)).pow_left 2)
  have hL (k) (hk : k ≠ i + 1) := power_commute (m := exponent m) (hs.commute k hk)
  have two := two_cusps H sy se Tz
  generalize word (h (i + 1) * S) (s ^ 2) f = Φ, word S (s ^ 2) f = Ψ at *
  have fix {u v : Q} (huv : Commute u v) (r : Q) : inn (r * u) v = inn r v := by
    rw [map_mul, Aut.mul_apply, innerAut_apply u, huv.mul_inv_cancel]
  have conj {r u v : Q} (hr : Commute r v) (hu : Commute u v) : Commute (inn r⁻¹ u) v :=
    (hr.inv_left.mul_left hu).mul_left hr.inv_left.inv_left
  have ΦF := (commute_path (f := f) hΦ).inv_left
  have LF := (commute_path (f := f) (k := i) fun k _ => hL k (by omega)).symm
  have Lx := (hL i (by omega)).symm
  have hpath : path f h (i + 2) = Φ⁻¹ * path f h i * word (h (i + 2))⁻¹ (h i) f * Ψ := by
    rw [ΦF.eq, ← inv_word H, eq_mul_inv_of_mul_eq P₁]
    simp only [path]
    group
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain hk | hk : k ≤ i ∨ i + 2 ≤ k := by omega
    · exact commute_act fun j _ => conj (hΦ j (by omega)) (hL j (by omega))
    have hΘ (k) (hk : i + 2 ≤ k) := conj (hΨ k hk) (hL k (by omega))
    have (k) (hk : i + 2 ≤ k) :
        inn (path f h k) (inn Ψ⁻¹ (power s (exponent m))) = inn Φ⁻¹ (power s (exponent m)) := by
      induction k, hk using Nat.le_induction with
      | base => rw [← Aut.mul_apply, ← map_mul, hpath, mul_inv_cancel_right,
          fix (word_commute (hL _ (by omega)).symm.inv_left Lx), fix LF]
      | succ k hk ih => rw [path, fix (commute_word (hΘ k hk) (hΘ _ (by omega)).inv_right).symm.inv_left, ih]
    exact this k hk ▸ (commute_power (hΘ k hk)).map _
  let W := Φ⁻¹ * path f h i * ((power (h i) m)⁻¹ * word (y * z) (h i) f)
  have first : Action.act (exponent m) f h (i + 1) =
      Action.act (exponent m) f h i * inn W (inn (word y (y * z)⁻¹ f) (power y (exponent m))) := by
    rw [act_succ H hy, ← fix (commute_power (word_commute (w := f) Ty Sy)), ← Aut.mul_apply, ← map_mul]
    simp only [mul_assoc] at P₂
    simp only [W, mul_assoc, P₂, ΦF.left_comm, (commute_power (hΦ i le_rfl)).inv_inv.left_comm]
  have second : Action.act (exponent m) f h (i + 2) =
      Action.act (exponent m) f h i * inn W (power (y * z) (exponent m)) := by
    rw [Action.act, hpath, fix (commute_power (hΨ _ le_rfl)), map_mul, Aut.mul_apply, he, third_cusp H,
      map_mul (inn _), ← Aut.mul_apply, ← map_mul inn]
    congr 1
    rw [ΦF.eq, fix (commute_power (hΦ i le_rfl)).inv_left, Action.act]
  convert two.map (inn W) using 1
  · rw [fix ((power_commute Lx).inv_left.mul_left (word_commute (commute_power se.symm) Lx)), fix LF]
  · rw [first, inv_mul_cancel_left]
  · rw [first, second, map_mul (inn W), map_inv (inn W)]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Action
