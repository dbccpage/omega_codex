import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.LocalToGlobal

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

def clampToPadicInt (q : ℚ_[p]) : ℤ_[p] :=
  ⟨if ‖q‖ ≤ 1 then q else 0, by
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact zero_le_one⟩

theorem clampToPadicInt_cont : Continuous (clampToPadicInt p) := by
  have h0 : Continuous (fun q : ℚ_[p] => if ‖q‖ ≤ 1 then q else 0) := by
    apply continuous_if
    · intro a ha
      have : {x : ℚ_[p] | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
      rw [this, (IsUltrametricDist.isClopen_closedBall (0 : ℚ_[p]) one_ne_zero).frontier_eq] at ha
      exact absurd ha (Set.notMem_empty _)
    · exact continuousOn_id
    · exact continuousOn_const
  exact h0.subtype_mk _

theorem clampToPadicInt_val (q : ℚ_[p]) (h : ‖q‖ ≤ 1) : ((clampToPadicInt p q : ℤ_[p]) : ℚ_[p]) = q := by
  show (if ‖q‖ ≤ 1 then q else 0) = q
  rw [if_pos h]

theorem clampToPadicInt_mul (b : ℤ_[p]) (hb : ‖b‖ = 1) (q : ℚ_[p]) :
    clampToPadicInt p ((b : ℚ_[p]) * q) = b * clampToPadicInt p q := by
  have hb' : ‖(b : ℚ_[p])‖ = 1 := hb
  apply Subtype.ext
  show (if ‖(b : ℚ_[p]) * q‖ ≤ 1 then (b : ℚ_[p]) * q else 0) =
    (b : ℚ_[p]) * (if ‖q‖ ≤ 1 then q else 0)
  rw [norm_mul, hb', one_mul]
  split_ifs <;> simp

def lt_T {ι : Type} (lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (a x : Lat p ι) : Lat p (Fin 3) :=
  fun j => clampToPadicInt p (((lam j x : ℤ_[p]) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p]))

theorem lt_T_cont {ι : Type} [Fintype ι] (lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (a : Lat p ι) :
    Continuous (lt_T p lam a) := by
  apply continuous_pi
  intro j
  exact (clampToPadicInt_cont p).comp
    ((continuous_subtype_val.comp (LinearMap.continuous_on_pi (lam j))).div_const _)

theorem lt_div_bd (z w : ℚ_[p]) (k V : ℕ) (hz : ‖z‖ ≤ InvPrimePow₂ p (k + V)) (hw : InvPrimePow₂ p V ≤ ‖w‖) :
    ‖z / w‖ ≤ InvPrimePow₂ p k := by
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (invPrimePow_gt_zero p V) hw
  rw [norm_div, div_le_iff₀ hw0]
  have h1 : InvPrimePow₂ p (k + V) = InvPrimePow₂ p k * InvPrimePow₂ p V := by
    have := invPrimePow_sub_mul p V (k + V) (by omega)
    rw [show k + V - V = k by omega] at this
    exact this.symm
  calc ‖z‖ ≤ InvPrimePow₂ p k * InvPrimePow₂ p V := h1 ▸ hz
    _ ≤ InvPrimePow₂ p k * ‖w‖ := by gcongr

theorem lt_T_near {ι : Type} [Fintype ι] (lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (a : Lat p ι)
    (V n : ℕ) (hV : ∀ j, InvPrimePow₂ p V ≤ ‖lam j a‖) (hVn : V ≤ n) (x : Lat p ι) (hx : x ∈ cell p n a)
    (j : Fin 3) :
    ((lt_T p lam a x j : ℤ_[p]) : ℚ_[p]) = ((lam j x : ℤ_[p]) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p]) ∧
      ‖lt_T p lam a x j - 1‖ ≤ InvPrimePow₂ p (n - V) := by
  have ha0 : ((lam j a : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h
    have : ‖lam j a‖ = 0 := by rw [PadicInt.norm_def, h, norm_zero]
    linarith [hV j, invPrimePow_gt_zero p V]
  have hq : ‖((lam j x : ℤ_[p]) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ InvPrimePow₂ p (n - V) := by
    have : ((lam j x : ℤ_[p]) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p]) - 1 =
        (((lam j x - lam j a : ℤ_[p])) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p]) := by
      rw [PadicInt.coe_sub]; field_simp
    rw [this]
    apply lt_div_bd p _ _ (n - V) V _ (hV j)
    rw [show n - V + V = n by omega, PadicInt.padic_norm_e_of_padicInt]
    exact lt_g_lam_close p (lam j) n a x hx
  have hq1 : ‖((lam j x : ℤ_[p]) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
    have h1 : InvPrimePow₂ p (n - V) ≤ 1 := by
      unfold InvPrimePow₂; exact zpow_le_one_of_nonpos₀ (lt_one_le_p p) (by omega)
    have := IsUltrametricDist.norm_add_le_max
      (((lam j x : ℤ_[p]) : ℚ_[p]) / ((lam j a : ℤ_[p]) : ℚ_[p]) - 1) 1
    rw [sub_add_cancel] at this
    refine le_trans this (max_le (le_trans hq h1) (by simp))
  have hv := clampToPadicInt_val p _ hq1
  refine ⟨hv, ?_⟩
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
  unfold lt_T
  rw [hv]
  exact hq

theorem lt_T_lip {ι : Type} [Fintype ι] (lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (a : Lat p ι)
    (V n : ℕ) (hV : ∀ j, InvPrimePow₂ p V ≤ ‖lam j a‖) (hVn : V ≤ n) (x y : Lat p ι) (hx : x ∈ cell p n a)
    (hy : y ∈ cell p n a) (m : ℕ) (hxy : ∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p (m + V)) (j : Fin 3) :
    ‖lt_T p lam a x j - lt_T p lam a y j‖ ≤ InvPrimePow₂ p m := by
  rw [PadicInt.norm_def, PadicInt.coe_sub, (lt_T_near p lam a V n hV hVn x hx j).1,
    (lt_T_near p lam a V n hV hVn y hy j).1, ← sub_div, ← PadicInt.coe_sub]
  apply lt_div_bd p _ _ m V _ (hV j)
  rw [PadicInt.padic_norm_e_of_padicInt]
  exact lt_g_lam_close p (lam j) (m + V) y x hxy

theorem lt_T_smul {ι : Type} (lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (a : Lat p ι) (c : Fin 3 → ℤ_[p])
    (hc : ∀ j, ‖c j‖ = 1) (A : Lat p ι → Lat p ι) (hA : ∀ j x, lam j (A x) = c j * lam j x)
    (x : Lat p ι) : lt_T p lam a (A x) = fun j => c j * lt_T p lam a x j := by
  funext j
  unfold lt_T
  rw [hA, PadicInt.coe_mul, mul_div_assoc, clampToPadicInt_mul p _ (hc j)]

theorem lt_close_cell {ι : Type} (n : ℕ) (a x y : Lat p ι) (h : ∀ i, ‖y i - x i‖ ≤ InvPrimePow₂ p n) :
    y ∈ cell p n a ↔ x ∈ cell p n a := by
  simp only [cell, Set.mem_ofPred_eq]
  constructor
  · intro hy i
    have : x i - a i = (y i - a i) + (x i - y i) := by ring
    rw [this]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hy i) (by rw [norm_sub_rev]; exact h i))
  · intro hx i
    have : y i - a i = (y i - x i) + (x i - a i) := by ring
    rw [this]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (h i) (hx i))

theorem lt_push_inv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (μ : Dist p X)
    (g : LocallyConstant X ℂ_[p]) (T : C(X, Y)) (A : X → X) (D : Y → Y)
    (hgA : ∀ x, g (A x) = g x) (hTA : ∀ x, T (A x) = D (T x)) (hA : Inv p μ A) :
    Inv p (push p (res p μ g) T) D := by
  intro F G hG
  simp only [base_push_apply, base_res_apply]
  apply hA
  intro x
  show g x * G (T x) = g (A x) * F (T (A x))
  rw [hgA, hTA, hG]

theorem lt_inv_pow {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (h : Inv p μ Φ) (k : ℕ) : Inv p μ ⇑(Φ ^ k) := by
  induction k with
  | zero =>
    intro f g hg
    congr 1
    ext x
    rw [hg]; rfl
  | succ k ih =>
    intro f g hg
    set f1 : LocallyConstant (Lat p ι) ℂ_[p] :=
      LocallyConstant.comap ⟨⇑(Φ ^ k), LinearMap.continuous_on_pi _⟩ f
    have h1 : μ g = μ f1 := h f1 g (fun x => by rw [hg, pow_succ, Module.End.mul_apply]; rfl)
    rw [h1]
    exact ih f f1 (fun x => rfl)

theorem lt_lam_pow {ι : Type} (Φ : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (c : ℤ_[p]) (h : ∀ x, l (Φ x) = c * l x) (k : ℕ) (x : Lat p ι) :
    l ((Φ ^ k) x) = c ^ k * l x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ]; ring

theorem lt_pow_inj (hU1 : U1_Cut p) (x y : ℤ_[p]) (hx : x ∈ U2 p) (hy : y ∈ U2 p) (k : ℕ)
    (hk : k ≠ 0) (hk' : ‖(k : ℤ_[p])‖ ≠ 0) (h : x ^ k = y ^ k) : x = y := by
  have hyu : IsUnit y := PadicInt.isUnit_iff.mpr (lt_norm_U2 p y hy)
  set yi : ℤ_[p] := ((hyu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hyyi : y * yi = 1 := by simp [yi]
  have hyi : ‖yi‖ = 1 := by
    have := congrArg norm hyyi
    rw [norm_mul, lt_norm_U2 p y hy, one_mul, norm_one] at this
    exact this
  set w := x * yi
  have hw1 : w - 1 = (x - y) * yi := by
    have : w - 1 = x * yi - y * yi := by rw [hyyi]
    rw [this]; ring
  have hwU : w ∈ U2 p := by
    simp only [U2, Set.mem_ofPred_eq]
    rw [hw1, norm_mul, hyi, mul_one]
    have : x - y = (x - 1) + (1 - y) := by ring
    rw [this]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx (by rw [norm_sub_rev]; exact hy))
  have hwk : w ^ k = 1 := by
    rw [mul_pow, h, ← mul_pow, hyyi, one_pow]
  have := hU1 w hwU k
  rw [hwk, sub_self, norm_zero] at this
  have hw0 : ‖w - 1‖ = 0 := by
    rcases mul_eq_zero.mp this.symm with h0 | h0
    · exact absurd h0 hk'
    · exact h0
  have hw : w = 1 := sub_eq_zero.mp (norm_eq_zero.mp hw0)
  calc x = x * (yi * y) := by rw [mul_comm yi y, hyyi, mul_one]
    _ = w * y := by ring
    _ = y := by rw [hw, one_mul]

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
