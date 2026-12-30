import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.CosetResidue
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ
variable {F G : (d → L.X) → C} {h e : ℕ}

variable (p) in
def dig (h : ℕ) (a : κ) : 𝕠 := WittVector.teichmuller p a * (p : 𝕠) ^ h

variable (L n) in
def yy (h : ℕ) (x : L.X) : C := Y B f n (-(h + 1 : ℕ)) (L.c x)

theorem c_digit_smul (a : κ) : L.c (dig p h a • L.ξ) = L.emb a * L.c ((p : 𝕠) ^ h • L.ξ) := by rw [dig, mul_smul, L.c_teich]

theorem yy_digit_smul_eq_mul (a : κ) : yy L n h (dig p h a • L.ξ) = Y B f n (-(h + 1 : ℕ)) (L.emb a) * Y B f n (-1) (L.c L.ξ) := by
  rw [yy, c_digit_smul, map_mul, Y_ppow]; simp

theorem norm_yy_digit_smul {a : κ} (ha : a ≠ 0) : ‖yy L n h (dig p h a • L.ξ)‖ = ϖ L := by simp [yy_digit_smul_eq_mul, norm_Y, norm_emb _ ha, ϖ]

theorem norm_yy_digit_smul_le (a : κ) : ‖yy L n h (dig p h a • L.ξ)‖ ≤ ϖ L := by
  by_cases ha : a = 0
  · simpa [yy_digit_smul_eq_mul, ha] using ϖ_pos.le
  · exact (norm_yy_digit_smul ha).le

theorem Y_add {s t : B.T} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (i) : ‖Y B f n i (s + t) - (Y B f n i s + Y B f n i t)‖ ≤ (p : ℝ)⁻¹ := by
  simp only [Y_apply, map_add]
  refine (B.teich n).add' ?_ ?_ <;> rw [norm_frobeniusIterate] <;> exact Real.rpow_le_one (norm_nonneg _) ‹_› (by positivity)

variable (L n) in
def fac (h : ℕ) (a : κ) (x : L.X) : C := yy L n h x - yy L n h (dig p h a • L.ξ)

theorem fac_approx (a a' : κ) (v : L.X) : ‖fac L n h a' (v + dig p h a • L.ξ) - (yy L n h v + yy L n h (dig p h (a - a') • L.ξ))‖ ≤
    max (p : ℝ)⁻¹ (‖yy L n h v‖ * ϖ L) := by
  have one (x : L.X) : ‖L.c x‖ ≤ 1 := by simpa using (L.norm_lt x).le
  have e1 := Y_add (f := f) (n := n) (one (dig p h (a - a') • L.ξ)) (one (dig p h a' • L.ξ)) (-(h + 1 : ℕ))
  rw [show L.c (dig p h (a - a') • L.ξ) + L.c (dig p h a' • L.ξ) = L.c (dig p h a • L.ξ) by simp [c_digit_smul, sub_mul]] at e1
  have k := norm_yy_digit_smul_le (L := L) (n := n) (h := h) a
  unfold fac yy at *
  generalize dig p h a • L.ξ = η at *
  generalize (-(h + 1 : ℕ) : ℤ) = l at *
  have e2 := Y_add (f := f) (n := n) (one v) (one η) l
  have e3 := Y_add (f := f) (n := n) (norm_sub_le_of_le_ultrametric₂ (one (v + η)) (norm_add_le_of_le_ultrametric₄ (one v) (one η))) (norm_add_le_of_le_ultrametric₄ (one v) (one η)) l
  rw [sub_add_cancel] at e3
  have e4 : ‖Y B f n l (L.c (v + η) - (L.c v + L.c η))‖ ≤ ‖Y B f n l (L.c v)‖ * ϖ L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k (norm_nonneg _))
    rw [← norm_mul, ← map_mul, norm_Y, norm_Y, ← sub_sub]; gcongr
    simpa using (L.honda v η).trans (pow_le_of_le_one (by positivity) (by simpa using nmul (one v) (one η)) (pow_ne_zero _ hp.1.ne_zero))
  refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le_of_le_ultrametric₄ (le_max_of_le_left (norm_add_le_of_le_ultrametric₄ (norm_add_le_of_le_ultrametric₄ e1 e2) e3)) (le_max_of_le_right e4))
  ring

theorem p_lt_ϖ : (p : ℝ)⁻¹ < ϖ L := by
  rw [ϖ_p L]; exact (ϖ_lt_iff.2 (by linarith [four_le L])).trans_eq (Real.rpow_one _)

theorem injective_yy_digit_smul : Function.Injective fun a : κ => yy L n h (dig p h a • L.ξ) := fun a a' (e : yy .. = yy ..) => by
  by_contra k
  have := fac_approx (L := L) (n := n) (h := h) a a' 0
  simp [fac, e, show yy L n h 0 = 0 by simp [yy, L.c_zero], norm_yy_digit_smul (sub_ne_zero.2 k)] at this
  exact p_lt_ϖ.not_ge this

variable (L) in
abbrev circ (e : ℕ) : Set L.X := {v | ‖v‖ = ‖L.rad e‖}

variable (L n) in
theorem exists_norm_yy_eq_on_circle (he : e = h ∨ e = h + 1) :
    ∃ t, (p : ℝ)⁻¹ < t ∧ (e = h → ϖ L < t) ∧ (e = h + 1 → t < ϖ L) ∧ ∀ v ∈ circ L e, ‖yy L n h v‖ = t := by
  have hq := four_le L
  have p0 := pR0 (p := p)
  suffices ∃ s : ℝ, s < (p : ℝ) ^ f - 1 ∧ (e = h → s < 1) ∧ (e = h + 1 → 1 < s) ∧
      (p : ℝ) ^ f / p * ((p : ℝ) ^ f) ^ e * (((p : ℝ) ^ f) ^ (h + 1))⁻¹ = s by
    obtain ⟨s, a, b, c, k⟩ := this
    refine ⟨ϖ L ^ s, by rwa [ϖ_p L, ϖ_lt_iff], fun e => by simpa using ϖ_lt_iff.2 (b e), fun e => by simpa using ϖ_lt_iff.2 (c e),
      fun v (hv : _ = _) => ?_⟩
    rw [yy, norm_Y, L.norm_c, hv, ϖ_rad, ← Real.rpow_mul ϖ_pos.le, zpow_neg, zpow_natCast, k]
  rcases he with rfl | rfl
  · have := inv_lt_one_of_one_lt₀ (pR (p := p))
    exact ⟨(p : ℝ)⁻¹, by linarith, fun _ => this, by simp, by field_simp; ring⟩
  · have : (2 : ℝ) ≤ p := mod_cast hp.1.two_le
    exact ⟨(p : ℝ) ^ f / p, by rw [div_lt_iff₀ p0]; nlinarith, by simp, fun _ => one_lt_prime_pow_div_prime L, by field_simp⟩

theorem fac_big {a a' : κ} (he : e = h ∨ e = h + 1 ∧ a = a') :
    Close (circ L e) (fun v => fac L n h a' (v + dig p h a • L.ξ)) (yy L n h) := by
  obtain ⟨t, pt, k, -, N⟩ := exists_norm_yy_eq_on_circle L n (he.imp_right And.left)
  have t0 := (inv_pos.2 pR0).trans pt
  have : ‖yy L n h (dig p h (a - a') • L.ξ)‖ < t := he.elim (fun e => (norm_yy_digit_smul_le _).trans_lt (k e)) fun e => by simpa [e.2, yy_digit_smul_eq_mul]
  exact .of_le (max_lt (max_lt pt (mul_lt_of_lt_one_right t0 (ϖ_lt (L := L)))) this) t0
    (fun v hv => norm_sub_le_trans_ultrametric₂ (le_max_of_le_left (N v hv ▸ fac_approx a a' v)) (by simp)) N

theorem fac_small {a a' : κ} (ha : a ≠ a') :
    Close (circ L (h + 1)) (fun v => fac L n h a' (v + dig p h a • L.ξ)) fun _ => yy L n h (dig p h (a - a') • L.ξ) := by
  obtain ⟨t, pt, -, k, N⟩ := exists_norm_yy_eq_on_circle L n (h := h) (.inr rfl)
  exact .of_le (k rfl) ϖ_pos (fun v hv => norm_sub_le_trans_ultrametric₂ ((fac_approx a a' v).trans (max_le pt.le
    ((mul_le_of_le_one_right (norm_nonneg _) ϖ_lt.le).trans_eq (N v hv)))) (by simp [N v hv])) fun _ _ => norm_yy_digit_smul (sub_ne_zero.2 ha)

theorem norm_prod_yy_digit_sub_prime_lt [DecidableEq κ] (a : κ) : ‖∏ a' ∈ Finset.univ.erase a, yy L n h (dig p h (a - a') • L.ξ) - p‖ < ‖(p : C)‖ := by
  have W : ∏ a' ∈ Finset.univ.erase a, (a - a') = -1 := by
    have := congrArg Units.val (FiniteField.prod_univ_units_id_eq_neg_one (K := κ))
    push_cast at this
    rw [← this]
    exact (Finset.prod_bij (fun (u : κˣ) _ => a - u) (by simp) (by simp [Units.ext_iff])
      (fun b hb => ⟨.mk0 (a - b) (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm), by simp⟩) (by simp)).symm
  simp only [yy_digit_smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod, W, Finset.card_erase_of_mem (by simp), Finset.card_univ,
    L.card, map_neg, map_one]
  generalize (-(h + 1 : ℕ) : ℤ) = l
  have := Y_add (f := f) (n := n) (s := (-1 : B.T)) (t := 1) (by simp) (by simp) l
  rw [neg_add_cancel, map_zero, map_one] at this
  rw [show ∀ u z : C, u * z - p = u * (z + p) + p * (0 - (u + 1)) by intros; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by simpa [norm_Y] using Y_ξ) ?_)
  rw [norm_mul]
  exact mul_lt_of_lt_one_right (by simp [B.norm_prime_eq_inv₈, hp.1.pos]) (this.trans_lt (inv_lt_one_of_one_lt₀ pR))

theorem Lo_close (he : e = h ∨ e = h + 1) (a : κ) :
    Close (circ L e) (fun v => Lo L n n (v + dig p h a • L.ξ)) fun v => (p : C) ^ h * ∏ a', fac L n h a' (v + dig p h a • L.ξ) := by
  classical
  have p0 : (p : C) ≠ 0 := norm_pos_iff.1 (by simp [B.norm_prime_eq_inv₈, hp.1.pos])
  simp only [map_add, Lo_smul, Lo_ξ, mul_zero, add_zero]
  refine ((ann_rad e).close n).trans (.symm ?_)
  rcases he with rfl | rfl
  · refine (Close.prod .univ fun a' _ => fac_big (n := n) (a := a) (a' := a') (.inl rfl)).congr fun v _ => ?_
    rw [mul_div_mul_left _ _ (pow_ne_zero _ p0), Finset.prod_const, Finset.card_univ, L.card]
    congr 1
    simpa [yy] using (Y_pow (f := f) (n := n) (-(e + 1 : ℕ)) (L.c v) 1).symm
  · refine ((fac_big (n := n) (a := a) (.inr ⟨rfl, rfl⟩)).mul ((Close.prod (.erase .univ a) fun a' k =>
      fac_small (n := n) (Finset.ne_of_mem_erase k).symm).trans (G' := fun _ => (p : C))
      (.of_le (norm_prod_yy_digit_sub_prime_lt (L := L) (n := n) (h := h) a) (norm_pos_iff.2 p0) (fun _ _ => le_rfl) fun _ _ => rfl))).congr fun v _ => ?_
    rw [pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ p0), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), mul_comm (p : C)]; rfl

theorem analytic_factor_coord_add {S : Set d} {U} (hU : L.Dom U) (a i z) : L.IsLaurentAnalyticOn (B.teich n) S U fun x => fac L n h a (x i + z) :=
  (analytic_Y_comp hU (hol_add hU i z) _).sub hU (.const _)

theorem refine_term (H : Holo L n ‖L.rad h‖ G) (a : d → κ) (M : ℕ) (hF : F = fun x => G x / ∏ i, fac L n h (a i) (x i) ^ M) :
    (∀ e, e = h ∨ e = h + 1 → ∀ c : d → κ, IsAnalyticAtCoset L n e (dig p h ∘ c) F) ∧
      ∀ (c : d → κ) α, Res L n h (dig p h ∘ c) F α = ∑ c : d → κ, Res L n (h + 1) (dig p h ∘ c) F α := by
  have D {e} : L.Dom (L.torus (rd L d e)) := rad_rd.dom
  have sm S (c : κ) i (k : c ≠ a i) : L.IsLaurentAnalyticOn (B.teich n) S (L.torus (rd L d (h + 1))) fun x => (fac L n h (a i) (x i + dig p h c • L.ξ))⁻¹ :=
    ((fac_small k).comp (V := L.torus (rd L d (h + 1))) (· i) fun x hx => hx i).analytic_inv_of_close D (analytic_factor_coord_add D ..) (.const _)
  have big {U : Set (d → L.X)} (hU : L.Dom U) {V z} i (k : Close V (fun v => fac L n h (a i) (v + z)) (yy L n h)) (m : ∀ x ∈ U, x i ∈ V) :
      L.IsLaurentAnalyticOn (B.teich n) .univ U fun x => (fac L n h (a i) (x i + z))⁻¹ :=
    (k.comp (V := U) (· i) m).analytic_inv_of_close hU (analytic_factor_coord_add hU ..) (analytic_Y_coord_inv hU (Set.mem_univ i) _)
  have le {e} (k : h ≤ e) x (hx : x ∈ L.torus (rd L d e)) i : ‖x i‖ ≤ ‖L.rad h‖ := (hx i).trans_le (rad_anti k)
  have A e (he : e = h ∨ e = h + 1) (c : d → κ) : IsAnalyticAtCoset L n e (dig p h ∘ c) F := by
    subst hF
    refine analytic_div_prod_pow D (H _ _ D (le (by omega))) (fun i => ?_) _
    by_cases k : e = h ∨ e = h + 1 ∧ c i = a i
    · exact big D i (fac_big k) fun x hx => hx i
    · obtain rfl : e = h + 1 := by tauto
      exact sm _ (c i) i (by tauto)
  refine ⟨A, fun c α => ?_⟩
  have S c := res_small (a := dig p h ∘ c) (fun i => dvd_mul_left _ _) (A h (.inl rfl) c)
  rw [S c, ← S a, Fintype.sum_eq_single a]
  · rw [Res, Res, principalPart_indep_radius (S := .univ) rad_rd (rad_rd (L := L) (h := h + 1))]
    subst hF
    exact analytic_div_prod_pow (D.union D) (H _ _ (D.union D) fun x hx => hx.elim (le le_rfl x) (le h.le_succ x))
      (fun i => big (D.union D) i ((fac_big (.inl rfl)).union (fac_big (.inr ⟨rfl, rfl⟩))) fun x hx => Or.imp (· i) (· i) hx) _
  · intro c hc
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    subst hF
    refine res_hol (i := j) (analytic_div_prod_pow D (H _ _ D (le h.le_succ)) (fun i => ?_) _) α
    by_cases k : c i = a i
    · exact ((fac_big (.inr ⟨rfl, k⟩)).comp (V := L.torus (rd L d (h + 1))) (· i) fun x hx => hx i).analytic_inv_of_close D (analytic_factor_coord_add D ..)
        (analytic_Y_coord_inv D (by rintro rfl; exact hj k) _)
    · exact sm _ (c i) i k

theorem partial_fractions {w : κ → C} (hw : Function.Injective w) (M : ℕ) :
    ∃ A : κ → Polynomial C, ∀ y, ∏ a, (y - w a) ≠ 0 → ∑ a, (A a).eval y / (y - w a) ^ M = ((∏ a, (y - w a)) ^ M)⁻¹ := by
  classical
  obtain ⟨A, e⟩ := (exists_sum_eq_one_iff_pairwise_coprime' (R := Polynomial C) (s := fun a => (Polynomial.X - Polynomial.C (w a)) ^ M)).2
    fun a b k => IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C hw k)
  refine ⟨A, fun y hy => eq_inv_of_mul_eq_one_left ?_⟩
  rw [← Polynomial.eval_one (x := y), ← e, Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.prod_pow, Fintype.prod_eq_mul_prod_compl a, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 hy a ha))]
  simp [Polynomial.eval_prod]

theorem refine_zero (H : Holo L n ‖L.rad h‖ G) (k α) :
    Res L n h 0 (frac L n G k) α = ∑ c : d → κ, Res L n (h + 1) (dig p h ∘ c) (frac L n G k) α := by
  obtain ⟨u, hu⟩ : ∃ u : (d → L.X) → C, ∀ x, u x = (∏ i, Lo L n n (x i)) / ∏ i, ((p : C) ^ h * ∏ a, fac L n h a (x i)) := ⟨_, fun _ => rfl⟩
  have cl {e} (he : e = h ∨ e = h + 1) (c : d → κ) i := (Lo_close (n := n) he (c i)).comp (V := L.torus (rd L d e)) (· i) fun x hx => hx i
  have key : ∀ᶠ M : ℕ in atTop, (∀ e, e = h ∨ e = h + 1 → ∀ c : d → κ, IsAnalyticAtCoset L n e (dig p h ∘ c) fun x => u x ^ M * frac L n G k x) ∧
      ∀ c : d → κ, Res L n h (dig p h ∘ c) (fun x => u x ^ M * frac L n G k x) α =
        ∑ c : d → κ, Res L n (h + 1) (dig p h ∘ c) (fun x => u x ^ M * frac L n G k x) α := by
    filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (k i + 1)] with M hM
    obtain ⟨A, hA⟩ := partial_fractions (injective_yy_digit_smul (L := L) (n := n) (h := h)) M
    let N i a (v : L.X) := (((p : C) ^ h) ^ M)⁻¹ * Lo L n n v ^ (M - (k i + 1)) * (A a).eval (yy L n h v)
    obtain ⟨T, hT⟩ : ∃ T : (d → κ) → (d → L.X) → C, ∀ a, T a = fun x => (G x * ∏ i, N i (a i) (x i)) / ∏ i, fac L n h (a i) (x i) ^ M :=
      ⟨_, fun _ => rfl⟩
    have R a := refine_term (G := fun x => G x * ∏ i, N i (a i) (x i)) (fun b U hU le => (H b U hU le).mul hU (IsLaurentAnalyticOn.prod hU _ fun i _ =>
      ((IsLaurentAnalyticOn.const _).mul hU (IsLaurentAnalyticOn.pow hU (by simpa [Phase.LT.cen] using analytic_logarithm_coord hU n i) _)).mul hU (by
        simp only [Polynomial.eval_eq_sum_range]
        exact IsLaurentAnalyticOn.sum _ fun j _ => (IsLaurentAnalyticOn.const _).mul hU ((analytic_Y_comp hU (hol_add hU i _) _).pow hU j)))) a M (hT a)
    have E {e} (he : e = h ∨ e = h + 1) (c : d → κ) x (hx : x ∈ L.torus (rd L d e)) :
        u (x + L.cen (dig p h ∘ c)) ^ M * frac L n G k (x + L.cen (dig p h ∘ c)) = ∑ a, T a (x + L.cen (dig p h ∘ c)) := by
      have l0 i : Lo L n n ((x + L.cen (dig p h ∘ c)) i) ≠ 0 := ((cl he c i).ne hx).1
      have f0 i : ∏ a, fac L n h a ((x + L.cen (dig p h ∘ c)) i) ≠ 0 := right_ne_zero_of_mul ((cl he c i).ne hx).2
      generalize x + L.cen (dig p h ∘ c) = y at *
      simp only [hT, hu, mul_div_assoc, ← Finset.prod_div_distrib, ← Finset.mul_sum]
      rw [← Fintype.prod_sum fun i a => N i a (y i) / fac L n h a (y i) ^ M, frac, mul_div_left_comm, ← Finset.prod_pow,
        ← Finset.prod_div_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      simp only [N, mul_div_assoc, ← Finset.mul_sum, fac]
      rw [hA _ (f0 i), pow_sub₀ _ (l0 i) (hM i), div_pow, mul_pow]; ring
    have S {e} (he : e = h ∨ e = h + 1) (c : d → κ) :
        Res L n e (dig p h ∘ c) (fun x => u x ^ M * frac L n G k x) α = ∑ a, Res L n e (dig p h ∘ c) (T a) α := by
      rw [res_congr (G := fun x => ∑ a, T a x) (E he c)]
      simpa using res_sum .univ 1 (fun a _ => (R a).1 e he c) α
    refine ⟨fun e he c => (IsLaurentAnalyticOn.sum _ fun a _ => (R a).1 e he c).congr (E he c), fun c => ?_⟩
    simp only [S (.inl rfl), S (.inr rfl), (R _).2]
    exact Finset.sum_comm
  replace key := (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt).eventually key
  have T {e} (he : e = h ∨ e = h + 1) (c : d → κ) := res_tendsto (H.anAt_frac_of_holo (h' := e) (by omega) k (dig p h ∘ c)) (u := fun N x => u x ^ p ^ N)
    (key.mono fun N r => r.1 e he c) (t := 1) (fun δ hδ => by
      simp only [hu]; exact (Close.prod .univ fun i _ => cl he c i).pow_p B hδ) α
  simp only [one_mul] at T
  rw [show (0 : d → 𝕠) = dig p h ∘ (0 : d → κ) from funext fun _ => by simp [dig]]
  exact tendsto_nhds_unique_of_eventuallyEq (T (.inl rfl) 0) (tendsto_finsetSum _ fun c _ => T (.inr rfl) c) (key.mono fun N r => r.2 0)

theorem res_refine (H : Holo L n ‖L.rad h‖ G) (k b α) :
    Res L n h b (frac L n G k) α = ∑ c : d → κ, Res L n (h + 1) (dig p h ∘ c + b) (frac L n G k) α := by
  have H' : Holo L n ‖L.rad h‖ fun x => G (x + L.cen b) := fun a => by simpa only [cen_add, add_assoc] using H (a + b)
  have e : (fun x => frac L n G k (x + L.cen b)) = frac L n (fun x => G (x + L.cen b)) k := funext fun x => frac_add ..
  conv_lhs => rw [← zero_add b, res_add (H.anAt_frac_of_holo le_rfl ..), e, funext (refine_zero H' k)]
  simp only [res_add (H.anAt_frac_of_holo (h.le_add_right 1) ..), e]
  simpa using op_sum (admissible_radius_zero (L := L) (-b)) .one .univ 1 (fun (c : d → κ) _ => res_conv (H'.anAt_frac_of_holo h.le_succ k (dig p h ∘ c))) α

end ArtinSoluble.P.LubinTateResidues
