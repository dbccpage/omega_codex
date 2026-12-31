import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PointsToComplexes

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch
open Near (Shallow Inherits)

variable {P : Type} {Y : Space P} {F : Setup Y} {τ C E G u : P → ℝ} {a K : ℝ} {ζ : ℕ → Tests.Poly P} {T : Sheaves P} {M : T.Ob}

structure IsConcaveAtInfinity (F : Fibre Y) (C : P → ℝ) : Prop where
  div : C ∈ Y.Div
  on : ∃ v ∈ Y.Convex, ∀ p, 0 < F.z p → C p = -v p

theorem isConcaveAtInfinity_sub_smul (h : -C ∈ Y.Convex) (c : ℝ) : IsConcaveAtInfinity F.toFibre (C - c • F.z) := by
  obtain ⟨A, a, b, e⟩ := F.unit
  refine ⟨sub_mem (Y.Div.neg_mem_iff.1 (Space.mem_div h)) (Y.Div.smul_mem _ F.dom.div), -C + c • A, add_mem h ((le_total 0 c).elim (Y.Convex.smul_mem · a)
    fun l => by simpa using Y.Convex.smul_mem (neg_nonneg.2 l) b), fun p z => ?_⟩
  have : max (A p) 0 = F.z p := congrFun e p
  dsimp; grind

theorem IsConcaveAtInfinity.inf : IsConcaveAtInfinity F.toFibre C → IsConcaveAtInfinity F.toFibre E → IsConcaveAtInfinity F.toFibre (C ⊓ E)
  | ⟨d, _, c, e⟩, ⟨d', _, c', e'⟩ => ⟨inf_div d d', _, Y.sup_mem c c', fun p z => by simp [e p z, e' p z, min_neg_neg]⟩

theorem IsConcaveAtInfinity.exists_concave (h : IsConcaveAtInfinity F.toFibre C) : ∃ A, -A ∈ Y.Convex ∧ A ⊔ 0 = (F.z ⊓ C) ⊔ 0 := by
  obtain ⟨A, -, b, e⟩ := F.unit
  obtain ⟨v, c, k⟩ := h.on
  refine ⟨-(-A ⊔ v), by simpa only [neg_neg] using Y.sup_mem b c, funext fun p => ?_⟩
  have : max (A p) 0 = F.z p := congrFun e p
  have := k p; dsimp; grind

theorem liesOn_congr (e : C ⊔ 0 = E ⊔ 0) : T.LiesOn C = T.LiesOn E := by rw [← liesOn_sup_zero, e, liesOn_sup_zero]

theorem liesOn_mono (h : T.LiesOn (u ⊓ C) M) (l : C ≤ E) : T.LiesOn (u ⊓ E) M := h.mono fun p _ => min_le_min_left _ (l p)

theorem IsConcaveAtInfinity.abs_le (h : IsConcaveAtInfinity F.toFibre C) (cτ : τ ∈ Y.Convex) (dG : G ∈ Y.Div) (mem : ∀ j, ζ j ∈ F.polys) (pa : 0 < a) (pK : 0 ≤ K)
    (k : ∀ L : ℕ, ∀ᶠ j in atTop, ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < G p ∧ τ p ≤ L * F.z p) → ‖F.cls (F.near F.z U) (ζ j)‖ ≤ a) :
    ∀ᶠ T in F.theories, Shallow T (τ ⊔ 0) K → ∀ {χ t c}, T.IsTest (fun _ => True) 1 χ → T.IsTest (fun _ => True) c t →
      (∀ M, Tendsto (fun j => T.op (ζ j) χ M) (hyperfilter ℕ) (𝓝 (t M))) →
      ∀ M, T.LiesOn (F.z ⊓ C) M → (∀ N, Inherits T M N → T.LiesOn (F.z ⊓ C) N → T.LiesOn G N) → |t M| ≤ 2 * K ^ 2 * a * T.mass M := by
  obtain ⟨A, cA, eA⟩ := h.exists_concave
  have top (L : ℕ) := isConcaveAtInfinity_sub_smul (F := F) (C := -τ) (by simpa) (-L)
  choose B cB eB using fun L => (h.inf (top L)).exists_concave
  filter_upwards [F.rich (eventually_nef cA), F.rich (eventually_nef (Y.sup_mem cA (zero_mem _))),
    F.rich (eventually_countable_forall.2 fun L => (eventually_eff (Y.Div.neg_mem_iff.1 (Space.mem_div (cB L)))).and (eventually_inf dG (top L).div)),
    eventually_countable_forall.2 fun L => eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2
      (normOn_of_based (K := K) (u := Empty.elim) (mem j) nofun (cB L) (inf_div dG (top L).div) (Space.mem_div cτ) le_rfl pa)]
    with T n n' eff norm shallow χ t c test bound lim M on cuts
  refine (shallow (a := 2 * K * a) n n' (liesOn_congr eA ▸ on) bound (by positivity) fun l =>
    ⟨_root_.Unit, inferInstance, fun _ => B (l + 1) ⊔ 0, fun _ => (eff _).1, ?_, ?_, fun _ N on inherits => ?_⟩).trans_eq (by ring)
  · simp only [Fintype.sum_unique, eA, eB]; gcongr; exact inf_le_left
  · simp only [Fintype.sum_unique, eA, eB]
    intro p
    have z := F.nonneg p
    dsimp at z ⊢; push_cast
    obtain le | le := le_total (τ p) (l * F.z p)
    · rw [min_left_comm (F.z p) (C p), min_eq_left (b := _ - _) (by linarith), min_comm, sub_self, mul_zero]; exact le_max_right ..
    exact le_max_of_le_left (le_trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (le_max_right ..)).trans (max_le (min_le_left ..) z)) l.cast_nonneg) le)
  have low {N} (on : T.LiesOn (B (l + 1)) N) := liesOn_congr (T := T) (eB _) ▸ on
  rw [liesOn_sup_zero] at on
  refine le_of_tendsto (lim N).abs (((k (l + 1)).filter_mono Nat.hyperfilter_le_atTop).mono fun j k => ?_)
  exact (norm (l + 1) j (fun U fin on => based_of_norm le_rfl (k U fin (on.mono fun p q => (lt_min_iff.1 q).imp_right fun q => by dsimp at q; linarith))) shallow 1 one_pos nofun test
    ⟨(low on).mono fun _ _ => min_le_left .., on, fun N i on => (eff _).2 N (cuts N (fun _ a b c => i a b (inherits a b c)) (liesOn_mono (low on) inf_le_left))
      ((low on).mono fun _ _ => min_le_of_right_le (min_le_right ..))⟩).trans_eq (by simp only [Fintype.card_empty]; ring)

theorem IsConcaveAtInfinity.isTest (h : IsConcaveAtInfinity F.toFibre C) (d : E ∈ Y.Div) (sum : ∀ p, E p + G p = F.z p) : ∀ᶠ T in F.theories, ∀ t, ∀ a ≥ 0, T.Additive (T.LiesOn (F.z ⊓ C)) t →
    (∀ M, T.LiesOn (F.z ⊓ (C ⊓ E)) M ∨ T.LiesOn (F.z ⊓ (C ⊓ G)) M → |t M| ≤ a * T.mass M) → T.IsTest (T.LiesOn (F.z ⊓ C)) (a * (2 ^ F.C) ^ 2) t := by
  obtain ⟨A, cA, eA⟩ := h.exists_concave
  have := h.div; have := F.dom.div
  filter_upwards [F.rich (eventually_nef cA), F.rich (eventually_nef (Y.sup_mem cA (zero_mem _))), price_eventually_theory_constants_eq F, F.rich (eventually_eff (D := F.z ⊓ (C ⊓ E)) (by divisor)),
    F.rich (eventually_div (u := (F.z ⊓ C) ⊔ 0 - (F.z ⊓ (C ⊓ E)) ⊔ 0) (by divisor))] with T n n' cost eff div t a pa add le
  rw [← liesOn_congr eA] at add ⊢
  refine cost.2 ▸ isTest_of_concave (D := ![(F.z ⊓ (C ⊓ E)) ⊔ 0, (F.z ⊓ C) ⊔ 0 - (F.z ⊓ (C ⊓ E)) ⊔ 0])
    (Fin.forall_fin_two.2 ⟨eff, div, sub_nonneg.2 (by gcongr; exact inf_le_left)⟩) n n' (by simp [eA]) add pa
    (Fin.forall_fin_two.2 ⟨fun N on => le N (.inl (liesOn_sup_zero ▸ on)), fun N on => le N (.inr (on.mono fun p => ?_))⟩)
  have := sum p; dsimp; grind

def IsWellInside (F : Setup Y) (U : Ultrafilter P) (C : P → ℝ) : Prop := ∃ c > 0, ∀ᶠ p in U, c * F.z p ≤ C p

theorem IsWellInside.inf {U} : IsWellInside F U C → IsWellInside F U E → IsWellInside F U (C ⊓ E)
  | ⟨a, pa, h⟩, ⟨b, pb, k⟩ => ⟨min a b, lt_min pa pb, (h.and k).mono fun p l => (min_mul_of_nonneg _ _ (F.nonneg p)).trans_le (min_le_min l.1 l.2)⟩

theorem between_or_between_sub (U) (C) (pos : 0 < a) : IsWellInside F U C ∨ IsWellInside F U (a • F.z - C) := (U.em fun p => a / 2 * F.z p ≤ C p).imp (⟨_, half_pos pos, ·⟩)
  fun h => ⟨_, half_pos pos, h.mono fun p l => by dsimp; linarith⟩

theorem of_long {Z : Y.Convex} {Q : ℕ → Sheaves P → Prop} (h : ∀ N, ∀ᶠ T in (long N (wider F) Z).theories, Q N T) :
    ∀ᶠ T in F.theories, ∀ s > (0 : ℝ), s ≤ 1 → T.Dom s Z.1 → ∃ N : ℕ, 1 / (N + 1) ≤ 2 * s ∧ Q N T := by
  filter_upwards [F.fits, F.rich (eventually_countable_forall.2 fun N => eventually_inf_principal.1 (h N))] with T fits h s ps one dom
  obtain ⟨N, e⟩ := Nat.exists_eq_add_one.2 (Nat.floor_pos.2 ((one_le_div ps).2 one))
  obtain ⟨a, b⟩ := (Nat.floor_eq_iff (by positivity)).1 e
  rw [le_div_iff₀ ps] at a; rw [div_lt_iff₀ ps] at b; push_cast at a b
  refine ⟨N, (div_le_iff₀ (by positivity)).2 (by nlinarith [N.cast_nonneg (α := ℝ)]), h N ⟨fits.1, ?_, fits.3⟩⟩
  convert add_mem fits.2 ((dom.smul (c := N + 1) (abs_of_pos (by positivity)).le).mono a).2 using 1
  module

end FormsAsCovers.Infinity.True.Single
