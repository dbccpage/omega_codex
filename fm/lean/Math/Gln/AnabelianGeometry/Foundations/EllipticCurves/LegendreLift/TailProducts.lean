import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Expansions
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section U2Le
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem norm_laurent_coeff_le_norm (x : K) (j : Fin (r + 1)) (n : ℤ) : ‖L.co x j n‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j n

theorem small_tail_mul_and_leading_coeff (ρ : ℝ) (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (u v : K) (j : Fin (r + 1)) (a b : ℕ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hua : ∀ n : ℤ, n < -(a : ℤ) → ‖L.co u j n‖ ≤ ρ)
    (hvb : ∀ n : ℤ, n < -(b : ℤ) → ‖L.co v j n‖ ≤ ρ) :
    (∀ n : ℤ, n < -((a + b : ℕ) : ℤ) → ‖L.co (u * v) j n‖ ≤ ρ) ∧
    (ρ < 1 → ‖L.co u j (-(a : ℤ))‖ = 1 → ‖L.co v j (-(b : ℤ))‖ = 1 → ‖L.co (u * v) j (-((a + b : ℕ) : ℤ))‖ = 1) := by
  have hU : IsUltrametricDist S := L.ul.1
  have hterm : ∀ n : ℤ, ∀ i : ℤ, (i < -(a : ℤ) ∨ n - i < -(b : ℤ)) → ‖L.co u j i * L.co v j (n - i)‖ ≤ ρ := by
    intro n i h
    rw [norm_mul]
    rcases h with h | h
    · calc ‖L.co u j i‖ * ‖L.co v j (n - i)‖ ≤ ρ * 1 :=
            mul_le_mul (hua i h) ((norm_laurent_coeff_le_norm L v j _).trans hv) (norm_nonneg _) hρ0
        _ = ρ := mul_one ρ
    · calc ‖L.co u j i‖ * ‖L.co v j (n - i)‖ ≤ 1 * ρ :=
            mul_le_mul ((norm_laurent_coeff_le_norm L u j _).trans hu) (hvb _ h) (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
  constructor
  · intro n hn
    rw [← (L.mu u v j n).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hρ0 fun i => hterm n i ?_
    push_cast at hn
    by_contra h
    push Not at h
    omega
  · intro hρ hu1 hv1
    set n : ℤ := -((a + b : ℕ) : ℤ) with hn
    have hs := L.mu u v j n
    set f : ℤ → S := fun i => L.co u j i * L.co v j (n - i) with hf
    have hs' : HasSum (Function.update f (-(a : ℤ)) 0) (L.co (u * v) j n - f (-(a : ℤ))) := by
      have h0 := hs.update (-(a : ℤ)) 0
      rw [zero_sub, neg_add_eq_sub] at h0
      exact h0
    have hrest : ‖L.co (u * v) j n - f (-(a : ℤ))‖ ≤ ρ := by
      rw [← hs'.tsum_eq]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hρ0 fun i => ?_
      by_cases hi : i = -(a : ℤ)
      · subst hi; simp [hρ0]
      · rw [Function.update_of_ne hi]
        refine hterm n i ?_
        rcases lt_or_gt_of_ne hi with h | h
        · exact Or.inl h
        · right; rw [hn]; push_cast; omega
    have hlead : ‖f (-(a : ℤ))‖ = 1 := by
      simp only [hf]
      rw [norm_mul, hu1, show n - -(a : ℤ) = -(b : ℤ) by rw [hn]; push_cast; ring, hv1, one_mul]
    have e : L.co (u * v) j n = f (-(a : ℤ)) + (L.co (u * v) j n - f (-(a : ℤ))) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hlead]; exact (lt_of_le_of_lt hrest hρ).ne'), hlead]
    exact max_eq_left (hrest.trans hρ.le)
end U2Le

section U2Le2
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem exists_pole_order_on_disc (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (lam : S) (hl : ‖lam‖ ≤ 1) (x y : K) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (j : Fin (r + 1)) (hdx : ∀ n, ‖L.co x j n‖ < 1 → ‖L.co x j n‖ ≤ ρ)
    (hdy : ∀ n, ‖L.co y j n‖ < 1 → ‖L.co y j n‖ ≤ ρ)
    (hres : ∀ n, ‖L.co (y * y - x * (x - L.c 1) * (x - L.c lam)) j n‖ ≤ ρ) :
    ∃ e : ℕ, (∀ n : ℤ, n < -(2 * e : ℤ) → ‖L.co x j n‖ < 1) ∧ (∀ n : ℤ, n < -(3 * e : ℤ) → ‖L.co y j n‖ < 1) ∧
      (0 < e → ‖L.co x j (-(2 * e : ℤ))‖ = 1) := by
  have hU : IsUltrametricDist S := L.ul.1
  have hcb := norm_laurent_coeff_le_norm L
  have hsubm : ∀ a b : S, ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
    rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
  have htail : ∀ z : K, (∀ n, ‖L.co z j n‖ < 1 → ‖L.co z j n‖ ≤ ρ) → ∃ d : ℕ, ∀ n : ℤ, n < -(d : ℤ) → ‖L.co z j n‖ ≤ ρ := by
    intro z hz
    have ht := ((L.rg (L.co z)).1 ⟨z, rfl⟩).2 j
    have hev := (Metric.tendsto_nhds.1 ht) 1 one_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atBot.1 hev
    refine ⟨(-N).toNat, fun n hn => hz n ?_⟩
    have := hN n (by omega)
    rwa [dist_zero_right] at this
  obtain ⟨hexx⟩ : Nonempty (∃ d : ℕ, ∀ n : ℤ, n < -(d : ℤ) → ‖L.co x j n‖ ≤ ρ) := ⟨htail x hdx⟩
  obtain ⟨hexy⟩ : Nonempty (∃ d : ℕ, ∀ n : ℤ, n < -(d : ℤ) → ‖L.co y j n‖ ≤ ρ) := ⟨htail y hdy⟩
  set dx := Nat.find hexx with hdxdef
  set dy := Nat.find hexy with hdydef
  have tx : ∀ n : ℤ, n < -(dx : ℤ) → ‖L.co x j n‖ ≤ ρ := Nat.find_spec hexx
  have ty : ∀ n : ℤ, n < -(dy : ℤ) → ‖L.co y j n‖ ≤ ρ := Nat.find_spec hexy
  have lead : ∀ (z : K) (d : ℕ), ‖z‖ ≤ 1 → (∀ n, ‖L.co z j n‖ < 1 → ‖L.co z j n‖ ≤ ρ) →
      (∀ n : ℤ, n < -(d : ℤ) → ‖L.co z j n‖ ≤ ρ) → (∀ d' < d, ¬ ∀ n : ℤ, n < -(d' : ℤ) → ‖L.co z j n‖ ≤ ρ) →
      0 < d → ‖L.co z j (-(d : ℤ))‖ = 1 := by
    intro z d hz hzd hzt hmin hd
    apply le_antisymm ((hcb z j _).trans hz)
    by_contra hlt
    push Not at hlt
    apply hmin (d - 1) (by omega)
    intro n hn
    rcases lt_or_eq_of_le (show n ≤ -(d : ℤ) by omega) with h | h
    · exact hzt n h
    · rw [h]; exact hzd _ hlt
  have lx : 0 < dx → ‖L.co x j (-(dx : ℤ))‖ = 1 :=
    lead x dx hx hdx tx (fun d' hd' => Nat.find_min hexx hd')
  have ly : 0 < dy → ‖L.co y j (-(dy : ℤ))‖ = 1 :=
    lead y dy hy hdy ty (fun d' hd' => Nat.find_min hexy hd')
  have hsh : ∀ s : S, ‖s‖ ≤ 1 → ‖x - L.c s‖ ≤ 1 ∧ (∀ n : ℤ, n < 0 → L.co (x - L.c s) j n = L.co x j n) := by
    intro s hs
    refine ⟨(L.nr _ 1 zero_le_one).2 fun j' i => ?_, fun n hn => ?_⟩
    · rw [map_sub, Pi.sub_apply, Pi.sub_apply, L.cs]
      split_ifs
      · exact (hsubm _ _).trans (max_le ((hcb x j' i).trans hx) hs)
      · rw [sub_zero]; exact (hcb x j' i).trans hx
    · rw [map_sub, Pi.sub_apply, Pi.sub_apply, L.cs, if_neg (by omega), sub_zero]
  obtain ⟨hn1, hc1⟩ := hsh 1 (by simp)
  obtain ⟨hnl, hcl⟩ := hsh lam hl
  have t1 : ∀ n : ℤ, n < -(dx : ℤ) → ‖L.co (x - L.c 1) j n‖ ≤ ρ := fun n hn => by rw [hc1 n (by omega)]; exact tx n hn
  have tl : ∀ n : ℤ, n < -(dx : ℤ) → ‖L.co (x - L.c lam) j n‖ ≤ ρ := fun n hn => by rw [hcl n (by omega)]; exact tx n hn
  have hnorm2 : ‖x * (x - L.c 1)‖ ≤ 1 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg x, norm_nonneg (x - L.c 1)])
  obtain ⟨a1, b1⟩ := small_tail_mul_and_leading_coeff L ρ hρ0 hρ1.le x (x - L.c 1) j dx dx hx hn1 tx t1
  obtain ⟨a2, b2⟩ := small_tail_mul_and_leading_coeff L ρ hρ0 hρ1.le (x * (x - L.c 1)) (x - L.c lam) j (dx + dx) dx hnorm2 hnl a1 tl
  obtain ⟨a3, b3⟩ := small_tail_mul_and_leading_coeff L ρ hρ0 hρ1.le y y j dy dy hy hy ty ty
  have hR : ∀ n, L.co (y * y) j n = L.co (x * (x - L.c 1) * (x - L.c lam)) j n + L.co (y * y - x * (x - L.c 1) * (x - L.c lam)) j n := by
    intro n; rw [map_sub, Pi.sub_apply, Pi.sub_apply]; ring
  have hmx : ∀ n, ‖L.co (y * y) j n‖ ≤ max ‖L.co (x * (x - L.c 1) * (x - L.c lam)) j n‖ ρ := fun n => by
    rw [hR]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl (hres n))
  have hmy : ∀ n, ‖L.co (x * (x - L.c 1) * (x - L.c lam)) j n‖ ≤ max ‖L.co (y * y) j n‖ ρ := fun n => by
    have e : L.co (x * (x - L.c 1) * (x - L.c lam)) j n = L.co (y * y) j n - L.co (y * y - x * (x - L.c 1) * (x - L.c lam)) j n := by
      rw [hR]; ring
    rw [e]; exact (hsubm _ _).trans (max_le_max le_rfl (hres n))
  by_cases hdx0 : dx = 0
  · refine ⟨0, fun n hn => lt_of_le_of_lt (tx n (by omega)) hρ1, fun n hn => ?_, fun h => absurd h (lt_irrefl 0)⟩
    by_cases hdy0 : dy = 0
    · exact lt_of_le_of_lt (ty n (by omega)) hρ1
    · exfalso
      have h1 := b3 hρ1 (ly (by omega)) (ly (by omega))
      have h2 := hmx (-((dy + dy : ℕ) : ℤ))
      rw [h1] at h2
      have h3 : ‖L.co (x * (x - L.c 1) * (x - L.c lam)) j (-((dy + dy : ℕ) : ℤ))‖ ≤ ρ := a2 _ (by push_cast; omega)
      have := h2.trans (max_le h3 le_rfl)
      linarith
  · have hP := b2 hρ1 (b1 hρ1 (lx (by omega)) (by rw [hc1 _ (by omega)]; exact lx (by omega)))
      (by rw [hcl _ (by omega)]; exact lx (by omega))
    have heq : 2 * dy = 3 * dx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h2 := hmy (-((dx + dx + dx : ℕ) : ℤ))
        rw [hP] at h2
        have h3 : ‖L.co (y * y) j (-((dx + dx + dx : ℕ) : ℤ))‖ ≤ ρ := a3 _ (by push_cast; omega)
        have := h2.trans (max_le h3 le_rfl)
        linarith
      · have h1 := b3 hρ1 (ly (by omega)) (ly (by omega))
        have h2 := hmx (-((dy + dy : ℕ) : ℤ))
        rw [h1] at h2
        have h3 : ‖L.co (x * (x - L.c 1) * (x - L.c lam)) j (-((dy + dy : ℕ) : ℤ))‖ ≤ ρ := a2 _ (by push_cast; omega)
        have := h2.trans (max_le h3 le_rfl)
        linarith
    obtain ⟨e, he⟩ : ∃ e, dx = 2 * e := ⟨dx / 2, by omega⟩
    have hdy3 : dy = 3 * e := by omega
    refine ⟨e, fun n hn => lt_of_le_of_lt (tx n (by omega)) hρ1,
      fun n hn => lt_of_le_of_lt (ty n (by omega)) hρ1, fun _ => ?_⟩
    have := lx (by omega)
    rwa [he, Nat.cast_mul, Nat.cast_ofNat] at this
end U2Le2

theorem expansionPoleOrders_of (hM2 : M2) (hAx : AxLemma₄) : ExpansionPoleOrders := by
  intro l f r _ k ρ R Ω κ F _ _ _ _ _ P b a ε E M τ S X i u x y hx hy hσ hu hNc hi'
  obtain ⟨-, -, hnx, hny, hk, hres⟩ :=
    expansionsNearlyOnCurve_of hM2 hAx l f r k ρ R Ω κ F P b a ε E M τ S X i u x y hx hy hσ hu hNc hi'
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hla := (norm_lift_parameter_eq_one E).1.le
  have hres' : ∀ j n, ‖S.C.co (X.ex y * X.ex y - X.ex x * (X.ex x - S.C.c 1) * (X.ex x - S.C.c E.la.1)) j n‖ ≤ ρ := by
    intro j n
    rw [map_one, ← sq]
    exact (norm_laurent_coeff_le_norm S.C.toLr _ j n).trans hres
  choose e he using fun j => exists_pole_order_on_disc S.C.toLr ρ hρ0 hρ1 E.la.1 hla (X.ex x) (X.ex y) hnx hny j
    (fun n h => norm_le_rho_of_norm_lt_one P _ (hk j n).1 h) (fun n h => norm_le_rho_of_norm_lt_one P _ (hk j n).2 h) (hres' j)
  exact ⟨e, he⟩

end PadicSections.G.LocalCurveModels
