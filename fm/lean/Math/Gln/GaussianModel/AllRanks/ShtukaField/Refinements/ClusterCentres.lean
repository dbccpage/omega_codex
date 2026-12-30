import Gln.GaussianModel.AllRanks.AmbientModel.Clusters.Main
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeDivisor

open GaussianFoundations Maass RankTwoForms.Planes Finset Grand
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Q' : Width τ} [Q.Linear] [Q'.Linear] {q : ℕ}
  {E : Type} [Field E] [NumberField E] {𝔭 : FPrime E} (φ : E →+* Qbar) {b : Fin q → E}

namespace Grand.Clusters
variable (power : ∃ n, q = (𝔭.p : ℕ) ^ n) (int : ∀ j, b j ∈ 𝔭.ring)
include power int

omit [NumberField E] in
theorem norm_centre_sub (j l : Fin q) : ‖𝔭.hom ((j : ℕ) + q * b j - ((l : ℕ) + q * b l))‖ = ‖𝔭.hom ((j : ℕ) - (l : ℕ))‖ := by
  obtain rfl | ne := eq_or_ne j l
  · simp
  obtain ⟨k, e⟩ := power
  have : ‖𝔭.hom (q * (b j - b l))‖ < ‖𝔭.hom ((j : ℕ) - (l : ℕ))‖ := by
    rw [map_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (𝔭.mem_ring.1 (sub_mem (int j) (int l)))).trans_lt (not_le.1 fun h => ne ?_)
    have := Int.eq_zero_of_abs_lt_dvd ((Padic.norm_int_le_pow_iff_dvd (p := 𝔭.p) ((j : ℕ) - (l : ℕ)) k).1 (le_trans (by simp) (h.trans (by simp [e]))))
      (by rw [← Nat.cast_pow, ← e, abs_lt]; omega)
    omega
  rw [← max_eq_right this.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, ← map_add]; ring_nf

theorem centre_injective : Function.Injective fun j : Fin q => (j : ℕ) + q * b j := fun j l e => by
  have := norm_centre_sub power int j l
  rw [sub_eq_zero.2 e, map_zero, norm_zero, eq_comm] at this; simpa [sub_eq_zero, Fin.val_inj] using this

theorem centres_near {V : L.Div} {r : ℝ} (z : 0 ≤ V) (d : V ≤ r • 𝔭.div W φ) : Centres (W.Integral V) (fun j : Fin q => φ ((j : ℕ) + q * b j)) (q / (𝔭.p : ℕ)) := by
  have := FPrime.fact_infty z d
  have old := centres_fin power.choose_spec z (FPrime.le_rat d)
  have unit {x y : E} (e : ‖𝔭.hom x‖ = ‖𝔭.hom y‖) : Powers (W.Integral V) (φ x / φ y) :=
    map_div₀ φ x y ▸ FPrime.powers z d (𝔭.mem_ring.2 (by rw [map_div₀, norm_div, e]; exact div_self_le_one _))
  have key {x y x' y' : E} (e : ‖𝔭.hom x'‖ = ‖𝔭.hom x‖) (f : ‖𝔭.hom y'‖ = ‖𝔭.hom y‖) (h : Powers (W.Integral V) (φ x / φ y)) : Powers (W.Integral V) (φ x' / φ y') := by
    obtain rfl | x0 := eq_or_ne x 0
    · simp [show x' = 0 by simpa using e]
    obtain rfl | y0 := eq_or_ne y 0
    · simp [show y' = 0 by simpa using f]
    simpa only [div_mul_div_cancel₀ ((map_ne_zero φ).2 x0), div_mul_div_cancel₀ ((map_ne_zero φ).2 y0)] using ((unit e).mul h).mul (unit f.symm)
  have pot (j : Fin q) : ‖𝔭.hom (∏ l ∈ univ.erase j, ((j : ℕ) + q * b j - ((l : ℕ) + q * b l)))‖ = ‖𝔭.hom (∏ l ∈ univ.erase j, ((j : ℕ) - (l : ℕ) : E))‖ := by
    simp only [map_prod, norm_prod, norm_centre_sub power int]
  refine ⟨φ.injective.comp (centre_injective power int), old.ne, fun j l => ?_, fun j l => ?_⟩
  · simpa using key (x := q / (𝔭.p : ℕ)) rfl (norm_centre_sub power int j l) (by simpa using old.apart j l)
  · simpa [potential] using key (pot j) (pot l) (by simpa [potential] using old.even j l)

end Grand.Clusters

theorem RankTwoForms.Planes.Frame.clusters_near (F : Frame W Q) (F' : Frame W Q') (power : ∃ n, q = (𝔭.p : ℕ) ^ n) (near : ∀ j, b j ∈ 𝔭.ring) (pos : 0 < Q.scale)
    (e : Q'.scale = q * Q.scale) :
    ∃ (u : L.Map Unit Unit) (P : Partition L (Fin q)), Function.Bijective u ∧ P.In Neutral ∧ P.In (On F.sitesᶜ) ∧
      ∀ {V θ}, PosDiv V → 0 ≤ θ → V ≤ (θ * Q.scale * Real.log 𝔭.p) • 𝔭.div W φ →
      ∀ {α : Type} (w) (S : Finset α) (j : α → Fin q) (y ψ), (∀ t ∈ S, Powers (W.Integral V) (y t)) →
        let X := u.image (F'.model w S (fun t => φ ((j t : ℕ) + q * b (j t)) + q * y t) fun t => ψ t / q)
        let Y := P.mix fun a => F.model w {t ∈ S | j t = a} y ψ
        ∀ m, distAt V X Y ≤ 2 * θ + 𝔼 a, |∑ t ∈ S with j t = a, max (ψ t) 0 - m| := by
  lift q to ℕ+ using let ⟨n, e⟩ := power; e ▸ pow_pos 𝔭.p.2.pos n
  have p0 : ((𝔭.p : ℕ) : Qbar) ≠ 0 := Nat.cast_ne_zero.2 𝔭.p.2.ne_zero
  obtain ⟨G, d⟩ := Frame.exists_fresh (W := W) (Q := Q.times q) F.finite.countable
  obtain ⟨v, b₁, turn⟩ := F'.ordinary.exists_turn G.ordinary (by simpa) (by rw [e]; positivity)
  obtain ⟨P, neutral, on, rank, into⟩ := Clusters.exists_blocks G
  obtain ⟨u, b₂, le⟩ := Clusters.exists_le F G d (c := fun j => φ ((j : ℕ) + (q : ℕ) * b j)) (δ := (q : ℕ) / (𝔭.p : ℕ))
    (φ.injective.comp (Clusters.centre_injective power near)) (by simp [p0]) p0 into
  refine ⟨u.comp v, P, b₂.comp b₁, neutral, fun a => On.compl (on a) d, fun {V θ} o z l α w S j y ψ int => ?_⟩
  intro X Y m
  have := FPrime.fact_infty o.nonneg l
  have first : exc (red V X) (red V Y) ≤ θ := by
    have := le (w := min w 1 - θ) (Clusters.centres_near φ power near o.nonneg l) (.nat 𝔭.p)
      (by simpa using F.kills_prime 𝔭.p o z (l.trans (𝔭.smul_div_le W φ (by positivity))) .one) z (by simp) S j y ψ int
    simp only [div_mul_cancel₀ _ p0, sub_add_cancel, Acts.model_min_one, Frame.ordinary_toActs] at this turn
    simp only [X, Y]
    grw [← this, Spec.excess_spec_le, Lin.Map.image_comp, Lin.Map.excess_image_le₄, turn _ _ _ _ (by simp), ← G.model_min_one, G.exc_model_le_add_sum (by simp)]
    simpa
  set μ := fun a => ∑ t ∈ S with j t = a, max (ψ t) 0
  have x : rk X = max (𝔼 a, (min w 1 - μ a)) 0 := by
    rw [Lin.Map.rk_image_eq _ _ (b₂.comp b₁).1, F'.rk_model_eq (by simp), expect_sub_distrib, Fintype.expect_const, expect_eq_sum_div_card, sum_fiberwise, sum_div]
    simp [← max_div_div_right]
  have y : rk Y = 𝔼 a, max (min w 1 - μ a) 0 := by
    rw [P.rk_mix fun _ => on.off (On.compl F.on_model d.symm)]
    simp [rank, F.rk_model_eq, expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, μ]
  suffices rk Y ≤ rk X + 𝔼 a, |μ a - m| by rw [distAt_eq o, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq]; linarith
  rw [x, y]
  rcases le_total (min w 1) m with h | h
  · grw [← le_max_right (𝔼 a, _), zero_add]; exact expect_le_expect fun a _ => max_le (by linarith [neg_le_abs (μ a - m)]) (abs_nonneg _)
  · grw [← le_max_left (𝔼 a, _), ← expect_add_distrib]; exact expect_le_expect fun a _ => max_le (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [le_abs_self (μ a - m)])
