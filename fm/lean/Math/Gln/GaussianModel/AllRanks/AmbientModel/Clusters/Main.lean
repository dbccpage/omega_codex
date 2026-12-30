import Gln.GaussianModel.AllRanks.AmbientModel.Clusters.Blocks
import Gln.GaussianModel.AllRanks.AmbientModel.FrameIndependence

noncomputable section
open GaussianFoundations Maass RankTwoForms.Planes Finset
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Q' : Width τ} [Q.Linear] [Q'.Linear] {T : Set Site} {q : ℕ}

namespace Grand.Clusters
open Polynomial
variable {k : ℕ+} (F : Frame W Q) (F' : Frame W (Q.times k)) (d : Disjoint F.sites F'.sites) {c : Fin k → Qbar} {δ ε : Qbar}
include d

theorem exists_jets (inj : c.Injective) (n : δ ≠ 0) (z : ε ≠ 0) : ∃ u : L.Map Unit Unit, Function.Bijective u ∧
    ∀ {w Ω t x}, 0 ≤ w → IsMonic Adm (Q.times k) Ω t → x ∈ F'.multiples Unit w Ω →
      LikeJets F.toActs (δ * ε) c w Ω fun l => F'.oper Unit Unit (takeBlock Q l) (u x) := by
  obtain ⟨sw, inv, -, h⟩ := F.ordinary.exists_swap F'.ordinary d Q (fun _ => le_rfl) fun _ => Nat.le_mul_of_pos_left _ k.pos
  have whole {T} (o : IsOper Adm T) : (F.oper Unit Unit fun i p => T i (p %ₘ X ^ Q i) %ₘ X ^ Q i) = F.oper Unit Unit T :=
    (F.oper_congr_cut o (.of_forall fun i p l => by simp_all [cut_eq_self, cut_cut_eq])).symm
  have jet (l) : IsOper Adm fun i p => near (δ * ε) (c l) p %ₘ X ^ Q i := (IsOper.cut Q).comp (.affine (by simp) (by simp))
  obtain ⟨u, key⟩ : ∃ u : L.Map Unit Unit, ∀ {T} (l : Fin k) (x), IsOper Adm T → F.oper Unit Unit T (F'.oper Unit Unit (takeBlock Q l) (u x)) =
      sw (F'.oper Unit Unit (fun i p => T i (near (δ * ε) (c l) p %ₘ X ^ Q i) %ₘ X ^ Q i) x) := by
    refine ⟨∑ a : Fin k, F'.oper Unit Unit (insertBlock Q a) * sw * F'.affine Unit (δ * ε) (c a), fun l x o => ?_⟩
    have := DFunLike.congr_fun (h .id o) (F'.affine Unit (δ * ε) (c l) x)
    simp only [Frame.ordinary_toActs] at this
    rw [whole o, whole .id] at this
    simp only [Acts.oper_id, one_mul, Lin.Map.mul_apply, cut_cut_eq, min_self] at this
    exact .trans (by simp [takeBlock_insertBlock]) (this.symm.trans (congrArg sw (F'.oper_affine ((IsOper.cut Q).comp (o.comp (.cut Q))) (.adm _) (.adm _) x)))
  refine ⟨u, ?_, fun {w _ _ _} z o m a T S t s e => ?_⟩
  · suffices Function.Injective u from ⟨this, (u.injective_iff_surjective rfl).1 this⟩
    refine (injective_iff_map_eq_zero u).2 fun x e => ?_
    have zero (l) : F'.oper Unit Unit (fun i p => near (δ * ε) (c l) p %ₘ X ^ Q i) x = 0 :=
      Function.Involutive.injective (f := sw) (DFunLike.congr_fun inv) (by simpa [e, cut_cut_eq] using (key l x .id).symm)
    obtain ⟨U, o, e⟩ := Centres.exists_tail (R := Adm) ⟨inj, n, by simp, by simp⟩ (.adm ε) z (Width.Linear.short (Q := Q)) (.const 0) 0
    simp only [add_zero, pow_zero, one_smul] at e
    refine (F'.bijective_affine (c := c 0) (mul_ne_zero n z) (by simp) (by simp) (by simp)).1 ?_
    rw [Acts.affine, F'.oper_congr_cut (.affine (.adm _) (.adm _)) (.of_forall fun i p l => congrArg (· %ₘ _) (e i p (by simpa using l)).symm)]
    simp [F'.oper_add (jet 0) (.sum fun l _ => (o l).comp (jet l)), F'.oper_sum fun l _ => (o l).comp (jet l), zero,
      ← fun l => F'.oper_oper (κ' := Unit) (o l) (jet l) (fun _ _ => degree_modByMonic_le_left.trans (Acts.degree_affine_le ..)) x]
  have o' (l) (_ : l ∈ univ) := (IsOper.cut Q).comp ((s l).comp (jet l))
  simp only [key _ _ t, key _ _ (s _)]
  rw [← map_sum, ← Lin.Map.sum_apply, ← F'.oper_sum o']
  refine congrArg sw (oper_congr_multiples _ (n := fun i => k * Q.len w i) ((IsOper.cut Q).comp (t.comp (jet a))) (.sum o') o m
    ((Q.ratio_len z).congr fun i => by simp [mul_div_mul_left]) fun i p l v => ?_)
  rw [e i p (by simpa using l) v]; exact map_sum (modByMonicHom _) ..

theorem exists_le (inj : c.Injective) (n : δ ≠ 0) (z : ε ≠ 0) {P : Partition L (Fin k)} (into : ∀ (a : Fin k) x, F'.oper Unit Unit (insertBlock Q a) x ∈ P a) :
    ∃ u : L.Map Unit Unit, Function.Bijective u ∧ ∀ {V θ w} [Fact (W.infty ⊓ V = 0)], Centres (W.Integral V) c δ → Powers (W.Integral V) ε →
      ((F.mod V).Kills fun i => ε ^ Q.len θ i) → 0 ≤ θ → w + θ ≤ 1 → ∀ {α : Type} (S : Finset α) (j : α → Fin k) (y ψ), (∀ t ∈ S, Powers (W.Integral V) (y t)) →
        red V (u.image (F'.model w S (fun t => c (j t) + δ * ε * y t) fun t => ψ t / k)) ≤ red V (P.mix fun a => F.model (w + θ) {t ∈ S | j t = a} y ψ) := by
  obtain ⟨u, b, h⟩ := exists_jets F F' d inj n z
  refine ⟨u, b, fun {V θ w} _ centres p kills pos le α S j y ψ int x m => ?_⟩
  have o := IsMonic.model (R := Adm) (Q := Q.times k) (S := S) (s := fun t => c (j t) + δ * ε * y t) (by simp) fun t => ψ t / k
  rcases le_total w 0 with w0 | w0
  · obtain rfl : x = 0 := by simpa [Acts.model, F'.multiples_eq_bot o (w0.trans o.nonneg)] using m
    exact zero_mem _
  rw [← sum_insertBlock_takeBlock (F'.mod V) x]
  refine sum_mem fun a _ => (F'.reduces_oper (isOper_insertBlock a)).mapsTo (X := F.model (w + θ) {t ∈ S | j t = a} y ψ) (fun v m => P.inf_le_mix _ a
    ⟨by simpa using F'.oper_mem (κ' := Unit) (x := v) (isOper_insertBlock (Q := Q) a) (F'.stable (On.compl F.on_model d.symm)) (by simpa using m), by simpa using into a v⟩) _ ?_
  have int' (t) (m : t ∈ {t ∈ S | j t = a}) := int t (mem_filter.1 m).1
  rw [F.red_model int']
  refine LikeJets.mem _ (y := fun l : Fin k => (F'.mod V).oper Unit Unit (takeBlock Q l) x) (Ω := (Q.times k).equation S (fun t => c (j t) + δ * ε * y t) fun t => ψ t / k)
    (fun a T U t s e => ?_) centres p z kills w0 pos le (.model int' ψ) fun i => ?_
  · have r {T} (t : IsOper (W.Integral V) T) (l : Fin k) := (F.reduces_oper (κ := Unit) (κ' := Unit) t).comp (F'.reduces_oper (κ := Unit) (isOper_take (Q := Q) l))
    refine sub_eq_zero.1 (Lin.Sub.mem_bot.1 ((red V).map_bot.le (((r t a).sub (.sum fun l _ => r (s l) l)).mapsTo (fun _ k => ?_) x m)))
    obtain ⟨v, mem, rfl⟩ := Lin.Map.mem_image.1 k
    exact Lin.Sub.mem_bot.2 (sub_eq_zero.2 (h w0 o mem a T U (t.mono fun _ h => h.1) (fun l => (s l).mono fun _ h => h.1) e))
  rw [Width.equation, Width.equation, map_prod]
  refine (prod_dvd_prod_of_dvd _ _ fun t m => ?_).trans (prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
  simp only [Width.root, map_pow, show (Q.times k).len (ψ t / k) i = Q.len (ψ t) i by simp [Width.len, ← mul_assoc]]
  exact pow_dvd_pow_of_dvd ⟨C (δ * ε), by simp [(mem_filter.1 m).2]; ring⟩ _

end Grand.Clusters

theorem RankTwoForms.Planes.Frame.clusters (F : Frame W Q) (F' : Frame W Q') (p : Nat.Primes) (power : ∃ n, q = (p : ℕ) ^ n) (pos : 0 < Q.scale)
    (e : Q'.scale = q * Q.scale) (c : T.Countable) :
    ∃ (u : L.Map Unit Unit) (P : Partition L (Fin q)), Function.Bijective u ∧ P.In Neutral ∧ P.In (On Tᶜ) ∧ P.In (On F.sitesᶜ) ∧
      (∀ j, rk (P j) = (q : ℝ)⁻¹) ∧ ∀ {V θ}, PosDiv V → 0 ≤ θ → V ≤ (θ * Q.scale * Real.log p) • W.splitting.div p →
      ∀ {α : Type} (w) (S : Finset α) (j : α → Fin q) (y ψ), (∀ t ∈ S, Powers (W.Integral V) (y t)) →
        let X := u.image (F'.model w S (fun t => (j t : ℕ) + q * y t) fun t => ψ t / q)
        let Y := P.mix fun a => F.model w {t ∈ S | j t = a} y ψ
        exc (red V X) (red V Y) ≤ θ ∧ ∀ m, distAt V X Y ≤ 2 * θ + 𝔼 a, |∑ t ∈ S with j t = a, max (ψ t) 0 - m| := by
  obtain ⟨n, power⟩ := power
  lift q to ℕ+ using power ▸ pow_pos p.2.pos n
  have p0 : ((p : ℕ) : Qbar) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
  obtain ⟨G, d⟩ := Frame.exists_fresh (W := W) (Q := Q.times q) (c.union F.finite.countable)
  rw [Set.disjoint_union_left] at d
  obtain ⟨v, b, turn⟩ := F'.ordinary.exists_turn G.ordinary (by simpa) (by rw [e]; positivity)
  obtain ⟨P, neutral, on, rank, into⟩ := Grand.Clusters.exists_blocks G
  obtain ⟨u, b', le⟩ := Grand.Clusters.exists_le F G d.2 (c := fun j => (j : ℕ)) (δ := (q : ℕ) / (p : ℕ)) (Nat.cast_injective.comp Fin.val_injective) (by simp [p0]) p0 into
  refine ⟨u.comp v, P, b'.comp b, neutral, fun a => On.compl (on a) d.1, fun a => On.compl (on a) d.2, rank, fun {V θ} o z l α w S j y ψ int => ?_⟩
  intro X Y
  have := fact_infty o.nonneg l
  have first : exc (red V X) (red V Y) ≤ θ := by
    have := le (w := min w 1 - θ) (Grand.Clusters.centres_fin power o.nonneg l) (.nat p) (by simpa using F.kills_prime p o z l .one) z (by simp) S j y ψ int
    simp only [div_mul_cancel₀ _ p0, sub_add_cancel, Acts.model_min_one, Frame.ordinary_toActs] at this turn
    simp only [X, Y]
    grw [← this, Spec.excess_spec_le, Lin.Map.image_comp, Lin.Map.excess_image_le₄, turn _ _ _ _ (by simp), ← G.model_min_one, G.exc_model_le_add_sum (by simp)]
    simpa
  refine ⟨first, fun m => ?_⟩
  set μ := fun a => ∑ t ∈ S with j t = a, max (ψ t) 0
  have x : rk X = max (𝔼 a, (min w 1 - μ a)) 0 := by
    rw [Lin.Map.rk_image_eq _ _ (b'.comp b).1, F'.rk_model_eq (by simp), expect_sub_distrib, Fintype.expect_const, expect_eq_sum_div_card, sum_fiberwise, sum_div]
    simp [← max_div_div_right]
  have y : rk Y = 𝔼 a, max (min w 1 - μ a) 0 := by
    rw [P.rk_mix fun _ => on.off (On.compl F.on_model d.2.symm)]
    simp [rank, F.rk_model_eq, expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, μ]
  suffices rk Y ≤ rk X + 𝔼 a, |μ a - m| by rw [distAt_eq o, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq]; linarith
  rw [x, y]
  rcases le_total (min w 1) m with h | h
  · grw [← le_max_right (𝔼 a, _), zero_add]; exact expect_le_expect fun a _ => max_le (by linarith [neg_le_abs (μ a - m)]) (abs_nonneg _)
  · grw [← le_max_left (𝔼 a, _), ← expect_add_distrib]; exact expect_le_expect fun a _ => max_le (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [le_abs_self (μ a - m)])
