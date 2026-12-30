import Gln.GaussianModel.AllRanks.Twisted.EventIsomorphism
import Gln.GaussianModel.AllRanks.Twisted.KernelGluing

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] {S S' R R' A : Set Site} {D V V' : L.Sub Unit} {e s δ : ℝ}

theorem cost_sizeBound_part_mul_mul_le_two_mul {a b : Auto L} (x : Neutral a.1.graph) (y : Neutral b.1.graph) (v : Neutral V) (p : Auto L) :
    cost (part (a * p * b) V) ≤ 2 * cost (part p (b • V)) := by
  grw [cost_sizeBound_part_mul_le, cost_sizeBound_part_mul_le, cost_sizeBound_part_le a, cost_sizeBound_part_le b, cost_sizeBound_smul_le_part p, cost_sizeBound_eq_zero_of_neutral x, cost_sizeBound_eq_zero_of_neutral y, cost_sizeBound_eq_zero_of_neutral v]; linarith

theorem dist_relation_le (X Y : L.Sub (Unit ⊕ Unit)) : dist X Y ≤ 2 := by simpa [one_add_one_eq_two] using Grand.Height.dist_le_card X Y

variable [Tame L]

theorem exists_up' {k : SubField L} (r : k.Rich) (c : Cancel S ⊥ V) (m : c.In k.toClass) (cR : R.Countable) (d : Disjoint R c.new) :
    ∃ (u : Auto L) (Q : L.Sub Unit) (A : Set Site), k u.1.graph ∧ k Q ∧ A.Countable ∧ On Aᶜ Q ∧ u • Q = V ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On R X → On A (c.down X) ∧ u • (c.down X ⊓ Q.pow ι) = X ⊓ V.pow ι := by
  obtain ⟨T, cT, oT⟩ := exists_sites c.ψ.graph
  obtain ⟨T', s, cT', oT'⟩ := exists_sites_in (c.off_new c.on_top)
  have cA := (cR.union cT).union c.countable
  obtain ⟨u, Q, a, b, -, o, f⟩ := exists_up c r m (cR.union cT') (by sites) (On.inr oT') cA
  exact ⟨u, Q, _, a, b, cA, o, by simpa using f (X := (⊤ : L.Sub Unit)) (Class.top _), fun x =>
    ⟨Cancel.In.down ⟨by sites, On.inr c.on_Q⟩ (Class.bot _) (by sites), f (On.inl x)⟩⟩

theorem exists_rescale {k : SubField L} (r : k.Rich) (c : Cancel S ⊥ V) (c' : Cancel S' ⊥ V') (m : c.In k.toClass) (m' : c'.In k.toClass) (p : Auto L)
    (cR : R.Countable) (cR' : R'.Countable) (d : Disjoint R c.new) (d' : Disjoint R' c'.new) :
    ∃ τ : Auto L, (k ≤ constants L → rk V * cost τ.1.graph ≤ 6 * cost (part p V) + 6 * dist (p • V) V') ∧
      ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, On R X → On R' Y →
        rk V * exc (τ • c.down X) (c'.down Y) ≤ exc (p • (X ⊓ V.pow ι)) (Y ⊓ V'.pow ι) + Nat.card ι * dist (p • V) V' := by
  obtain ⟨u, Q, A, a, b, cA, o, e, f⟩ := exists_up' r c m cR d
  obtain ⟨u', Q', A', a', -, cA', o', e', f'⟩ := exists_up' r c' m' cR' d'
  obtain ⟨τ, s, t⟩ := exists_events (u'⁻¹ * p * u) (fun z => by simpa [← e, z] using c.pos) cA cA' o o'
  have x : dist ((u'⁻¹ * p * u) • Q) Q' = dist (p • V) V' := by rw [mul_smul, mul_smul, e, Auto.dist_inv_smul, e', dist_comm]
  have y : rk Q = rk V := by rw [← e, Auto.rk_smul]
  simp only [x, y] at s t
  refine ⟨τ, fun l => by linarith [e ▸ cost_sizeBound_part_mul_mul_le_two_mul (Auto.inv_mem (l a')) (l a) (l b) p], fun x y => (t (f x).1 (f' y).1).trans (add_le_add ?_ le_rfl)⟩
  rw [mul_smul, mul_smul, (f x).2, ← Auto.excess_smul₂ u', smul_inv_smul, ← (f' y).2]
  exact excess_mono₃ le_rfl (Auto.smul_mono _ inf_le_left)

theorem Tied.exists_auto (h : Tied D V V' e) (c : Cancel S ⊥ V) (c' : Cancel S' ⊥ V') (m : c.In Neutral) (m' : c'.In Neutral) (nD : Neutral D)
    (nV : Neutral V) (nV' : Neutral V') (cR : R.Countable) (l : S ∪ S' ⊆ R) (d : Disjoint R (c.new ∪ c'.new)) (o : On R D) (cA : A.Countable)
    (dA : Disjoint A (R ∪ c.new ∪ c'.new)) : ∃ π : Auto L, On Aᶜ π.1.graph ∧ cost π.1.graph ≤ 18 * e ∧
      (∀ X, On (R \ S) X → dist (π • X) (induced c' V D X) ≤ 6 * e) ∧ ∀ Y, On (R \ S') Y → dist (π • induced c V' D Y) Y ≤ 5 * e := by
  have z : 0 < rk V := by simpa [rk_bot] using c.pos
  obtain ⟨p, -, -, x⟩ := exists_extends (R := congruenceRel D V V') rich_top trivial Set.countable_empty (by simp)
  rw [relation_inl_eq, relation_inr_eq, h.left, h.right, rk_bot] at x
  have ds : dist (p • V) V' ≤ 2 * e * rk V := by
    rw [dist_eq_two_mul_excess, Auto.rk_smul]; linarith [exc_smul_le_add_exc_congruence (K := D) p (le_refl V) (le_refl V'), h.exc_le, h.rk_eq]
  obtain ⟨τ, s, t⟩ := exists_rescale Tame.rich c c' m m' p cR cR (by sites) (by sites)
  obtain ⟨T, cT, oT⟩ := exists_sites τ.1.graph
  obtain ⟨g, f, dj⟩ := exists_perm_disjoint ((cR.union c.countable).union c'.countable) cT cA dA
  have fix {X : L.Sub Unit} : On (R ∪ c.new ∪ c'.new) X → perm g X = X := fun ⟨_, l, _, k⟩ => k g fun s m => f s (l m)
  have key {X Y : L.Sub Unit} {a} (oX : On R X) (oY : On R Y) (k : exc (X ⊓ V) (Y ⊓ V' ⊔ D) ≤ a * rk V) : exc (Auto.copy g τ • c.down X) (c'.down Y) ≤ a + 2 * e := by
    rw [← fix (X := c.down X) (by sites), ← fix (X := c'.down Y) (by sites), copy_smul, Emb.excess_hom_eq]
    have t := t oX oY; simp only [pow_unit, Nat.card_unique, Nat.cast_one] at t
    exact le_of_mul_le_mul_left (by linarith [exc_smul_le_add_exc_congruence (K := D) p (inf_le_right : X ⊓ V ≤ V) (inf_le_right : Y ⊓ V' ≤ V')]) z
  have := c.on_top; have := c'.on_top
  refine ⟨Auto.copy g τ, by rw [Auto.graph_copy]; exact On.compl (On.image oT g) dj, le_of_mul_le_mul_left ?_ z, fun X oX => ?_, fun Y oY => ?_⟩
  · have r := rk_map_le .fst (congruenceRel D V V'); rw [map_fst_congruence] at r
    rw [cost_sizeBound_graph_copy]
    linarith [s le_rfl, cost_sizeBound_part_le_add_exc p (show congruenceRel D V V' ≤ V.comap .fst from inf_le_left.trans inf_le_left), cost_sizeBound_eq_zero_of_neutral (congruenceRel_mem nD nV nV'),
      excess_eq_rank_sub_rank_inf₂ V (V' ⊔ D), h.exc_le]
  · have k := key (X := X) (Y := V ⊓ X ⊔ D) (a := e) (by sites) (by sites) (by rw [inf_comm X]; exact h.excess_le_mul_rk inf_le_left)
    rw [c.down_off (by sites), ← induced] at k
    rw [dist_eq_two_mul_excess, Auto.rk_smul]; linarith [(h.rk_induced (X := X) c' (by sites) (by sites)).2]
  · have k := key (X := V' ⊓ Y ⊔ D) (Y := Y) (a := 0) (by sites) (by sites) (by rw [excess_eq_zero₂.2 (by order), zero_mul])
    rw [c'.down_off (by sites), ← induced] at k
    rw [dist_eq_two_mul_excess, Auto.rk_smul]; linarith [(h.symm.rk_induced (X := Y) c (by sites) (by sites)).1]

theorem Presents.exists_conj {X Y : L.Sub (Unit ⊕ Unit)} {a : Auto L} (h : Presents (constants L) δ X a) (c : Cancel S ⊥ V) (m : c.In Neutral)
    (o : On c.newᶜ Y) (x : X ≤ V'.pow _) (y : Y ≤ V.pow _) {n : Auto L} (d : dist (n • X) Y ≤ δ * rk V) (r : rk V ≤ rk Y + δ * rk V)
    (l : cost (part n V') ≤ s * rk V) : ∃ τ : Auto L, cost τ.1.graph ≤ 200 * (s + δ) ∧ dist (τ • a.1.graph) (c.down Y) ≤ 200 * δ := by
  have z : 0 < rk V := by simpa [rk_bot] using c.pos
  have δ₀ := nonneg_of_mul_nonneg_left (dist_nonneg.trans d) z
  have s₀ := nonneg_of_mul_nonneg_left ((cost_complexity_nonneg _).trans l) z
  obtain big | small := le_total (1 / 8) δ
  · exact ⟨1, by rw [cost_sizeBound_eq_zero_of_neutral (Auto.one_mem _)]; positivity, (dist_relation_le ..).trans (by linarith)⟩
  obtain ⟨b, Q, nb, nQ, nz, i, e⟩ := h
  obtain ⟨T, T', cT, -, dj, oT, oQ⟩ := i.exists_countable
  obtain ⟨R, sR, cR, oR⟩ := exists_sites_in o
  obtain ⟨u, Q', A, nu, -, cA, oA, eu, f⟩ := exists_up' Tame.rich c m cR (by sites)
  obtain ⟨τ, co, t⟩ := exists_events (u⁻¹ * n * b⁻¹) nz cT cA (On.compl oQ dj) oA
  have near : dist ((u⁻¹ * n * b⁻¹) • (a.1.graph ⊓ Q.pow _)) (c.down Y ⊓ Q'.pow _) ≤ δ * rk Q + δ * rk V := by
    rw [mul_assoc, mul_smul, Auto.dist_inv_smul, (f oR).2, inf_eq_left.2 y, dist_comm]
    grw [Auto.dist_mul_smul _ _ _ X, Auto.dist_inv_smul, e, d]
  have src : (a.1.graph ⊓ Q.pow _).map .fst = Q := by rw [map_inf_pow i]; simp
  have proj (p : Auto L) {Z N} (l : Z ≤ Lin.Sub.pow _ N) : exc (p • Q) N ≤ dist (p • (a.1.graph ⊓ Q.pow _)) Z := by
    conv_lhs => rw [← src, Auto.smul_map]
    grw [← show Z.map .fst ≤ N from map_le_iff.2 (l.trans (pow_eq_prod N ▸ inf_le_left)), excess_map_le₃, excess_le_dist₂]
  have e₁ := (proj _ inf_le_right).trans near
  have e₂ := proj b⁻¹ x; rw [Auto.dist_inv_smul] at e₂
  have rY : rk (c.down Y ⊓ Q'.pow _) = rk Y := by rw [← Auto.rk_smul u, (f oR).2, inf_eq_left.2 y]
  have rQ : rk Q' = rk V := by rw [← eu, Auto.rk_smul]
  have rs := abs_le.1 ((abs_rk_sub_le ..).trans near)
  simp only [Auto.rk_smul, rk_inf_pow i, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one, rY] at rs
  have half : rk V ≤ 2 * rk Q := by linarith [mul_le_mul_of_nonneg_right small z.le, mul_le_mul_of_nonneg_right small (rk_nonneg Q)]
  have hd := mul_le_mul_of_nonneg_left half δ₀
  have ds : dist ((u⁻¹ * n * b⁻¹) • Q) Q' ≤ 11 * δ * rk Q := by rw [dist_eq_two_mul_excess, Auto.rk_smul]; linarith
  have sub : cost (part n (b⁻¹ • Q)) ≤ cost (part n V') + exc (b⁻¹ • Q) V' := by
    grw [cost_complexity_le_add_dist _ ((b⁻¹ • Q).comap .fst ⊓ part n V'), cost_subadditive_inf _ (part n V'), cost_complexity_comap_le, cost_sizeBound_eq_zero_of_neutral (Auto.smul_mem (Auto.inv_mem nb) nQ), zero_add]
    gcongr; grw [part, part, ← inf_assoc, ← comap_inf, dist_inf_inf, dist_comap_le, dist_self, dist_comm, dist_of_le inf_le_left, excess_eq_rank_sub_rank_inf₂, add_zero]
  have zQ : 0 < rk Q := by linarith
  have := mul_nonneg δ₀ zQ.le
  refine ⟨τ, le_of_mul_le_mul_left ?_ zQ, le_of_mul_le_mul_left ?_ zQ⟩
  · linarith [cost_sizeBound_part_mul_mul_le_two_mul (Auto.inv_mem nu) (Auto.inv_mem nb) nQ n, mul_le_mul_of_nonneg_left half s₀, mul_nonneg s₀ zQ.le]
  · have t := t oT (f oR).1
    simp only [Nat.card_sum, Nat.card_unique, Nat.cast_add, Nat.cast_one] at t
    rw [rk_inf_pow (On.indep_compl (f oR).1 oA), rQ] at rY
    simp only [dist_eq_two_mul_excess _ (c.down Y), Auto.rk_smul, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one]
    have up := rk_le_rk_add_excess ((u⁻¹ * n * b⁻¹) • Q) Q'; rw [Auto.rk_smul] at up
    have two : rk Q ≤ 2 * rk V := by linarith [mul_le_mul_of_nonneg_right small zQ.le]
    have : rk (c.down Y) ≤ 1 + 12 * δ := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left two δ₀]) z
    linarith [(excess_mono₃ le_rfl inf_le_left).trans ((excess_le_dist₂ ..).trans near), mul_le_mul_of_nonneg_left this zQ.le]

end Grand.Twisted
