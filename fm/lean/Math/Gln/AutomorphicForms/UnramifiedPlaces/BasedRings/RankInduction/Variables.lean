import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.StableProduct
set_option autoImplicit false
open Filter Multiset
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.A
theorem power_mem_aux {n : ℕ} {c : ℤ} {μ : Z n} : μ ∈ pw n c ↔ ∃ i, μ = Pi.single i c := by simp [pw]
theorem full {n : ℕ} (R : Rg n) {x y : Multiset R.E} (hy : R.Φ y = pw n (-1)) (hx : R.Φ x ≤ pw n 1) (T : ∀ e s, count s (R.m y {e}) ≤ count e (R.m x {s})) :
    R.Φ x = pw n 1 := by
  refine le_antisymm hx (le_iff_count.2 fun τ => ?_)
  by_contra hc
  have := count_pw_le_one 1 one_ne_zero τ
  obtain ⟨j, rfl⟩ := power_mem_aux.1 (count_pos.1 (by omega : 0 < count τ (pw n 1)))
  have fx : ∀ μ ∈ R.Φ x, μ j = 0 := fun μ hμ => by
    obtain ⟨i, rfl⟩ := power_mem_aux.1 (mem_of_le hx hμ)
    refine Pi.single_eq_of_ne (fun h => ?_) _
    have := count_pos.2 hμ
    subst h; omega
  let Q : R.E → ℤ := fun s => if ∀ μ ∈ R.Φ {s}, μ j = 0 then 0 else 1
  have fq (s) : Q s = 0 ↔ ∀ μ ∈ R.Φ {s}, μ j = 0 := by simp [Q]
  have fl (v) (hv : ∀ u ∈ v, Q u = 0) : ∀ u ∈ R.m x v, Q u = 0 := fun u hu => (fq u).2 fun τ hτ => by
    have := (mem_addMonoidHom_multiset_iff R.Φ τ _).2 ⟨u, hu, hτ⟩
    rw [R.Φm] at this
    obtain ⟨μ, hμ, ν, hν, rfl⟩ := mem_convolution.1 this
    obtain ⟨s, hs, hν⟩ := (mem_addMonoidHom_multiset_iff _ _ _).1 hν
    simp [fx μ hμ, (fq s).1 (hv s hs) ν hν]
  let D := (pr Q 0).comp (R.m y)
  have ie : ∀ v, (∀ u ∈ v, Q u = 0) → R.m x (D v) + v ≤ D (R.m x v) := ind (by simp)
    (fun a b ha hb => by simp only [_root_.map_add]; rw [add_add_add_comm]; exact add_le_add ha hb) fun s hs => by
      have q (u) : Q u = 0 ∨ Q u = 0 + 1 := by simp only [Q]; split_ifs <;> simp
      have e : D (R.m x {s}) = pr Q 0 (R.m x (pr Q (0 + 1) (R.m y {s}) + D {s})) :=
        congrArg (pr Q 0) ((R.lc _ _ _).trans (congrArg _ (split fun u _ => q u)))
      rw [e, _root_.map_add, _root_.map_add, levelPart_eq_self (fl (D {s}) fun u hu => (mem_levelPart.1 hu).2), add_comm]
      refine add_le_add (singleton_le.2 (mem_levelPart.2 ⟨?_, hs⟩)) le_rfl
      obtain ⟨μ, hμ⟩ := exists_mem_of_ne_zero (R.ne s)
      obtain ⟨u, hu, hτ⟩ := (mem_addMonoidHom_multiset_iff R.Φ (Pi.single j (-1) + μ) (R.m y {s})).1 (by rw [R.Φm, hy]; exact mem_convolution.2 ⟨_, power_mem_aux.2 ⟨j, rfl⟩, μ, hμ, rfl⟩)
      refine (mem_addMonoidHom_multiset_iff _ _ _).2 ⟨u, mem_levelPart.2 ⟨hu, (q u).resolve_left fun h => ?_⟩, count_pos.1 ((count_pos.2 hu).trans_le (T _ _))⟩
      simpa [(fq s).1 hs μ hμ] using (fq u).1 h _ hτ
  let p := fun k => it (R.m x) k {R.o}
  have h1 (k : ℕ) : (∀ u ∈ p k, Q u = 0) ∧ card (R.Φ (p k)) = card (R.Φ x) ^ k := by
    induction k with
    | zero => exact ⟨fun u hu => by rw [mem_singleton.1 hu, fq, R.Φo]; simp, by simp [p, it, R.Φo]⟩
    | succ k ih => exact ⟨fl _ ih.1, by rw [pow_succ', ← ih.2, ← card_convolution, ← R.Φm]; rfl⟩
  have h2 (k : ℕ) : (k + 1) • p k ≤ D (p (k + 1)) := by
    induction k with
    | zero => exact le_trans (by rw [zero_add, one_nsmul]; exact Multiset.le_add_left _ _) (ie _ (h1 0).1)
    | succ k ih =>
      refine le_trans ?_ (ie _ (h1 (k + 1)).1)
      rw [succ_nsmul]
      exact add_le_add (by have := mono (R.m x) ih; rwa [_root_.map_nsmul] at this) le_rfl
  have h3 (k : ℕ) : (k + 1) * card (R.Φ x) ^ k ≤ card (R.Φ y) * card (R.Φ x) * card (R.Φ x) ^ k := by
    have := card_le_card (mono R.Φ ((h2 k).trans levelPart_le))
    rwa [_root_.map_nsmul, card_nsmul, (h1 k).2, R.Φm, card_convolution, (h1 _).2, pow_succ', ← mul_assoc] at this
  have h4 : 0 < card (R.Φ x) := Nat.pos_of_ne_zero fun h => by simpa [h] using h3 0
  have := Nat.le_of_mul_le_mul_right (h3 (card (R.Φ y) * card (R.Φ x))) (pow_pos h4 _)
  omega
namespace Step
variable {n : ℕ} {L : Lat (n + 1)} (S : Step L)
theorem px {v : Multiset L.E} {j : ℤ} (hv : ∀ u ∈ v, S.H u ≤ j + 1) :
    pr S.H (j + 1) (L.m L.x v) = pr S.H (j + 1) (L.m L.x (pr S.H (j + 1) v)) + pr S.H (j + 1) (L.m L.x (pr S.H j v)) :=
  ext1 (F := (pr S.H (j + 1)).comp (L.m L.x)) (G := ((pr S.H (j + 1)).comp (L.m L.x)).comp (pr S.H (j + 1)) + ((pr S.H (j + 1)).comp (L.m L.x)).comp (pr S.H j)) v fun u hu => by
    have := hv u hu
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, levelPart_singleton]
    split_ifs with p q q
    · omega
    · simp
    · simp
    · rw [levelPart_eq_zero fun t ht => by have := S.lev.m (L.lx S.lev).1 (le_s u) t ht; omega]; simp
variable {x : Multiset S.R.E} (hx : ∀ᶠ k in atTop, L.m L.x {S.σ k S.R.o} = {S.σ (k + 1) S.R.o} + x.map (S.σ k))
include hx
theorem star (s : S.R.E) : ∃ ta : ℤ → Multiset L.E, (∀ j, ∀ u ∈ ta j, S.H u = j) ∧ (∃ C, ∀ j u, count u (ta j) ≤ C) ∧
    (∀ᶠ j in atTop, pr S.H (j + 1) (L.m L.x {S.σ (j + 1) s}) + pr S.H (j + 1) (L.m L.x (ta j)) = ta (j + 1) + (S.R.m x {s}).map (S.σ (j + 1))) ∧
    ∃ A B h, ∀ᶠ j in atTop, card (S.R.Φ (S.π (ta j))) ≤ A * card (S.sig (j + h)) + B := by
  obtain ⟨C, hC⟩ := L.bd (S.σ 0 s)
  set r := S.σ 0 s with hr
  have lv : ∀ᶠ j in atTop, ∀ u ∈ L.m {r} {S.σ (j + -S.H r + 1) S.R.o}, S.H u ≤ j + 1 := by
    filter_upwards [sh (-S.H r) (sh 1 (S.Hσ S.R.o))] with j h u hu
    have := S.lev.m (le_s _) (le_s _) u hu; omega
  refine ⟨fun j => pr S.H j (L.m {r} {S.σ (j + -S.H r + 1) S.R.o}), fun j u hu => (mem_levelPart.1 hu).2, ⟨C, fun j u => (count_le_of_le _ levelPart_le).trans (hC _ _)⟩, ?_,
    card (co (S.H r - 1 + 1) (L.Φ {r})), card (co (S.H r - 1) (L.Φ {r})), -S.H r, ?_⟩
  · filter_upwards [lv, sh (-S.H r) (sh 1 (S.G {r} _ (le_s r) {S.R.o})), sh (-S.H r) (sh 1 (S.G {r} _ (le_s r) x)), sh (-S.H r) (sh 1 hx)] with j h0 h1 h2 h3
    rw [show j + -S.H r + 1 + S.H r = j + 1 by ring, pr_singleton_self, S.πσ] at h1 h2
    rw [S.R.mo, map_singleton, map_singleton] at h1
    rw [← h1, ← S.px h0, L.lc, h3, _root_.map_add, _root_.map_add, h2, S.R.cm, add_right_comm j 1]
  · filter_upwards [lv, sh (-S.H r) (sh 1 (S.Φσ S.R.o))] with j h0 ⟨h1, h2⟩
    have e := co_cv' (h := S.H r - 1) (fun μ hμ => by have := (S.lev r).1 μ hμ; omega) h2
    rw [show S.H r - 1 + (j + -S.H r) + 1 = j by ring, ← L.Φm, S.cs h0, h1, S.R.Φo, cv0] at e
    have := congrArg card e
    rw [card_add, card_add, card_convolution] at this
    exact le_of_add_le_right this.le
theorem t1 (e s : S.R.E) : S.nn s e ≤ count e (S.R.m x {s}) := by
  by_contra hc
  obtain ⟨ta, -, ⟨C, hC⟩, h, -⟩ := S.star hx s
  have h : ∀ᶠ j in atTop, count (S.σ j e) (ta j) < count (S.σ (j + 1) e) (ta (j + 1)) := by
    filter_upwards [h, sh 1 (S.a1 s e), sh 1 (S.Hσ e), S.a3 e] with j h h1 h2 h3
    have p := congrArg (count (S.σ (j + 1) e)) h
    rw [count_add, count_add, count_levelPart h2, count_map_eq_count' _ _ (S.inj _)] at p
    have q := L.T (S.σ (j + 1) e) (S.σ (j + 1) s)
    have r := count_le_of_le (S.σ (j + 1) e) (mono ((pr S.H (j + 1)).comp (L.m L.x)) (le_count_iff_replicate_le.1 (le_refl (count (S.σ j e) (ta j)))))
    rw [← nsmul_singleton, _root_.map_nsmul, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h3, count_nsmul, count_singleton_self] at r
    omega
  obtain ⟨k, h1, h2⟩ := (h.and (ev_b (fun j => count (S.σ j e) (ta j)) C (h.mono fun _ h => h.le) (.of_forall fun _ => hC _ _))).exists
  omega
theorem s1 (hs : ∀ᶠ k in atTop, S.sig (k + 1) = S.sig k) (s : S.R.E) (h : ∀ f, 1 ≤ S.nn s f → count f (S.R.m x {s}) ≤ S.nn s f) : S.R.MultisetPairCondition x S.w s ∧
    ∀ᶠ k in atTop, L.toRg.MultisetPairCondition L.x L.y (S.σ k s) ∧ L.m L.x {S.σ k s} = {S.σ (k + 1) s} + (S.R.m x {s}).map (S.σ k) := by
  obtain ⟨a, ha⟩ := exists_multiset_count_eq (S.nn s) ((S.R.m x {s}).finite_toSet.subset fun e he => count_pos.1 ((Nat.pos_of_ne_zero he).trans_le (S.t1 hx e s)))
  obtain ⟨ta, l, -, h1, A, B, c, h2⟩ := S.star hx s
  obtain ⟨C, hC⟩ := ev_c (fun k => card (S.sig k)) (hs.mono fun _ h => by rw [h])
  have e (f) : ∀ᶠ j in atTop, S.nn s f + count f (S.π (S.ν s a (j + 1))) + count f (S.π (ta j)) = count f (S.π (ta (j + 1))) + count f (S.R.m x {s}) := by
    filter_upwards [h1, sh 1 (S.a2 s a fun e => (ha e).le)] with j h1 h3
    have p := congrArg S.π h1
    have q := S.πm L.x (ta j) 1 j (L.lx S.lev).1 (l j)
    rw [add_comm 1 j, S.πx, S.R.cm, S.R.mo] at q
    rw [h3.2, _root_.map_add, _root_.map_add, _root_.map_add, S.su, S.su, q] at p
    simpa only [count_add, ha] using congrArg (count f) p
  have k := S.key s a ha (ev_mem a fun f hf => by
    have p := h f (by rw [← ha]; exact count_pos.2 hf)
    have q := ev_b (fun j => count f (S.π (ta j))) (A * C + B) ((e f).mono fun _ h => by omega) (by
      filter_upwards [h2, sh c hC] with j h2 h3
      exact (count_le_card _ _).trans ((card_le_h S.R.Φ S.R.ne _).trans (h3.1 ▸ h2)))
    filter_upwards [sh (-1) ((e f).and q)] with j ⟨h1, h2⟩
    rw [neg_add_cancel_right] at h1 h2
    exact count_eq_zero.1 (by omega))
  have sy : S.R.MultisetPairCondition x S.w s := fun f => by
    have t := S.t1 hx f s
    have p : ∀ᶠ j in atTop, S.nn s f + count f (S.π (ta j)) = count f (S.π (ta (j + 1))) + count f (S.R.m x {s}) := by
      filter_upwards [e f, sh 1 k] with j h1 h2
      simpa [h2.2.2] using h1
    obtain ⟨c, hc⟩ := ev_c (fun j => count f (S.π (ta j))) (p.mono fun _ h => by omega)
    obtain ⟨j, h1, h2⟩ := (p.and hc).exists
    show S.nn s f = _
    omega
  have : a = S.R.m x {s} := Multiset.ext.2 fun f => (ha f).trans (sy f)
  exact ⟨sy, k.mono fun j h => ⟨h.1, this ▸ h.2.1⟩⟩
end Step
end UnramifiedPlaces.BasedRingRigidity.A
