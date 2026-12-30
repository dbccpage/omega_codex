import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.SplittingRelations
noncomputable section
namespace ArtinAllFields.EF.Sh.Meta.MetaplecticSplitting
open Matrix Function
variable {n q : ℕ} {K E : Type} [Field K] [CharZero K] [Group E] {π : E →* GL (Fin (n + 1)) K} {ℓ : Kˣ →* E} {C : Subgroup Kˣ} {𝔪 I : NonUnitalSubring K}
  (h : IsCover q π ℓ C 𝔪) {i j k : Fin (n + 1)} {u v : Fin (n + 1) → K} {S : Finset (Fin (n + 1))} {c c' : Kˣ} {a : K} {e : E}

def Rad (C : Subgroup Kˣ) (I : NonUnitalSubring K) : Prop := ∀ x ∈ I, ∃ c ∈ C, c.val = 1 + x ∧ c⁻¹.val - 1 ∈ I
def IsOneUnitMod (I : NonUnitalSubring K) (c : Kˣ) : Prop := c.val - 1 ∈ I
def Col (I : NonUnitalSubring K) (k : Fin (n + 1)) (v : Fin (n + 1) → K) : Prop := v k = 0 ∧ ∀ i, v i ∈ I

theorem IsOneUnitMod.one : IsOneUnitMod I 1 := by simp [IsOneUnitMod]
theorem IsOneUnitMod.mem (hc : IsOneUnitMod I c) (ha : a ∈ I) : c * a ∈ I := by convert add_mem (mul_mem hc ha) ha using 1; ring
theorem IsOneUnitMod.mul (hc : IsOneUnitMod I c) (hd : IsOneUnitMod I c') : IsOneUnitMod I (c * c') := by rw [IsOneUnitMod, Units.val_mul]; convert add_mem (hc.mem hd) hc using 1; ring
theorem Rad.un (R : Rad C I) (hc : IsOneUnitMod I c) : c ∈ C ∧ IsOneUnitMod I c⁻¹ := by
  obtain ⟨d, a, e, b⟩ := R _ hc
  obtain rfl : d = c := Units.ext (by simpa using e)
  exact ⟨a, b⟩

theorem Col.zero : Col I k 0 := by simp [Col]
theorem Col.add (a : Col I k u) (b : Col I k v) : Col I k (u + v) := ⟨by simp [a.1, b.1], fun i => add_mem (a.2 i) (b.2 i)⟩
theorem Col.single (ne : i ≠ k) (ha : a ∈ I) : Col I k (Pi.single i a) := ⟨by simp [ne], fun j => by rw [Pi.single_apply]; split_ifs <;> simp [ha]⟩
theorem Col.split (hv : Col I k v) (j) : ∃ u, Col I k u ∧ u j = 0 ∧ ∃ a ∈ I, v = u + Pi.single j a :=
  ⟨update v j 0, ⟨by simp [update_apply, hv.1], fun i => by rw [update_apply]; split_ifs <;> simp [hv.2]⟩, by simp, v j, hv.2 j,
    funext fun i => by by_cases e : i = j <;> simp [e]⟩

def H (I : NonUnitalSubring K) (S : Finset (Fin (n + 1))) : Subgroup E :=
  .closure {e | ∃ k ∈ S, (∃ v, Col I k v ∧ Y h k v = e) ∨ ∃ c, IsOneUnitMod I c ∧ T h k c = e}

theorem Y_mem (hv : Col I k v) (hk : k ∈ S := by simp) : Y h k v ∈ H h I S := Subgroup.subset_closure ⟨k, hk, .inl ⟨v, hv, rfl⟩⟩
theorem T_mem (hc : IsOneUnitMod I c) (hk : k ∈ S := by simp) : T h k c ∈ H h I S := Subgroup.subset_closure ⟨k, hk, .inr ⟨c, hc, rfl⟩⟩

theorem H_le {G : Subgroup E} (x : ∀ i j, i ≠ j → ∀ a ∈ I, Y h j (Pi.single i a) ∈ G) (t : ∀ k c, IsOneUnitMod I c → T h k c ∈ G) : H h I S ≤ G := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨k, -, ⟨v, hv, rfl⟩ | ⟨c, hc, rfl⟩⟩
  · rw [← Finset.univ_sum_single v]
    refine (Finset.sum_induction _ (fun v : Fin (n + 1) → K => v k = 0 ∧ Y h k v ∈ G)
      (fun _ _ a b => ⟨by simp [a.1, b.1], Y_add h a.1 b.1 ▸ mul_mem a.2 b.2⟩) (by simp) fun i _ => ?_).2
    by_cases e : i = k
    · simp [e, hv.1]
    · exact ⟨by simp [e], x _ _ e _ (hv.2 i)⟩
  · exact t k c hc

def Near (I : NonUnitalSubring K) (S : Finset (Fin (n + 1))) (γ : GL (Fin (n + 1)) K) : Prop := ∀ i j, (γ.val - 1) i j ∈ I ∧ (j ∉ S → (γ.val - 1) i j = 0)

theorem Near.mul {γ δ} (a : Near I S γ) (b : Near I S δ) : Near I S (γ * δ) := by
  unfold Near at *
  rw [show (γ * δ).val - 1 = (γ.val - 1) * (δ.val - 1) + (γ.val - 1) + (δ.val - 1) by rw [Units.val_mul]; noncomm_ring]
  generalize γ.val - 1 = A, δ.val - 1 = B at *
  simp only [Matrix.add_apply, Matrix.mul_apply]
  exact fun i j => ⟨add_mem (add_mem (sum_mem fun k _ => mul_mem (a i k).1 (b k j).1) (a i j).1) (b i j).1, fun m => by simp [(a _ j).2 m, (b _ j).2 m]⟩

theorem column_liftedColumn_mul_liftedTorus (hv : v k = 0) (i) : (π (Y h k v * T h k c)).val i k = ((1 : Matrix _ _ K) i k + v i) * c := by
  simp [pi_Y h hv, pi_T, cm]

variable (R : Rad C I)
include R

theorem H_ind (P : E → Prop) (one : P 1) (y : ∀ k ∈ S, ∀ v, Col I k v → ∀ e, P e → P (Y h k v * e))
    (t : ∀ k ∈ S, ∀ c, IsOneUnitMod I c → ∀ e, P e → P (T h k c * e)) (m : e ∈ H h I S) : P e := by
  induction m using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left _ g e _ ih =>
    obtain ⟨k, hk, ⟨v, hv, rfl⟩ | ⟨c, hc, rfl⟩⟩ := g
    exacts [y k hk v hv e ih, t k hk c hc e ih]
  | inv_mul_cancel _ g e _ ih =>
    obtain ⟨k, hk, ⟨v, hv, rfl⟩ | ⟨c, hc, rfl⟩⟩ := g
    · rw [← Y_neg h hv.1]; exact y k hk _ (by simpa [Col] using hv) e ih
    · rw [← map_inv]; exact t k hk _ (R.un hc).2 e ih

theorem near (m : e ∈ H h I S) : Near I S (π e) := by
  refine H_ind h R (fun e => Near I S (π e)) (by simp [Near]) ?_ ?_ m <;> intro k hk v hv e ih <;> rw [map_mul] <;> refine .mul (fun i j => ?_) ih
  · by_cases e : j = k <;> simp [pi_Y h hv.1, cm, e, hk, hv.2]
  · obtain rfl | ne := eq_or_ne i j
    · by_cases e : i = k <;> simp [pi_T, e, hk, show v.val - 1 ∈ I from hv]
    · simp [pi_T, ne]

theorem exists_column_eq_torus_conj (j) (hc : IsOneUnitMod I c) (hv : Col I k v) : ∃ u, Col I k u ∧ Y h k u = T h j c * Y h k v * (T h j c)⁻¹ := by
  have t (i) : IsOneUnitMod I ((Pi.mulSingle j c : Fin (n + 1) → Kˣ) i) := by rw [Pi.mulSingle_apply]; split_ifs; exacts [hc, .one]
  rw [← act_pi h, pi_T, act_dg_lifted_column h _ hv.1]
  exact ⟨_, ⟨by simp [hv.1], fun i => ((t i).mul (R.un (t k)).2).mem (hv.2 i)⟩, rfl⟩

theorem decomp (hk : k ∉ S) (m : e ∈ H h I (insert k S)) : ∃ v c p, Col I k v ∧ IsOneUnitMod I c ∧ p ∈ H h I S ∧ e = Y h k v * T h k c * p := by
  let A (e : E) := ∃ v c p, Col I k v ∧ IsOneUnitMod I c ∧ p ∈ H h I S ∧ e = Y h k v * T h k c * p
  have yk (u) (hu : Col I k u) (e) : A e → A (Y h k u * e) := fun ⟨v, c, p, hv, hc, hp, e⟩ =>
    ⟨_, c, p, hu.add hv, hc, hp, by simp [e, Y_add h hu.1 hv.1, mul_assoc]⟩
  have tk (d) (hd : IsOneUnitMod I d) (e) : A e → A (T h k d * e) := fun ⟨v, c, p, hv, hc, hp, e⟩ =>
    let ⟨u, hu, f⟩ := exists_column_eq_torus_conj h R k hd hv; ⟨u, _, p, hu, hd.mul hc, hp, by simp [e, f, mul_assoc]⟩
  have tj (j) (hj : j ∈ S) (d) (hd : IsOneUnitMod I d) (e) : A e → A (T h j d * e) := fun ⟨v, c, p, hv, hc, hp, e⟩ =>
    let ⟨u, hu, f⟩ := exists_column_eq_torus_conj h R j hd hv; ⟨u, c, _, hu, hc, mul_mem (T_mem h hd hj) hp, by
      simp [e, f, mul_assoc, (T_comm h j (R.un hd).1 (pi_T h k c)).symm.left_comm]⟩
  refine H_ind h R A ⟨0, 1, 1, .zero, .one, one_mem _, by simp⟩ ((Finset.forall_mem_insert ..).2 ⟨yk, fun j hj => ?_⟩) ((Finset.forall_mem_insert ..).2 ⟨tk, tj⟩) m
  have yj (u) (hu : Col I j u) (z : u k = 0) (e) : A e → A (Y h j u * e) := fun ⟨v, c, p, hv, hc, hp, e⟩ =>
    let ⟨w, hw, f⟩ := exists_column_eq_torus_conj h R k (R.un hc).2 hu
    ⟨v + v j • u, c, _, hv.add ⟨by simp [z], fun i => mul_mem (hv.2 j) (hu.2 i)⟩, hc, mul_mem (Y_mem h hw hj) hp, by
      simp [e, f, ← mul_assoc, column_lift_mul_column_lift h hu.1 z hv.1]⟩
  have ne : k ≠ j := fun e => hk (e ▸ hj)
  rintro u hu _ ⟨v', c, p, hv', hc, hp, rfl⟩
  obtain ⟨v, hv, z, b, hb, rfl⟩ := hv'.split j
  obtain ⟨w, hw, z', a, ha, e⟩ := Col.split (I := I) (k := j) (v := u - u k • v) ⟨by simp [z, hu.1], fun i => sub_mem (hu.2 i) (mul_mem (hu.2 k) (hv.2 i))⟩ k
  obtain ⟨r, rC, er, ri⟩ := R _ (mul_mem ha hb)
  obtain ⟨x, hx, f⟩ := exists_column_eq_torus_conj h R k (R.un hc).2 (Col.single ne (IsOneUnitMod.mem ri ha))
  convert yk v hv _ (yj w hw z' _ (yk _ (.single ne.symm (IsOneUnitMod.mem ri hb)) _ (tk _ (R.un ri).2 _ (tj j hj _ ri _
    ⟨0, c, _, .zero, hc, mul_mem (Y_mem h hx hj) hp, rfl⟩)))) using 1
  rw [Y_add h hv.1 (by simp [ne])]
  simp only [← mul_assoc]
  rw [YY' h hu.1 z hv.1, e, Y_add h hw.1 (by simp [ne]), mul_assoc (Y h k v), mul_assoc (Y h j w), opp h ne rC er, f]
  simp [mul_assoc]

theorem eq_one (m : e ∈ H h I S) (z : π e = 1) : e = 1 := by
  induction S using Finset.induction generalizing e with
  | empty => simpa [H] using m
  | insert k S hk ih =>
    obtain ⟨v, c, p, hv, hc, hp, rfl⟩ := decomp h R hk m
    have e (i) := (near h R (inv_mem hp) i k).2 hk
    simp only [map_inv, inv_eq_of_mul_eq_one_left ((map_mul ..).symm.trans z), Matrix.sub_apply, column_liftedColumn_mul_liftedTorus h hv.1] at e
    obtain rfl : c = 1 := by simpa [hv.1, sub_eq_zero] using e k
    obtain rfl : v = 0 := funext (by simpa using e)
    exact ih (by simpa) z

theorem onto {γ} (m : Near I S γ) : ∃ e ∈ H h I S, π e = γ := by
  induction S using Finset.induction generalizing γ with
  | empty => exact ⟨1, one_mem _, π.map_one.trans (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => (m i j).2 (by simp))).symm)⟩
  | insert k S hk ih =>
    obtain ⟨e, he, col⟩ : ∃ e ∈ H h I (insert k S), ∀ i, (π e).val i k = γ.val i k := by
      obtain ⟨c, -, e, ci⟩ := R _ (m k k).1
      have hv : Col I k fun i => if i = k then 0 else c⁻¹.val * (γ.val - 1) i k :=
        ⟨by simp, fun i => by beta_reduce; split_ifs; exacts [zero_mem _, IsOneUnitMod.mem ci (m i k).1]⟩
      refine ⟨_, mul_mem (Y_mem h hv) (T_mem h (k := k) (R.un ci).2), fun i => ?_⟩
      rw [column_liftedColumn_mul_liftedTorus h hv.1]
      by_cases z : i = k
      · rw [z]; simp [e]
      · simp [z, inv_mul_eq_div]
    obtain ⟨p, hp, f⟩ := ih (γ := π e⁻¹ * γ) fun i j => (((near h R (inv_mem he)).mul m) i j).imp_right fun z hj => by
      by_cases l : j = k
      · rw [l, map_inv, ← (π e).inv_mul]; simp only [Units.val_mul, Matrix.sub_apply, Matrix.mul_apply, col, sub_self]
      · exact z (by simp [l, hj])
    exact ⟨e * p, mul_mem he (Subgroup.closure_mono (by exact fun _ ⟨j, a, b⟩ => ⟨j, Finset.mem_insert_of_mem a, b⟩) hp), by simp [f]⟩

omit R

def nb : Filter K where
  sets := {U | ∃ d ∈ 𝔪, d ≠ 0 ∧ ∀ x ∈ 𝔪, d * x ∈ U}
  univ_sets := (h.frac 0).imp (by simp)
  sets_of_superset := fun ⟨d, a, b, c⟩ l => ⟨d, a, b, fun x m => l (c x m)⟩
  inter_sets := fun ⟨d, a, b, c⟩ ⟨d', a', b', c'⟩ => ⟨d * d', mul_mem a a', mul_ne_zero b b', fun x m =>
    ⟨by rw [mul_assoc]; exact c _ (mul_mem a' m), by rw [mul_comm d, mul_assoc]; exact c' _ (mul_mem a m)⟩⟩

theorem eventually_mul_mem_of_eventually_mem (m : ∀ᶠ x in nb h, x ∈ I) (a : K) : ∀ᶠ x in nb h, a * x ∈ I := by
  obtain ⟨d, m, z, l⟩ := m
  obtain ⟨e, m', z', l'⟩ := h.frac a
  exact ⟨d * e, mul_mem m m', mul_ne_zero z z', fun x hx => by
    rw [Set.mem_setOf, show a * (d * e * x) = d * (e * a * x) by ring]; exact l _ (mul_mem l' hx)⟩

def IsOpenRadicalSubring (I : NonUnitalSubring K) : Prop := Rad C I ∧ ∀ᶠ x in nb h, x ∈ I

theorem exists_opn_forall_of_eventually_nb {P : K → Prop} (m : ∀ᶠ x in nb h, P x) : ∃ I, IsOpenRadicalSubring h I ∧ ∀ x ∈ I, P x := by
  obtain ⟨d, m, z, l⟩ := m
  refine ⟨{ 𝔪.toAddSubgroup.map (.mulLeft d) with mul_mem' := ?_ }, ⟨?_, d, m, z, fun x hx => ⟨x, hx, rfl⟩⟩, ?_⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * (d * y), 𝔪.mul_mem hx (𝔪.mul_mem m hy), (mul_assoc ..).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, a, e, b⟩ := h.unit _ (𝔪.mul_mem m hx)
    exact ⟨c, a, e, -(c⁻¹.val * x), 𝔪.neg_mem (IsOneUnitMod.mem b hx), show d * _ = _ by linear_combination c⁻¹.val * e - c.inv_mul⟩
  · rintro _ ⟨x, hx, rfl⟩; exact l x hx

def IsContinuousOnColumnGroups (γ : GL (Fin (n + 1)) K) : Prop := ∀ I, IsOpenRadicalSubring h I → ∃ J, IsOpenRadicalSubring h J ∧ H h J .univ ≤ (H h I .univ).comap (act h γ).toMonoidHom

theorem cts_dg_torus_element (t) : IsContinuousOnColumnGroups h (dg t) := fun I o => by
  obtain ⟨J, oJ, l⟩ := exists_opn_forall_of_eventually_nb h (o.2.and (Filter.eventually_all.2 fun i : Fin (n + 1) × Fin (n + 1) => eventually_mul_mem_of_eventually_mem h o.2 (t i.1 * (t i.2)⁻¹).val))
  refine ⟨J, oJ, H_le h (fun i j ne a ha => ?_) fun k c hc => ?_⟩ <;> change act h _ _ ∈ H h I _
  · rw [act_dg_lifted_column_single h t ne]; exact Y_mem h (.single ne ((l a ha).2 (i, j)))
  · rw [act_dg_lifted_torus h t k (o.1.un (l _ hc).1).1]; exact T_mem h (l _ hc).1

theorem cts_lifted_column_single (ne : i ≠ j) (a : K) : IsContinuousOnColumnGroups h (π (Y h j (Pi.single i a))) := fun I o => by
  obtain ⟨J, oJ, L⟩ := exists_opn_forall_of_eventually_nb h (o.2.and ((eventually_mul_mem_of_eventually_mem h o.2 a).and (eventually_mul_mem_of_eventually_mem h o.2 (-a * a))))
  have z (a) : (Pi.single i a : _ → K) j = 0 := by simp [ne]
  have sub {x y} (m : x - y ∈ I) : Y h j (Pi.single i x) * (Y h j (Pi.single i y))⁻¹ ∈ H h I .univ := by
    rw [← Y_neg h (z y), ← Y_add h (z x) (by simp [ne]), ← sub_eq_add_neg, ← Pi.single_sub]; exact Y_mem h (.single ne m)
  refine ⟨J, oJ, H_le h (fun k l ne' b hb => ?_) fun k c hc => ?_⟩ <;> change act h _ _ ∈ H h I _ <;> rw [act_pi]
  · obtain ⟨m, m1, m2⟩ := L b hb
    have hv := Col.single ne' m
    have m' (x y) : (Pi.single i a : _ → K) x * (Pi.single k b : _ → K) y ∈ I := by simp only [Pi.single_apply]; split_ifs <;> simp [m1]
    obtain e | rfl := ne_or_eq i l
    · rw [column_lift_mul_column_lift h (z a) (by simp [e]) hv.1, mul_inv_cancel_right]
      exact Y_mem h (hv.add ⟨by simp [e], fun x => by simpa [mul_comm] using m' x j⟩)
    obtain e | rfl := ne_or_eq j k
    · rw [YY' h (z a) (by simp [e]) hv.1, sub_eq_neg_add, Y_add h (by simp [e]) (z a), mul_assoc, mul_inv_cancel_right]
      exact mul_mem (Y_mem h hv) (Y_mem h ⟨by simp [e], fun x => neg_mem (m' i x)⟩)
    obtain ⟨r, rC, er, ri⟩ := o.1 _ m1
    rw [opp h ne rC er, mul_assoc]
    refine mul_mem (mul_mem (Y_mem h (.single ne' (IsOneUnitMod.mem ri m))) (mul_mem (T_mem h (o.1.un ri).2) (T_mem h ri))) (sub ?_)
    convert IsOneUnitMod.mem ri m2 using 1
    linear_combination a * r.inv_mul - a * r⁻¹.val * er
  · obtain ⟨m, m1, -⟩ := L _ hc
    have e (x t : E) : x * t * x⁻¹ = x * (act h (π t) x)⁻¹ * t := by rw [act_pi]; group
    rw [e, pi_T, act_dg_lifted_column_single h _ ne]
    refine mul_mem (sub ?_) (T_mem h m)
    obtain rfl | e := eq_or_ne i k
    · convert neg_mem m1 using 1; simp [ne]; ring
    obtain rfl | e' := eq_or_ne j k
    · convert (o.1.un m).2.mem m1 using 1; simp [ne]; field_simp
    · simp [e, e']

theorem cts (γ) : IsContinuousOnColumnGroups h γ := by
  obtain ⟨δ, e, c⟩ := diagonal_transvection_induction_of_det_ne_zero (fun M => ∃ δ : GL (Fin (n + 1)) K, δ.val = M ∧ IsContinuousOnColumnGroups h δ) γ.val γ.det_ne_zero
    (fun D z => ⟨dg fun i => .mk0 (D i) (Finset.prod_ne_zero_iff.1 (det_diagonal.symm.trans_ne z) i (by simp)), rfl, cts_dg_torus_element h _⟩)
    (fun t => ⟨_, pi_x h t.hij t.c, cts_lifted_column_single h t.hij t.c⟩)
    fun _ _ _ _ ⟨a, e, ca⟩ ⟨b, f, cb⟩ => ⟨a * b, by simp [e, f], fun I o =>
      let ⟨J, o, l⟩ := ca I o; let ⟨J', o, l'⟩ := cb J o; ⟨J', o, fun x m => by rw [map_mul]; exact l (l' m)⟩⟩
  exact Units.ext e ▸ c

theorem exists_sec : ∃ s : GL (Fin (n + 1)) K → E, (∀ γ, π (s γ) = γ) ∧ s 1 = 1 ∧ ∀ γ, ∀ e ∈ H h 𝔪 .univ, s (γ * π e) = s γ * e := by
  choose r hr using (QuotientGroup.mk_surjective (s := (H h 𝔪 .univ).map π)).comp h.onto
  choose t m ht using fun γ : GL (Fin (n + 1)) K => Subgroup.mem_map.1 (QuotientGroup.eq.1 (hr γ))
  refine ⟨fun γ => (r (QuotientGroup.mk 1) * t 1)⁻¹ * (r γ * t γ), by simp [ht], inv_mul_cancel _, fun γ e he => ?_⟩
  have a := QuotientGroup.mk_mul_of_mem γ (Subgroup.mem_map_of_mem π he)
  have b := div_eq_one.1 (eq_one h h.unit (div_mem (m (γ * π e)) (mul_mem (m γ) he)) (by simp [ht, a, mul_assoc]))
  simp only [a, b, mul_assoc]

theorem exists_tor (S : Finset (Fin n)) : ∃ τ : (Fin (n + 1) → Kˣ) → E,
    (∀ t, π (τ t) = dg ((∏ i ∈ S, Pi.mulSingle i.castSucc (t i.castSucc)) * Pi.mulSingle (.last n) (t (.last n)))) ∧
    (∀ t t', (∀ i : Fin n, t' i.castSucc ∈ C) → τ (t * t') = τ t * τ t') ∧ (∀ t, (∀ i, IsOneUnitMod 𝔪 (t i)) → τ t ∈ H h 𝔪 .univ) ∧
    ∀ x, τ (Pi.mulSingle (.last n) x) = ℓ x := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨fun t => T h (.last n) (t (.last n)), by simp [pi_T], by simp, fun t m => T_mem h (m _), by simp [T_last]⟩
  | cons i S _ ih =>
    obtain ⟨τ, a, b, c, d⟩ := ih
    refine ⟨fun t => T h i.castSucc (t i.castSucc) * τ t, fun t => by simp only [Finset.prod_cons, map_mul, pi_T, a, mul_assoc], fun t t' m => ?_,
      fun t m => mul_mem (T_mem h (m _)) (c t m), by simp [d]⟩
    simpa [b t t' m] using (T_comm h i.castSucc (m i) (a t)).mul_mul_mul_comm _ _

include h in
theorem main : ∃ s τ, IsSplit π ℓ C 𝔪 s τ := by
  obtain ⟨s, sec, one, mul⟩ := exists_sec h
  obtain ⟨τ, a, b, c, d⟩ := exists_tor h .univ
  have sp {e} (m : e ∈ H h 𝔪 .univ) : s (π e) = e := by simpa [one] using mul 1 e m
  replace a (t) : π (τ t) = dg t := by
    rw [a, ← Fin.prod_univ_castSucc fun i => (Pi.mulSingle i (t i) : _ → Kˣ), Finset.univ_prod_mulSingle]
  refine ⟨s, τ, sec, fun γ δ m => ?_, fun g => ?_, a, b, fun t m => by rw [← a, sp (c t m)], d⟩
  · obtain ⟨e, he, rfl⟩ := onto h (S := .univ) h.unit fun i j => ⟨m i j, by simp⟩
    rw [sp he, mul γ e he]
  · have o : IsOpenRadicalSubring h 𝔪 := ⟨h.unit, (h.frac 0).imp fun d m => ⟨m.1, m.2.1, fun _ => 𝔪.mul_mem m.1⟩⟩
    obtain ⟨I, oI, l⟩ := cts h (π g) 𝔪 o
    obtain ⟨J, ⟨R, d, -, z, hd⟩, le⟩ := exists_opn_forall_of_eventually_nb h (o.2.and oI.2)
    refine ⟨d⁻¹, fun δ m => ?_⟩
    obtain ⟨e, he, rfl⟩ := onto h (S := .univ) R (γ := δ) fun i j => ⟨by simpa [z] using hd _ (m i j), by simp⟩
    have mono {I} (le : J ≤ I) : e ∈ H h I .univ := H_le h (fun _ _ ne _ m => Y_mem h (.single ne (le m))) (fun _ _ m => T_mem h (le m)) he
    rw [sp (mono fun x m => (le x m).1), ← pi_act h, ← act_pi h]
    exact (sp (l (mono fun x m => (le x m).2))).symm

end ArtinAllFields.EF.Sh.Meta.MetaplecticSplitting
