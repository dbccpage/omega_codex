import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.SurfaceRelation.Main

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Submodule Module
open scoped Classical
section
variable {R A S : Type} [CommRing R] [Ring A] [Algebra R A] {J : Submodule R A} {y : S → A} {a b z : S} {c : ℕ} (e : Basis {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} R A) (he : ∀ w, e w = (w.1.map y).prod)
  (h : ∀ k ≠ 0, ∀ x, x ∈ J ^ k ↔ ∀ w, w.1.length < k → e.repr x w = 0) (m : ∀ s, y s ∈ J) (za : z ≠ a) (zb : z ≠ b)
include he h m za zb
theorem cl_ad [Finite S] {k : ℕ} (k0 : k ≠ 0) (l : k + 1 < c) {n u : A} {q : R} (n1 : n ∈ J ^ k) (o : y z * n - n * y z - q • u ∈ J ^ (k + 2)) : ∃ (t : R), ∃ w ∈ J ^ k, n - t • y z ^ k - q • w ∈ J ^ (k + 1) := by
  have r1 : ∀ {w : List S}, ¬ [a, b] <:+: w → ¬ [a, b] <:+: z :: w := fun o i => (List.infix_cons_iff.1 i).elim (fun ⟨_, e⟩ => za (List.head_eq_of_cons_eq e).symm) o
  have r2 : ∀ {w : List S}, ¬ [a, b] <:+: w → ¬ [a, b] <:+: w ++ [z] := fun o i => (List.infix_concat_iff.1 i).elim (fun ⟨_, e⟩ => zb (by simpa using (congrArg List.getLast? e).symm)) o
  have sp := (mem_span_words_iff_repr_eq_zero e he).2 ((h k k0 n).1 n1)
  have g : ∀ (f : List S → List S) (F : End R A) (G : A →ₗ[R] R) v, v.1.length = k + 1 → (∀ w, F (w.map y).prod = ((f w).map y).prod ∧ (f w).length = w.length + 1 ∧ (¬ [a, b] <:+: w → ¬ [a, b] <:+: f w)) →
      (∀ w, G (e w) = if f w.1 = v.1 then 1 else 0) → e.repr (F n) v = G n := fun f F G v v1 p r => LinearMap.eqOn_span' (f := e.coord v ∘ₗ F) (by
    rintro _ ⟨w, ⟨w1, w2⟩, rfl⟩
    change e.repr (F (w.map y).prod) v = G (w.map y).prod
    rw [(p w).1, ← he ⟨w, w2⟩, r]
    rcases w1.eq_or_lt with i | i
    · rw [← he ⟨f w, by rw [(p w).2.1, ← i]; exact l, (p w).2.2 w2.2⟩]; simp [Finsupp.single_apply, Subtype.ext_iff]
    have := (p w).2.1
    rw [(h _ (by omega) _).1 (list_prod_map_mem_pow_length m _) v (by omega), if_neg fun i => by rw [i] at this; omega]) sp
  have st : ∀ (w) (G : A →ₗ[R] R), w.1.length = k → (∀ v, G (e v) = if v.1 ++ [z] = z :: w.1 then 1 else 0) → q ∣ e.repr n w - G n := fun w G w1 r => by
    have := (h _ (by omega) _).1 o ⟨z :: w.1, by simpa [w1] using l, r1 w.2.2⟩ (by simp [w1])
    rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, show e.repr (y z * n) _ = _ from g (z :: ·) (.mulLeft R (y z)) (e.coord w) _ (by simp [w1]) (fun w => ⟨rfl, rfl, r1⟩) fun v => by simp [Finsupp.single_apply, Subtype.ext_iff],
      show e.repr (n * y z) _ = _ from g (· ++ [z]) (.mulRight R (y z)) G _ (by simp [w1]) (fun w => ⟨by simp, by simp, r2⟩) r, map_smul] at this
    exact ⟨_, sub_eq_zero.1 this⟩
  have dv : ∀ (j : ℕ) (u : List S) s w, s ≠ z → w.1 = u ++ [s] ++ List.replicate j z → w.1.length = k → q ∣ e.repr n w := fun j => by
    induction j with
    | zero => exact fun u s w i w0 w1 => by simpa using st w 0 w1 fun v => (if_neg fun r => i (by rw [w0, List.replicate_zero, List.append_nil, ← List.cons_append] at r; exact (List.singleton_inj.1 (List.append_inj_right' r rfl)).symm)).symm
    | succ j ih =>
      intro u s w i w0 w1
      rw [List.replicate_succ', ← List.append_assoc] at w0
      have w2 : (z :: (u ++ [s] ++ List.replicate j z)).length = k := by simpa [w0, add_assoc] using w1
      let w' : {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} := ⟨_, by omega, r1 fun r => w.2.2 (w0 ▸ r.trans (List.prefix_append _ _).isInfix)⟩
      simpa using dvd_add (st w (e.coord w') w1 fun v => by rw [w0, ← List.cons_append]; simp only [List.append_left_inj]; simp [Finsupp.single_apply, Subtype.ext_iff, w']) (ih (z :: u) s w' i rfl w2)
  have sh : ∀ w : List S, w = List.replicate w.length z ∨ ∃ j u s, s ≠ z ∧ w = u ++ [s] ++ List.replicate j z := fun w => by
    induction w using List.reverseRecOn with
    | nil => exact .inl rfl
    | append_singleton w s i =>
      obtain rfl | r := eq_or_ne s z
      · exact i.imp (fun r => by rw [List.length_append, List.length_singleton, List.replicate_succ', ← r]) fun ⟨j, u, t, r, i⟩ => ⟨j + 1, u, t, r, by rw [List.replicate_succ', ← List.append_assoc, ← i]⟩
      exact .inr ⟨0, w, s, r, by simp⟩
  let w0 : {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} := ⟨List.replicate k z, by simp; omega, fun r => za (List.eq_of_mem_replicate (r.subset (by simp))).symm⟩
  have : Finite {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} := (List.finite_length_lt _ c).subset fun _ o => o.1
  have : ∀ w, ∃ d, (w.1.length < k → d = 0) ∧ (w.1.length < k + 1 → e.repr (n - e.repr n w0 • e w0) w = q * d) := fun w => by
    obtain rfl | r := eq_or_ne w w0
    · exact ⟨0, by simp⟩
    rcases lt_trichotomy w.1.length k with i | i | i
    · exact ⟨0, fun _ => rfl, fun _ => by simp [r, (h k k0 n).1 n1 w i]⟩
    · obtain ⟨j, u, s, p1, p2⟩ := (sh w.1).resolve_left fun o => r (Subtype.ext (o.trans (by rw [i])))
      exact (dv j u s w p1 p2 i).imp fun d o => ⟨by omega, fun _ => by simpa [r] using o⟩
    exact ⟨0, fun _ => rfl, by omega⟩
  choose d d1 d2 using this
  have ed : ∀ w, e.repr (e.equivFun.symm d) w = d w := congrFun (e.equivFun.apply_symm_apply d)
  refine ⟨e.repr n w0, e.equivFun.symm d, (h k k0 _).2 fun w o => (ed w).trans (d1 w o), (h _ k.succ_ne_zero _).2 fun w o => ?_⟩
  rw [show y z ^ k = e w0 by simp [he, w0], map_sub, Finsupp.sub_apply, d2 w o, map_smul, Finsupp.smul_apply, ed, smul_eq_mul, sub_self]
theorem cl_core [IsDomain R] [Finite S] (j1 : J * J ≤ J) (j2 : 1 ⊔ J = ⊤) {Y n : A} {q : R} (q0 : q ≠ 0) (hY : Y ∈ J) (n1 : n - q • 1 ∈ J) (o : n * Y = y z * n) : ∃ u, u - 1 ∈ J ∧ u * Y = y z * u := by
  have tf : ∀ k ≠ 0, ∀ q ≠ (0 : R), ∀ x, q • x ∈ J ^ k → x ∈ J ^ k := fun k k0 q q0 x i => (h k k0 x).2 fun w r => by simpa [q0] using (h k k0 _).1 i w r
  have cm : ∀ k (q : R) n u, n * Y = y z * n → n - q • u ∈ J ^ k → q • (u * Y - y z * u) = y z * (n - q • u) - (n - q • u) * Y ∧ q • (u * Y - y z * u) ∈ J ^ (k + 1) := fun k q n u o i =>
    have r : q • (u * Y - y z * u) = y z * (n - q • u) - (n - q • u) * Y := by simp only [mul_sub, sub_mul, smul_sub, o, mul_smul_comm, smul_mul_assoc]; abel
    ⟨r, r ▸ sub_mem (pow_succ' J k ▸ mul_mem_mul (m z) i) (pow_succ J k ▸ mul_mem_mul i hY)⟩
  have y2 : Y - y z ∈ J ^ 2 := by simpa using tf 2 two_ne_zero q q0 _ (cm 1 q n 1 o ((pow_one J).ge n1)).2
  have : ∀ k, k = 0 ∨ k + 1 < c → ∃ q ≠ (0 : R), ∃ n u, u - 1 ∈ J ∧ n * Y = y z * n ∧ n - q • u ∈ J ^ (k + 1) := fun k => by
    induction k with
    | zero => exact fun _ => ⟨q, q0, n, 1, by simp, o, (pow_one J).ge n1⟩
    | succ k i =>
      intro l
      obtain ⟨q, q0, n, u, u1, o, i⟩ := i (by omega)
      obtain ⟨t, w, w1, w2⟩ := cl_ad e he h m za zb k.succ_ne_zero (by omega) i (u := u * Y - y z * u) (q := q) (by
        rw [(cm _ q n u o i).1, sub_sub_sub_cancel_left, ← mul_sub, pow_add]; exact mul_mem_mul i y2)
      have lo : ∀ {x}, x ∈ J ^ (k + 1) → x ∈ J := fun r => (pow_one J).le (submodule_pow_le_pow_of_mul_le j1 one_ne_zero k.succ_pos r)
      refine ⟨q * q, mul_ne_zero q0 q0, q • n - t • y z ^ (k + 1) * n, u + w, add_sub_right_comm u w 1 ▸ add_mem u1 (lo w1), ?_, Set.mem_of_eq_of_mem ?_ (sub_mem (smul_mem _ q w2) (smul_mem _ t (pow_succ J (k + 1) ▸
        mul_mem_mul (pow_mem_pow J (m z) (k + 1)) (add_mem (lo i) (smul_mem _ q u1)))))⟩
      · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, o, (Commute.self_pow (y z) (k + 1)).left_comm]
      simp only [mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one]; module
  obtain ⟨q, q0, n, u, u1, o, i⟩ := this (c - 2) (by omega)
  exact ⟨u, u1, sub_eq_zero.1 (e.ext_elem fun w => ((h _ (Nat.succ_ne_zero _) _).1 (tf _ (Nat.succ_ne_zero _) q q0 _ (cm _ q n u o i).2) w (by have := w.2.1; omega)).trans (by simp))⟩
end
theorem cl_holds : ConjugateOfRationallyConjugate := by
  intro p _ Q _ _ _ _ _ _ g x _ _ sf A _ _ c ι _ ⟨⟨_, _, a3⟩, un, i, e, he⟩ X Y l m n hl ul n1 o
  obtain ⟨j1, j3⟩ := augmentation_mul_le_and_pow_eq_bot (R := ℤ_[p]) ι a3 rfl
  have mj : ∀ q, ι q - 1 ∈ span ℤ_[p] (Set.range (ι · - 1)) := fun q => subset_span ⟨q, rfl⟩
  rcases le_or_gt c 1 with c1 | c1
  · have : ∀ q, ι q = 1 := fun q => sub_eq_zero.1 (by rw [← pow_one (ι q - 1), ← Nat.add_sub_cancel' c1, pow_add, show (ι q - 1) ^ c = 0 from j3.le (pow_mem_pow _ (mj q) c), zero_mul])
    exact ⟨1, by simp, by simp [this]⟩
  obtain ⟨f, hf⟩ := un (TrivSqZeroExt ℤ_[p] ℤ_[p]) ⟨⟨fun q => 1 + .inr (l q), TrivSqZeroExt.ext (by simp) (by simpa using hl.2.2 1 trivial 1 trivial)⟩, fun a b => TrivSqZeroExt.ext (by simp) (by simp [hl.2.2, add_comm])⟩
    ⟨inferInstanceAs (Module.Finite ℤ_[p] (ℤ_[p] × ℤ_[p])), fun k => by
      convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := p ^ (-k : ℤ)) (zpow_ne_zero _ (NeZero.ne _))).preimage hl.1
      ext y
      simp only [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact ⟨fun ⟨z, o⟩ => ⟨z.snd, by rw [← Nat.cast_pow, ← nsmul_eq_mul]; simpa [-nsmul_eq_mul] using congrArg TrivSqZeroExt.snd o⟩, fun ⟨z, o⟩ => ⟨.inr z, TrivSqZeroExt.ext (by simp) (by simp [o, mul_comm])⟩⟩, by
      rintro (_ | ⟨a, _ | ⟨b, t⟩⟩) rfl
      · simp at c1
      · simp at c1
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc]
      exact mul_eq_zero_of_left (TrivSqZeroExt.ext (by simp) (by simp)) _⟩
  replace hf : ∀ q, f (ι q - 1) = .inr (l q) := fun q => by rw [map_sub, map_one, show f (ι q) = _ from congrFun hf q]; exact TrivSqZeroExt.ext (by simp) (by simp)
  have f1 : ∀ u ∈ span ℤ_[p] (Set.range (ι · - 1)), (f u).fst = 0 := span_le (p := LinearMap.ker ((TrivSqZeroExt.fstHom ℤ_[p] _ _).comp f).toLinearMap) |>.2 (by rintro _ ⟨q, rfl⟩; exact congrArg TrivSqZeroExt.fst (hf q))
  generalize span ℤ_[p] (Set.range (ι · - 1)) = J at *
  have t : ⊤ ≤ 1 ⊔ (span ℤ_[p] (Set.range fun s => ι (x s) - 1) ⊔ J ^ 2) := e.span_eq.ge.trans (span_le.2 (by
    rintro _ ⟨⟨_ | ⟨a, _ | ⟨b, t⟩⟩, w⟩, rfl⟩ <;> rw [he]
    exacts [mem_sup_left (one_le.1 le_rfl), mem_sup_right (mem_sup_left (subset_span ⟨a, (mul_one _).symm⟩)), mem_sup_right (mem_sup_right (submodule_pow_le_pow_of_mul_le j1 two_ne_zero (by simp) (list_prod_map_mem_pow_length (fun s => mj _) _)))]))
  have l2 : span ℤ_[p] (Set.range fun s => ι (x s) - 1) ⊔ J ^ 2 ≤ J := sup_le (span_le.2 (Set.range_subset_iff.2 fun s => mj _)) ((sq J).le.trans j1)
  have j2 := top_le_iff.1 (t.trans (sup_le_sup_left l2 _))
  have j4 : J ≤ span ℤ_[p] (Set.range fun s => ι (x s) - 1) ⊔ J ^ 2 := fun u r => by
    obtain ⟨_, a', b, b1, rfl⟩ := mem_sup.1 (t (mem_top (x := u)))
    obtain ⟨a, rfl⟩ := mem_one.1 a'
    rwa [show a = 0 by simpa [f1 b (l2 b1), TrivSqZeroExt.algebraMap_eq_inl] using f1 _ r, map_zero, zero_add]
  obtain ⟨_, r, d, d1, d2⟩ := mem_sup.1 (j4 (mj X))
  obtain ⟨ξ, rfl⟩ := (mem_span_range_iff_exists_fun _).1 r
  obtain ⟨s, u, rfl'⟩ : ∃ s, IsUnit (ξ s) := by
    have := congrArg (fun u => (f u).snd) d2
    simp only [map_add, map_sum, map_smul, hf, TrivSqZeroExt.snd_add, show (f d).snd = 0 from Submodule.mul_induction_on (C := fun d => (f d).snd = 0) ((sq J).le d1) (fun a r b t => by simp [f1 a r, f1 b t]) fun a b r t => by simp [r, t]] at this
    exact (IsLocalRing.exists_of_isUnit_sum (s := Finset.univ) (f := fun s => ξ s * l (x s)) (by simpa [← show _ = l X from this, TrivSqZeroExt.snd_sum] using ul)).imp fun s r => isUnit_of_mul_isUnit_left r.2
  obtain ⟨k, k1, k2⟩ : ∃ k, s ≠ .inl k ∧ s ≠ .inr k := by
    have := Fin.nontrivial_iff_two_le.2 sf.1
    rcases s with s | s <;> simpa using (exists_ne s).imp fun _ => Ne.symm
  let y := Function.update (fun s => ι (x s) - 1) s (ι X - 1)
  have my : ∀ t, y t ∈ J := fun t => by simp only [y, Function.update_apply]; split_ifs <;> exact mj _
  obtain ⟨M, m1, m2⟩ : ∃ M : _ → _ → ℤ_[p], (∀ t, ι (x t) - 1 - ∑ r, M t r • y r ∈ J ^ 2) ∧ ∀ t ≠ s, ∀ r, M t r = if t = r then 1 else 0 := by
    refine ⟨Function.update (fun t r => if t = r then 1 else 0) s fun r => u⁻¹.1 * if r = s then 1 else -ξ r, fun t => ?_, fun t o r => by rw [Function.update_of_ne o]⟩
    obtain rfl | o := eq_or_ne t s
    · refine Set.mem_of_eq_of_mem ?_ (smul_mem _ (-u⁻¹.1) d1)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at d2 ⊢
      rw [Function.update_self, Finset.sum_congr rfl (g := fun r => -u⁻¹.1 • ξ r • (ι (x r) - 1)) fun r o => by simp [y, (Finset.mem_erase.1 o).1, smul_smul], ← Finset.smul_sum]
      simp only [y, Function.update_self, ← d2, ← rfl', if_true, mul_one, smul_add, smul_smul, Units.inv_mul, one_smul, neg_smul]; abel
    simp [y, o]
  let σ := (Equiv.swap i k).sumCongr (Equiv.swap i k)
  have g1 : J ≤ span ℤ_[p] (Set.range (y ∘ σ)) ⊔ J ^ 2 := j4.trans (sup_le (span_le.2 (Set.range_subset_iff.2 fun t => sub_add_cancel (ι (x t) - 1) _ ▸ add_mem (mem_sup_right (m1 t))
    (mem_sup_left (sum_mem fun r _ => smul_mem _ _ (subset_span ⟨σ.symm r, by simp⟩))))) le_sup_right)
  have sp := fun k' => pow_le_span_words_avoiding_pair (k := k') (fun t => my (σ t)) g1 j3 (a := .inl i) (b := .inr i) Sum.inl_ne_inr (fun t => ∑ j, (M (.inl j) (σ t.1) * M (.inr j) (σ t.2) - M (.inr j) (σ t.1) * M (.inl j) (σ t.2))) (by
    rw [Finset.sum_eq_single k (fun j _ o => ?_) (by simp)]
    · simp [σ, m2 _ k1.symm, m2 _ k2.symm]
    by_cases r : s = .inl j
    · simp [σ, m2 (.inr j) (by simp [r]), o]
    simp [σ, m2 _ (Ne.symm r), o]) (by simp [mul_comm]) (by
    have := neg_mem (surfaceRelation_sub_leading_term_mem_cube ι mj (x ∘ .inl) (x ∘ .inr))
    rw [sf.2.1, map_one, sub_self, zero_sub, neg_neg] at this
    have pr : ∀ t r, (ι (x t) - 1) * (ι (x r) - 1) - (∑ v, M t v • y v) * ∑ v, M r v • y v ∈ J ^ 3 := fun t r => Set.mem_of_eq_of_mem (by noncomm_ring) (add_mem (pow_succ J 2 ▸ mul_mem_mul (m1 t) (mj (x r)))
      (pow_succ' J 2 ▸ mul_mem_mul (sum_mem (t := Finset.univ) fun v _ => smul_mem _ (M t v) (my v)) (m1 r)))
    refine Set.mem_of_eq_of_mem ?_ (sub_mem this (sum_mem (t := Finset.univ) fun j _ => sub_mem (pr (.inl j) (.inr j)) (pr (.inr j) (.inl j))))
    rw [← Finset.sum_sub_distrib]
    simp only [Finset.sum_smul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ((σ.prodCongr σ).sum_comp fun t => (M (.inl j) t.1 * M (.inr j) t.2 - M (.inr j) t.1 * M (.inl j) t.2) • (y t.1 * y t.2)).trans ?_)
    simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm, sub_smul, Finset.sum_sub_distrib, Function.comp_apply]; abel)
  have : Finite {w : List (Fin g ⊕ Fin g) // w.length < c ∧ ¬ [.inl i, .inr i] <:+: w} := (List.finite_length_lt _ c).subset fun _ o => o.1
  have := Fintype.ofFinite {w : List (Fin g ⊕ Fin g) // w.length < c ∧ ¬ [.inl i, .inr i] <:+: w}
  have u0 := fun k l => (sp k l).trans (span_mono (t := Set.range fun w : {w : List (Fin g ⊕ Fin g) // w.length < c ∧ ¬ [.inl i, .inr i] <:+: w} => (w.1.map (y ∘ σ)).prod) fun _ ⟨w, m, q⟩ => ⟨⟨w, m.2⟩, q⟩)
  have := Module.Free.of_basis e
  have he' := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ (j2.ge.trans (sup_le (pow_zero J ▸ u0 0 c.zero_le) (pow_one J ▸ u0 1 c1.le))) (finrank_eq_card_basis e).symm)
  obtain ⟨v, v1, v2⟩ := cl_core _ he' (z := σ.symm s) (fun k k0 x => Iff.trans ⟨fun m => (le_total k c).elim (sp k · m) fun l => Set.mem_of_eq_of_mem (j3.le (submodule_pow_le_pow_of_mul_le j1 (by omega) l m)) (zero_mem _),
    fun m => span_le.2 (by rintro _ ⟨w, o, rfl⟩; exact submodule_pow_le_pow_of_mul_le j1 k0 o.1 (list_prod_map_mem_pow_length (fun t => my (σ t)) w)) m⟩ (mem_span_words_iff_repr_eq_zero _ he')) (fun t => my (σ t)) (fun r => k1 (by simpa [σ] using σ.symm_apply_eq.1 r)) (fun r => k2 (by simpa [σ] using σ.symm_apply_eq.1 r))
    j1 j2 (q := p ^ m) (n := n) (pow_ne_zero _ (NeZero.ne _)) (mj Y) (by rwa [← Algebra.algebraMap_eq_smul_one, map_pow, map_natCast]) (by simp [y, mul_sub, sub_mul, o])
  exact ⟨v, v1, by simpa [y, mul_sub, sub_mul] using v2⟩
end ProPGrothendieck.VirtuallySolubleAction
