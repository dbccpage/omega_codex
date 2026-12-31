import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] {N A B : Set F} {T : Set Site} {Λ θ : ℝ}

theorem exists_dvd_all (s : Finset ι) (y : ι → F) : ∃ w : F, (∀ i ∈ s, w ∣ y i) ∧ ‖w‖ ≤ ∑ i ∈ s, ‖y i‖ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s n h =>
    obtain ⟨w, d, l⟩ := h
    obtain ⟨z, a, b, k⟩ := exists_gcd (y i) w
    exact ⟨z, (Finset.forall_mem_insert ..).2 ⟨⟨_, a.symm⟩, fun j m => .trans ⟨_, b.symm⟩ (d j m)⟩, by grw [Finset.sum_insert n, k, l]⟩

theorem exists_fix_all (s : Finset ι) (y : ι → F) : ∃ w : F, (∀ i ∈ s, y i * w = y i) ∧ ‖w‖ ≤ ∑ i ∈ s, ‖y i‖ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s n h =>
    obtain ⟨w, d, l⟩ := h
    obtain ⟨z, a, b, k⟩ := exists_gcd_left (y i) w
    exact ⟨z, (Finset.forall_mem_insert ..).2 ⟨a, fun j m => by rw [← d j m, mul_assoc, b]⟩, by grw [Finset.sum_insert n, k, l]⟩

theorem exists_copy_off {α : Type*} [MulAction 𝔖 α] [Nominal α] (x : α) (c : T.Countable) : ∃ g : 𝔖, Lies Tᶜ (g • x) :=
  (Lies.exists_copy (x := ()) (.of_fixed fun _ => rfl) c (Nominal.lies x)).imp fun _ => And.right

theorem exists_lies_all (h : A.Countable) : ∃ T : Set Site, T.Countable ∧ ∀ s ∈ A, Lies T s :=
  have := h.to_subtype
  (exists_lies (Subtype.val : A → F)).imp fun _ h => ⟨h.1, fun s m => h.2.apply ⟨s, m⟩⟩

theorem commute_off {c : K} {s : F} (h : Lies Tᶜ c) (k : Lies T s) : Commute (emb K F c) s :=
  (((emb K F).lies_iff.2 h).apart k disjoint_compl_left).commute

theorem const_mul_mem {c : K} (h : Lies Tᶜ c) (k : ∀ s ∈ A, Lies T s) {x} (m : x ∈ span Kᵐᵒᵖ A) : emb K F c * x ∈ span Kᵐᵒᵖ A :=
  (span_le (p := (span Kᵐᵒᵖ A).comap (lmul K (emb K F c)))).2
    (fun s m => mem_of_eq_of_mem (s := span Kᵐᵒᵖ A) (commute_off h (k s m)) (Submodule.smul_mem _ (op c) (subset_span m))) m

theorem copy_mem_span (g : 𝔖) {x : F} (m : x ∈ span Kᵐᵒᵖ A) : g • x ∈ span Kᵐᵒᵖ ((g • ·) '' A) :=
  map_mem_span (MulSemiringAction.toRingHom 𝔖 K g) (DistribSMul.toAddMonoidHom F g) (by simp) m

theorem flanders_rank_inequality (c : T.Countable) (ha : ∀ s ∈ A, Lies T s) {Y : Submodule Kᵐᵒᵖ F} (hy : ∀ c, Lies Tᶜ c → ∀ x ∈ Y, emb K F c * x ∈ Y) (f g : F) {a}
    (m : a ∈ span Kᵐᵒᵖ A) (k : f * a ∈ Y) : ∃ t, Lies Tᶜ t ∧ 2 * Rk ((span Kᵐᵒᵖ A).map (lmul K f)) Y + Rk (Kᵐᵒᵖ ∙ (g * a)) ((span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y) ≤
      2 * Rk ((span Kᵐᵒᵖ A).map (lmul K (f + g * emb K F t))) Y := by
  obtain ⟨S, s, l⟩ := exists_lies (f, g, a)
  obtain ⟨lf, lg, la⟩ : Lies (S ∪ T) f ∧ Lies (S ∪ T) g ∧ Lies (S ∪ T) a := by simpa using l.mono subset_union_left
  obtain ⟨t, u, lt, lu, tt, one⟩ : ∃ t u : K, Lies (S ∪ T)ᶜ t ∧ Lies (S ∪ T)ᶜ u ∧ t * t = 0 ∧ u * t + t * u = 1 := by
    obtain ⟨E, e, o, -⟩ := exists_matrix_units K Bool
    obtain ⟨h, l⟩ := exists_copy_off E (s.union c)
    exact ⟨h • E false true, h • E true false, (l.apply false).apply true, (l.apply true).apply false, by simp [← smul_mul', e],
      by simpa [← smul_mul', e] using congrArg (h • ·) o⟩
  have off {c : K} (h : Lies (S ∪ T)ᶜ c) : Lies Tᶜ c := h.mono (compl_subset_compl.2 subset_union_right)
  refine ⟨t, off lt, ?_⟩
  replace tt : emb K F t * emb K F t = 0 := by simp [← map_mul, tt]
  replace one : emb K F u * emb K F t + emb K F t * emb K F u = 1 := by simpa using congrArg (emb K F) one
  set P := (span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y
  set Q := (span Kᵐᵒᵖ A).map (lmul K (f + g * emb K F t)) ⊔ Y
  set τ := lmul K (emb K F t)
  have e : Q.map τ = P.map τ := by
    simp only [P, Q, Submodule.map_sup, ← Submodule.map_comp]; congr 2; ext x
    simp [τ, ← mul_assoc, mul_add, (commute_off lt lg).left_comm, tt]
  have p : P ⊓ Y.comap τ ≤ Q ⊓ Y.comap τ := by
    rintro _ ⟨m, n⟩
    obtain ⟨_, ⟨b, i, rfl⟩, y, j, rfl⟩ := Submodule.mem_sup.1 m
    refine ⟨Submodule.mem_sup.2 ⟨_, ⟨_, const_mul_mem (off lt) ha (const_mul_mem (off lu) ha i), rfl⟩, _,
      add_mem (hy u (off lu) _ n) (hy t (off lt) _ (hy u (off lu) _ j)), ?_⟩, n⟩
    simp only [lmul_apply, τ]
    linear_combination (norm := noncomm_ring) one * (f * b + y) + g * tt * (emb K F u * b) - (commute_off lt lf).eq * (emb K F u * b) -
      emb K F t * (commute_off lu lf).eq * b
  have q : τ (g * a) ∈ Q ⊓ Y.comap τ := ⟨Submodule.mem_sup.2 ⟨_, ⟨a, m, rfl⟩, _, neg_mem k, by simp [τ, add_mul, mul_assoc, (commute_off lt lg).left_comm]⟩,
    by simp [τ, ← mul_assoc, tt]⟩
  have r : Rk (Kᵐᵒᵖ ∙ (g * a)) P ≤ 2 * Rk (Q ⊓ Y.comap τ) (P ⊓ Y.comap τ) := by
    refine (Rk.mono_left (X' := (Q ⊓ Y.comap τ).map (lmul K (emb K F u)) ⊔ Q ⊓ Y.comap τ) ((Submodule.span_singleton_le_iff_mem ..).2 ?_)).trans <|
      (Rk.sup_le_add ..).trans <| (add_le_add ((Rk.map_left ..).trans_le (Rk.anti_right (inf_le_left.trans (sup_le ?_ ?_)))) (Rk.anti_right inf_le_left)).trans_eq
        (two_mul _).symm
    · refine Submodule.mem_sup.2 ⟨_, ⟨_, q, rfl⟩, _, Submodule.smul_mem _ (op u) q, ?_⟩
      simp only [lmul_apply, τ, smul_eq, MulOpposite.unop_op]
      linear_combination (norm := noncomm_ring) one * (g * a) - emb K F t * (commute_off lu (lies_mul lg la)).eq
    · rintro _ ⟨b, i, rfl⟩; exact Submodule.mem_sup_left ⟨_, const_mul_mem (off lu) ha i, (commute_off lu lf).symm.left_comm b⟩
    · exact fun x m => Submodule.mem_sup_right (hy u (off lu) x m)
  grw [r, ← mul_add, ← Rk.sup_self _ Y, ← Rk.sup_self (.map (lmul K (_ + _)) _) Y, ← Rk.map_add_comap τ (Y' := Y) (hy t (off lt)) Q,
    ← Rk.map_add_comap τ (Y' := Y) (hy t (off lt)) P, e, add_assoc, add_comm (Rk (P ⊓ _) Y), Rk.add_of_le p (le_inf le_sup_right (hy t (off lt)))]

variable [Serves K F]

theorem exists_denominator (n : N.Finite) (a : A.Finite) (b : B.Finite) (ap : ∀ s ∈ N, ∀ t ∈ A ∪ B, s ⫫ t) (l : 0 < Λ) (h : excess K Λ (N * A) B < θ)
    {m : ℕ} (p : 0 < m) : ∃ σ ∈ span Kᵐᵒᵖ A, excess K Λ A ∅ ≤ m * θ + ‖σ‖ ∧ ∃ (g : 𝔖) (w : F), ‖w‖ ≤ θ + (m : ℝ)⁻¹ ∧
      (∀ s ∈ A ∪ B, g • s = s) ∧ ∀ s ∈ N, g • s ⫫ σ ∧ g • s * σ ∈ span Kᵐᵒᵖ B ⊔ ideal K w := by
  obtain ⟨y, r, r0, rk, lt⟩ := exists_of_excess_lt h
  obtain ⟨T, c, ha⟩ := exists_lies_all a.countable
  obtain ⟨G, u, v, off, idem, nG, one⟩ : ∃ (G : K) (u v : Fin m → K), Lies Tᶜ (G, u, v) ∧ G * G = G ∧ ‖G‖ = (m : ℝ)⁻¹ ∧ ∑ k, u k * G * v k = 1 := by
    obtain ⟨u, v, e⟩ := exists_compression (x := corner K m) (n := m) (by simp [corner_spec.2, p.ne'])
    obtain ⟨g, l⟩ := exists_copy_off (corner K m, u, v) c
    exact ⟨g • corner K m, g • u, g • v, l, by rw [← smul_mul', corner_spec.1], by simp [corner_spec.2], by simpa [Finset.smul_sum] using congrArg (g • ·) e⟩
  replace off k : Lies Tᶜ (u k * G) := lies_mul ((lies_prod.1 (lies_prod.1 off).2).1.apply k) (lies_prod.1 off).1
  set Y := span Kᵐᵒᵖ B ⊔ ideal K y
  let P := {f : F | f * emb K F G = f ∧ ∀ s ∈ A, f * s ∈ span Kᵐᵒᵖ (N * A)}
  have le f (i : f ∈ P) : Rk ((span Kᵐᵒᵖ A).map (lmul K f)) Y ≤ .ofReal (Λ * r) :=
    le_trans (Rk.mono_left ((Submodule.map_span_le ..).2 i.2)) rk
  have := n.fintype
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Fintype.card (N × Fin m) * 2)
  obtain ⟨f, i, max⟩ : ∃ f ∈ P, ∀ g ∈ P, Rk ((span Kᵐᵒᵖ A).map (lmul K g)) Y < Rk ((span Kᵐᵒᵖ A).map (lmul K f)) Y + .ofReal η := by
    have k := ENNReal.lt_add_right (ne_top_of_le_ne_top (by simp) (iSup₂_le le)) (ENNReal.ofReal_pos.2 η0).ne'
    rw [ENNReal.biSup_add (s := P) ⟨0, by simp [P]⟩, lt_biSup_iff] at k
    exact k.imp fun f ⟨i, k⟩ => ⟨i, fun g j => lt_of_le_of_lt (le_iSup₂_of_le g j le_rfl) k⟩
  let Z := span Kᵐᵒᵖ A ⊓ Y.comap (lmul K f)
  have key g (j : g ∈ P) z (k : z ∈ Z) : Rk (Kᵐᵒᵖ ∙ (g * z)) ((span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y) < .ofReal (2 * η) := by
    obtain ⟨S, c, s⟩ := exists_lies_all (((a.union b).insert y).insert (emb K F G)).countable
    simp only [forall_mem_insert, mem_union, or_imp, forall_and] at s
    obtain ⟨t, o, e⟩ := flanders_rank_inequality (Y := Y) c s.2.2.1 (fun c o x m => by
      obtain ⟨b, m, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
      rw [mul_add]; exact Submodule.add_mem_sup (const_mul_mem o s.2.2.2 ‹_›) ⟨_, (commute_off o s.2.1).left_comm z⟩) f g k.1 k.2
    have := e.trans_lt <| ENNReal.mul_lt_mul_right (by simp) (by simp) <| max (f + g * emb K F t) ⟨by rw [add_mul, (commute_off o s.1).right_comm, i.1, j.1],
      fun x m => by rw [add_mul, (commute_off o (s.2.2.1 x m)).right_comm]; exact add_mem (i.2 x m) (Submodule.smul_mem _ (op t) (j.2 x m))⟩
    rw [mul_add] at this
    simpa [ENNReal.ofReal_mul] using lt_of_add_lt_add_left this
  let W := ⨆ k, Z.map (lmul K (emb K F (u k * G)))
  have sub : W ≤ span Kᵐᵒᵖ A := iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun _ m => const_mul_mem (off k) ha m.1
  have near : Rk (span Kᵐᵒᵖ A) W ≤ m * .ofReal (Λ * r) := by
    refine (Rk.mono_left (X' := ⨆ k, (span Kᵐᵒᵖ A).map (lmul K (emb K F (u k * G)))) (span_le.2 fun s m => ?_)).trans <| (Rk.iSup_le_sum ..).trans <|
      le_trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (Rk.anti_right (le_iSup _ k)).trans ((Rk.map_le ..).trans (le_trans ?_ (le f i)))) (by simp)
    · rw [← mul_one s, ← map_one (emb K F), ← one, map_sum, Finset.mul_sum]
      exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨_, Submodule.smul_mem _ (op (v k)) (subset_span m),
        ((commute_off (off k) (ha s m)).left_comm _).trans (by simp)⟩
    · rw [Rk.self_inf, Rk.map_left]
  obtain ⟨_, le', ⟨S, rfl⟩, e⟩ := Rk.exists_fg_near (X := W) (Y := ⊥) (ne_top_of_le_ne_top (Rk_ne_top (Submodule.fg_span a) ⊥) (Rk.mono_left sub))
    (ε := .ofReal (Λ * m * (θ - r))) (ENNReal.ofReal_pos.2 (mul_pos (by positivity) (by linarith [norm_nonneg y]))).ne'
  obtain ⟨σ, mem, dvd⟩ := exists_sample K S.finite_toSet
  refine ⟨σ, sub (le' mem), excess_le (mul_nonneg m.cast_nonneg (excess_nonneg.trans h.le)) ?_, ?_⟩
  · refine (Rk.triangle _ W _).trans ((add_le_add near ((Rk.anti_right (sup_le (le_sup_of_le_right ((span_le (p := ideal K σ)).2 dvd)) bot_le)).trans e.le)).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul m.cast_nonneg, ← ENNReal.ofReal_add (by positivity) (ENNReal.ofReal_pos.1 e.bot_lt).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨z, hz, rfl⟩ : ∃ z : Fin m → F, (∀ k, z k ∈ Z) ∧ ∑ k, emb K F (u k * G) * z k = σ := by
    obtain ⟨x, m, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 (le' mem)
    choose z m k using m
    exact ⟨z, m, by rw [← e, Finsupp.sum_fintype _ _ fun _ => rfl]; exact Finset.sum_congr rfl fun i _ => k i⟩
  have := (a.union b).to_subtype
  obtain ⟨g, fix, ap⟩ := Apart.exists_away (x := (Subtype.val : N → F)) (w := (Subtype.val : ↑(A ∪ B) → F))
    (pi_apart.2 fun s => .symm (pi_apart.2 fun t : ↑(A ∪ B) => (ap s s.2 t t.2).symm)) (∑ k, emb K F (u k * G) * z k)
  obtain ⟨x, range⟩ := countable_iff_exists_subset_range.1 (n.union (a.union b)).countable
  obtain ⟨_, ⟨t, rfl⟩, -, swap⟩ := Serves.out (K := K) g ∅ x countable_empty nofun
  replace swap s (m : s ∈ N ∪ (A ∪ B)) : emb K F t * s = g • s * emb K F t := let ⟨k, e⟩ := range m; e ▸ swap k
  have comm s (m : s ∈ A ∪ B) : Commute (Units.map (emb K F : K →* F) t).1 s := (swap s (.inr m)).trans (congrArg (· * _) (congrFun fix ⟨s, m⟩))
  choose c nc hc using fun q : N × Fin m => exists_of_Rk_lt <| key (q.1 * emb K F (t⁻¹.1 * (u q.2 * G))) ⟨by simp only [mul_assoc, ← map_mul, idem], fun s m => by
    rw [Commute.right_comm (by rw [map_mul]; exact (comm s (.inl m)).units_inv_left.mul_left (commute_off (off _) (ha s m)))]
    exact Submodule.smul_mem _ (op _) (subset_span (mul_mem_mul q.1.2 m))⟩ _ (hz q.2)
  obtain ⟨w₁, d, n₁⟩ := exists_dvd_all .univ fun q : N × Fin m => op (c q) • (q.1 * emb K F (t⁻¹.1 * (u q.2 * G)) * z q.2)
  obtain ⟨w, d', nw⟩ := exists_dvd_all .univ ![w₁, y, f]
  refine ⟨g, emb K F t * w, ?_, fun s m => congrFun fix ⟨s, m⟩, fun s m => ⟨ap.apply ⟨s, m⟩, ?_⟩⟩
  · have := n₁.trans (Finset.sum_le_card_nsmul _ _ (2 * η) fun q _ => (rank_mul_le_right ..).trans (by simpa using (nc q).le))
    have k := i.1 ▸ rank_mul_le_right f (emb K F G)
    simp only [Fin.sum_univ_three, Matrix.cons_val, Finset.card_univ, nsmul_eq_mul, OpHom.rank_map] at nw this k
    linarith [rank_mul_le_right (emb K F t) w]
  have : s * emb K F t⁻¹.1 * ∑ k, emb K F (u k * G) * z k ∈ span Kᵐᵒᵖ B ⊔ ideal K w := by
    rw [Finset.mul_sum]
    refine sum_mem fun k _ => ?_
    have l : (span Kᵐᵒᵖ A).map (lmul K f) ⊔ Y ≤ span Kᵐᵒᵖ B ⊔ ideal K w :=
      sup_le (le_sup_of_le_right fun _ ⟨_, _, e⟩ => e ▸ (d' 2 (by simp)).mul_right _) (sup_le_sup_left (ideal_mono (d' 1 (by simp))) _)
    simpa [mul_assoc] using add_mem (l (hc (⟨s, m⟩, k))) (Submodule.mem_sup_right ((d' 0 (by simp)).trans (d (⟨s, m⟩, k) (by simp))))
  obtain ⟨b, i, _, ⟨x, rfl⟩, e⟩ := Submodule.mem_sup.1 this
  refine Submodule.mem_sup.2 ⟨emb K F t * b, (span_le (p := (span Kᵐᵒᵖ B).comap (lmul K (emb K F t)))).2 (fun s m =>
    mem_of_eq_of_mem (s := span Kᵐᵒᵖ B) (comm s (.inr m)) (Submodule.smul_mem _ (op t.1) (subset_span m))) i, _, ⟨x, rfl⟩, ?_⟩
  rw [mul_assoc, ← mul_add, e, ← mul_assoc, ← mul_assoc, swap s (.inl m), mul_assoc (g • s), ← map_mul]; simp

theorem exists_unit_denominator (n : N.Finite) (a : A.Finite) (b : B.Finite) (l : 0 < Λ) (h : excess K Λ (tens N A) (od '' B) < θ) {m : ℕ} (p : 0 < m) :
    ∃ σ ∈ span Kᵐᵒᵖ (A ∪ 1), IsUnit σ ∧ ∃ (g : 𝔖) (y : F), ‖y‖ ≤ (m + 1) * θ + (m : ℝ)⁻¹ + (1 - excess K Λ A ∅) ∧
      ∀ s ∈ N, ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' B) ⊔ ideal K y := by
  obtain ⟨σ, mem, big, g, w, nw, -, k⟩ := exists_denominator (n.image ev) (a.image od) (b.image od) (by simp [← image_union, evenEmbedding_apart_oddEmbedding]) l h p
  rw [← image_empty od, excess_image_oddEmbedding a finite_empty] at big
  obtain ⟨γ, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (a.union b).countable
  rw [show od '' A = _ from image_congr fun s m => e s (.inl m)] at mem
  rw [show od '' B = _ from image_congr fun s m => e s (.inr m), forall_mem_image] at k
  have := n.to_subtype
  obtain ⟨δ, d⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd (γ⁻¹ • σ)
  obtain ⟨f, u, v⟩ := (pi_apart.2 fun s : N => (k s.2).1).exists_glue (g := g⁻¹) (h := δ * γ⁻¹)
    (pi_apart.2 fun s => by rw [mul_smul, ← d, Pi.smul_apply, inv_smul_smul]; exact evenEmbedding_apart_oddEmbedding ..)
  obtain ⟨c, nc, unit⟩ := exists_isUnit_add K (γ⁻¹ • σ)
  obtain ⟨y, i, j, ny⟩ := exists_ideal_sup K (f • w) (od (emb K F c))
  refine ⟨_, add_mem (Submodule.span_mono (by simp [-image_smul, image_image]) (copy_mem_span γ⁻¹ mem))
    (one_mul (emb K F c) ▸ Submodule.smul_mem _ (op c) (subset_span (.inr rfl))), unit, f * γ, y, by simp at ny nc; linarith, fun s m => ?_⟩
  obtain ⟨x, hx, _, ⟨z, rfl⟩, e⟩ := Submodule.mem_sup.1 (k m).2
  refine Submodule.mem_sup.2 ⟨f • x, by simpa [-image_smul, image_image, mul_smul] using copy_mem_span f hx, _,
    add_mem (i ⟨f • z, rfl⟩) (j ⟨ev s, (commute_evenEmbedding_oddEmbedding ..).eq⟩), ?_⟩
  replace u : f • g • ev s = ev s := by simpa using congrFun u ⟨s, m⟩
  rw [← add_assoc, ← smul_mul', ← smul_add, e, smul_mul', u, v, mul_smul, ← d, map_add, mul_add]; rfl

end Grand.Variety
