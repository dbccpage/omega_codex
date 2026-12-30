import Gln.GaussianModel.AllRanks.LefschetzLift.LargeDegreeLifts

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Function
open GaussianFoundations.TestsBoundedBy (odd)
open Submodule (span)
open scoped Pointwise

variable {U K κ : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField K] [Fintype κ] {S T : Set Site}

theorem gauge_pi_le {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {X : Submodule R V} (fin : G X ⊥ ≠ ⊤) (φ : K →+* Module.End R V)
    (h : ∀ a, ∀ v ∈ X, φ a v ∈ X) (I : Submodule Kᵐᵒᵖ (κ → K)) {Y : Submodule R (κ → V)} (k : ∀ c ∈ I, ∀ v ∈ X, vec φ c v ∈ Y) :
    G (.pi univ fun _ => X) Y ≤ G X ⊥ * Rk ⊤ I := by
  classical
  let ψ : K →+* Module.End R X := .mk' ⟨⟨fun a => (φ a).restrict (h a), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp
  have := (G.map_le (X.subtype.compLeft κ) _ _).trans (gauge_moduleProduct_le (φ := ψ) G (by simpa) ⊤ I)
  rw [Gauge.top_bot_subtype] at this
  refine le_trans (G.mono (fun y m => ?_) (Submodule.map_le_iff_le_comap.2 (moduleProduct_le_iff.2 fun c m (v : X) => ?_))) this; swap; exact k c m v v.2
  refine ⟨fun i => ⟨y i, m i trivial⟩, ?_, rfl⟩
  rw [SetLike.mem_coe]
  convert sum_mem (t := .univ) fun i _ => vec_mem (φ := ψ) (Submodule.mem_top (x := Pi.single i (1 : K))) ⟨y i, m i trivial⟩ with i
  rw [Finset.sum_apply, Fintype.sum_eq_single i (by simp +contextual)]; simp

theorem Rk_span_mul_le {s : Set K} {z : K} (h : ∀ x ∈ s, Lies S x) (o : Lies Sᶜ z) : Rk (span Kᵐᵒᵖ ((· * z) '' s)) ⊥ ≤ .ofReal ‖z‖ * Rk (span Kᵐᵒᵖ s) ⊥ := by
  classical
  refine Rk.le_of_fg fun Z l ⟨t, e⟩ => ?_
  obtain ⟨_, part, le⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.1 (e.trans_le l))
  obtain ⟨u, sub, rfl⟩ := Finset.subset_set_image_iff.1 part
  obtain ⟨y, k⟩ := exists_eq_img (A := K) ⟨u, rfl⟩
  obtain ⟨g, same, far⟩ := exists_img_apart (a := y) <| ((lies_pi (x := fun x : u => x.1).2 fun x => h x (sub x.2)).apart o disjoint_compl_right).of fun g f => by
    rw [← k, Submodule.span_eq_iSup_of_singleton_spans]
    simp only [RIdeal.copy_iSup]; exact biSup_congr fun x m => RIdeal.copy_img.trans (congrArg _ (congrFun f ⟨x, m⟩))
  rw [← same] at k
  calc _ ≤ Rk (QuaternionForms.img (z * g • y)) ⊥ := Rk.mono_left (e.ge.trans ((Submodule.span_le.2 le).trans (Submodule.span_le.2 ?_)))
    _ = .ofReal ‖z‖ * Rk (QuaternionForms.img (g • y)) ⊥ := by simp [far.symm.rank_mul]
    _ ≤ _ := by rw [← k]; gcongr
  rw [Finset.coe_image, image_subset_iff, ← smul_img]
  exact fun x m => ⟨x, k.le (Submodule.subset_span m), ((h x (sub m)).apart o disjoint_compl_right).commute.symm⟩

theorem exists_copies (c : S.Countable) (l : S ⊆ range odd) : ∃ (T : Set Site) (g : ℕ → 𝔖), T.Countable ∧ S ⊆ T ∧ T ⊆ range odd ∧
    (∀ k, ∀ t ∉ T, g k t = t) ∧ Pairwise (Disjoint on fun k => g k '' S) := by
  have := c.to_subtype
  obtain ⟨j, out⟩ := exists_sites_embedding (c.preimage odd.injective)
  obtain ⟨u, e⟩ : ∃ u : ℕ × S ↪ Site, ∀ p, u p = if p.1 = 0 then p.2.1 else odd (j (p.1, p.2)) :=
    ⟨⟨fun p => if p.1 = 0 then p.2.1 else odd (j (p.1, p.2)), fun ⟨a, x, _⟩ ⟨b, y, _⟩ => by
      dsimp only; have := out (a, x); have := out (b, y); split_ifs <;> grind [Embedding.apply_eq_iff_eq]⟩, fun _ => rfl⟩
  have zero (t : S) : t.1 = u (0, t) := (e (0, t)).symm
  refine ⟨range u, fun k => Equiv.Perm.viaEmbedding ((Equiv.swap 0 k).prodCongr (.refl S)) u, countable_range u, fun t m => ⟨_, (zero ⟨t, m⟩).symm⟩,
    range_subset_iff.2 fun p => by rw [e]; split; exacts [l p.2.2, ⟨_, rfl⟩], fun _ => Equiv.Perm.viaEmbedding_apply_of_notMem _ _, fun a b n => ?_⟩
  simp [onFun, image_eq_range, disjoint_range_iff, -Subtype.forall, zero, Equiv.Perm.viaEmbedding_apply, n]

theorem rich_img_of_injective {v c : κ → K} {n : ℕ} {g : Fin n → 𝔖} (pos : 0 < n) (l : S ⊆ T) (fix : ∀ k, ∀ t ∉ T, g k t = t)
    (apart : Pairwise (Disjoint on fun k => g k '' S)) (hv : ∀ a, Lies (S ∪ Tᶜ) (v a)) (hc : ∀ a, Lies Tᶜ (c a))
    (inj : ∀ x : κ → K, (∀ k, ∑ a, g k • (v a * c a) * x a = 0) → ∀ a, c a * x a = 0) {e : K} (site : Lies S e) (comm : ∀ a, Commute e (v a)) (r : ℝ) :
    Rich T v (QuaternionForms.img e) r ((1 - (∑ a, ‖c a‖ - r) / n) * ‖e‖) := fun m o I small => by
  obtain rfl | ne := eq_or_ne e 0; simp
  have sub (k) : g k '' S ⊆ T := image_subset_iff.2 fun t m => not_not.1 fun n => n (by rw [mem_preimage, (g k).injective (fix k _ n)]; exact l m)
  obtain ⟨z, pz, oz, split⟩ : ∃ z : K, 0 < ‖z‖ ∧ Lies (⋃ k ∈ Finset.univ, g k '' S) z ∧ ∀ k ∈ Finset.univ, ∃ y, Lies (T \ g k '' S) y ∧ z = g k • e * y := by
    induction Finset.univ (α := Fin n) using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert k t new ih =>
      obtain ⟨z, p, o, h⟩ := ih
      have o' : Lies (T \ g k '' S) z := o.mono (iUnion₂_subset fun i m => subset_sdiff.2 ⟨sub i, apart (by grind)⟩)
      refine ⟨g k • e * z, by simp [((site.image (g k)).apart o' disjoint_sdiff_right).rank_mul, p, ne],
        lies_mul ((site.image _).mono (by simp)) (o.mono (by rw [Finset.set_biUnion_insert]; exact le_sup_right)), Finset.forall_mem_insert .. |>.2 ⟨⟨z, o', rfl⟩, fun i m => ?_⟩⟩
      obtain ⟨y, oy, rfl⟩ := h i m
      have d := @apart k i (by grind)
      exact ⟨_, lies_mul ((site.image _).mono (subset_sdiff.2 ⟨sub k, d⟩)) oy, ((site.image _).apart (site.image _) d).commute.left_comm y⟩
  replace oz := oz.mono (iUnion₂_subset fun k _ => sub k)
  choose y oy eq using fun k => split k (Finset.mem_univ k)
  let s := (form v m · * e) '' I
  let Y (k) := span Kᵐᵒᵖ ((· * y k) '' ((g k • ·) '' s))
  obtain ⟨L, hL⟩ : ∃ L : (κ → K) →ₗ[Kᵐᵒᵖ] Fin n → K, ∀ x k, L x k = ∑ a, g k • v a * x a := ⟨Mx.lin (.of fun k a => g k • v a), fun _ _ => rfl⟩
  have size (k) : Rk.real (Y k) ⊥ ≤ ‖z‖ / ‖e‖ * Rk.real (span Kᵐᵒᵖ s) ⊥ := by
    rw [eq k, ((site.image _).apart (oy k) disjoint_sdiff_right).rank_mul, rank_smul, mul_div_cancel_left₀ _ (by simpa), Gauge.real, Gauge.real,
      ← ENNReal.toReal_ofReal_mul _ _ (norm_nonneg _)]
    refine ENNReal.toReal_mono (by finiteness) ((Rk_span_mul_le (S := g k '' (S ∪ Tᶜ)) ?_ ((oy k).mono ?_)).trans (mul_le_mul' le_rfl
      (Variety.Rk_image_le (MulSemiringAction.toRingHom 𝔖 K (g k)) (DistribSMul.toAddMonoidHom K (g k)) (by simp) s (by simp))))
    · rintro _ ⟨_, ⟨c, -, rfl⟩, rfl⟩
      exact (lies_mul (lies_sum fun a _ => lies_mul (hv a) ((o _).mono le_sup_right)) (site.mono le_sup_left)).image _
    · rintro _ h ⟨t, m | m, rfl⟩; exacts [h.2 ⟨t, m, rfl⟩, m (fix k t m ▸ h.1)]
  have a := gauge_pi_le Rk (X := QuaternionForms.img z) (Rk.ne_top _ _) ((Module.toModuleEnd Kᵐᵒᵖ K).comp m) (fun a => ((o a).apart oz disjoint_compl_left).commute.mem_stab) I
    (Y := .comap L (.pi univ Y)) fun c n w d k _ => by
      obtain ⟨w, rfl⟩ := QuaternionForms.mem_img.1 d
      convert RIdeal.mul_mem (I := Y k) (Submodule.subset_span ⟨_, ⟨_, ⟨c, n, rfl⟩, rfl⟩, rfl⟩) w using 0
      simp [hL, eq k, Finset.smul_sum, Finset.sum_mul, mul_assoc, (o _).fixed (fix k)]
  let A : Submodule Kᵐᵒᵖ (κ → K) := .pi univ fun a => QuaternionForms.img (c a * z)
  have b : Rk.real (A.map L) ⊥ = (∑ a, ‖c a‖) * ‖z‖ := by
    rw [Rk.real_map_left, ← Rk.real_self_inf, show A ⊓ .comap L ⊥ = ⊥ from bot_unique fun x h => ?_, Gauge.real, Mx.Rk_pi_bot, ENNReal.toReal_sum (by simp)]
    · simp [((hc _).apart oz disjoint_compl_left).rank_mul, Finset.sum_mul]
    choose w e using fun a => dvd_of_mul_right_dvd (QuaternionForms.mem_img.1 (h.1 a trivial))
    exact funext fun a => (e a).trans (inj w (fun k => .trans (by simp [hL, e, (hc _).fixed (fix k), mul_assoc]) (congrFun h.2 k)) a)
  replace a : Rk.real (A.map L) (.pi univ Y) ≤ ‖z‖ * r := by
    refine (Rk.real_map_left ..).trans_le ((ENNReal.toReal_mono (by finiteness) ((Rk.mono_left (Submodule.pi_mono fun i _ =>
      img_le_img.2 ⟨_, ((hc i).apart oz disjoint_compl_left).commute⟩)).trans a)).trans ?_)
    rw [ENNReal.toReal_mul]; exact mul_le_mul (Rk_real_img z).le small (by simp) pz.le
  have d : Rk.real (.pi univ Y) ⊥ ≤ n * (‖z‖ / ‖e‖ * Rk.real (span Kᵐᵒᵖ s) ⊥) := by
    rw [Gauge.real, Mx.Rk_pi_bot, ENNReal.toReal_sum fun _ _ => Rk.ne_top _ _]; exact (Finset.sum_le_sum fun k _ => size k).trans (by simp)
  have f : span Kᵐᵒᵖ s ≤ QuaternionForms.img e ⊓ times (form v m) I ⊤ := Submodule.span_le.2 (image_subset_iff.2 fun c n => ⟨QuaternionForms.mem_img.2 ⟨_, (Commute.sum_right _ _ _ fun a _ =>
    (comm a).mul_right ((site.mono l).apart (o _) disjoint_compl_right).commute).symm⟩, mem_times n trivial⟩)
  have sum := (Rk.real_add_of_le (f.trans inf_le_left) bot_le).trans (Rk_real_img e : _ = ‖e‖)
  have := (b.ge.trans (Rk.real_triangle _ _ _)).trans (add_le_add a d)
  have : (∑ a, ‖c a‖ - r) / n * ‖e‖ ≤ Rk.real (span Kᵐᵒᵖ s) ⊥ := by have p := norm_pos_iff.2 ne; field_simp at this ⊢; linarith
  linarith [Rk.real_mono' (le_refl (QuaternionForms.img e)) (f.trans inf_le_right), show rkOf e = ‖e‖ from rfl]

theorem Thin.rich {s L d : ℕ} {τ : Fin s → U} {σ : 𝒜.A →+* K} {D} {C c c₀ ε ε' : ℝ} (h : Thin τ S σ D L (C / L ^ s) ε') (l : S ⊆ T) {v : κ → 𝒜.A}
    (rich : Rich T (σ <| v ·) ⊤ c₀ ε) (site : ∀ p, Lies T (σ (param 𝒜 τ p))) {u y : 𝒜.A} (sec : ∀ i, ∃ b ∈ 𝒜.sec D, y ∣ v i - u * b)
    (big : d < L) (pC : 0 < C) (p₀ : 0 < c₀) (p : 0 < c) :
    Rich T (fun i : κ × (Fin s → Fin (d + 1)) => σ (v i.1) * σ (param 𝒜 τ (monomial (i.2 ·)))) ⊤ (c * c₀ * (d + 1) ^ s) (ε + ε' + ‖σ y‖ + 2 ^ s * 4 * C * c) := by
  obtain ⟨X, X', Y, spans, a, b, maps⟩ := h
  have pos : 0 < L := by omega
  have comm (p a) := (commute_param τ p a).map σ
  refine (rich.mul (r := C / L ^ s) (c := c * c₀ * (d + 1) ^ s) p₀ (by positivity) (by positivity) (X := X) (X' := σ u • X') (Z := Y) (Y := Y ⊔ QuaternionForms.img (σ y))
    (t := fun w : Fin s → Fin (d + 1) => σ (param 𝒜 τ (monomial (w ·)))) (q := fun w : Fin s → Fin (L / (d + 1) + 1) => σ (param 𝒜 τ (monomial ((d + 1) * w ·))))
    (fun _ _ => comm ..) (fun x m => ?_) (spans.trans (sup_le_sup_left (iSup₂_le fun w le => ?_) Y)) (fun i x o => ?_) ((real_smul_le _ bot_le).trans a)).mono le_rfl ?_
  · obtain ⟨p, rfl⟩ : ∃ p, σ (param 𝒜 τ p) = x := by obtain ⟨_, e⟩ | ⟨_, e⟩ := m <;> exact ⟨_, e⟩
    exact ⟨site p, fun _ => comm .., RIdeal.mem_stab_sup (mul_one (σ _) ▸ (maps _ 1 lies_one).2) (comm ..).mem_stab⟩
  · refine le_iSup₂_of_le (fun i => ⟨w i / (d + 1), Nat.lt_succ_of_le (Nat.div_le_div_right (le i))⟩) (fun i => .ofNat _ (w i)) ?_
    simp [← map_mul, ← monomial_add, Pi.add_def, Nat.div_add_mod]
  · replace o := o.mono (compl_subset_compl.2 l)
    obtain ⟨b, m, t, e⟩ := sec i
    refine ⟨fun w n => ?_, fun w n => Submodule.mem_sup_left ((maps _ x o).2 n)⟩
    simpa only [eq_add_of_sub_eq' e, map_add, map_mul, add_mul, mul_assoc] using
      Submodule.add_mem_sup (RIdeal.mul_mem_smul (σ u) (RIdeal.mem_colon.1 ((maps b x o).1 m n))) (Submodule.mem_sup_right (S := Y) (mul_mem_img (σ y) (σ t * x * w)))
  have few : ((L / (d + 1) + 1 : ℕ) : ℝ) ≤ 2 * L / (d + 1) := by
    rw [le_div_iff₀ (by positivity)]; norm_cast; linarith [Nat.div_mul_le_self L (d + 1)]
  rw [add_assoc ε ε', Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
  grw [few]
  refine add_le_add (add_le_add le_rfl ((real_le_add le_rfl).trans (add_le_add b (Rk_real_img _).le))) (le_of_eq ?_)
  rw [div_pow, mul_pow]; field_simp

end Grand.Lift
