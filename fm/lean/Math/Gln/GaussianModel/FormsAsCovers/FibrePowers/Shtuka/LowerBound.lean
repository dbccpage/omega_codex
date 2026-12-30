import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Entropy
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Stepanov

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Grand Grand.Count Grand.Growth Filter Topology Real Finset
open Grand.Variety (late)

theorem log_le_linear {η x : ℝ} (p : 0 < η) (q : 0 < x) : log x ≤ η * x - log η := by linarith [log_le_self (mul_pos p q).le, log_mul p.ne' q.ne']

theorem _root_.Grand.Setting.isSharp {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) : 𝓖.factor.IsSharp := by
  refine ⟨Sht.IsTame.one, fun _ => Sht.IsTame.flow _, fun ⟨A, ne, a, e⟩ => e ▸ Lower.isFinite_sys (over_top.2 ne) a.2.bdl _, fun {ε} ε0 => ?_⟩
  obtain ⟨d, ed⟩ : ∃ d : ℝ, (2 * frank n : ℕ) = d := ⟨_, rfl⟩
  have d2 : (2 * (frank n - 1) : ℕ) = d - 2 := by rw [← ed, Nat.cast_mul, Nat.cast_pred (fieldRank_pos n)]; push_cast; ring
  have d0 : 0 ≤ d := ed ▸ by positivity
  obtain ⟨j, near, j0⟩ := ((((((tendsto_const_div_atTop_nhds_zero_nat (21 : ℝ)).add_const 1).pow 2).mul_const (d + ε / 2)).eventually_le_const (u := d + ε)
    (by simpa)).and (eventually_gt_atTop 0)).exists
  replace near : (21 + j) ^ 2 * (d + ε / 2) ≤ j ^ 2 * (d + ε) := by grw [← near]; exact le_of_eq (by field_simp)
  refine ⟨(21 + j) ^ 2 * (5 + countExp n), ?_⟩
  rintro _ ⟨A, ne, tame, rfl⟩ q q1
  obtain ⟨Y, lip, gives⟩ := tame.1
  have ⟨q0, lq⟩ := And.intro (one_pos.trans q1) (log_pos q1)
  obtain ⟨K, count, K1, big⟩ := ((eventually_forall_ge_atTop.2 ((gives.isCounted lip ne).and (ent_le_of_counts gives ne (Sht.finiteOnLegs tame) j0))).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (log q)))).exists
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (mul_pos (half_pos ε0) lq) (5 + countExp n)
  have ρ : 0 ≤ -log (1 - rk A) := neg_nonneg.2 (log_nonpos (corank_pos ne).le (by simp))
  refine ⟨2 + (21 + j) ^ 2 * (5 + countExp n) * (log K - log η) + 32 * j ^ 4 * -log (1 - rk A) + (d + ε) * log q * j ^ 2, fun l r r0 => ?_⟩
  obtain ⟨a, a0, lo, hi⟩ : ∃ a, 0 < a ∧ l ≤ a * (j * j) ∧ a * (j * j) ≤ l + j * j := ⟨l / (j * j) + 1, Nat.succ_pos _,
    by linarith [Nat.lt_div_mul_add (a := l) (mul_pos j0 j0)], by linarith [l.div_mul_le_self (j * j)]⟩
  have ⟨_, _⟩ := And.intro (NeZero.of_pos a0) (NeZero.of_pos r0)
  have ⟨a1, r1⟩ : (1 : ℝ) ≤ a ∧ (1 : ℝ) ≤ r := ⟨Nat.one_le_cast.2 a0, Nat.one_le_cast.2 r0⟩
  obtain ⟨F⟩ := Factors.nonempty (Fin a × Fin r) Y.countable
  have le : K ≤ K * (a * r) := by grw [← a1, ← r1]; simp
  have card : Fintype.card (Fin a × Fin r) ≤ K * (a * r) := by grw [← K1]; simp
  have mem (i : Fin a × Fin r) : q ^ i.1.1 ∈ Set.Icc 1 (q ^ a) := ⟨one_le_pow₀ q1.le, pow_le_pow_right₀ q1.le i.1.2.le⟩
  have h := (count _ le).2 F (ξ := fun i => log (q ^ i.1.1)) (u := log (q ^ a)) (ν := (K * (a * r)) ^ countExp n * (q ^ a) ^ (2 * (frank n - 1))) card
    (fun i => ⟨log_nonneg (mem i).1, log_le_log (by positivity) (mem i).2⟩) (by grw [← le, ← K1, ← q1.le]; simp) le_rfl (inv_le_one_of_one_le₀ (K1.trans le))
    (inv_mul_eq_div (K * (a * r)) _ ▸ (count _ le).1 F _ (q ^ a) card (by grw [log_pow, big, ← r1]; linarith) fun i => by rw [exp_log (by positivity)]; exact mem i)
  have o := over_top (k := Sht.consts _ n).2 ne
  have eq : (Sht.scaling _ n).run (∏ i : Fin a × Fin r, sys ⊤ (Sht.flow _ n (log (q ^ i.1.1)) A)) (q ^ a) (j * j) = (Sht.scaling _ n).run (sys ⊤ A) q (a * (j * j)) ^ r := by
    rw [← Scaling.run_run _ q0]; simp [Scaling.run, Fintype.prod_prod_type, prod_range, ← prod_pow]
  rw [exp_log (by positivity), eq] at h
  grw [(inv_mul_le_one₀ (by positivity)).2 card] at h
  refine le_trans ?_ (h.trans ?_)
  · rw [Scaling.run, Scaling.run, ← prod_range_mul_prod_Ico _ lo, mul_pow]
    exact ent_le_mul 𝓖.stable.rich (.pow (.prod fun _ _ => Scaling.over_flow _ _ o) _) (.pow (.prod fun _ _ => Scaling.over_flow _ _ o) _)
  simp (disch := positivity) only [log_mul, log_pow, d2, ed]
  rify at hi
  linear_combination (21 + j : ℝ) ^ 2 * ((5 + countExp n : ℝ) * log_le_linear η0 (one_pos.trans_le a1) + (a : ℝ) * small.le) + a * log q * near + (d + ε) * log q * hi

theorem ent_one {Ω : Lin} [Tensor Ω] [Complete Ω] (k : SubField Ω) : ent k 1 = 0 := by
  rw [(Varieties.Printed.Counting.eq_14_3 (.one (F := ⊤))).2, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (g := fun x => x ^ (-2 : ℝ)) fun x (l : 1 < x) => by
    simp [Sys.hull_one (zero_le_one.trans l.le), l.le], integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

theorem exists_run_ent {𝓕 : Factor} (h : 𝓕.IsSharp) {e : ℝ} (lt : e < 𝓕.d) : ∀ᶠ q in atTop, ∃ V, 𝓕.𝒯 V ∧ ∀ a : ℕ, e * (a * log q) ≤ ent 𝓕.k (𝓕.φ.run V q a) := by
  obtain ⟨C, gains⟩ := exists_gains h
  obtain ⟨c, le⟩ := Sizes.Gains.ent_le (k := 𝓕.k) 𝓕.d C
  filter_upwards [eventually_ge_atTop 2, (tendsto_log_atTop.atTop_mul_const (sub_pos.2 lt)).eventually_ge_atTop (c + 𝓕.d * log (2 * C + 1))] with q two big
  have q0 : 0 < q := by positivity
  obtain ⟨V, tame, v, g⟩ := gains q q0
  have size : ∀ a, 𝓕.H.Size (𝓕.φ.run V q a) (q ^ a * (2 * C + 1)) := Nat.rec (by rw [Scaling.run_zero]; exact Sizes.Size.one.mono (by positivity)) fun a ih => by
    rw [Scaling.run_succ]
    exact (ih.mul (v.flow 𝓕.stable.scales (pow_pos q0 a))).mono (by rw [pow_succ]; linear_combination q ^ a * ((C + 1 : ℝ) * two + zero_le_one (α := ℝ)))
  refine ⟨V, tame, Nat.rec (by simp [ent_one]) fun a ih => ?_⟩
  have step := le _ _ _ _ (2 * C + 1) 𝓕.stable.rich g (by simp) (((size a).flow 𝓕.stable.scales (inv_pos.2 (pow_pos q0 a))).mono (inv_mul_cancel_left₀ (by positivity) _).le)
  rw [← 𝓕.φ.ent_flow (q ^ a) ((𝓕.φ.over_flow _ (size a).over).mul v.over), map_mul, 𝓕.φ.flow_flow (by positivity) (by positivity), mul_inv_cancel₀ (by positivity),
    Scaling.flow_one, 𝓕.φ.ent_flow _ (size a).over, ← Scaling.run_succ, log_div q0.ne' (by positivity)] at step
  push_cast; linarith

section
variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k k' : SubField Ω} {X Y : Sys Ω} {x y η c : ℝ} {p : ℕ}

theorem above_le_map {σ : SitedFieldEmbedding F Ω} (h : ∀ C : Ω.Sub Unit, k C → ∃ C₀, k₀ C₀ ∧ σ C₀ = C) (X : Sys F) (x) : above k₀ X x ≤ above k (sysMap σ X) x := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [above, sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
  have ⟨_, _⟩ := And.intro (exc_nonneg N A) (show Nonempty {K : Ω.Sub Unit // k K} from ⟨_, k.top⟩)
  gcongr ?_ / _ / _
  refine le_ciInf fun C => ?_
  obtain ⟨C₀, c, e⟩ := h C C.2
  simpa only [← e, Emb.excess_hom_eq] using rawHull_le (exp_nonneg x) c

variable [Complete Ω]

theorem hasRelations_of_above (o : X.Over k ⊤) (h : above k X x ≤ η) : HasRelations k X (exp x) η := by
  obtain ⟨K, σ, sub, ⟨z, -⟩, rank, size, -⟩ := exists_minimiser o (exp_nonneg x)
  have pos := o.pos
  have := nonneg_of_mul_nonneg_left (size ▸ (sub_nonneg.2 sub.rank_le).trans sub.rank_sub_le) pos
  refine ⟨K, sub, ?_, ?_⟩
  · rw [size]; gcongr; linarith [Sys.hull_le o.source (exp_nonneg x), mul_nonneg (exp_nonneg x) z]
  · rw [rank]; gcongr; exact ((le_div_iff₀ (exp_pos x)).2 (by linarith)).trans h

theorem above_tower (r : k.Rich) (r' : k'.Rich) (le : k ≤ k') (e : X.Over k k') (o : Y.Over k ⊤) (full : exp x ≤ X.hull k (exp x)) : above k' Y y ≤ above k (X * Y) (x + y) := by
  grw [above_le_mul r' (o.mono le le_rfl) (e.mono le le_top), mul_comm Y]
  obtain ⟨M, A, N, B, S, -, m, a, n, b, rfl, rfl⟩ := Sys.exists_pair X Y
  have ⟨⟨km, ka, p⟩, kn, _, q⟩ := And.intro (Sys.over_sys.1 e) (Sys.over_sys.1 o)
  have c : (sys N ⊥).Over k ⊤ := Sys.over_sys.2 ⟨kn, trivial, q.trans_le (excess_mono₃ le_rfl bot_le)⟩
  have pos := (e.top.mul c).pos
  replace full := full.trans (Sys.hull_le_mul r e.source c (exp_nonneg x))
  rw [sys_mul m a n (Class.bot _), sup_bot_eq] at full pos
  rw [Sys.hull_sys, le_div_iff₀ (by simpa using pos)] at full
  obtain ⟨C, i⟩ : ∃ C, IsMinimiser k (exp (x + y)) (M ⊓ N) (A ⊔ B) C := ⟨_, isMinimiser (k.inf km kn) (exp_nonneg _) _⟩
  have h₁ := full.trans (rawHull_le (exp_nonneg x) (k.inf i.mem (k.inf km kn)))
  have h₂ := rawHull_le (N := M ⊓ N) (A := A ⊔ B) (exp_nonneg y) (k'.sup (le (k.inf i.mem (k.inf km kn))) ka)
  have h₃ : exc (M ⊓ N) A = exc (M ⊓ N) (C ⊓ (M ⊓ N) ⊔ A) + exc (C ⊓ (M ⊓ N)) A := by simp only [exc, ← sup_assoc, sup_of_le_left (inf_le_right (a := C))]; ring
  grw [excess_inf_le₂ (M ⊓ N) C, excess_self₃] at h₁
  grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left (a := A)), excess_mono₃ (inf_le_left (a := C)) (le_refl (A ⊔ B))] at h₂
  rw [sys_mul m a n b, above, above, Sys.hull_sys, Sys.hull_sys, div_right_comm, div_right_comm _ (exc _ _), i.eq, exp_add]
  refine div_le_div_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_) (exc_nonneg ..)
  linear_combination exp x * exp y * h₂ + exp y * (h₁ - exp x * h₃)

def Fast (k : SubField Ω) (X : ℕ → Sys Ω) (e : ℝ) : Prop := ∃ η > 0, ∃ b, ∀ᶠ a : ℕ in atTop, η ≤ above k (X a) (e * a + b)

omit [Complete Ω] in
theorem Fast.map {σ : SitedFieldEmbedding F Ω} (h : ∀ C : Ω.Sub Unit, k C → ∃ C₀, k₀ C₀ ∧ σ C₀ = C) {X e} : Fast k₀ X e → Fast k (sysMap σ <| X ·) e
  | ⟨η, z, b, l⟩ => ⟨η, z, b, l.mono fun _ l => l.trans (above_le_map h ..)⟩

omit [Complete Ω] in
theorem Fast.mono {X e e'} (le : e' ≤ e) : Fast k X e → Fast k X e' | ⟨η, z, b, l⟩ => ⟨η, z, b, l.mono fun _ l => l.trans (above_anti (by gcongr))⟩

theorem Fast.mul (r : k.Rich) (r' : k'.Rich) (le : k ≤ k') {X Y : ℕ → Sys Ω} (x : ∀ a, (X a).Over k k') (y : ∀ a, (Y a).Over k ⊤) {e e'} :
    Fast k X e → Fast k' Y e' → Fast k (X * Y) (e + e') := by
  refine fun ⟨η, z, b, h⟩ ⟨η', z', b', h'⟩ => ⟨η / 2 * η', by positivity, b + log (η / 2) + b', (h.and h').mono fun a ⟨h, h'⟩ => ?_⟩
  obtain ⟨K, σ, sub, ⟨σ0, -⟩, rank, -, full, tangent⟩ := exists_minimiser (x a).top (exp_nonneg (e * a + b + log (η / 2)))
  have big : η / 2 ≤ σ := by
    have := ((le_div_iff₀ (exp_pos _)).1 h).trans (tangent _ (exp_nonneg _))
    grw [Sys.hull_le (x a).source (exp_nonneg _), sub_le_self _ (exp_nonneg _), exp_add _ (log _), exp_log (half_pos z)] at this
    exact le_of_mul_le_mul_left (by linarith) (exp_pos (e * a + b))
  obtain ⟨o, full⟩ := full (by linarith)
  have o' : K.Over k k' := by obtain ⟨C, N, A, c, -, rfl, e⟩ := sub; exact Sys.over_sys.2 ⟨c, (Sys.over_sys.1 (e ▸ x a)).2.1, (Sys.over_sys.1 o).2.2⟩
  grw [big, h', above_tower r r' le o' (y a) full, above, ← mul_div_assoc, share_mul_hull_le sub (x a).top rank.ge (y a) (exp_nonneg _)]
  exact above_anti (by linarith)

end

variable {J : Type} [Fintype J] {𝓕 : J → Factor} {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {φ : Powers.Flow k} {𝓚 : Compositum 𝓕 φ}

theorem fast_of_ent (ψ : Scaling k) {V : Sys Ω} {e e' q : ℝ} (o : V.Over k ⊤) (q1 : 1 < q) (z : 0 ≤ e') (lt : e' < e) (h : ∀ a : ℕ, e * (a * log q) ≤ ent k (ψ.run V q a)) :
    Fast k (ψ.run V q) (e' * log q) := by
  have lq := log_pos q1
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 lt) lq) (log (V.size / V.rank))
  refine ⟨η, η0, 0, ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 small)).eventually_gt_atTop 1).mono fun a big => not_lt.1 fun few => ?_⟩
  have o := ψ.over_run o q a
  have := (hasRelations_of_above o few.le).ent_le o (one_le_exp (by positivity))
  rw [log_exp, Scaling.size_run, Scaling.rank_run, ← div_pow, log_pow] at this
  linarith [h a]

omit [Complete Ω] in
theorem run_pow (ψ : Scaling k) (V : Sys Ω) (q a) (p : ℕ) : ψ.run (V ^ p) q a = ψ.run V q a ^ p := by simp [Scaling.run, prod_pow]

theorem le_dim_of_fast (sharp : ∀ j, (𝓕 j).IsSharp) {R} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (N : tame sharp) {q e : ℝ} (q1 : 1 < q)
    (h : Fast k (fun a => 𝓚.prod fun j => (𝓕 j).φ.run (N.1 j) q a) (e * log q)) : e ≤ 𝓢.D := by
  obtain ⟨η, z, b, h⟩ := h
  obtain ⟨p, c, amp⟩ := exists_amplifies z
  refine le_dim_of_run sharp 𝓢 (b := c - b) (N ^ p).2 q1 (h.mono fun a h => ?_)
  have := amp.le_level 𝓢.rich (𝓚.over_prod fun j => (𝓕 j).φ.over_run (Tame.over N j) q a) h
  simp only [← map_pow, Pi.pow_def, ← run_pow, SubmonoidClass.coe_pow] at this ⊢; linarith

theorem le_dim (sharp : ∀ j, (𝓕 j).IsSharp) {R} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (i : J) (same : ∀ C : Ω.Sub Unit, k C → ∃ C₀, (𝓕 i).k C₀ ∧ 𝓚.emb i C₀ = C) :
    (𝓕 i).d ≤ 𝓢.D := le_of_forall_lt_imp_le_of_dense fun e lt => (le_total e 0).elim (·.trans 𝓢.nonneg) fun z => by
  classical
  obtain ⟨e', l, l'⟩ := exists_between lt
  obtain ⟨q, q1, V, v, h⟩ := ((eventually_gt_atTop 1).and (exists_run_ent (sharp i) l')).exists
  refine le_dim_of_fast sharp 𝓢 ⟨Pi.mulSingle i V, (Function.forall_update_iff _ fun j => (𝓕 j).𝒯).2 ⟨v, fun j _ => (sharp j).one⟩⟩ q1 ?_
  convert (fast_of_ent _ ((sharp i).size v).choose_spec.over q1 z l h).map same using 2 with a
  rw [funext (Pi.apply_mulSingle (fun j N => (𝓕 j).φ.run N q a) (by simp [Scaling.run]) i V), 𝓚.prod_single]

end FormsAsCovers.Powers.Shtuka
