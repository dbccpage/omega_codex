import Gln.GaussianModel.Arakelov.Places.NormDescent
import Gln.GaussianModel.Arakelov.Places.Rigidity
import Gln.GaussianModel.Arakelov.Places.GenericPlaces

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology GaussianVarieties GaussianVarieties.Pascal Function RankTwoForms.Planes Real Setting Ground
open Maass (ulim HasLim FieldUltrapower)
variable [Ground] {α : Type} [Finite α] {ε b : ℝ} {v : L.Place}

theorem rk_remote (h : Remote matrices v) {M : Width τ} [M.Linear] (𝔉 : Frame matrices M) (t a c) :
    rk (val v (step 𝔉.toActs (none, t)) ⊓ val v (step 𝔉.toActs (some 0, a)) ⊓ val v (step 𝔉.toActs (some 1, c))) ≤
      rk (step 𝔉.toActs (none, t) ⊓ step 𝔉.toActs (some 0, a) ⊓ step 𝔉.toActs (some 1, c)) := by
  choose! f value using fun a (m : Entries Adm a) => h (.act 𝔉 m)
  let 𝒜 : RankTwoForms.Planes.Acts M Adm (Fib v) :=
    { act := f
      act_one := (value _ .one).unique (𝔉.act_one ▸ .one)
      act_congr m e := (value _ m).unique (𝔉.act_congr m e ▸ value _ (m.congr e))
      act_add m n := (value _ (m.add n)).unique (𝔉.act_add m n ▸ (value _ m).add (value _ n))
      act_mul m n := (value _ (m.mul n (by simpa using M.poly))).unique (𝔉.act_mul m n ▸ (value _ m).comp (value _ n)) }
  have jet x e : HasValue (val v) (𝔉.jet Unit x e) (𝒜.jet Unit x e) := by
    have op {Λ : Lin} (𝒜 : RankTwoForms.Planes.Acts M Adm Λ) {ι : τ → Type} [∀ i, Fintype (ι i)] (A : Space M ι Unit) (a) : 𝒜.op A A a = 𝒜.act (A.part A a () ()) := by
      ext x; simp [RankTwoForms.Planes.Acts.op_apply]
    simp only [RankTwoForms.Planes.Acts.jet, RankTwoForms.Planes.Acts.oper, op]
    exact value _ (((IsOper.jet (.adm x) _).entries (Width.Linear.short.mul _)).part ..)
  have le m : val v (step 𝔉.toActs m) ≤ step 𝒜 m := fun x k => by
    obtain ⟨_ | p, t⟩ := m
    · refine 𝒜.mem_polys.2 (sub_eq_zero.1 ?_)
      simpa using ((jet 0 t).sub .one).mem (Y := ⊥) k fun u m => by simpa [sub_eq_zero] using 𝔉.mem_polys.1 m
    exact ⟨(step_one 𝒜).ge trivial, by simpa using (jet p t).mem (Y := ⊥) k fun u m => Lin.Map.mem_preimage.1 m.2⟩
  grw [rk_three, ← rk_tripod 𝒜 (clamp_mem t) (clamp_mem a).1 (clamp_mem c).1, ← le, ← le, ← le]; simp only [step_clamp_eq_step, le_rfl]

theorem Conj.alike {X Y : α → L.Sub Unit} {h} : Conj ε h X Y → Alike ε X Y
  | ⟨u, i, _, _, d⟩ => by
    simpa using Alike.of_map (A := X) (B := Y) u (rk_eq_zero.2 (u.injective_iff.1 i.1)).le fun a => by
      simpa only [u.preimage_image, u.injective_iff.1 i.1, sup_bot_eq] using (u.dist_preimage_le ..).trans (d a)

instance instHasLimRealUnitToFunValLineMatrices (f : ℝ → ℝ) (m) : HasLim fun t => val v (line matrices (f t) m) :=
  .of_on ((levels matrices).frame 1).finite.countable fun _ => on_val v (On.mono (on_step ..) (by simp [Levels.sites_frame]))

theorem exists_alike (remote : Remote matrices v) {𝒰 : Ultrafilter ℝ} (σ : PartialFieldEmb Kbar (FieldUltrapower 𝒰 (Fib v)))
    (lim : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Kbar X → σ X = ulim 𝒰 fun t => val v (flow t X)) (m : α → Mark) (pb : 0 < b) (pos : 0 < ε) :
    ∃ A : α → L.Sub Unit, (∀ a, Kbar (A a)) ∧ Alike ε (line matrices (log b) <| m ·) A ∧
      Alike (ε + ε) (fun a => ulim 𝒰 fun t => val v (line matrices (log b + t) (m a))) (σ <| A ·) := by
  obtain ⟨p, big, thin⟩ := ((eventually_ge_atTop 2).and ((tendsto_const_div_atTop_nhds_zero_nat (100 : ℝ)).eventually_le_const pos)).exists
  obtain ⟨n, size⟩ : ∃ n, n = 12 * (p ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, N0, fine⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_le_const
    (show 0 < min ε ((n : ℝ)⁻¹ ^ 2 / 13) by rw [size]; positivity))).exists
  have N0' : (0 : ℝ) < N := mod_cast N0
  let net (k : Option Bool × Fin (N + 1)) : Mark := (k.1.map (cond · 1 0), k.2 / N)
  obtain ⟨A, num, h⟩ := exists_translates (Sum.elim m net) pb (one_div_pos.2 N0')
  have mem a := field_le (num a).field
  have scale t : ((levels matrices).width (exp (log b + t))).scale = b * exp t := by rw [Levels.scale_width _ (exp_pos _), exp_add, exp_log pb]
  replace h t (𝔉 : Frame matrices ((levels matrices).width (exp (log b + t)))) : Conj (1 / N) (1 / N * exp t) (fun a => step 𝔉.toActs (Sum.elim m net a)) (flow t <| A ·) := by
    have e a : translate matrices t 1 (A a) = flow t (A a) := by
      simpa [galOf_flow, act_apply, galExt.one_apply (mem a)] using (act_eq (time t) (num a).field).symm
    simpa only [conj_one, e] using (h t 𝔉 (scale t)).comp (1, ·)
  refine ⟨(A <| .inl ·), fun _ => mem _, ?_, ?_⟩
  · have := ((h 0 ((levels matrices).frame _)).alike.comp .inl).mono (le_min_iff.1 fine).1
    simp only [(flow_spec (mem _)).1] at this; rwa [← add_zero (log b)]
  have lims a := hasLim_flow (v := v) (mem a)
  simp only [lim (mem _)]
  refine Alike.ulim 𝒰 (A := fun t a => val v (line matrices (log b + t) (m a))) (B := fun t a => val v (flow t (A (.inl a)))) ?_
  have calm i j k : ∀ᶠ t in 𝒰, rk (val v (flow t (A i)) ⊓ val v (flow t (A j)) ⊓ val v (flow t (A k))) < rk (A i ⊓ A j ⊓ A k) + 1 / N :=
    (Maass.tendsto_rk_ultralimit 𝒰 _).eventually_lt_const (by
      rw [← σ.rk_eq (X := A i ⊓ _ ⊓ _) (by simp [Class.inf, mem])]; simp [-PartialRankEmbedding.rk_eq, Class.inf, mem, lim (mem _), N0])
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (calm i j)] with t calm
  let 𝔊 := (levels matrices).frame (exp (log b + t))
  obtain ⟨u, bij, -, -, d⟩ := h t 𝔊
  obtain ⟨S, c, lies⟩ := exists_on u.graph
  obtain ⟨𝔉, dis⟩ := Frame.exists_fresh ((levels matrices).width (exp (log b + t))) matrices (c.union 𝔊.finite.countable)
  rw [Set.disjoint_union_left] at dis
  let y : L.Sub Unit →o (Fib v).Sub Unit := ⟨fun X => val v (u.image X), fun _ _ l => (val v).mono (u.image_mono l)⟩
  have fix m : y (step 𝔉.toActs m) = val v (step 𝔉.toActs m) := congrArg (val v ·) (image_eq_self bij.1 (On.indep lies (on_step ..) dis.1))
  have key := Keeps.alike (y := y) (S := 𝔉.sites) (fun X => ((val v).rk_eq _).trans (u.rk_image_eq X bij.1)) big size dis.2.symm
    ⟨fun m => fix m ▸ on_val v (on_step ..), fun _ _ _ => by simp only [fix]; exact (rk_remote remote ..).trans (le_add_of_nonneg_right (by positivity))⟩
    ⟨fun m => on_val v (Class.HasMap.image (On.compl lies dis.1.symm) (On.compl (on_step ..) dis.2.symm)), fun s a c => by
      have near (o : Option Bool) s : ∃ i, dist (u.image (step 𝔊.toActs (o.map (cond · 1 0), s))) (flow t (A i)) ≤ 1 / N + 1 / N := by
        refine ⟨.inr (o, ⟨⌊clamp s * N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith [(clamp_mem s).2]))⟩), (dist_triangle ..).trans (add_le_add ?_ (d _))⟩
        dsimp only [Sum.elim_inr, net]
        grw [u.dist_image_le, ← step_clamp_eq_step, dist_step, sub_div' N0'.ne', abs_div, abs_of_pos N0', Nat.abs_sub_floor_le (mul_nonneg (clamp_mem s).1 N0'.le)]
      have three {Λ : Lin} [Ranked Λ] {a b c a' b' c' : Λ.Sub Unit} {e} (i : dist a a' ≤ e) (j : dist b b' ≤ e) (k : dist c c' ≤ e) :
        |rk (a ⊓ b ⊓ c) - rk (a' ⊓ b' ⊓ c')| ≤ e + e + e := by grw [abs_rk_sub_le, dist_inf_inf, dist_inf_inf, i, j, k]
      obtain ⟨i, p⟩ := near none s; obtain ⟨j, q⟩ := near (some false) a; obtain ⟨k, r⟩ := near (some true) c
      have h₁ := (abs_le.1 (three p q r)).1
      have h₂ := (abs_le.1 (three (((val v).dist_le ..).trans p) (((val v).dist_le ..).trans q) (((val v).dist_le ..).trans r))).2
      rw [← image_inf bij.1, ← image_inf bij.1, u.rk_image_eq _ bij.1, ← PHom.map_inf _ (mem i) (mem j), ← PHom.map_inf _ (Class.inf _ (mem i) (mem j)) (mem k),
        (flow t).rk_eq (by simp [Class.inf, mem])] at h₁
      simp only [Option.map, cond, show ∀ X, y X = val v (u.image X) from fun _ => rfl] at h₁ h₂ ⊢
      linarith [calm i j k, (le_min_iff.1 fine).2]⟩
  simp only [fix] at key
  exact ((((alike_line_point 𝔉 (point v) (exact_val v) (Levels.scale_width _ (exp_pos _))).symm.trans key).comp m).trans
    (.of_dist fun a => ((val v).dist_le ..).trans (d (.inl a)))).mono (by linarith [(le_min_iff.1 fine).1])

theorem wandering (remote : Remote matrices v) (free : periods v = ⊥) : IsWanderingPlace v := by
  refine ⟨remote, fun {ι _ X Y} x y => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_, fun {Λ α β} _ _ _ _ A b ε pb pos => ?_⟩
  · obtain ⟨σ, lim⟩ := exists_generic free le
    have := hasLim_flow (v := v) x; have := hasLim_flow (v := v) y
    rw [← σ.dist_eq x y, lim x, lim y]; exact Maass.tendsto_dist_ultralimit 𝒰 _ _
  obtain ⟨J, _, s, A, rfl⟩ := exists_finite A
  rw [germs, lineRank_eq A s id pb]
  have key : Tendsto (fun t => formRank A (fun j => name (s j).1) (fun j => val v (line matrices (log b + t) (markOf s j))) fun c => val v (flow t (graphIn c))) atBot
      (𝓝 (formRank A (fun j => name (s j).1) (line matrices (log b) <| markOf s ·) graphIn)) := (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => by
    obtain ⟨σ, lim⟩ := exists_generic free le
    have (c : F) := hasLim_flow (v := v) (graphIn_mem c)
    rw [← formRank_map A _ _ _ σ graphIn_mem (Y := fun j => ulim 𝒰 fun t => val v (line matrices (log b + t) (markOf s j))) fun K k => ?_]
    · simp only [lim (graphIn_mem _)]; exact GaussianVarieties.Pascal.tendsto_formRank A _ 𝒰 _ _
    refine eq_of_forall_dist_le fun ε pos => ?_
    obtain ⟨e, e0, small⟩ := exists_pos_mul_lt pos (3 * Nat.card ((α × β) × J × Bool))
    obtain ⟨B, mem, p, q⟩ := exists_alike remote σ lim (markOf s) pb e0
    replace p := (p.comp (Prod.snd (α := α × β))).dist_meet (fun j => name (s j.2.1).1) K
    replace q := (q.comp (Prod.snd (α := α × β))).dist_meet (fun j => name (s j.2.1).1) (σ K)
    rw [meet_map σ (fun _ => mem _) k] at q
    exact ((dist_triangle_right ..).trans (add_le_add q p)).trans (by linarith)
  filter_upwards [Metric.tendsto_nhds.1 key ε pos] with t near n P ratio off
  have e (y : F) : (toMap (toOps (actOp (time t) y))).graph = flow t (graphIn y) := by simp [act_apply, galExt.one_apply]
  refine near.le.trans_eq' (congrArg (dist · _) (.symm (.trans ?_ ((relRank_legs A s (point v) (exact_val v) (toMap <| toOps <| actOp (time t) ·) P (fun _ => log b + t)
    (by rwa [exp_add, exp_log pb]) fun p q c k => e c ▸ (flow t).on (graphIn_mem c) (Ground.lies_iff.1 (off p q c (by simp [k])))).trans ?_))))
  · unfold rankAt; congr! 3 with p q; simp only [Matrix.map_apply]; cases A p q <;> rfl
  simp only [point_apply, e]

end Arakelov.Places
