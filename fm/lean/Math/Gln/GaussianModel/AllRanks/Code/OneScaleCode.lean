import Gln.GaussianModel.AllRanks.Code.GenericCode
import Gln.GaussianModel.AllRanks.Code.Matching

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent Maass RamanujanBound Lin.Sub Finset

variable {L : Lin} [Tensor L] {c J A K ι κ : Type} [Fintype c] [Fintype A] [Fintype K] [DecidableEq K] [Fintype J] [Finite ι] [Finite κ] {S T : Set Site}
  {V : Finset (c → Op L)} {X : L.Sub c} {η ε : ℝ}

theorem exists_smoothing (level : K → ℕ) {f : A → Finset K → ℝ} {M : ℝ} (M0 : 0 < M) (mono : ∀ a, Monotone (f a)) (bound : ∀ a s, f a s ≤ f a ∅ + M)
    [Nonempty A] (l₁ m : ℕ) (many : ∀ l < m, 2 ^ (4 * l + l₁) ≤ #{k | level k = 4 * l + l₁}) :
    ∃ (s : Finset K) (k : Fin m → K) (G : Finset A), Fintype.card A ≤ 2 * #G ∧ ∀ l, k l ∉ s ∧ level (k l) = 4 * l + l₁ ∧
      ∀ a ∈ G, f a (insert (k l) s) - f a s ≤ 8 * M / 2 ^ l₁ / 8 ^ l.1 := by
  have p : 0 < Fintype.card A * M := by positivity
  obtain ⟨s, max⟩ := Finite.exists_max fun s => ∑ a, f a s - ∑ k ∈ s, 2 * (Fintype.card A * M) / 2 ^ level k
  have ex (l : Fin m) : ∃ k, level k = 4 * l + l₁ ∧ k ∉ s := by
    by_contra! h
    have := max ∅
    grw [bound _ s, ← sum_le_sum_of_subset_of_nonneg (s := {k | level k = 4 * l + l₁}) (t := s) (by grind) (by intros; positivity)] at this
    rw [sum_congr (s₁ := {k | level k = _}) rfl fun k m => by rw [(mem_filter.1 m).2], sum_const, nsmul_eq_mul] at this
    grw [← many l l.2] at this; simp [sum_add_distrib, mul_div_cancel₀] at this; linarith
  choose k lev new using ex
  let g (a) := ∑ l : Fin m, 8 ^ l.1 * (f a (insert (k l) s) - f a s)
  have nn (a) (l : Fin m) : 0 ≤ 8 ^ l.1 * (f a (insert (k l) s) - f a s) := mul_nonneg (by positivity) (sub_nonneg.2 (mono a (subset_insert ..)))
  refine ⟨s, k, univ.filter (g · ≤ 8 * M / 2 ^ l₁), ?_, fun l => ⟨new l, lev l, fun a h =>
    (le_div_iff₀' (by positivity)).2 ((single_le_sum (fun l _ => nn a l) (mem_univ l)).trans (mem_filter.1 h).2)⟩⟩
  have total : ∑ a, g a ≤ Fintype.card A / 4 * (8 * M / 2 ^ l₁) * ∑ l ∈ range m, (1 / 2) ^ l := by
    rw [sum_comm, sum_range, mul_sum]; gcongr with l
    have := max (insert (k l) s)
    rw [sum_insert (new l), lev] at this; rw [← mul_sum, sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * (Fintype.card A * M) / 2 ^ (4 * l + l₁) by linarith) (by positivity)).trans_eq ?_
    rw [show (8 : ℝ) ^ l.1 = (2 ^ 3) ^ l.1 by norm_num, ← pow_mul, div_pow]; field_simp; ring
  have bad := ((card_nsmul_le_sum {a | ¬g a ≤ 8 * M / 2 ^ l₁} g _ fun a h => le_of_not_ge (mem_filter.1 h).2).trans
    (sum_le_univ_sum_of_nonneg fun a => sum_nonneg fun l _ => nn a l)).trans total
  grw [sum_geometric_two_le, nsmul_eq_mul, mul_right_comm _ _ (2 : ℝ), mul_le_mul_iff_left₀ (by positivity)] at bad
  have := card_filter_add_card_filter_not (s := univ) (g · ≤ 8 * M / 2 ^ l₁)
  rw [card_univ] at this; rify at this ⊢; linarith

def mulBy (V : Finset (c → Op L)) (X : L.Sub c) : L.Sub c := V.sup fun u => (act u).image X

omit [Tensor L] in
theorem mulBy_le {Y} : mulBy V X ≤ Y ↔ ∀ u ∈ V, ∀ x ∈ X, (fun v => u v (x v)) ∈ Y := by
  simp only [mulBy, Finset.sup_le_iff, Lin.Map.image_le_iff]; simp [SetLike.le_def]

omit [Tensor L] in
theorem mem_mulBy {u x} (m : u ∈ V) (h : x ∈ X) : (fun v => u v (x v)) ∈ mulBy V X := mulBy_le.1 le_rfl u m x h

omit [Tensor L] in
theorem mulBy_mem {P : Class L} (h : ∀ u ∈ V, ∀ v, P (u v).graph) (x : P X) : P (mulBy V X) := P.finsetSup fun u m => (hasMap_act (h u m)).image x

def code (V : Finset (c → Op L)) : L.Sub c := mulBy V ((⊤ : L.Sub Unit).map (.pull fun _ => ()))

theorem Gaps.mono {I : Type} [Fintype I] {P : I → L.Sub c} (h : Gaps ε P) (p : 0 < ε) (l : ε ≤ η) : Gaps η P := fun w =>
  (h w).trans (mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_right (le_trans (by positivity) (h w)) p))

variable [Complete L] [Products L]

theorem exists_choice {R : L.Sub (ι ⊕ κ)} (total : ∀ x, ∃ y, R.Rel x y) (cT : T.Countable) (o : On Tᶜ R) :
    ∃ f : L.Map ι κ, On Tᶜ f.graph ∧ ∀ x, R.Rel x (f x) := by
  obtain ⟨C, -, oC, i⟩ := (Products.out (L := L)).rich.exists_isCompl_off (X := R.comap .inr) auxiliaryOperator_top cT ((On _).comap o)
  have mem {x y} : (R ⊓ C.comap .snd).Rel x y ↔ R.Rel x y ∧ y ∈ C := by simp [Lin.Sub.Rel]
  let f := Lin.Map.ofGraph (R ⊓ C.comap .snd) (top_unique fun x _ => by
    obtain ⟨y, r⟩ := total x
    obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 (i.sup_eq_top.ge (mem_top (x := y)))
    exact mem_map_fst.2 ⟨b, mem.2 ⟨by simpa using r.sub (mem_comap_inr.1 m), n⟩⟩)
    (bot_unique fun y m => i.inf_eq_bot.le ((mem.1 (mem_comap_inr.1 m)).imp_left mem_comap_inr.2))
  have e : f.graph = _ := Lin.Map.graph_ofGraph ..
  exact ⟨f, e ▸ (On _).inf o ((On _).comap oC), fun x => (mem.1 (e ▸ Lin.Map.rel_graph.2 rfl)).1⟩

theorem exists_scale (cluster : c → ℕ) (rich : ∀ k, (1 - ε) * #{v | cluster v = k} ≤ rankAt {v | cluster v = k} (code V)) (cT : T.Countable)
    (o : ∀ u ∈ V, ∀ v, On Tᶜ (u v).graph) : ∃ s : Scale L Tᶜ c, s.cluster = cluster ∧ ∀ X, On T X → X ≤ mulBy V X →
      exc (spread s.u X) (mulBy V X) ≤ ε * Fintype.card c := by
  classical
  have oC : On Tᶜ (code V) := mulBy_mem o ((On _).map (Class.top _))
  obtain ⟨G⟩ : Nonempty (Grading L c) := inferInstance
  let C (k : ℕ) := code V ⊔ axes (↑({v | cluster v = k} : Finset c))ᶜ
  have oC (k) : On Tᶜ (C k) := (On _).sup oC (axes_mem ..)
  choose Z _ oZ compl using fun v => (Products.out (L := L)).rich.exists_isCompl_off auxiliaryOperator_top cT (G.mem _ v (oC (cluster v)))
  have out {k v} (n : cluster v ≠ k) : G.piece v (C k) = ⊤ := top_unique (le_trans (by simp [G.piece_axes, n]) ((G.piece v).mono le_sup_right))
  have small : ∑ v, (rk (Z v) - ε) ≤ 0 := by
    rw [← sum_fiberwise_of_maps_to fun v => mem_image_of_mem cluster]; refine sum_nonpos fun k _ => ?_
    have a : ∑ v with cluster v = k, rk (Z v) + rk (C k) = ∑ _ : c, 1 := by
      rw [← G.grades.rk_eq (C k), sum_filter, ← sum_add_distrib]; congr! 1 with v
      obtain rfl | n := eq_or_ne (cluster v) k; exacts [by simpa using rk_add_of_isCompl (compl v).symm, by simp [n, out n]]
    have b := rich k
    rw [rankAt, exc, rk_axes] at b; nth_rw 2 [← coe_compl] at b
    rw [Set.ncard_coe_finset, card_compl, Nat.cast_sub (card_le_univ _)] at b
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at a ⊢; linarith
  have top (k) : C k ⊔ RamanujanBound.diag Z = ⊤ := eq_of_le_of_rk_le le_top <| by
    rw [← G.grades.rk_eq, ← G.grades.rk_eq (_ ⊔ _)]; gcongr 3 with v
    grw [← Flag.Map.le_sup, G.piece_diag]; obtain rfl | n := eq_or_ne (cluster v) k; exacts [by simp [(compl v).sup_eq_top], by simp [out n]]
  let F : L.Map V c := ∑ u : V, (act u.1).comp (.ofMat (.pull fun _ => u))
  have range : code V ≤ F.range := mulBy_le.2 <| by
    rintro u m _ ⟨a, -, rfl⟩
    exact Lin.Map.mem_image.2 ⟨Pi.single ⟨u, m⟩ (a ()), trivial, by
      rw [Lin.Map.sum_apply, Fintype.sum_eq_single ⟨u, m⟩ fun _ n => by simp [n]]; simp⟩
  have ex (v) : ∃ g : V → Op L, (∀ u, Lies Tᶜ (g u)) ∧ ∀ a w, cluster w = cluster v → (fun _ => (if w = v then a else 0) - ∑ u : V, u.1 w (g u a)) ∈ Z w := by
    let δ : Mat Unit c := .of fun x w => if w = v then x () else 0
    obtain ⟨f, of, rel⟩ := exists_choice (R := ((Lin.Map.ofMat δ).comp (.ofMat .fst) - F.comp (.ofMat .snd)).preimage
      (axes (↑({w | cluster w = cluster v} : Finset c))ᶜ ⊔ RamanujanBound.diag Z)) (fun x => by
        obtain ⟨a, m, b, n, e⟩ := Lin.Sub.mem_sup.1 (((sup_assoc ..).symm.trans (top (cluster v))).ge (mem_top (x := δ.app x)))
        obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (range m)
        exact ⟨y, by simpa [Lin.Sub.Rel, ← e] using n⟩) cT
      (Class.HasMap.preimage (.sub (.comp (.ofMat _) (.ofMat _)) (.comp (.sum fun u _ => .comp (hasMap_act (o _ u.2)) (.ofMat _)) (.ofMat _)))
        ((On _).sup (axes_mem ..) (diag_mem _ oZ)))
    choose g graph app using fun u : V => exists_op ((Lin.Map.ofMat (.pull fun _ => u)).comp f)
    refine ⟨g, fun u => Op.lies_iff.2 (graph u ▸ Class.HasMap.comp (.ofMat _) of), fun a w e => ?_⟩
    obtain ⟨x, m, z, n, k⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 (rel fun _ => a))
    convert RamanujanBound.mem_diag.1 n w
    have this (u) : f (fun _ => a) u = g u a := by simpa using congrFun (app u a) ()
    simpa [mem_axes.1 m w (by simpa), δ, F, this] using (congrFun k w).symm
  choose g og near using ex
  refine ⟨⟨cluster, fun v w => if cluster w = cluster v then if w = v then 1 else 0 else ∑ u : V, u.1 w * g v u, fun v w => mem_lying.1 ?_, by simp,
    by simp +contextual⟩, rfl, fun X x l => ?_⟩
  · split_ifs; exacts [one_mem _, zero_mem _, sum_mem fun u _ => mul_mem (Op.lies_iff.2 (o _ u.2 w)) (og v u)]
  refine (excess_mono₃ (c := mulBy V X ⊔ RamanujanBound.diag Z) (spread_le.2 ⟨le_sup_of_le_left l, fun v y m => ?_⟩) le_rfl).trans ?_
  · refine Lin.Sub.mem_sup.2 ⟨_, sum_mem (t := univ) fun (u : V) _ => mem_mulBy u.2 (Op.apply_mem (On.indep_compl x (Op.lies_iff.1 (og v u))) m),
      _, RamanujanBound.mem_diag.2 fun w => ?_, add_sub_cancel ..⟩
    by_cases e : cluster w = cluster v; swap; simp [e]
    convert near v (y w) w e using 2; by_cases k : w = v <;> simp [e, k]
  grw [excess_sup_le₂, excess_self₃, excess_le_rk₂]; simpa [mul_comm] using small

structure RayValues {I : Type} [Fintype I] (e : ℕ) (level : K → ℕ) (W : Finset K → Finset (c → Op L)) (X : I → L.Sub c) : Prop where
  one_mem (s) : 1 ∈ W s
  mul {s t} : Disjoint s t → ∀ a ∈ W s, ∀ b ∈ W t, (∀ v w, a v ⫫ b w) ∧ a * b ∈ W (s ∪ t)
  many (l) : 2 ^ l ≤ Fintype.card c → 2 ^ l ≤ #{k | level k = l}
  rich (k) : ∃ f : c → ℕ, (∀ v, f v < 2 ^ (e * (level k + 1))) ∧ ∀ r, (1 - 2 / 2 ^ level k : ℝ) * #{v | f v = r} ≤ rankAt {v | f v = r} (code (W {k}))
  plain (i) (P : Class L) : P (X i)
  gaps {s} : (∀ k, level k = 2 → k ∈ s) → Gaps (e + 1) fun i => mulBy (W s) (X i)

theorem exists_matching (k : ℝ) (e m : ℕ) (pos : 0 < η) : ∃ R : ℕ, ∀ {L : Lin} [Tensor L] [Complete L] [Products L], HardWith L k →
    (∀ x : L.M, x + x = 0 → x = 0) → ∀ {c I J K : Type} [Fintype c] [Nonempty c] [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [DecidableEq K]
      {level : K → ℕ} {W : Finset K → Finset (c → Op L)} {X : I → L.Sub c} {S₀ : Set Site}, RayValues e level W X → Fintype.card I + Fintype.card J ≤ m →
      S₀.Countable → ∀ P : Fin R → J → L.Sub c, (∀ a j, ∀ u ∈ W univ, ∀ v, Indep (P a j) (u v).graph) →
      ∃ (Q : Bool → Partition L (Fin R)) (φ : c → Op L), (∀ s, (Q s).In (On S₀ᶜ)) ∧ (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ v, IsUnit (φ v)) ∧ ∀ j δ,
        (∀ a, exc (mulBy (W univ) (P a j)) (P a j) ≤ δ) → dist ((act φ).image ((Q true).mix (P · j))) ((Q false).mix (P · j)) ≤ 2 * δ + η * Fintype.card c := by
  obtain ⟨l₁, big, l3⟩ : ∃ l, 8 * m + 2 ≤ 2 ^ l ∧ 3 ≤ l := ⟨8 * m + 3, le_trans (by simp) Nat.lt_two_pow_self.le, by simp⟩
  obtain ⟨E, E1, E2⟩ := exists_ge_ge m ((e + 1) * (l₁ + 5))
  obtain ⟨b, small, b0⟩ := ((((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (16800000 * E ^ 3 * k ^ 3)).eventually_le_const
    pos).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨2 * 2 ^ b, fun {L} _ _ _ hard two c I J K _ _ _ _ _ _ _ level W X S₀ h few c0 P ind => ?_⟩
  classical
  have m0 : 0 < m := Fintype.card_pos.trans_le (le_of_add_le_left few)
  have up : Monotone W := fun s t l a m => by simpa [union_eq_right.2 l] using (h.mul (disjoint_sdiff (t := t)) a m 1 (h.one_mem _)).2
  have levels (l : ℕ) : (e + 1) * (4 * l + l₁ + 1) ≤ E * 2 ^ l := by grw [← E2, mul_assoc]; gcongr; nlinarith [l.lt_two_pow_self]
  obtain ⟨n, last, early⟩ := Nat.findX (p := fun l => Fintype.card c ≤ 2 ^ (E * 2 ^ l))
    ⟨Fintype.card c, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (le_trans (by nlinarith) (levels _)))⟩
  let P' (s : Finset K) (a) (j : I ⊕ J) := mulBy (W (s ∪ ({k | level k = 2} : Finset K))) (j.elim X (P a))
  have mono (a j) : Monotone (P' · a j) := fun _ _ l => sup_mono (up (union_subset_union_left l))
  obtain ⟨s, q, G, half, H⟩ := exists_smoothing level (f := fun a s => ∑ j, rk (P' s a j)) (M := m * Fintype.card c) (by positivity)
    (fun a _ _ l => sum_le_sum fun j _ => rk_mono (mono a j l)) (fun a s => le_add_of_nonneg_of_le (sum_nonneg (by simp)) (by grw [rk_le_card, ← few]; simp))
    l₁ n fun l lt => h.many _ ((Nat.pow_le_pow_right two_pos (le_trans (by nlinarith) (levels l))).trans (le_of_not_ge (early l lt)))
  have new (l) : Disjoint {q l} (s ∪ ({k | level k = 2} : Finset K)) := by simp [(H l).1, (H l).2.1]; omega
  obtain ⟨S, cS, oP, oP', oW⟩ : ∃ S : Set Site, S.Countable ∧ (∀ a j, On S (P a j)) ∧ (∀ a j, On S (P' s a j)) ∧ ∀ l, ∀ u ∈ W {q l}, ∀ v, On Sᶜ (u v).graph := by
    obtain ⟨T, x, y⟩ := Indep.exists_common (X := Sum.elim (fun p : _ × J => P p.1 p.2) fun p : _ × _ => P' s p.1 p.2)
      (Y := fun p : (Σ l, W {q l}) × c => (p.1.2.1 p.2).graph) (by
        rintro (p | ⟨a, j⟩) ⟨⟨l, u⟩, v⟩; exact ind _ _ _ (up (subset_univ _) u.2) v
        refine mulBy_mem (P := GaussianFoundations.Apart _) (fun b m w => Op.apart_iff.1 ((h.mul (new l) _ u.2 b m).1 v w).symm) ?_
        cases j; exacts [h.plain .., ind _ _ _ (up (subset_univ _) u.2) v])
    obtain ⟨S, l, cS, x⟩ := On.exists_countable_family x
    exact ⟨S, cS, fun a j => x (.inl (a, j)), fun a j => x (.inr (a, j)), fun k u m v => On.mono (y (⟨k, u, m⟩, v)) (by simpa)⟩
  have ex (l : ℕ) : ∃ t : Scale L Sᶜ c, l < n → (∀ v, t.cluster v < 2 ^ (E * 2 ^ l)) ∧ ∀ a ∈ G, ∀ j, exc (spread t.u (P' s a j)) (P' s a j) ≤ Fintype.card c / 8 ^ l := by
    by_cases lt : l < n; swap
    · exact ⟨⟨fun v => Fintype.equivFin c v, 1, fun _ _ => (lying _ _).one_mem, fun _ => rfl, by simp +contextual [Fin.val_inj]⟩, (absurd · lt)⟩
    obtain ⟨-, lev, inc⟩ := H ⟨l, lt⟩
    obtain ⟨f, bound, rich⟩ := h.rich (q ⟨l, lt⟩)
    obtain ⟨t, rfl, loss⟩ := exists_scale f rich cS (oW _)
    refine ⟨t, fun _ => ⟨fun v => (bound v).trans_le (Nat.pow_le_pow_right two_pos (le_trans (by rw [lev]; exact Nat.mul_le_mul_right _ e.le_succ) (levels l))), fun a g j => ?_⟩⟩
    have sub : mulBy (W {q ⟨l, lt⟩}) (P' s a j) ≤ P' (insert (q ⟨l, lt⟩) s) a j := Finset.sup_le fun u m => Lin.Map.image_le_iff.2 (mulBy_le.2 fun b k x x' =>
      Lin.Map.mem_preimage.2 (mem_mulBy (u := u * b) (by simpa using (h.mul (new _) u m b k).2) x'))
    have one := (single_le_sum (fun j _ => sub_nonneg.2 (rk_mono (mono a j (subset_insert _ s)))) (mem_univ j)).trans ((sum_sub_distrib ..).trans_le (inc a g))
    grw [excess_triangle₄, loss _ (oP' a j) fun x => mem_mulBy (h.one_mem _), sub, excess_of_ge₂ (mono a j (subset_insert ..)), one, lev, pow_add _ (4 * _), pow_mul,
      ← show (8 : ℝ) ≤ 2 ^ 4 by norm_num]
    rify at big; field_simp; linarith
  choose t good using ex
  obtain ⟨U, lU, cU, oU⟩ := (lies_pi.2 fun p : ℕ × c × c => (t p.1).lies p.2.1 p.2.2).exists_countable
  obtain ⟨Q, φ, o, apart, unit, close⟩ := (matched_of_smooth (P := fun a : G => P' s a) (l₁ := .inl) hard two cU
    ⟨n, fun l => { t l with lies v w := oU.apply (l, v, w) }, last, fun l lt => (good l lt).1⟩ b0 (by simpa using half)
    (fun _ _ => On.mono (oP' ..) (Set.subset_compl_comm.1 lU)) (by simp; omega) (fun a j l lt => (good l lt).2 a a.2 j)
    (fun _ => (h.gaps (by simp +contextual)).mono (by positivity) (by norm_cast; nlinarith)) (cS.union c0)).mono small
  have off (s) {X : L.Sub c} (x : On S X) := (o s).off_compl (On.inl x)
  refine ⟨fun s => (Q s).map Subtype.val, φ, fun s => ((o s).subset (by simp)).map _, fun a => ?_, unit, fun j δ near => ?_⟩
  · simp only [Partition.map_apply, Finset.sup_eq_bot_iff]; clear * - apart; grind
  have k (b) := (Q b).dist_mix_le (c := δ) (fun a => off b (oP a j)) (fun a => off b (oP' a (.inr j))) fun a => by
    have l : P a j ≤ P' s a (.inr j) := fun x => mem_mulBy (h.one_mem _)
    rw [dist_of_le l, ← excess_of_ge₂ l]; exact (excess_mono₃ (sup_mono (up (subset_univ _))) le_rfl).trans (near a)
  rw [← Partition.mix_comp _ _ fun _ => off _ (oP ..), ← Partition.mix_comp _ _ fun _ => off _ (oP ..)]
  grw [dist_triangle4 _ ((act φ).image ((Q true).mix (P' s · (.inr j)))) ((Q false).mix (P' s · (.inr j))), close, Lin.Map.dist_image_le, k, dist_comm, k]; linarith

end Grand.Code
