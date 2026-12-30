import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace SeparatedTwistLoops
open NestedConfigurationExpansion Classical

theorem bump {α H : Type} [DecidableEq α] [Group H] (h : α → H) (a : α) (k : ℤ) (M : α → ℤ) :
    ∀ l : List α, l.Nodup → a ∈ l → (∀ B ∈ l, Commute (h a) (h B)) →
    (l.map fun B => h B ^ ((if B = a then k else 0) + M B)).prod =
      h a ^ k * (l.map fun B => h B ^ M B).prod := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons x l ih =>
    intro hn ha hc
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.prod_cons]
    by_cases hx : x = a
    · subst hx
      rw [if_pos rfl, zpow_add, mul_assoc]
      congr 3
      refine List.map_congr_left fun B hB => ?_
      rw [if_neg (fun e => hn.1 (by rw [← e]; exact hB)), zero_add]
    · rw [if_neg hx, zero_add, ih hn.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx))
        (fun B hB => hc B (List.mem_cons_of_mem _ hB)), ← mul_assoc, ← mul_assoc,
        ((hc x List.mem_cons_self).zpow_zpow k (M x)).eq]

theorem reord {α H : Type} [DecidableEq α] [Group H] (h : α → H) (m : α → ℤ) (l : List α) (hn : l.Nodup)
    (hc : ∀ A ∈ l, ∀ B ∈ l, Commute (h A) (h B)) : ∀ L : List α, (∀ A ∈ L, A ∈ l) →
    (l.map fun B => h B ^ (L.map fun A => if B = A then m A else 0).sum).prod =
      (L.map fun A => h A ^ m A).prod := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x L ih =>
    intro hL
    have hx := hL x List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [bump h x (m x) _ l hn hx (hc x hx), ih fun A hA => hL A (List.mem_cons_of_mem _ hA)]

theorem sum_filter_map_eq_cnt {I : Type} (N : Finset (Set I)) (m : Set I → ℤ) (i j : I) :
    ∀ L : List (Set I), (∀ A ∈ L, A ∈ N) →
    ∑ B ∈ N.filter (fun B => i ∈ B ∧ j ∈ B), (L.map fun A => if B = A then m A else 0).sum =
      cnt L m i j := by
  intro L
  induction L with
  | nil => intro _; simp [cnt]
  | cons x L ih =>
    intro hL
    have hx := hL x List.mem_cons_self
    have := ih fun A hA => hL A (List.mem_cons_of_mem _ hA)
    simp only [cnt, List.map_cons, List.sum_cons] at this ⊢
    rw [Finset.sum_add_distrib, this, Finset.sum_ite_eq']
    simp [hx]

theorem rad {I : Type} [Finite I] (A : Set I) (f : I → ℝ) (a : I) (ha : a ∈ A)
    (h : ∀ i ∈ A, ∀ k ∉ A, f i < f k) : ∃ r, (∀ i ∈ A, f i < r) ∧ ∀ k ∉ A, r < f k := by
  obtain ⟨x, hx, hm⟩ := Set.exists_max_image A f (Set.toFinite _) ⟨a, ha⟩
  rcases Set.eq_empty_or_nonempty Aᶜ with e | e
  · refine ⟨f x + 1, fun i hi => by linarith [hm i hi], fun k hk => ?_⟩
    have : k ∈ Aᶜ := hk
    rw [e] at this; cases this
  · obtain ⟨y, hy, hm'⟩ := Set.exists_min_image Aᶜ f (Set.toFinite _) e
    have := h x hx y hy
    exact ⟨(f x + f y) / 2, fun i hi => by linarith [hm i hi], fun k hk => by linarith [hm' k hk]⟩

theorem F_empty {I : Type} (L : List (Set I)) (c : Set I → I → ℂ) (z : Set I → ℂ) (u : ℂ) (i : I) :
    F L c (rz z ∅ u) i = F L c z i := by
  unfold F
  refine Finset.sum_congr rfl fun A hA => ?_
  congr 1
  unfold scale₃
  refine Finset.prod_congr rfl fun B hB => ?_
  have h1 := (Finset.mem_filter.1 hA).2
  have h2 := (Finset.mem_filter.1 hB).2
  unfold rz
  rw [Function.update_of_ne]
  rintro rfl
  exact h2 h1

theorem univ_one {I : Type} {b : PlaneConfiguration I} (γ : Path b b) (h : Turn Set.univ γ) :
    profinitePathMap mk (cls γ) = 1 := by
  obtain ⟨z, r, -, -, h⟩ := h
  rw [gmap_cls_eq_cls_map, ← cls_refl (mk b)]
  refine cls_congr _ _ fun s => ?_
  refine (Quotient.sound (s := affineSetoid I) (a := b) (b := γ s) ?_).symm
  refine ⟨Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)),
    z - Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * z, Complex.exp_ne_zero _, fun i => ?_⟩
  rw [(h s).1 i trivial]; ring

theorem frame (tp : ModuliFrameLemmas.TurnTransport) (fr : ModuliFrameLemmas.FrameProperties₂) {I : Type} [Finite I] (o o' : I ↪ ℝ) (b : PlaneConfiguration I)
    (q : Path (rc o') b) (ho : ∀ i j, o i < o j ↔ o' i < o' j) :
    ∃ g, Frm o (mk b) g ∧ ∀ A, Itv o A → (∃ w : C(unitInterval, ℂ), ∀ s, ∀ i ∈ A, ∀ k ∉ A,
      ‖(q s).1 i - w s‖ < ‖(q s).1 k - w s‖) → ∀ γ : Path b b, Turn A γ → g A = profinitePathMap mk (cls γ) := by
  obtain ⟨⟨g0, hg0⟩, hI, h0⟩ := fr I o' (mk (rc o'))
  obtain ⟨⟨g, hg⟩, -, h⟩ := fr I o (mk b)
  obtain ⟨p, hp, e⟩ := id hg0
  have h1 := (h0 g0 hg0).2.2.1 (mk b) _ (P.mul (P.map mk (cls_mem q)) (P.inv hp))
  obtain ⟨t, ht, et⟩ := (h g hg).2.2.2.1 o' _ _ ho h1
  refine ⟨_, (h g hg).2.2.1 _ t ht, ?_⟩
  rintro A hA ⟨w, hw⟩ γ hγ
  have hle : ∀ i j, o' i ≤ o' j → o i ≤ o j := fun i j hh =>
    not_lt.1 fun k => not_lt.2 hh ((ho _ _).1 k)
  obtain ⟨δ, hδ⟩ := (hI A).1 fun i hi k hk j h1 h2 => hA i hi k hk j (hle _ _ h1) (hle _ _ h2)
  have := et A hA
  beta_reduce at this ⊢
  rw [← this, e A δ hδ, tp I A _ _ q w δ γ hw hδ hγ, map_mul, map_mul, map_inv]
  group

theorem loop (s1 : WindingAndOrder.S1) {I : Type} [Finite I] (L : List (Set I)) (c : Set I → I → ℂ) (b : PlaneConfiguration I)
    (hL : Lam L) (ha : Adm L c) (ht : Tm L c 1) (hb : ∀ i, b.1 i = F L c 1 i) (M : Set I → ℤ) :
    ∃ γ : Path b b, ∀ (s : unitInterval) (i : I), (γ s).1 i =
        F L c (fun B => Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (M B : ℂ))) i := by
  have hi : ∀ s : unitInterval, Function.Injective
      (F L c (fun B => Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (M B : ℂ)))) := by
    intro s
    refine (s1 I L c _ hL ha ((s1 I L c 1 hL ha ht).2.2.1 _ fun B => ?_)).2.1
    have : 2 * Real.pi * Complex.I * (s : ℝ) * (M B : ℂ) =
      ((2 * Real.pi * (s : ℝ) * (M B : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]; simp
  refine ⟨⟨⟨fun s => ⟨_, hi s⟩, Continuous.subtype_mk (continuous_pi fun i => ?_) _⟩, ?_, ?_⟩,
    fun _ _ => rfl⟩
  · unfold F scale₃
    fun_prop
  · refine Subtype.ext (funext fun i => ?_)
    rw [hb]
    change F L c _ i = _
    congr 1
    funext B
    simp
  · refine Subtype.ext (funext fun i => ?_)
    rw [hb]
    change F L c _ i = _
    congr 1
    funext B
    have := Complex.exp_int_mul_two_pi_mul_I (M B)
    rw [mul_comm] at this
    simpa using this

end SeparatedTwistLoops

open NestedConfigurationExpansion SeparatedTwistLoops Classical in
theorem SeparatedTwistLoops.main (cn : ConfigurationFact) (tc : T.ClusterTurnsExistAndConjugate) (tp : ModuliFrameLemmas.TurnTransport) (fr : ModuliFrameLemmas.FrameProperties₂) (s1 : WindingAndOrder.S1) (s2 : WindingAndOrder.S2) (s3 : WindingAndOrder.S3) (s4 : WindingAndOrder.S4) (s5 : WindingAndOrder.S5) : ModuliFrameLemmas.SeparatedClustersFrame := by
  intro I _
  obtain ⟨κ, hκ⟩ := s2 I
  refine ⟨κ, fun o L b hL hI hs => ?_⟩
  obtain ⟨c, ha, hb, ht⟩ := hκ L b hL hs
  have hb' : ∀ i, b.1 i = F L c 1 i := fun i => (hb i).symm
  have ht1 : Tm L c 1 := ht 1 fun B => by simp
  obtain ⟨o', q, ho, hq⟩ := s3 I o L c hL hI ha ht b hb'
  obtain ⟨g, hg, eg⟩ := frame tp fr o o' b q ho
  have eg' := fun A hA => eg A (hI A hA) (hq A hA)
  refine ⟨g, hg, eg', fun m n γ hγ => ?_⟩
  obtain ⟨τ, hτ, hc, hM⟩ := s4 I L c b hL ha ht1 hb'
  obtain ⟨-, -, -, -, c1, c2⟩ := s1 I L c 1 hL ha ht1
  have hT : ∀ D ∈ nd L, Turn D (τ D) := by
    intro D hD
    rcases Set.eq_empty_or_nonempty D with rfl | ⟨a, haD⟩
    · refine ⟨0, -1, fun i hi => hi.elim, fun i _ => by linarith [norm_nonneg (b.1 i - 0)],
        fun s => ⟨fun i hi => hi.elim, fun i _ => ?_⟩⟩
      rw [hτ _ hD, F_empty, hb]
    · obtain ⟨r, r1, r2⟩ := rad D (fun i => ‖F L c 1 i - wc L c 1 D a‖) a haD (c1 D hD a haD)
      simp only [hb] at r1 r2
      refine ⟨wc L c 1 D a, r, r1, r2, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
      · rw [hτ _ hD, c2 D hD a haD, if_pos hi, hb]
      · rw [hτ _ hD, c2 D hD a haD, if_neg hi, hb]
  have hu : Set.univ ∈ nd L := Finset.mem_insert_self _ _
  have hN : ∀ A ∈ L, A ∈ nd L := fun A hA => Finset.mem_insert_of_mem (List.mem_toFinset.2 hA)
  obtain ⟨μ, hμ⟩ := loop s1 L c b hL ha ht1 hb' fun B =>
    (if B = Set.univ then n else 0) + (L.map fun A => if B = A then m A else 0).sum
  obtain ⟨m1, m2⟩ := hM _ μ hμ
  have e : cls γ = cls μ := by
    refine s5 I b (fun i j => n + cnt L m i j) γ μ hγ fun i j s => ?_
    have := m2 i j s
    rw [Finset.sum_add_distrib, sum_filter_map_eq_cnt _ m i j L hN, Finset.sum_ite_eq',
      if_pos (Finset.mem_filter.2 ⟨hu, trivial, trivial⟩)] at this
    exact this
  have hc' : ∀ A ∈ (nd L).toList, ∀ B ∈ (nd L).toList, Commute (cls (τ A)) (cls (τ B)) :=
    fun A hA B hB => hc A (Finset.mem_toList.1 hA) B (Finset.mem_toList.1 hB)
  rw [e, m1 _ (Finset.nodup_toList _) fun B => Finset.mem_toList,
    bump (fun A => cls (τ A)) Set.univ n _ _ (Finset.nodup_toList _) (Finset.mem_toList.2 hu)
      (hc' _ (Finset.mem_toList.2 hu)),
    reord (fun A => cls (τ A)) m _ (Finset.nodup_toList _) hc' L
      fun A hA => Finset.mem_toList.2 (hN A hA),
    map_mul, map_zpow, univ_one _ (hT _ hu), one_zpow, one_mul, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun A hA => ?_
  rw [eg' A hA _ (hT A (hN A hA))]
  exact map_zpow _ _ _

end PadicSections.GrothendieckTeichmullerTheory
