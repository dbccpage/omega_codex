import Gln.GaussianModel.AllRanks.Code.FlagToSubspace
import Gln.GaussianModel.Ramanujan.Pigeonhole.SubspaceToMap

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent Maass RamanujanBound Lin.Sub Finset

variable {L : Lin} [Tensor L] {c J A ι κ : Type} [Fintype c] [Fintype A] [Finite ι] [Finite κ] {S₀ : Set Site}

theorem rk_sup_of_le (Q : Partition L A) {X : A → L.Sub ι} (l : ∀ a, X a ≤ (Q a).pow ι) (s : Finset A) : rk (s.sup X) = ∑ a ∈ s, rk (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    have k : s.sup X ≤ (s.sup Q).pow ι := Finset.sup_le fun b m x h => Lin.Sub.mem_pow.2 fun i => le_sup (f := Q) m (Lin.Sub.mem_pow.1 (l b h) i)
    have : X a ⊓ s.sup X = ⊥ := bot_unique fun x m => funext fun i =>
      congrFun ((Q.disjoint_sup (disjoint_singleton_left.2 n)).le_bot ⟨by simpa using Lin.Sub.mem_pow.1 (l a m.1) i, Lin.Sub.mem_pow.1 (k m.2) i⟩) ()
    simpa [this, ih] using rk_sup_add_inf (X a) (s.sup X)

omit [Tensor L] in
theorem diag_inf (X Y : c → L.Sub Unit) : RamanujanBound.diag X ⊓ RamanujanBound.diag Y = RamanujanBound.diag fun v => X v ⊓ Y v := by ext; simp [forall_and]

omit [Tensor L] in
theorem exists_op (f : L.Map Unit Unit) : ∃ x : Op L, x.graph = f.graph ∧ ∀ a, f (fun _ => a) = fun _ => x a :=
  (Op.exists_graph.2 ⟨f.graph_total, f.graph_functional⟩).imp fun x e => ⟨e, fun a => by rw [← Lin.Map.rel_graph, ← e]; simp⟩

theorem excess_image_eq_excess_preimage (f : L.Map ι κ) (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  have := f.rk_exact (X ⊓ f.preimage Y)
  rw [inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le), f.image_inf_preimage] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]

def Matched (S₀ : Set Site) (P : A → J → L.Sub c) (η : ℝ) : Prop :=
  ∃ (Q : Bool → Partition L A) (φ : c → Op L), (∀ s, (Q s).In (On S₀ᶜ)) ∧ (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ v, IsUnit (φ v)) ∧
    ∀ l, dist ((act φ).image ((Q true).mix (P · l))) ((Q false).mix (P · l)) ≤ η * Fintype.card c

variable {P : A → J → L.Sub c} {C η : ℝ}

theorem Matched.mono (h : Matched S₀ P C) (l : C ≤ η) : Matched S₀ P η :=
  let ⟨Q, φ, o, d, u, n⟩ := h; ⟨Q, φ, o, d, u, fun j => by grw [n, l]⟩

theorem perm_act (g : Laurent.Sym) (φ : c → Op L) (X : L.Sub c) : perm g ((act φ).image X) = (act fun v => g • φ v).image (perm g X) := by
  have (φ : c → Op L) : (act φ).graph = inter fun v => (φ v).graph.comap (.prod (.pull fun _ => v) (.pull fun _ => v)) := rel_ext fun _ _ => by
    rw [Lin.Map.rel_graph, Lin.Sub.Rel, Lin.Sub.mem_inter, funext_iff]
    exact forall_congr' fun v => ((rel_comap_prod (R := (φ v).graph)).trans (by simp)).symm
  simp [Lin.Map.image, this]

theorem Matched.fresh {S} (h : Matched S P η) (cS : S.Countable) (oP : ∀ a l, On S (P a l)) (c0 : S₀.Countable) : Matched S₀ P η := by
  obtain ⟨Q, φ, o, d, u, n⟩ := h
  obtain ⟨T, l, cT, o⟩ := On.exists_countable_family fun p : Bool × A => o p.1 p.2
  obtain ⟨g, fix, new⟩ := exists_copy cS cT c0 (Set.subset_compl_iff_disjoint_left.1 l)
  refine ⟨fun s => (Q s).image (perm g), fun v => g • φ v, fun s a => On.compl (On.image (o (s, a)) g) new,
    fun a => (d a).imp (by simp +contextual) (by simp +contextual), fun v => (u v).map (MulSemiringAction.toRingHom _ _ g), fun l => (n l).trans_eq' ?_⟩
  rw [← (perm g).dist_eq]; simp only [perm_act, Partition.map_mix, fun a => On.fixed (oP a l) fix]

variable [Complete L] [Products L] (c0 : S₀.Countable)
include c0

theorem exists_of_rk {r : ℝ} (p : 0 ≤ r) : ∃ (κ : Type) (_ : Fintype κ) (D : L.Sub κ), On S₀ᶜ D ∧ rk D = r := by
  obtain ⟨D, -, -, -, e⟩ := (Products.out (L := L)).rich.exists_between (ι := Fin ⌈r⌉₊) (N' := ⊥) (N := ⊤) (t := r) trivial trivial le_top (by simpa)
    (by simp [Nat.le_ceil])
  obtain ⟨g, o⟩ := exists_on_compl c0 D
  exact ⟨_, inferInstance, _, o, by simpa⟩

theorem exists_onto {F : L.Sub κ} (o : On S₀ᶜ F) (r : rk F = 1) : ∃ i : L.Map Unit κ, On S₀ᶜ i.graph ∧ i.ker = ⊥ ∧ i.range = F := by
  obtain ⟨i, -, k, rfl⟩ := (Products.out (L := L)).rich.exists_map (ι := Unit) (E := ⊥) (F := F) trivial trivial (by simpa)
  obtain ⟨g, e, o⟩ := exists_perm_off c0 o i.graph
  exact ⟨(perm g).onMap i, by simpa using o, by simpa using congr(perm g $k), by simpa using e⟩

theorem matched_of_near (oP : ∀ a l, On S₀ (P a l)) (Q : Partition L A) {E : Bool → A → L.Sub Unit} (le : ∀ s a, E s a ≤ Q a) (oE : ∀ s a, On S₀ᶜ (E s a))
    (apart : ∀ a, E true a = ⊥ ∨ E false a = ⊥) {σ : ℝ} (pos : 0 < σ) (sum : ∀ s, ∑ a, rk (E s a) = σ) (Z : c → L.Sub Unit)
    (meet : ∀ s, ∑ v, rk (univ.sup (E s) ⊓ Z v) ≤ η * Fintype.card c * σ) (big : ∑ v, (1 - rk (Z v)) ≤ (1 + η) * Fintype.card c * σ)
    (near : ∀ s l, exc (Q.mix (P · l)) (RamanujanBound.diag Z) ≤ ∑ a, rk (E s a) * rk (P a l) + η * Fintype.card c * σ) : Matched S₀ P (14 * η) := by
  have rich := (Products.out (L := L)).rich
  obtain ⟨V, cV, SV, vE, vZ, vQ⟩ := Site.exists_large ((Site.eventually_subset c0).and ((Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun a =>
    eventually_on (E s a)).and ((Filter.eventually_all.2 fun v => eventually_on (Z v)).and (Filter.eventually_all.2 fun a => eventually_on (Q a)))))
  obtain ⟨κ, _, D, oD, rD⟩ := exists_of_rk (L := L) cV (inv_pos.2 pos).le
  have ind {ι : Type} [Finite ι] {X : L.Sub ι} (o : On V X) : Indep D X := (On.indep_compl o oD).symm
  have vS (s) : On V (univ.sup (E s)) := (On V).finsetSup fun a _ => vE s a
  choose i oi ker range using fun s => exists_onto (F := D ⊓ (univ.sup (E s)).pow κ) c0
    ((On _).inf (On.mono oD (by simpa)) ((On _).pow ((On _).finsetSup fun a _ => oE s a)))
    (by rw [rk_inf_pow (ind (vS s)), rk_sup_of_le Q (by simpa using le s), sum, rD, inv_mul_cancel₀ pos.ne'])
  have inj (s) := (i s).injective_iff.2 (ker s)
  have img (s) (X : L.Sub Unit) : (i s).image ((i s).preimage (X.pow κ)) = D ⊓ (univ.sup (E s) ⊓ X).pow κ := by
    rw [Lin.Map.image_preimage, range, inf_assoc]; congr 1; exact diag_inf ..
  have rank (s) {X : L.Sub Unit} (o : On V X) : rk ((i s).preimage (X.pow κ)) = rk (univ.sup (E s) ⊓ X) / σ := by
    rw [← (i s).rk_image_eq _ (inj s), img, rk_inf_pow (ind ((On V).inf (vS s) o)), rD, inv_mul_eq_div]
  have sub (s a) : univ.sup (E s) ⊓ E s a = E s a := inf_eq_right.2 (le_sup (mem_univ a))
  let M (s) : Partition L A := ⟨fun a => (i s).preimage ((E s a).pow κ), eq_of_le_of_rk_le le_top (by
    rw [← (i s).rk_image_eq _ (inj s), ← (i s).rk_image_eq _ (inj s)]
    refine rk_mono ((range s).trans_le ?_)
    rw [inf_pow_finsetSup fun a _ => ind (vE s a)]
    exact Finset.sup_le fun a m => by rw [← sub, ← img]; exact (i s).image_mono (le_sup (f := fun a => (i s).preimage ((E s a).pow κ)) m)),
    by simp only [fun a => rank s (vE s a), sub, ← sum_div, sum, div_self pos.ne']⟩
  have oM (s) : (M s).In (On S₀ᶜ) := fun a => Class.HasMap.preimage (oi s) ((On _).pow (oE s a))
  have rM (s a) : rk (M s a) = rk (E s a) / σ := (rank s (vE s a)).trans (by rw [sub])
  have mem (s x) : i s x ∈ D := ((range s).le (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)).1
  have ex (v) : ∃ (φ : Op L) (K : L.Sub Unit), IsUnit φ ∧ (∀ a, (fun _ => a) ∈ K → (i true fun _ => a) + (i false fun _ => φ a) ∈ (Z v).pow κ) ∧
      1 - rk K ≤ (2 * (rk (univ.sup (E true) ⊓ Z v) + rk (univ.sup (E false) ⊓ Z v)) + (1 - rk (Z v))) / σ - 1 := by
    let R := ((i true).copair (i false)).preimage ((Z v).pow κ)
    obtain ⟨θ, -, b, d⟩ := rich.exists_bijective_near (R := R) trivial
    obtain ⟨φ, -, e⟩ := exists_op θ
    refine ⟨φ, (Lin.Map.pair 1 θ).preimage R, Op.isUnit_iff_bijective.2 ?_, fun a m => by simpa [R, e] using m, ?_⟩
    · convert (Equiv.funUnique Unit L.M).bijective.comp (b.comp (Equiv.funUnique Unit L.M).symm.bijective); ext a; exact (congrFun (e a) ()).symm
    have a : (Lin.Map.pair 1 θ).range ≤ θ.graph := Lin.Map.image_le_iff.2 fun x _ => by simp [Lin.Map.mem_graph]
    have r : 2 - (1 - rk (Z v)) / σ ≤ rk R := by
      have : ((i true).copair (i false)).range ≤ D := Lin.Map.image_le_iff.2 fun x _ => by simpa using add_mem (mem ..) (mem ..)
      grw [Lin.Map.rk_preimage, this, exc_pow_eq_rk_mul_one_sub (ind (vZ v)), rD, inv_mul_eq_div]; simp
    rw [show R.comap .inl = (i true).preimage ((Z v).pow κ) by ext; simp [R], show R.comap .inr = (i false).preimage ((Z v).pow κ) by ext; simp [R],
      rank _ (vZ v), rank _ (vZ v)] at d
    grw [Lin.Map.rk_preimage, a, excess_le_dist₂, d, ← r, Nat.card_unique]; exact le_of_eq (by push_cast; ring)
  choose φ K unit rel corank using ex
  refine ⟨M, φ, oM, fun a => by simpa [← rk_eq_zero (a := M _ a), rM, pos.ne', -rk_eq_zero, ← rk_eq_zero (a := E _ a)] using apart a, unit, fun l => ?_⟩
  let I (s) : L.Map c (c × κ) := .tuple fun v => (i s).comp (.ofMat (.pull fun _ => v))
  have into (s) : (M s).mix (P · l) ≤ (I s).preimage ((Q.mix (P · l)).tens D) := (M s).mix_le_iff'.2 fun a x m => by
    simp only [Lin.Map.mem_preimage, mem_tens, I, Lin.Map.tuple_apply, Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app]
    exact ⟨fun k => Q.inf_le_mix (P · l) a ⟨keeps_of_indep (On.indep_compl (oP a l) (oi s)).symm (fun _ => x) (fun _ => m.1) k,
      Lin.Sub.mem_pow.2 fun v => le s a (Lin.Sub.mem_pow.1 (Lin.Map.mem_preimage.1 (Lin.Sub.mem_pow.1 m.2 v)) k)⟩, fun v => mem ..⟩
  set N := (act φ).image ((M true).mix (P · l) ⊓ RamanujanBound.diag K)
  have a : (I false).image (N ⊔ (M false).mix (P · l)) ≤ (Q.mix (P · l)).tens D ⊔ (RamanujanBound.diag Z).tens ⊤ := by
    refine Lin.Map.image_le_iff.2 (_root_.sup_le (Lin.Map.image_le_iff.2 fun x m => ?_) ((into _).trans (Lin.Map.preimage_mono _ le_sup_left)))
    rw [Lin.Map.mem_preimage, Lin.Map.mem_preimage]
    refine Lin.Sub.mem_sup.2 ⟨_, neg_mem (Lin.Map.mem_preimage.1 (into _ m.1)), _, mem_tens.2 ⟨fun k => RamanujanBound.mem_diag.2 fun v => ?_, by simp⟩, neg_add_cancel_left ..⟩
    simpa [I] using Lin.Sub.mem_pow.1 (rel v _ (RamanujanBound.mem_diag.1 m.2 v)) k
  have b : exc ((I false).image (N ⊔ (M false).mix (P · l))) ((RamanujanBound.diag Z).tens ⊤) ≤ exc ((Q.mix (P · l)).tens D) ((RamanujanBound.diag Z).tens D) := by
    grw [a, excess_sup_le₂, excess_self₃, add_zero]; exact excess_mono₃ le_rfl fun x m => mem_tens.2 ⟨(mem_tens.1 m).1, by simp⟩
  rw [excess_image_eq_excess_preimage, exc_tens_left_eq_mul_rk (ind (Partition.In.mix vQ fun a => On.mono (oP a l) SV)).symm (ind (diag_mem _ vZ)).symm, rD, ← div_eq_mul_inv,
    show (I false).preimage ((RamanujanBound.diag Z).tens ⊤) = RamanujanBound.diag fun v => (i false).preimage ((Z v).pow κ) by ext; simpa [I] using forall_comm] at b
  replace b := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl b)
  simp only [rk_diag, fun v => rank false (vZ v), ← sum_div] at b
  have d : exc ((act φ).image ((M true).mix (P · l))) N ≤ ∑ v, (1 - rk (K v)) := by
    grw [Lin.Map.excess_image_le₄, excess_inf_le₂, excess_self₃, exc, rk_le_card]; simp
  grw [corank, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, sum_add_distrib, meet, meet, big] at d
  have r (s) : exc (Q.mix (P · l)) (RamanujanBound.diag Z) / σ ≤ rk ((M s).mix (P · l)) + η * Fintype.card c := by
    grw [near s, (M s).rk_mix fun a => (oM s).off_compl (oP a l)]; simp [rM, add_div, sum_div, pos.ne', div_mul_eq_mul_div]
  grw [meet] at b
  grw [dist_eq_two_mul_excess, excess_triangle₄ _ N, d, exc, b, (act φ).rk_image_eq _ fun x y e => funext fun v => (Op.isUnit_iff_bijective.1 (unit v)).1 (congrFun e v)]
  simp only [← add_mul, ← mul_assoc, mul_div_cancel_right₀ _ pos.ne', sum_const, card_univ, nsmul_eq_mul]; linarith [r true, r false]

omit c0 in
theorem Packed.hall (h : Packed S₀ P C) (s) (X : c → A → L.Sub Unit) (o : ∀ v a, On h.Sᶜ (X v a)) : (1 - ∑ a, h.w s a - h.ε) * Fintype.card c ≤
    ∑ v, (∑ a, (rk (h.Q a) - h.w s a) * (1 - rk (X v a)) + exc (h.Q.mix (X v)) (h.Y v)) := by
  have up := h.upper s (fun a => RamanujanBound.diag (X · a)) fun a => diag_mem _ (o · a)
  rw [show (h.Q.mix fun a => RamanujanBound.diag (X · a)) = RamanujanBound.diag fun v => h.Q.mix (X v) by simp only [RamanujanBound.diag, h.Q.mix_inter, h.Q.mix_comap], diag_inf] at up
  simp only [rk_diag, mul_sum, inf_comm (h.Y _)] at up; rw [sum_comm] at up
  simp only [excess_eq_rank_sub_rank_inf₂, fun v => h.Q.rk_mix fun a => h.lies.off (o v a), mul_sub, sub_mul, mul_one, sum_sub_distrib, sum_add_distrib, h.Q.sum_rk, sum_const,
    card_univ, nsmul_eq_mul]
  linarith

theorem exists_rado {I T : Type} [Fintype I] [Finite T] {S : Set Site} (cS : S.Countable) (d : Disjoint S₀ S) {Q : Partition L A} (oQ : Q.In (On S))
    (pt : I → A) (Y : T → L.Sub Unit) (s : T → Finset I) (pos : 0 < η) {r : I → ℝ} (lo : ∀ i, 0 ≤ r i) (hi : ∀ i, r i ≤ rk (Q (pt i))) :
    ∃ B : I → L.Sub Unit, (∀ i, On S₀ᶜ (B i) ∧ B i ≤ Q (pt i)) ∧ (∀ i, rk (B i) = r i) ∧ ∀ t, ∃ (X : I → L.Sub Unit) (Z : L.Sub Unit), (∀ i, On Sᶜ (X i)) ∧
      (∀ i, X i ⊓ Q (pt i) ≤ Z) ∧ ∑ i ∈ s t, r i * (1 - rk (X i)) + exc Z (Y t) ≤ exc ((s t).sup B) (Y t) + η := by
  classical
  have ex (a) : ∃ z : Op L, Lies S z ∧ z * z = z ∧ z.range = Q a := by
    have i : IsCompl (Q a) (({a}ᶜ : Finset A).sup Q) := ⟨by simpa using Q.disjoint_sup (disjoint_compl_right (a := {a})),
      codisjoint_iff.2 (by rw [← sup_insert, insert_compl_self, Q.sup_eq])⟩
    obtain ⟨z, k, r, e⟩ := Op.exists_proj i
    refine ⟨z, (lies_iff cS).2 fun g f => Op.idem_ext (by rw [← smul_mul', k]) k ?_ ?_, k, r⟩
    · rw [Op.range_smul, r, On.fixed (oQ a) f]
    · rw [Op.ker_smul, e, On.fixed ((On _).finsetSup fun a _ => oQ a) f]
  choose z oz idem range using ex
  obtain ⟨B, prop, hall⟩ := Pigeon.rado c0 cS d (fun i => oz (pt i)) Y s pos lo
  choose q _ sub _ rank le oq using fun i => Pigeon.exists_between c0 (idem (pt i)) ((oz _).mono d.subset_compl_left) (prop i).1 (prop i).2.1 (prop i).2.2
    (by rw [← Op.rk_range, range]; exact hi i)
  refine ⟨fun i => (q i).range, fun i => ⟨(On _).map (Op.lies_iff.1 (oq i)), by dsimp only; rw [← range, ← sub]; exact Op.range_mul_le⟩, rank, fun t => ?_⟩
  obtain ⟨X, Z, o, pre, big⟩ := hall t
  exact ⟨X, Z, o, fun i x m => by simpa [(Op.mem_range_idem (idem _)).1 ((range _).ge m.2)] using Pigeon.mem_pre.1 (pre i m.1),
    big.trans (add_le_add (excess_mono₃ (sup_mono_fun fun i _ => le i) le_rfl) le_rfl)⟩

theorem Packed.exists_general (h : Packed S₀ P C) : ∃ (B : A → L.Sub Unit) (E : Bool → A → L.Sub Unit), (∀ a, On S₀ᶜ (B a) ∧ B a ≤ h.Q a) ∧
    (∀ s a, On S₀ᶜ (E s a) ∧ E s a ≤ h.Q a) ∧ (∀ s a, rk (E s a) = max (h.w true a) (h.w false a) - h.w s a) ∧
    (∀ s a, rk (B a) + rk (E s a) + h.w s a = rk (h.Q a)) ∧
    ∀ s, (1 - ∑ a, h.w s a - C * ∑ a, |h.w true a - h.w false a|) * Fintype.card c ≤ ∑ v, exc (univ.sup B ⊔ univ.sup (E s)) (h.Y v) := by
  let r (i : A × Option Bool) := i.2.elim (rk (h.Q i.1) - max (h.w true i.1) (h.w false i.1)) (max (h.w true i.1) (h.w false i.1) - h.w · i.1)
  have lo : ∀ i, 0 ≤ r i := by rintro ⟨a, _ | _ | _⟩ <;> simp [r, h.w_le]
  obtain ⟨B, k, rank, hall⟩ := exists_rado c0 h.countable h.disjoint h.lies Prod.fst (fun t : Bool × c => h.Y t.2) (fun t => univ ×ˢ {none, some t.1})
    (sub_pos.2 h.small) lo (by
      rintro ⟨a, _ | _⟩
      exacts [sub_le_self _ (le_max_of_le_left (h.w_nonneg ..)), (sub_le_self _ (h.w_nonneg ..)).trans (max_le (h.w_le ..) (h.w_le ..))])
  refine ⟨fun a => B (a, none), fun s a => B (a, s), fun a => k (a, none), fun s a => k (a, s), fun s a => rank (a, s), by simp [rank, r], fun s => ?_⟩
  choose X Z oX pre big using fun v => hall (s, v)
  have := (h.hall s (fun v a => X v (a, none) ⊔ X v (a, s)) fun _ _ => (On _).sup (oX ..) (oX ..)).trans
    (sum_le_sum fun v _ => le_trans (add_le_add ?_ (excess_mono₃ ?_ le_rfl)) (big v))
  · simp only [sup_product_right, sup_insert, sup_singleton, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this; linarith
  · rw [sum_product]; refine sum_le_sum fun a _ => ?_
    rw [sum_pair (by simp), show rk (h.Q a) - h.w s a = r (a, none) + r (a, s) by simp [r], add_mul]
    apply add_le_add <;> exact mul_le_mul_of_nonneg_left (sub_le_sub_left (rk_mono (by simp)) _) (lo _)
  · rw [h.Q.mix_sup (fun _ => h.lies.off (oX ..)) fun _ => h.lies.off (oX ..), h.Q.mix_unit, h.Q.mix_unit]
    apply _root_.sup_le <;> exact Finset.sup_le fun a _ => pre v (a, _)

variable [Nonempty c]

theorem Packed.matched (h : Packed S₀ P C) (oP : ∀ a l, On S₀ (P a l)) : Matched S₀ P (14 * (4 * C)) := by
  obtain ⟨B, E, kB, kE, rE, parts, big⟩ := h.exists_general c0
  have total (s) : ∑ a, rk (B a) + ∑ a, rk (E s a) + ∑ a, h.w s a = 1 := by simp only [← sum_add_distrib, parts, h.Q.sum_rk]
  obtain ⟨σ, sum⟩ : ∃ σ, ∀ s, ∑ a, rk (E s a) = σ := ⟨_, Bool.forall_bool.2 ⟨rfl, by linarith [total true, total false, h.sum]⟩⟩
  have Δ : ∑ a, |h.w true a - h.w false a| = σ + σ := by
    nth_rw 1 [← sum true]; rw [← sum false, ← sum_add_distrib]; congr! 1; simp only [rE]; clear * -; grind
  have small := h.small
  rw [Δ] at small big
  have n0 : (0 : ℝ) < Fintype.card c := mod_cast Fintype.card_pos
  have ε0 : 0 ≤ h.ε * Fintype.card c := by simpa using h.upper true (fun _ => ⊥) (by simp)
  replace small := mul_lt_mul_of_pos_right small n0
  have meet (s) : ∑ v, rk (univ.sup (E s) ⊓ (univ.sup B ⊔ h.Y v)) + ∑ v, rk (univ.sup B ⊓ h.Y v) ≤ C * (σ + σ) * Fintype.card c := by
    have k (v) : exc (univ.sup B ⊔ univ.sup (E s)) (h.Y v) = 1 - ∑ a, h.w s a - (rk (univ.sup (E s) ⊓ (univ.sup B ⊔ h.Y v)) + rk (univ.sup B ⊓ h.Y v)) := by
      rw [exc, sup_assoc, sup_left_comm]
      linarith [total s, rk_sup_of_le h.Q (X := B) (by simp [kB]) univ, rk_sup_of_le h.Q (X := E s) (by simp [kE]) univ,
        rk_sup_add_inf (univ.sup B) (h.Y v), rk_sup_add_inf (univ.sup (E s)) (univ.sup B ⊔ h.Y v)]
    have := big s
    simp only [k, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at this; linarith
  have nn (X : c → L.Sub Unit) : 0 ≤ ∑ v, rk (X v) := sum_nonneg (by simp)
  have near (s) (X : A → L.Sub c) (o : ∀ a, On S₀ (X a)) (e : X = ⊤ ∨ ∃ l, X = (P · l)) :
      exc (h.Q.mix X) (RamanujanBound.diag fun v => univ.sup B ⊔ h.Y v) ≤ ∑ a, rk (E s a) * rk (X a) + 4 * C * Fintype.card c * σ := by
    let N := univ.sup fun a => X a ⊓ (B a).pow c
    have rN : rk N = ∑ a, rk (B a) * rk (X a) := (rk_sup_of_le h.Q (fun a => inf_le_of_right_le (by gcongr; exact (kB a).2)) _).trans
      (sum_congr rfl fun a _ => (rk_inf_pow (On.indep_compl (o a) (kB a).1)).trans (mul_comm ..))
    have l : N ≤ h.Q.mix X ⊓ RamanujanBound.diag fun _ => univ.sup B := Finset.sup_le fun a m => _root_.le_inf (le_trans (by gcongr; exact (kB a).2) (h.Q.inf_le_mix X a))
      fun x k => RamanujanBound.mem_diag.2 fun v => le_sup (f := B) m (Lin.Sub.mem_pow.1 k.2 v)
    have a : N ⊔ RamanujanBound.diag h.Y ⊓ h.Q.mix X ≤ h.Q.mix X ⊓ RamanujanBound.diag fun v => univ.sup B ⊔ h.Y v := _root_.sup_le
      (fun x m => ⟨(l m).1, RamanujanBound.mem_diag.2 fun v => le_sup_left (a := univ.sup B) (RamanujanBound.mem_diag.1 (l m).2 v)⟩)
      fun x m => ⟨m.2, RamanujanBound.mem_diag.2 fun v => le_sup_right (b := h.Y v) (RamanujanBound.mem_diag.1 m.1 v)⟩
    have b := rk_mono (inf_le_inf (l.trans inf_le_right) (inf_le_left (a := RamanujanBound.diag h.Y) (b := h.Q.mix X)))
    have r := h.Q.rk_mix fun a => h.lies.off_of_disjoint h.disjoint (o a)
    rw [diag_inf, rk_diag] at b; simp only [← parts s, add_mul, sum_add_distrib] at r
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono a, rk_sup_add_inf N (RamanujanBound.diag h.Y ⊓ h.Q.mix X), h.lower s X e, meet s, nn fun v => univ.sup (E s) ⊓ (univ.sup B ⊔ h.Y v)]
  refine matched_of_near c0 oP h.Q (kE · · |>.2) (kE · · |>.1) (fun a => by simp only [← rk_eq_zero, rE, sub_eq_zero, max_choice])
    (lt_of_le_of_ne (sum true ▸ sum_nonneg (by simp)) (by rintro rfl; linarith)) sum _
    (fun s => by linarith [meet s, nn fun v => univ.sup B ⊓ h.Y v]) ?_ fun s l => near s _ (oP · l) (.inr ⟨l, rfl⟩)
  have := near true (fun _ => ⊤) (by simp) (.inl rfl)
  simp [exc, ← sum_mul, sum] at this ⊢; linarith

omit c0 in
theorem matched_of_smooth [Fintype J] {K : ℝ} {b e : ℕ} {U : Set Site} (hard : HardWith L K) (two : ∀ x : L.M, x + x = 0 → x = 0) (cU : U.Countable)
    (s : Scales L U c e) (b0 : 0 < b) (big : 2 ^ b ≤ Fintype.card A) (oP : ∀ a l, On Uᶜ (P a l)) (few : Fintype.card J ≤ e) (smooth : ∀ a l, s.Smooth (P a l))
    {I : Type} [Fintype I] [Nonempty I] {l₁ : I → J} (gap : ∀ a, Gaps e fun k => P a (l₁ k)) (c0 : S₀.Countable) :
    Matched S₀ P (16800000 * e ^ 3 * K ^ 3 / √b) := by
  classical
  choose Q _ oQ compl using fun a l => (Products.out (L := L)).rich.exists_isCompl_off auxiliaryOperator_top cU (oP a l)
  obtain ⟨⟨S, lS, cS, oP⟩, T, lT, cT, oQ⟩ := And.intro (On.exists_countable_family fun p : A × J => oP p.1 p.2) (On.exists_countable_family fun p : A × J => oQ p.1 p.2)
  have c1 := cS.union cT
  have o (a l) : On (S ∪ T) (P a l) := On.inl (oP (a, l))
  obtain ⟨h⟩ := slotData hard two cU c1 (Set.subset_compl_iff_disjoint_left.1 (Set.union_subset lS lT)) s b0 big compl o
    (fun a l => On.inr (oQ (a, l))) few smooth gap
  exact (((h.packed c1 o).some.matched c1 o).fresh c1 o c0).mono (le_of_eq (by ring))

end Grand.Code
