import Gln.GaussianModel.AllRanks.Code.OneScaleCode

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent Maass RamanujanBound Lin.Sub Finset Function

variable {L : Lin} [Tensor L] {c ι κ J : Type} [Fintype c] [Fintype ι] [Finite κ] [Fintype J] {S T U : Set Site} {E E' : L.Sub ι} {D : L.Sub κ}
  {ψ ψ' : L.Map Unit (ι × κ)} {X : L.Sub (ι × c)}

theorem forall_mem_iff {f : L.Map Unit κ} (i : Indep f.graph E) (inj : Injective f) (x : ι → L.M) : (∀ k, (fun a => f (fun _ => x a) k) ∈ E) ↔ x ∈ E := by
  refine ⟨fun m => ?_, fun m => keeps_of_indep i (fun _ => x) fun _ => m⟩
  obtain ⟨y, h, e⟩ := Lin.Sub.mem_map.1 ((map_tens i .snd).le (x := fun p => f (fun _ => x p.2) p.1)
    (mem_tens.2 ⟨fun a => mem_map_snd.2 ⟨fun _ => x a, Lin.Map.rel_graph.2 rfl⟩, m⟩))
  convert (mem_tens.1 h).2 (.inl ()) using 2 with a
  refine (congrFun (inj (a₂ := fun _ => x a) ((Lin.Map.mem_graph.1 ((mem_tens.1 h).1 a)).trans ?_)) ()).symm
  ext k; simpa using congrFun e (k, a)

structure Rescales (ψ : L.Map Unit (ι × κ)) (E : L.Sub ι) (D : L.Sub κ) : Prop where
  injective : Injective ψ
  range : ψ.range = E.tens D

def rescale (ψ : L.Map Unit (ι × κ)) (X : L.Sub (ι × c)) : L.Sub c :=
  ((ψ.right c).preimage (inter fun k => X.comap (.pull fun p => (p.2, p.1, k)))).comap (.pull Prod.fst)

omit [Tensor L] in
theorem mem_rescale {y} : y ∈ rescale ψ X ↔ ∀ k, (fun p => ψ (fun _ => y p.2) (p.1, k)) ∈ X := by simp [rescale]

omit [Tensor L] in
theorem rescale_mem {P : Class L} (h : P.HasMap ψ) (x : P X) : P (rescale ψ X) := P.comap (h.right.preimage (P.inter fun _ => P.comap x))

theorem mix_rescale {Q : Partition L J} {X : J → L.Sub (ι × c)} (h : Q.Off.HasMap ψ) (x : ∀ a, Q.Off (X a)) :
    (Q.mix fun a => rescale ψ (X a)) = rescale ψ (Q.mix X) := by
  simp only [rescale, Q.mix_comap, Lin.Map.preimage]
  rw [Q.mix_relPreimage (fun _ => h.right) fun a => Class.inter _ fun _ => Class.comap _ (x a), Q.mix_const h.right]; simp only [Q.mix_inter, Q.mix_comap]

def cellwise (Φ : c → L.Map ι ι) : L.Map (ι × c) (ι × c) := (Lin.Map.ofMat (.pull .swap)).comp ((Lin.Map.pi Φ).comp (.ofMat (.pull .swap)))

omit [Tensor L] in
@[simp] theorem cellwise_apply (Φ : c → L.Map ι ι) (x) : cellwise Φ x = fun p => Φ p.2 (fun i => x (i, p.2)) p.1 := by simp [cellwise]

variable [Complete L] [Products L]

theorem Rescales.exists_swap (h : Rescales ψ E D) (k : Rescales ψ' E' D) (i : Indep ψ'.graph E) :
    ∃ θ : L.Map ι ι, ∀ x ∈ E, ∀ i j k, ψ (fun _ => θ x j) (i, k) = ψ' (fun _ => x i) (j, k) := by
  obtain ⟨f, -, inv, -⟩ := (Products.out (L := L)).rich.exists_extension (R := ψ.graph.relSymm) trivial
    (bot_unique fun x m => h.injective (by simpa using mem_comap_inr.1 m))
  refine ⟨(Lin.Map.ofMat (.pull (·, ()))).comp (.tuple fun j => f.comp ((Lin.Map.ofMat (.pull fun p : ι × κ => (p.1, j, p.2))).comp
    ((ψ'.right ι).comp (.ofMat (.pull Prod.fst))))), fun x m a j b => ?_⟩
  obtain ⟨y, -, e⟩ := Lin.Map.mem_image.1 (h.range.ge (x := fun p => ψ' (fun _ => x p.1) (j, p.2)) (mem_tens.2
    ⟨fun b => keeps_of_indep i (fun _ => x) (fun _ => m) (j, b), fun a => (mem_tens.1 (k.range.le (Lin.Map.mem_image.2 ⟨fun _ => x a, trivial, rfl⟩))).2 j⟩))
  have : f (ψ y) = y := Lin.Map.rel_graph.1 (inv (show ψ.graph.relSymm.Rel _ _ by simp))
  simpa [← e, this] using congrFun e (a, b)

theorem Rescales.exists_exchange (h : Rescales ψ E D) (cU : U.Countable) (oD : On U D) (oE : On Uᶜ E) (cS : S.Countable) :
    ∃ (E' : L.Sub ι) (θ θ' : L.Map ι ι), On Sᶜ E' ∧ rk E' = rk E ∧ (∀ x ∈ E, θ x ∈ E' ∧ θ' (θ x) = x) ∧ (∀ y ∈ E', θ' y ∈ E ∧ θ (θ' y) = y) ∧
      ∀ X ≤ E.left c, On S X → On Uᶜ X → (θ.left c).image X = E'.tens (rescale ψ X) ∧ (θ'.left c).image (E'.tens (rescale ψ X)) = X := by
  obtain ⟨V, cV, SV, vψ, vE⟩ := Site.exists_large ((Site.eventually_subset cS).and ((eventually_on ψ.graph).and (eventually_on E)))
  obtain ⟨g, fix, new⟩ := exists_copy cU (cV.mono (Set.sdiff_subset (t := U))) cV Set.disjoint_sdiff_right
  have oE' : On Vᶜ (perm g E) := On.compl (On.image (On.inter vE oE) g) new
  obtain ⟨ψ', k, ind⟩ : ∃ ψ', Rescales ψ' (perm g E) D ∧ On (V ∩ Uᶜ)ᶜ ψ'.graph := ⟨(perm g).onMap ψ,
    ⟨(Lin.Map.injective_iff _).2 (by simpa using congr(perm g $(ψ.injective_iff.1 h.injective))), by simpa [On.fixed oD fix] using congr(perm g $h.range)⟩, by
      rw [← Hom.map_graph]; exact On.mono (On.copy (T := V \ U) (On.mono vψ (by simp)) fix)
        (Set.union_subset (fun _ m n => n.2 m) (new.mono_left Set.inter_subset_left).subset_compl_left)⟩
  have i := (On.indep_compl (On.inter vE oE) ind).symm
  have i' := On.indep_compl vψ oE'
  obtain ⟨⟨θ, a⟩, θ', b⟩ := And.intro (h.exists_swap k i) (k.exists_swap h i')
  have back {ψ ψ' E E'} {θ θ' : L.Map ι ι} (h : Rescales ψ E D) (k : Rescales ψ' E' D) (i : Indep ψ.graph E')
      (a : ∀ x ∈ E, ∀ i j k, ψ (fun _ => θ x j) (i, k) = ψ' (fun _ => x i) (j, k))
      (b : ∀ x ∈ E', ∀ i j k, ψ' (fun _ => θ' x j) (i, k) = ψ (fun _ => x i) (j, k)) (x) (m : x ∈ E) : θ x ∈ E' ∧ θ' (θ x) = x :=
    have n : θ x ∈ E' := (forall_mem_iff i h.injective _).1 fun (i, j) => by
      simpa only [a x m] using (mem_tens.1 (k.range.le (Lin.Map.mem_image.2 ⟨fun _ => x i, trivial, rfl⟩))).1 j
    ⟨n, funext fun i => congrFun (k.injective (funext fun _ => (b _ n ..).trans (a x m ..))) ()⟩
  have u := back h k i' a b
  have v := back k h i b a
  refine ⟨_, θ, θ', On.mono oE' (by simpa), by simp, u, v, fun X l s o => ?_⟩
  have mem (x) (m : x ∈ E.left c) : θ.left c x ∈ (perm g E).tens (rescale ψ X) ↔ x ∈ X := by
    rw [← forall_mem_iff (On.indep_compl (On.inter (On.mono s SV) o) ind).symm k.injective]
    simp [mem_rescale, fun w => a _ (mem_left.1 m w), fun w => (u _ (mem_left.1 m w)).1]
  have e : (θ.left c).image X = (perm g E).tens (rescale ψ X) := le_antisymm (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ((mem x (l m)).2 m))
    fun y m => by
      have k (w) := v _ ((mem_tens.1 m).1 w)
      have e : θ.left c (θ'.left c y) = y := by simp [k]
      exact Lin.Map.mem_image.2 ⟨_, (mem _ (by simp [k])).1 (e.symm ▸ m), e⟩
  refine ⟨e, ?_⟩
  have k (x) (m : x ∈ X) : θ'.left c (θ.left c x) = x := by simp [fun w => (u _ (mem_left.1 (l m) w)).2]
  rw [← e]; ext; simp only [Lin.Map.mem_image]; clear * - k; grind

def Matches (W : Finset (c → Op L)) (J : Type) (R : ℕ) (η : ℝ) : Prop := ∀ {S₀ : Set Site}, S₀.Countable → ∀ P : Fin R → J → L.Sub c,
  (∀ a j, ∀ u ∈ W, ∀ v, Indep (P a j) (u v).graph) →
    ∃ (Q : Bool → Partition L (Fin R)) (φ : c → Op L), (∀ s, (Q s).In (On S₀ᶜ)) ∧ (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ v, IsUnit (φ v)) ∧ ∀ j δ,
      (∀ a, exc (mulBy W (P a j)) (P a j) ≤ δ) → dist ((act φ).image ((Q true).mix (P · j))) ((Q false).mix (P · j)) ≤ 2 * δ + η * Fintype.card c

theorem Matches.cells {W : Finset (c → Op L)} {R η} (h : Matches W J R η) (cS : S.Countable) (cT : T.Countable) (oW : ∀ u ∈ W, ∀ v, Lies T (u v))
    (oE : On Tᶜ E) (P : Fin R → J → L.Sub (ι × c)) (oP : ∀ a j, On Tᶜ (P a j)) (le : ∀ a j, P a j ≤ E.left c) :
    ∃ (Q : Bool → Partition L (Fin R)) (Φ : c → L.Map ι ι), (∀ s, (Q s).In (On Sᶜ)) ∧ (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ v, ∀ x ∈ E, Φ v x = 0 → x = 0) ∧
      ∀ j δ, (∀ a, exc (W.sup fun u => (act fun p : ι × c => u p.2).image (P a j)) (P a j) ≤ δ) →
        dist ((cellwise Φ).image ((Q true).mix (P · j))) ((Q false).mix (P · j)) ≤ 2 * δ + η * Fintype.card c * rk E := by
  obtain rfl | pos := (rk_nonneg E).eq_or_lt'.imp_left rk_eq_zero.1
  · obtain ⟨Q, -, o, d, -⟩ := h cS (fun _ _ => ⊥) (by simp)
    obtain rfl : P = fun _ _ => ⊥ := funext₂ fun a j => rk_eq_zero.1 (le_antisymm ((rk_mono (le a j)).trans (by simp)) (rk_nonneg _))
    exact ⟨Q, 0, o, d, by simp, fun j δ k => by simpa using k (Q true).exists_ne_bot.choose⟩
  have rich := (Products.out (L := L)).rich
  obtain ⟨V, cV, TV, vE, vP⟩ := Site.exists_large ((Site.eventually_subset cT).and ((eventually_on E).and
    (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun j => eventually_on (P a j))))
  obtain ⟨κ, _, D, oD, rD⟩ := exists_of_rk (L := L) cV (inv_pos.2 pos).le
  obtain ⟨ψ, oψ, ker, range⟩ := exists_onto cT ((On _).tens oE (On.mono oD (by simpa))) (by rw [rk_tens (On.indep_compl vE oD), rD, mul_inv_cancel₀ pos.ne'])
  obtain ⟨U, lU, cU, oD⟩ := On.exists_countable oD
  rw [Set.subset_compl_comm] at lU
  have ex {S} := Rescales.exists_exchange (c := c) (S := S) ⟨ψ.injective_iff.2 ker, range⟩ cU oD (On.mono vE lU)
  have rank {X} (l : X ≤ E.left c) (o : On V X) : rk (rescale ψ X) = rk X / rk E := by
    obtain ⟨Y, cY, k⟩ := exists_on (rescale ψ X)
    obtain ⟨E', θ, θ', oE', r, -, -, e⟩ := ex (cV.union cY)
    obtain ⟨a, b⟩ := e X l (On.inl o) (On.mono o lU)
    rw [eq_div_iff pos.ne', mul_comm, ← r, ← rk_tens (On.indep_compl (On.inr k) oE').symm]
    exact le_antisymm (a ▸ Lin.Map.rk_image_le ..) (congr(rk $b).ge.trans (Lin.Map.rk_image_le ..))
  obtain ⟨Z, cZ, sub, zψ⟩ := Site.exists_large ((Site.eventually_subset (cS.union (cV.union cU))).and (eventually_on ψ.graph))
  simp only [Set.union_subset_iff] at sub
  obtain ⟨Q, φ, o, d, unit, near⟩ := h cZ (fun a j => rescale ψ (P a j)) fun a j u m v =>
    (On.indep_compl (Op.lies_iff.1 (oW u m v)) (rescale_mem oψ (oP a j))).symm
  obtain ⟨Y, cY, yψ, yφ, yM⟩ := Site.exists_large ((eventually_on ψ.graph).and ((Filter.eventually_all.2 fun v => eventually_on (φ v).graph).and
    (Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun j => eventually_on ((Q s).mix (P · j)))))
  obtain ⟨E', θ, θ', oE', r, a, b, e⟩ := ex cY
  have keep (v) {x} : x ∈ E' → (fun i => φ v (x i)) ∈ E' := Op.apply_mem (On.indep_compl (yφ v) oE').symm
  have inj (v) := (Op.isUnit_iff_bijective.1 (unit v)).1
  refine ⟨Q, fun v => θ'.comp ((act fun _ => φ v).comp θ), fun s => (o s).subset (by simp [sub]), d, fun v x m z => ?_, fun j δ small => ?_⟩
  · have := (b _ (keep v (a x m).1)).2.symm.trans congr(θ $z)
    rw [← (a x m).2, show θ x = 0 from funext fun i => inj v (by simpa using congrFun this i), map_zero]
  replace e s := e _ ((Q s).mix_le_iff'.2 fun a => inf_le_of_left_le (le a j)) (yM s j) (((o s).subset (by simp [sub])).mix fun a => On.mono (vP a j) lU)
  have ind {N : L.Sub c} (o : On Y N) : Indep E' N := (On.indep_compl o oE').symm
  have turn {N : L.Sub c} (o : On Y N) : (act fun p : ι × c => φ p.2).image (E'.tens N) = E'.tens ((act φ).image N) := by
    refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_tens.2 ⟨fun v => keep v ((mem_tens.1 m).1 v),
      fun i => Lin.Map.mem_image.2 ⟨_, (mem_tens.1 m).2 i, rfl⟩⟩)) ?_
    grw [rk_tens (ind ((hasMap_act yφ).image o)), (act φ).rk_image_le, Lin.Map.rk_image_eq _ _ fun _ _ e => funext fun p => inj _ (congrFun e p), rk_tens (ind o)]
    simp
  replace near := near j (δ / rk E) fun a => by
    set N := W.sup fun u => (act fun p : ι × c => u p.2).image (P a j) with eN
    have mem {u} (m : u ∈ W) {x} (k : x ∈ P a j) : (fun p : ι × c => u p.2 (x p)) ∈ N := (le_sup m : _ ≤ N) (Lin.Map.mem_image.2 ⟨x, k, rfl⟩)
    have keep {ι : Type} [Finite ι] {X : L.Sub ι} (o : On Tᶜ X) {u} (m : u ∈ W) (v) {x} : x ∈ X → (fun i => u v (x i)) ∈ X :=
      Op.apply_mem (On.indep_compl (Op.lies_iff.1 (oW u m v)) o).symm
    have : mulBy W (rescale ψ (P a j)) ⊔ rescale ψ (P a j) ≤ rescale ψ (N ⊔ P a j) := _root_.sup_le (mulBy_le.2 fun u m y k => mem_rescale.2 fun b => by
        convert (le_sup_left : N ≤ N ⊔ P a j) (mem m (mem_rescale.1 k b)) using 2 with p
        exact congrFun (Lin.Map.mem_graph.1 (keep oψ m p.2 (x := Sum.elim (fun _ => y p.2) (ψ fun _ => y p.2)) (Lin.Map.mem_graph.2 rfl))) _)
      fun y m => mem_rescale.2 fun b => (le_sup_right : _ ≤ N ⊔ P a j) (mem_rescale.1 m b)
    grw [exc, this, rank (le a j) (vP a j), rank (_root_.sup_le (Finset.sup_le fun u m => Lin.Map.image_le_iff.2 fun x k => ?_) (le a j))
      ((On V).sup ((On V).finsetSup fun u m => (hasMap_act fun _ => Op.lies_iff.1 ((oW u m _).mono TV)).image (vP a j)) (vP a j)), ← sub_div, ← small a]
    exacts [le_rfl, Lin.Map.mem_preimage.2 (mem_left.2 fun v => keep oE m v (mem_left.1 (le a j k) v))]
  simp only [fun s => mix_rescale (Q := Q s) ((o s).off_compl zψ) fun a => (o s).off_compl (On.mono (vP a j) sub.2.1)] at near
  rw [show cellwise _ = (θ'.left c).comp ((act fun p : ι × c => φ p.2).comp (θ.left c)) by ext; simp, Lin.Map.image_comp, Lin.Map.image_comp, (e true).1,
    turn (rescale_mem yψ (yM ..)), ← (e false).2]
  grw [Lin.Map.dist_image_le, dist_tens_right (ind ((hasMap_act yφ).image (rescale_mem yψ (yM ..)))) (ind (rescale_mem yψ (yM ..))), r, near]
  exact le_of_eq (by field_simp)

theorem exists_unit_eq (f : L.Map Unit Unit) {K : L.Sub Unit} (inj : ∀ x ∈ K, f x = 0 → x = 0) : ∃ φ : Op L, IsUnit φ ∧ ∀ x ∈ K, f x = fun _ => φ (x ()) := by
  obtain ⟨⟨C, i⟩, D, j⟩ := And.intro (exists_isCompl K) (exists_isCompl (f.image K))
  obtain ⟨g, -, ker, range⟩ := (Products.out (L := L)).rich.exists_map (E := K) (F := D) trivial trivial (by
    rw [← rk_add_of_isCompl j, ← f.rk_exact K, show K ⊓ f.ker = ⊥ from bot_unique fun x m => inj x m.1 (Lin.Map.mem_preimage.1 m.2)]; simp)
  obtain ⟨φ, -, e⟩ := exists_op (f.comp (projAlong i) + g)
  have eq (x) (m : x ∈ K) : f x = fun _ => φ (x ()) := by
    rw [← e]; change _ = f (projAlong i x) + g x; rw [(projAlong_eq_self i).2 m, Lin.Map.mem_preimage.1 (ker.ge m), add_zero]
  refine ⟨φ, isUnit_iff_rank.2 (sub_eq_zero.1 (Op.rk_ker.symm.trans (rk_eq_zero.2 (bot_unique fun x m => ?_)))).symm, eq⟩
  have z : f (projAlong i x) + g x = 0 := (e (x ())).trans (funext fun _ => Op.mem_ker.1 m)
  have k : x ∈ K := ker.le (Lin.Map.mem_preimage.2 (j.inf_eq_bot.le ⟨Lin.Map.mem_image.2 ⟨_, neg_mem (projAlong_mem i x),
    by simpa using neg_eq_of_add_eq_zero_right z⟩, range.le (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)⟩))
  exact inj x k ((eq x k).trans (funext fun _ => Op.mem_ker.1 m))

open Classical in
def lineAt (o : Option ι) : Mat Unit ι := .of fun x i => if ∀ j ∈ o, j = i then x () else 0

variable [Nonempty ι] (G : L.Sub Unit)

theorem exists_scalar (Φ : L.Map ι ι) (inj : ∀ x ∈ G.pow ι, Φ x = 0 → x = 0) : ∃ (φ : Op L) (K : L.Sub Unit), IsUnit φ ∧ K ≤ G ∧
    (∀ x ∈ K.pow ι, Φ x = fun i => φ (x i)) ∧ exc G K ≤ ∑ o, exc (G.map (lineAt o)) (Φ.preimage (G.map (lineAt o))) := by
  classical
  inhabit ι
  let K := G ⊓ univ.inf fun o => (Φ.preimage (G.map (lineAt o))).comap (lineAt o)
  let f : L.Map Unit Unit := (Lin.Map.ofMat (.pull fun _ => default)).comp (Φ.comp (.ofMat (lineAt none)))
  have diag (x) (m : x ∈ K.pow ι) (i) : Φ x i = Φ ((lineAt i).app fun _ => x i) i := by
    conv_lhs => rw [show x = ∑ j : ι, (lineAt j).app fun _ => x j by ext; simp [lineAt], map_sum, Finset.sum_apply]
    refine Fintype.sum_eq_single i fun j n => ?_
    obtain ⟨y, -, e⟩ := Lin.Map.mem_preimage.1 (mem_finsetInf.1 (Lin.Sub.mem_pow.1 m j).2 j (mem_univ _))
    exact (congrFun e i).symm.trans (by simp [lineAt, n])
  have eq (x) (m : x ∈ K.pow ι) (i) : Φ x i = f (fun _ => x i) () := by
    have k := Lin.Sub.mem_pow.1 m i
    obtain ⟨y, -, e⟩ := Lin.Map.mem_preimage.1 (mem_finsetInf.1 k.2 none (mem_univ _))
    rw [diag x m, ← diag (fun _ => x i) (Lin.Sub.mem_pow.2 fun _ => k)]; simp [f, lineAt] at e ⊢; rw [← e]
  obtain ⟨φ, u, e⟩ := exists_unit_eq f (K := K) fun x m z => funext fun _ => congrFun (inj (fun _ => x ()) (Lin.Sub.mem_pow.2 fun _ => m.1)
    (funext fun i => (eq _ (Lin.Sub.mem_pow.2 fun _ => m) i).trans (congrFun z ()))) default
  refine ⟨φ, K, u, inf_le_left, fun x m => funext fun i => by rw [eq x m, e _ (Lin.Sub.mem_pow.1 m i)], ?_⟩
  grw [excess_inf_le₂, excess_self₃, zero_add]; nth_rw 1 [← inf_const (univ_nonempty (α := Option ι)) G]
  exact (exc_finsetInf_le_sum₂ ..).trans (sum_le_sum fun o _ => by simpa using (excess_image_eq_excess_preimage (.ofMat (lineAt o)) G (Φ.preimage (G.map (lineAt o)))).ge)

theorem exists_scalars (Φ : c → L.Map ι ι) (inj : ∀ v, ∀ x ∈ G.pow ι, Φ v x = 0 → x = 0) {ε : ℝ}
    (h : ∀ o, dist ((cellwise Φ).image ((G.map (lineAt o)).left c)) ((G.map (lineAt o)).left c) ≤ ε) : ∃ φ : c → Op L, (∀ v, IsUnit (φ v)) ∧
    ∀ X ≤ (G.pow ι).left c, dist ((act fun p : ι × c => φ p.2).image X) ((cellwise Φ).image X) ≤ 2 * (Fintype.card ι * ((Fintype.card ι + 1) * ε)) := by
  choose φ K u le eq small using fun v => exists_scalar G (Φ v) (inj v)
  refine ⟨φ, u, fun X l => ?_⟩
  have sum (Y : L.Sub ι) (Z : c → L.Sub ι) : exc (Y.left c) (columns Z) = ∑ v, exc Y (Z v) := by
    simp [excess_eq_rank_sub_rank_inf₂, show Y.left c ⊓ columns Z = columns fun v => Y ⊓ Z v by ext; simp [forall_and]]
  set N := X ⊓ columns fun v => (K v).pow ι
  have near : dist N X ≤ Fintype.card ι * ((Fintype.card ι + 1) * ε) := by
    have k (v) : exc (G.pow ι) ((K v).pow ι) = Fintype.card ι * exc G (K v) := by rw [excess_of_ge₂ (le v), excess_of_ge₂ (by gcongr; exact le v)]; simp [mul_sub]
    grw [dist_of_le inf_le_left, ← excess_eq_rank_sub_rank_inf₂, l, sum]; simp only [k, ← mul_sum]; gcongr
    grw [small, sum_comm]; refine (sum_le_card_nsmul _ _ ε fun o _ => le_trans ?_ (h o)).trans (by simp)
    grw [← sum, ← excess_le_dist₂, excess_image_eq_excess_preimage]; exact le_of_eq (by congr 1; ext; simp)
  have e : (act fun p : ι × c => φ p.2).image N = (cellwise Φ).image N := by
    ext y; simp only [Lin.Map.mem_image]; exact exists_congr fun x => and_congr_right fun m => by simp [fun v => eq v _ (mem_columns.1 m.2 v)]
  grw [dist_triangle_left _ _ ((cellwise Φ).image N), (cellwise Φ).dist_image_le, ← e, Lin.Map.dist_image_le]; linarith

end Grand.Code
