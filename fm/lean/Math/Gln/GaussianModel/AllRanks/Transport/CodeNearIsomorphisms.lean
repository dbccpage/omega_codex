import Gln.GaussianModel.AllRanks.Transport.IntegralGrid

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub

variable {L : Lin} {c ι κ α : Type} [Fintype c] [Finite ι] [Finite κ] [Finite α]

def tuples (Z : ι → L.Sub (c ⊕ Unit)) : L.Sub ((ι × c) ⊕ ι) := inter fun i => (Z i).comap (.prod (.pull (i, ·)) (.pull fun _ => i))

@[simp] theorem rel_inter {Z : α → L.Sub (ι ⊕ κ)} {x y} : (inter Z).Rel x y ↔ ∀ a, (Z a).Rel x y := mem_inter

@[simp] theorem rel_tuples {Z : ι → L.Sub (c ⊕ Unit)} {y x} : (tuples Z).Rel y x ↔ ∀ i, (Z i).Rel (fun v => y (i, v)) fun _ => x i := by simp [tuples]

theorem tuples_mem {C : Class L} {Z : ι → L.Sub (c ⊕ Unit)} (h : ∀ i, C (Z i)) : C (tuples Z) := by unfold tuples; in_class

theorem map_tuples (Z : ι → L.Sub (c ⊕ Unit)) (i) : ((tuples Z).relPreimage ⊥).map (.pull (i, ·)) = (Z i).relPreimage ⊥ := by
  classical
  ext y; simp only [mem_map, mem_relPreimage, mem_bot, rel_tuples, exists_eq_left, Mat.pull_app]
  refine ⟨fun ⟨z, r, e⟩ => e ▸ r i, fun r => ⟨fun v => if v.1 = i then y v.2 else 0, fun j => ?_, by simp⟩⟩
  by_cases h : j = i <;> simp only [h, ite_true, ite_false]
  exacts [r, .zero]

def join (Z : Bool → L.Sub (c ⊕ Unit)) : L.Sub Bool := (inter fun b => (Z b).comap (.prod 1 (.pull fun _ => b)) : L.Sub (c ⊕ Bool)).map .snd

@[simp] theorem mem_join {Z : Bool → L.Sub (c ⊕ Unit)} {x} : x ∈ join Z ↔ ∃ y, ∀ b, (Z b).Rel y fun _ => x b := by
  rw [join, mem_map_snd]; simp

theorem join_mem {C : Class L} {Z : Bool → L.Sub (c ⊕ Unit)} (h : ∀ b, C (Z b)) : C (join Z) := by unfold join; in_class

def paired (X : ι → L.Sub Bool) (K : L.Sub ι) (b : Bool) : L.Sub ι := (pi X ⊓ K.left Bool).map (.pull (·, b))

theorem mem_paired {X : ι → L.Sub Bool} {K b x} :
    x ∈ paired X K b ↔ ∃ z : Bool → ι → L.M, (∀ i, (z · i) ∈ X i) ∧ (∀ b, z b ∈ K) ∧ z b = x := by
  simp only [paired, mem_map, mem_inf, mem_pi, mem_left, Mat.pull_app]
  exact ⟨fun ⟨z, ⟨p, q⟩, e⟩ => ⟨fun b i => z (i, b), p, q, e⟩, fun ⟨z, p, q, e⟩ => ⟨fun v => z v.2 v.1, ⟨p, q⟩, e⟩⟩

variable [Tensor L] {δ ε ε' : ℝ} {X Y : ι → L.Sub Bool} {K : L.Sub ι}

theorem excess_inter_le {X Y : α → L.Sub ι} (h : ∀ a, exc (X a) (Y a) ≤ δ) : exc (inter X) (inter Y) ≤ Nat.card α * δ := by
  let _ := Fintype.ofFinite α
  suffices ∀ s : Finset α, exc (s.inf X) (s.inf Y) ≤ s.card * δ by simpa [inter] using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s m ih => rw [Finset.inf_cons, Finset.inf_cons, Finset.card_cons]; grw [excess_inf_inf, h, ih]; push_cast; linarith

theorem exc_tuples_le_card_mul {Z Z' : ι → L.Sub (c ⊕ Unit)} (h : ∀ i, exc (Z i) (Z' i) ≤ δ) : exc (tuples Z) (tuples Z') ≤ Nat.card ι * δ :=
  excess_inter_le fun i => (excess_comap_le₄ ..).trans (h i)

theorem excess_join_le {Z Z' : Bool → L.Sub (c ⊕ Unit)} (h : ∀ i, exc (Z i) (Z' i) ≤ δ) : exc (join Z) (join Z') ≤ 2 * δ :=
  (excess_map_le₃ ..).trans ((excess_inter_le fun b => (excess_comap_le₄ ..).trans (h b)).trans (by simp))

def Carries (X : ι → L.Sub Bool) (K : L.Sub ι) (ε : ℝ) : Prop := ∀ b, exc K (paired X K b) ≤ ε

theorem Carries.mono (h : Carries X K ε) (l : X ≤ Y) (e : ε ≤ ε') : Carries Y K ε' := fun b =>
  le_trans (excess_mono₃ le_rfl fun _ m => mem_paired.2 ((mem_paired.1 m).imp fun _ h => ⟨fun i => l i (h.1 i), h.2⟩)) ((h b).trans e)

theorem Carries.map (h : Carries X K ε) (u : κ → ι) : Carries (X ∘ u) (K.map (.pull u)) ε := fun b => by
  refine le_trans (excess_mono₃ le_rfl (map_le_iff.2 fun x m => ?_)) ((excess_map_le₃ (.pull u) ..).trans (h b))
  obtain ⟨z, p, q, rfl⟩ := mem_paired.1 m
  exact mem_comap.2 (mem_paired.2 ⟨fun b k => z b (u k), fun k => p (u k), fun b => mem_map.2 ⟨_, q b, by simp⟩, by simp⟩)

theorem rk_join_le (Z : Bool → L.Sub (c ⊕ Unit)) :
    rk (join Z) ≤ 1 + exc ((Z true).relPreimage ⊥) ((Z false).relPreimage ⊥) + rk ((Z false).relImage ⊥) := by
  have e := rk_exact (.pull fun _ : Unit => true) (join Z)
  rw [← rk_map_eq (X := _ ⊓ _) (f := .pull fun _ : Unit => false) (by simp +contextual [funext_iff])] at e
  have a : (join Z ⊓ ker (.pull fun _ : Unit => true)).map (.pull fun _ : Unit => false) ≤ (Z false).relImage ((Z true).relPreimage ⊥) := by
    rw [map_le_iff]; intro x m
    obtain ⟨⟨y, r⟩, z⟩ : (∃ y, ∀ b, (Z b).Rel y fun _ => x b) ∧ (fun _ : Unit => x true) = 0 := by simpa [-Bool.forall_bool] using m
    simpa using ⟨y, z ▸ r true, r false⟩
  have b : (Z false).relImage ((Z false).relPreimage ⊥) ≤ (Z false).relImage ⊥ := fun x m => by
    obtain ⟨y, r, s⟩ : ∃ y, (Z false).Rel y 0 ∧ (Z false).Rel y x := by simpa using m
    simpa using s.sub r
  have := exc_relImage_le₂ (Z false) (Z false) ((Z true).relPreimage ⊥) ((Z false).relPreimage ⊥)
  rw [excess_self₃] at this
  linarith [rk_mono a, rk_mono b, rk_le_one ((join Z).map (.pull fun _ : Unit => true)),
    rk_le_rk_add_excess ((Z false).relImage ((Z true).relPreimage ⊥)) ((Z false).relImage ((Z false).relPreimage ⊥))]

theorem carries_join {Z : Bool → ι → L.Sub (c ⊕ Unit)} (onto : ∀ b i, 1 - δ ≤ rk ((Z b i).map .snd))
    (h : dist ((tuples (Z true)).relPreimage K) ((tuples (Z false)).relPreimage K) ≤ ε) : Carries (fun i => join (Z · i)) K (Nat.card ι * δ + ε) := fun b => by
  let R := tuples (Z b) ⊓ K.comap .snd
  let K' := K ⊓ inter fun i => ((Z b i).map .snd).comap (.pull fun _ => i)
  have u : K' ≤ R.relImage ((tuples (Z b)).relPreimage K) := fun x m => by
    choose y r using fun i => mem_map_snd.1 (mem_comap.1 (mem_inter.1 m.2 i))
    have : (tuples (Z b)).Rel (fun p => y p.1 p.2) x := by simpa using r
    exact mem_relImage.2 ⟨_, mem_relPreimage.2 ⟨x, m.1, this⟩, rel_inf.2 ⟨this, rel_comap_snd.2 m.1⟩⟩
  have v : R.relImage ((tuples (Z !b)).relPreimage K) ≤ paired (fun i => join (Z · i)) K b := fun x m => by
    simp only [R, mem_relImage, mem_relPreimage, rel_inf, rel_tuples, rel_comap_snd] at m
    obtain ⟨y, ⟨x', m', r'⟩, r, m⟩ := m
    refine mem_paired.2 ⟨fun a => if a = b then x else x', fun i => mem_join.2 ⟨fun v => y (i, v), fun b' => ?_⟩, fun b' => ?_, by simp⟩
    all_goals obtain rfl | rfl := Bool.eq_or_eq_not b' b <;> simp [r, r', m, m']
  have w := (excess_mono₃ u v).trans (exc_relImage_le₂ ..)
  have n : exc ((tuples (Z b)).relPreimage K) ((tuples (Z !b)).relPreimage K) ≤ ε :=
    (excess_le_dist₂ ..).trans (by cases b; exacts [dist_comm (α := L.Sub (ι × c)) .. ▸ h, h])
  have o : exc K K' ≤ Nat.card ι * δ := by
    grw [excess_inf_le₂, excess_self₃, zero_add]
    refine le_trans (excess_mono₃ (fun _ _ => by simp) le_rfl) (excess_inter_le fun i => (excess_comap_le₄ _ ⊤ _).trans ?_)
    rw [excess_of_ge₂ le_top]; linarith [rk_le_one (⊤ : L.Sub Unit), onto b i]
  rw [excess_self₃] at w
  linarith [excess_triangle₄ K K' (paired (fun i => join (Z · i)) K b)]

variable [Complete L] [Products L] {Φ : Type*} {S T O : Set Site} {R : ℕ}

theorem exists_perm_into (c : S.Countable) (d : T.Countable) (big : ¬O.Countable) : ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ g '' (T \ S) ⊆ O \ S := by
  have e := Set.Infinite.natEmbedding (O \ S) fun f => big (f.countable.of_sdiff c)
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 d
  obtain ⟨g, h⟩ := Site.exists_extend d ((Subtype.val_injective.comp e.injective).comp_injOn i)
  have sub : g '' (T \ S) ⊆ O \ S := Set.image_subset_iff.2 fun t m => show g t ∈ O \ S from h t m.1 ▸ (e _).2
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ c (d.mono Set.sdiff_subset) 1 g Set.disjoint_sdiff_right (by simpa using Set.disjoint_sdiff_right.mono_right sub)
  exact ⟨k, a, Set.image_congr b ▸ sub⟩

theorem exists_unit_mix (Q : Partition L (Fin R)) (c : S.Countable) (o : Q.In (On Sᶜ)) (big : ¬O.Countable) :
    ∃ (P : Partition L (Fin R)) (θ : Op L), P.In (On (O \ S)) ∧ (∀ a, Q a = ⊥ → P a = ⊥) ∧ IsUnit θ ∧ Lies Sᶜ θ ∧
      ∀ {ι : Type} [Finite ι] (X : Fin R → L.Sub ι), (∀ a, On S (X a)) → (diag fun _ => θ).image (P.mix X) = Q.mix X := by
  obtain ⟨T, sub, cT, oT⟩ := On.exists_countable_family o
  obtain ⟨g, fix, d⟩ := exists_perm_into c cT big
  obtain ⟨Θ, -, oΘ, p, e⟩ := (Products.out (L := L)).swaps g⁻¹ S (ι := fun _ => Unit) (fun n => if h : n < R then perm g (Q ⟨n, h⟩) else ⊥) c
    (fun s m => by rw [Equiv.Perm.inv_eq_iff_eq, fix s m]) fun _ => trivial
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
  refine ⟨Q.image (perm g), θ, ((Partition.In.subset (T := T \ S) oT fun _ m => ⟨m, sub m⟩).copy g).subset d, by simp +contextual, u, Op.lies_iff.2 oΘ, fun {ι} _ X h => ?_⟩
  have t (Y : L.Sub ι) : (diag fun _ => θ).image Y = Op.turnEmb u Y := by ext; simp [Op.mem_turn_graph]
  rw [t, Partition.map_mix]
  refine congrArg₂ _ (Maass.Partition.ext fun a : Fin R => by simpa using e a) (funext fun a => eq_of_le_of_rk_le ?_ (Emb.rk_eq ..).ge)
  rw [← t, Lin.Map.image_le_iff]
  exact fun x m => Lin.Map.mem_preimage.2 (Op.apply_mem (On.indep_compl (h a) oΘ) m)

theorem Pigeon.exists_indep {p : Φ → c → Op L} {V : Set Φ} {η : ℝ} (h : Pigeon p V (fun _ : Bool => ι) R η) {G : L.Sub Unit}
    {P : Fin R → Bool → L.Sub (ι × c)} (big : ¬O.Countable) (cS : S.Countable) (sub : T ⊆ S) (v : ∀ f ∈ V, ∀ v, Lies T (p f v)) (g : On Tᶜ G)
    (o : ∀ a j, On Tᶜ (P a j)) (s : ∀ a j, On S (P a j)) (l : ∀ a j, P a j ≤ G.pow _)
    (e : ∀ a j, exc (spread (fun f v => p f v.2) V (P a j)) (P a j) ≤ δ) :
    ∃ (Q : Bool → Partition L (Fin R)) (φ : Bool → c → Op L), (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ b, (Q b).In (On (O \ S))) ∧
      (Q false).In (Q true).Off ∧ (∀ b v, IsUnit (φ b v) ∧ Lies Tᶜ (φ b v)) ∧ ∀ j,
        dist ((diag fun v : ι × c => φ true v.2).image ((Q true).mix (P · j))) ((diag fun v : ι × c => φ false v.2).image ((Q false).mix (P · j))) ≤
          4 * δ + η * (Fintype.card c * rk G) := by
  obtain ⟨Q, φ, dis, on, u, near⟩ := h G P S T δ cS (cS.mono sub) v g o l e
  rw [Set.union_eq_left.2 sub] at on
  obtain ⟨Q₁, θ₁, on₁, z₁, u₁, l₁, mix₁⟩ := exists_unit_mix (Q true) cS (on true) big
  obtain ⟨A, cA, oA⟩ := Q₁.exists_on
  obtain ⟨Q₂, θ₂, on₂, z₂, u₂, l₂, mix₂⟩ := exists_unit_mix (O := O \ A) (Q false) cS (on false) fun c => big (c.of_sdiff cA)
  rw [← Set.compl_subset_compl] at sub
  refine ⟨(cond · Q₁ Q₂), (cond · (φ · * θ₁) fun _ => θ₂), fun a => (dis a).imp (z₁ a) (z₂ a), Bool.forall_bool.2 ⟨on₂.subset fun _ m => ⟨m.1.1, m.2⟩, on₁⟩,
    fun a => oA.off (On.mono (on₂ a) fun _ m => m.1.2), Bool.forall_bool.2 ⟨fun _ => ⟨u₂, l₂.mono sub⟩,
      fun v => ⟨(u v).1.mul u₁, (lying (Op L) _).mul_mem (u v).2 (l₁.mono sub)⟩⟩, fun j => le_of_eq_of_le ?_ (near j)⟩
  rw [← mix₁ _ (s · j), ← mix₂ _ (s · j), ← Lin.Map.image_comp]; rfl

def moved (Q : Partition L (Fin R)) (φ : c → Op L) (Z : Fin R → L.Sub (c ⊕ Unit)) : L.Sub (c ⊕ Unit) := ((diag φ).prod (.ofMat 1)).image (Q.mix Z)

variable {Q : Partition L (Fin R)} {φ : c → Op L} {Z Z' : Fin R → L.Sub (c ⊕ Unit)}

theorem rel_moved {y x} : (moved Q φ Z).Rel y x ↔ ∃ z, (Q.mix Z).Rel z x ∧ (fun v => φ v (z v)) = y := by
  refine Lin.Map.mem_image.trans ⟨fun ⟨w, m, e⟩ => ?_, fun ⟨z, r, e⟩ => ⟨_, r, by simp [e]⟩⟩
  simp only [Lin.Map.prod_apply, Sum.elim_eq_iff, Lin.Map.ofMat_apply, Mat.one_app] at e
  exact ⟨_, e.2 ▸ mem_iff_rel.1 m, e.1⟩

theorem on_moved (q : Q.In (On T)) (l : ∀ v, Lies T (φ v)) (z : ∀ a, On T (Z a)) : On T (moved Q φ Z) :=
  (On T).relImage (by rw [Lin.Map.graph_prod, Lin.Map.graph_ofMat]; exact (On T).relProd (on_diag l) (by simp)) (q.mix z)

theorem exc_moved_le (z : ∀ a, Q.Off (Z a)) (z' : ∀ a, Q.Off (Z' a)) (h : ∀ a, exc (Z a) (Z' a) ≤ δ) : exc (moved Q φ Z) (moved Q φ Z') ≤ δ :=
  (Lin.Map.excess_image_le₄ ..).trans (Q.excess_mix_le z z' h)

theorem preimage_moved {Z : ι → Fin R → L.Sub (c ⊕ Unit)} (z : ∀ i a, Q.Off (Z i a)) (k : Q.Off K) :
    (diag fun v : ι × c => φ v.2).image (Q.mix fun a => (tuples (Z · a)).relPreimage K) = (tuples fun i => moved Q φ (Z i)).relPreimage K := by
  rw [Q.mix_relPreimage (fun a => tuples_mem (z · a)) fun _ => k, Q.mix_const k,
    show (Q.mix fun a => tuples (Z · a)) = tuples fun i => Q.mix (Z i) by simp only [tuples, Partition.mix_inter, Partition.mix_comap]]
  ext y; simp only [Lin.Map.mem_image, mem_relPreimage, rel_tuples, rel_moved]
  refine ⟨fun ⟨z, ⟨x, m, r⟩, e⟩ => ⟨x, m, fun i => ⟨_, r i, by simp [← e]⟩⟩, fun ⟨x, m, r⟩ => ?_⟩
  choose z r e using r
  exact ⟨fun v => z v.1 v.2, ⟨x, m, r⟩, funext fun v => congrFun (e v.1) v.2⟩

theorem le_rk_moved (z : ∀ a, Q.Off (Z a)) (h : ∀ a, δ ≤ rk ((Z a).map .snd)) : δ ≤ rk ((moved Q φ Z).map .snd) := by
  refine le_trans ?_ (rk_mono (a := (Q.mix Z).map .snd) fun x m => (mem_map_snd.1 m).elim fun y r => mem_map_snd.2 ⟨_, rel_moved.2 ⟨y, r, rfl⟩⟩)
  rw [← Q.mix_map _ z, Q.rk_mix fun a => by have := z a; in_class]
  exact Q.le_mean fun a _ => h a

theorem rk_moved_le (u : ∀ v, IsUnit (φ v)) (z : ∀ a, Q.Off (Z a)) (h : ∀ a, rk ((Z a).relImage ⊥) ≤ δ) : rk ((moved Q φ Z).relImage ⊥) ≤ δ := by
  refine (rk_mono (b := (Q.mix Z).relImage ⊥) fun x m => ?_).trans ?_
  · obtain ⟨y, e, r⟩ := mem_relImage.1 m
    obtain ⟨y, r, rfl⟩ := rel_moved.1 r
    exact mem_relImage.2 ⟨y, mem_bot.2 (funext fun v => (Op.isUnit_iff_bijective.1 (u v)).1 (by simpa using congrFun (mem_bot.1 e) v)), ‹_›⟩
  rw [relImage_bot, ← Partition.mix_comap, Q.rk_mix fun a => by have := z a; in_class]
  exact Q.mean_le fun a _ => relImage_bot (Z a) ▸ h a

theorem rel_moved_act {u : c → Op L} {w : Fin R → Op L} {ψ : Op L} (com : ∀ v, Commute (φ v) (u v)) (ou : ∀ v, Q.Off (u v).graph) (ow : ∀ a, Q.Off (w a).graph)
    (eq : ∀ a x, (fun _ => x) ∈ Q a → ψ x = w a x) (h : ∀ a y x, (Z a).Rel y x → (Z' a).Rel (fun v => u v (y v)) fun i => w a (x i)) {y x}
    (m : (moved Q φ Z).Rel y x) : (moved Q φ Z').Rel (fun v => u v (y v)) fun i => ψ (x i) := by
  obtain ⟨z, r, rfl⟩ := rel_moved.1 m
  refine rel_moved.2 ⟨fun v => u v (z v), ?_, funext fun v => congr($((com v).eq) (z v))⟩
  suffices Q.mix Z ≤ ((diag u).prod (diag fun _ : Unit => ψ)).preimage (Q.mix Z') by simpa [Lin.Sub.Rel] using this r
  refine Q.mix_le_iff'.2 fun a t k => Lin.Map.mem_preimage.2 (Q.inf_le_mix _ a ?_)
  have q := mem_pow.1 k.2
  simp only [Lin.Map.prod_apply, diag_apply, eq a _ (q _)]
  exact mem_inf.2 ⟨h a _ _ (mem_iff_rel.1 k.1), mem_pow.2 (Sum.forall.2 ⟨fun v => Op.apply_mem (Partition.off_iff.1 (ou v) a).symm (q (.inl v)),
    fun i => Op.apply_mem (Partition.off_iff.1 (ow a) a).symm (q (.inr i))⟩)⟩

attribute [irreducible] tuples join moved

end Grand.Transport
