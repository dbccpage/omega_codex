import Gln.GaussianModel.AllRanks.Transport.CodeNearIsomorphisms

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub
open scoped Pointwise

attribute [local irreducible] spread

variable {L : Lin} [Tensor L] [Complete L] [Products L] {c ι κ : Type} [Fintype c] [Finite ι] [Fintype κ] {Φ : Type*} [Monoid Φ] (p : c → Φ →* Op L)
  (π : Φ →* Op L) {U U' V : Set Φ} {G : L.Sub Unit} {K : L.Sub ι} {S T O : Set Site} {R : ℕ} {δ : ℝ}

variable (U G) in
def code : L.Sub c := spread (fun f v => p v f) U (G.map (.pull fun _ => ()))

variable (U G) in
def graph : L.Sub (c ⊕ Unit) := code (Sum.elim p fun _ => π) U G

theorem map_code (u : κ → c) : (code p U G).map (.pull u) = code (fun k => p (u k)) U G := by
  rw [code, map_spread, code]; congr 1; ext; simp

theorem graph_fst : (graph p π U G).map .fst = code p U G := map_code ..

theorem graph_snd : (graph p π U G).map .snd = spread (fun f _ => π f) U G := by
  rw [graph, map_code, code]; congr 1; ext; simp

@[gcongr] theorem code_mono (h : U ⊆ U') : code p U G ≤ code p U' G := spread_mono h le_rfl

variable {p π}

theorem graph_mono (h : U ⊆ U') : graph p π U G ≤ graph p π U' G := code_mono _ h

theorem rel_graph_mul {f x y} (m : f ∈ V) (r : (graph p π U G).Rel y x) :
    (graph p π (V * U) G).Rel (fun v => p v f (y v)) fun u => π f (x u) := by
  rw [graph, code, spread_mul, Lin.Sub.Rel]
  convert mem_spread (ρ := fun f i => Sum.elim p (fun _ => π) i f) m r using 1
  · rfl
  ext (_ | _) <;> rfl

theorem excess_graph_le (h : U ⊆ U') (a : rk (code p U' G) ≤ rk (code p U G) + δ) (b : rk ((graph p π U' G).relImage ⊥) ≤ δ) :
    exc (graph p π U' G) (graph p π U G) ≤ 2 * δ := by
  rw [excess_of_ge₂ (graph_mono h), ← rk_map_fst_add (graph p π U' G), ← relImage_bot, graph_fst]
  linarith [graph_fst p π ▸ rk_map_le .fst (graph p π U G)]

theorem excess_relations_le₂ {π : ι → Φ →* Op L} (one : 1 ∈ V) (a : rk (code p (V * U) G) ≤ rk (code p U G) + δ) (b : ∀ i, rk ((graph p (π i) (V * U) G).relImage ⊥) ≤ δ)
    (k : exc (spread (fun f i => π i f) V K) K ≤ δ) : exc (spread (fun f v => p v.2 f) V ((tuples fun i => graph p (π i) U G).relPreimage K))
      ((tuples fun i => graph p (π i) U G).relPreimage K) ≤ Nat.card ι * (2 * δ) + δ := by
  refine (excess_mono₃ (c := (tuples fun i => graph p (π i) (V * U) G).relPreimage (spread (fun f i => π i f) V K)) (spread_le_iff.2 fun f m y k => ?_) le_rfl).trans
    ((excess_relPreimage_le ..).trans (add_le_add (exc_tuples_le_card_mul fun i => excess_graph_le (Set.subset_mul_right _ one) a (b i)) k))
  obtain ⟨x, k, r⟩ := mem_relPreimage.1 k
  exact mem_relPreimage.2 ⟨_, mem_spread m k, rel_tuples.2 fun i => rel_graph_mul m (rel_tuples.1 r i)⟩

theorem exists_match {π : ι → Fin R → Φ →* Op L} {W N : Set Φ} {η : ℝ} (h : Pigeon (fun f v => p v f) V (fun _ : Bool => ι) R η) (big : ¬O.Countable)
    (cS : S.Countable) (cT : T.Countable) (cN : N.Countable) (one : 1 ∈ V) (wu : W ⊆ U) (vu : V * U ⊆ U') (nw : N * W ⊆ U')
    (new : ∀ f ∈ V ∪ N, ∀ v, Lies T (p v f)) (old : ∀ f ∈ U, (∀ v, Lies Tᶜ (p v f)) ∧ ∀ i a, Lies Tᶜ (π i a f)) (oG : On Tᶜ G) (oK : On Tᶜ K)
    (inG : code p U G ≤ G.pow c) (small : η * (Fintype.card c * rk G) ≤ δ) (hW : rk (code p (V * W) G) ≤ rk (code p W G) + δ)
    (hU : rk (code p U' G) ≤ rk (code p U G) + δ) (ker : ∀ i a, rk ((graph p (π i a) U' G).relImage ⊥) ≤ δ)
    (gen : ∀ i a, 1 - δ ≤ rk (spread (fun f (_ : Unit) => π i a f) W G)) (hK : ∀ a, exc (spread (fun f i => π i a f) V K) K ≤ δ) :
    ∃ (Q : Bool → Partition L (Fin R)) (X : ι → L.Sub Bool), (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ b, (Q b).In (On (O \ S))) ∧
      (Q false).In (Q true).Off ∧ X.FactorsThrough π ∧ (∀ i, On Tᶜ (X i)) ∧ Carries X K ((9 * Nat.card ι + 10) * δ) ∧ ∀ i (ψ : Φ → Bool → Op L),
        (∀ f ∈ N, ∀ b a x, (fun _ => x) ∈ Q b a → ψ f b x = π i a f x) → rk (spread ψ N (X i)) ≤ 1 + (9 * Nat.card ι + 10) * δ := by
  have pos : 0 ≤ δ := by linarith [rk_mono (code_mono p (G := G) (Set.subset_mul_right W one))]
  have pos' : 0 ≤ Nat.card ι * δ := by positivity
  have uu : U ⊆ U' := (Set.subset_mul_right _ one).trans vu
  obtain ⟨Y, rfl, rfl⟩ : ∃ Y : Bool → Set Φ, Y true = W ∧ Y false = U := ⟨(cond · W U), rfl, rfl⟩
  have le : ∀ j, Y j ⊆ Y false := Bool.forall_bool.2 ⟨le_rfl, wu⟩
  have ker' i a {U} (l : U ⊆ U') : rk ((graph p (π i a) U G).relImage ⊥) ≤ δ := le_trans (rk_mono (relImage_mono (graph_mono l) le_rfl)) (ker i a)
  have oZ j i a : On Tᶜ (graph p (π i a) (Y j) G) :=
    on_spread (fun f m => Sum.forall.2 ⟨(old f (le j m)).1, fun _ => (old f (le j m)).2 i a⟩) (by in_class)
  have cls {C : Class L} (k : C K) j : C (cond j K ⊥) := by cases j <;> simp [k]
  obtain ⟨A, cA, sub, aK, aZ, aN, aπ⟩ : ∃ A : Set Site, A.Countable ∧ S ∪ T ⊆ A ∧ On A K ∧ (∀ j i a, On A (graph p (π i a) (Y j) G)) ∧
      (∀ i a, On A (graph p (π i a) U' G)) ∧ ∀ f ∈ N, ∀ i a, On A (π i a f).graph := Site.exists_large <| (Site.eventually_subset (cS.union cT)).and <| by
    simp only [Filter.eventually_and, eventually_countable_ball cN, Filter.eventually_all, eventually_on, implies_true, and_self]
  rw [Set.union_subset_iff] at sub
  obtain ⟨Q, φ, dis, on, ind, lies, near⟩ := h.exists_indep (P := fun a j => (tuples fun i => graph p (π i a) (Y j) G).relPreimage (cond j K ⊥))
    (δ := Nat.card ι * (2 * δ) + δ) big cA sub.2
    (fun f m => new f (.inl m)) oG (fun a j => (On Tᶜ).relPreimage (tuples_mem (oZ j · a)) (cls oK j))
    (fun a j => (On A).relPreimage (tuples_mem (aZ j · a)) (cls aK j)) (fun a j y m => mem_pow.2 fun v => by
      obtain ⟨x, -, r⟩ := mem_relPreimage.1 m
      have := mem_map_fst.2 ⟨_, rel_tuples.1 r v.1⟩
      rw [graph_fst] at this
      exact mem_pow.1 (inG (code_mono p (le j) this)) v.2)
    fun a j => excess_relations_le₂ one (by cases j; exacts [(rk_mono (code_mono p vu)).trans hU, hW]) (ker' · a ((Set.mul_subset_mul_left (le j)).trans vu))
      (by cases j; exacts [(excess_eq_zero₂.2 (spread_le_iff.2 (by simp +contextual [funext_iff]))).trans_le pos, hK a])
  have off b {κ : Type} [Finite κ] {Y : L.Sub κ} (o : On A Y) : (Q b).Off Y := (on b).off_of_disjoint Set.disjoint_sdiff_right o
  simp only [fun b j => preimage_moved (φ := φ b) (fun i a => off b (aZ j i a)) (off b (cls aK j))] at near
  refine ⟨Q, fun i => join fun b => moved (Q b) (φ b) fun a => graph p (π i a) (Y true) G, dis, fun b => (on b).subset (Set.sdiff_subset_sdiff_right sub.1), ind,
    fun i j e => by simp only [e], fun i => join_mem fun b => on_moved ((on b).subset fun _ m n => m.2 (sub.2 n)) (lies b · |>.2) (oZ _ i), ?_, fun i ψ eq => ?_⟩
  · refine (carries_join (δ := δ) (Z := fun b i => moved (Q b) (φ b) fun a => graph p (π i a) (Y true) G)
      (fun b i => le_rk_moved (fun a => off b (aZ _ i a)) fun a => ?_) (near true)).mono le_rfl (by linarith)
    rw [graph_snd]; exact gen i a
  have a : spread ψ N (join fun b => moved (Q b) (φ b) fun a => graph p (π i a) (Y true) G) ≤ join fun b => moved (Q b) (φ b) fun a => graph p (π i a) U' G :=
    spread_le_iff.2 fun f m x k => (mem_join.1 k).elim fun y r => mem_join.2 ⟨fun v => p v f (y v), fun b =>
      rel_moved_act (w := (π i · f)) (fun v => (Lies.apart (lies b v).2 (new f (.inr m) v) disjoint_compl_left).commute)
        (fun v => off b (Op.lies_iff.1 ((new f (.inr m) v).mono sub.2))) (fun a => off b (aπ f m i a)) (eq f m b)
        (fun a _ _ r => rel_le_iff.1 (graph_mono nw) _ _ (rel_graph_mul m r)) (r b)⟩
  have b := excess_join_le fun b => exc_moved_le (φ := φ b) (fun a => off b (aN i a)) (fun a => off b (aZ false i a)) fun a => excess_graph_le uu hU (ker i a)
  have z := rk_moved_le (lies false · |>.1) (fun a => off false (aZ false i a)) fun a => ker' i a uu
  have n := (excess_map_le₃ (.pull fun v : c => (i, v)) _ _).trans ((excess_le_dist₂ _ _).trans (near false))
  simp only [Bool.cond_false, map_tuples] at n
  linarith [(rk_mono a).trans (rk_le_rk_add_excess _ (join fun b => moved (Q b) (φ b) fun a => graph p (π i a) (Y false) G)),
    rk_join_le fun b => moved (Q b) (φ b) fun a => graph p (π i a) (Y false) G]

end Grand.Transport
