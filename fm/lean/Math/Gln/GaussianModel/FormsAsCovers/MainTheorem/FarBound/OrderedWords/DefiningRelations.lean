import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.WordExactness

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat Filter Topology

variable {G L : Type} {S : Set G} {U V W : Formula G} {s : FreeRing G} {ε : ℝ}

variable (G) in
structure Link : Type 1 where
  {ι κ : Type}
  [unknowns : Fintype ι]
  [equations : Fintype κ]
  (p q : ι → FreeRing G)
  c : κ → ι → FreeRing G

attribute [instance] Link.unknowns Link.equations

def Tuple.row (X : Tuple G) {ι : Type} [Fintype ι] (p : ι → FreeRing G) : (ι → X.X.M) →ₗ[X.V.R] X.X.M := ∑ i, X.X.act (p i) ∘ₗ .proj i

theorem Tuple.row_apply (X : Tuple G) {ι : Type} [Fintype ι] (p : ι → FreeRing G) (x) : X.row p x = ∑ i, X.X.act (p i) (x i) := by simp [row]

theorem finite_pi {Λ : Type} [Ring Λ] {V : Values} (X : Mod Λ V) (ι : Type) [Finite ι] : RamanujanBound.moduleLength V.R (ι → X.M) ≠ ⊤ := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e h => rwa [RamanujanBound.moduleLength_congr (LinearEquiv.funCongrLeft V.R X.M e)]
  | h_empty => simp
  | h_option h => rw [RamanujanBound.moduleLength_congr (LinearEquiv.piOptionEquivProd V.R), RamanujanBound.moduleLength_eq_add_of_exact .inl_snd LinearMap.inl_injective LinearMap.snd_surjective]; simp [h, X.finite]

namespace Link

variable (R R' : Link G)

def Uses (S : Set G) : Prop := ∀ i, R.p i ∈ polys S ∧ R.q i ∈ polys S ∧ ∀ k, R.c k i ∈ polys S

def Holds (X : Tuple G) (v w : X.X.M) : Prop := ∃ x, (∀ k, X.row (R.c k) x = 0) ∧ X.row R.p x = v ∧ X.row R.q x = w

def push (V : Formula G) : Formula G := fun X => ((⨅ k, (X.row (R.c k)).ker) ⊓ (V X).comap (X.row R.p)).map (X.row R.q)

abbrev flip : Link G := ⟨R.q, R.p, R.c⟩

abbrev graph (s : FreeRing G) : Link G := ⟨fun _ : Unit => 1, fun _ => s, Empty.elim⟩

def error (s : FreeRing G) : Formula G := push ⟨R.p, fun i => s * R.p i - R.q i, R.c⟩ ⊤

abbrev join (p q e : R.ι ⊕ R'.ι → FreeRing G) : Link G := ⟨p, q, fun k : Option (R.κ ⊕ R'.κ) => k.elim e (Sum.elim (fun k => Sum.elim (R.c k) 0) (Sum.elim 0 <| R'.c ·))⟩

abbrev comp : Link G := R.join R' (Sum.elim 0 R'.p) (Sum.elim R.q 0) (Sum.elim R.p (-R'.q))

abbrev add : Link G := R.join R' (Sum.elim 0 R'.p) (Sum.elim R.q R'.q) (Sum.elim R.p (-R'.p))

variable {R R'} {X : Tuple G} {v w : X.X.M}

@[simp] theorem mem_push : w ∈ R.push V X ↔ ∃ v ∈ V X, R.Holds X v w := by simp [push, Holds]; grind

@[simp] theorem holds_flip : R.flip.Holds X v w ↔ R.Holds X w v := exists_congr (by grind)

@[simp] theorem holds_graph : (graph s).Holds X v w ↔ X.X.act s v = w := by simp [Holds, Tuple.row_apply, (Equiv.funUnique Unit _).exists_congr_left]

@[simp] theorem holds_comp : (R.comp R').Holds X v w ↔ ∃ u, R'.Holds X v u ∧ R.Holds X u w := by
  simp [Holds, Tuple.row_apply, (Equiv.sumArrowEquivProdArrow ..).exists_congr_left, Option.forall, add_neg_eq_zero]
  exact ⟨fun ⟨x, y, ⟨e, a, b⟩, p, q⟩ => ⟨y, ⟨b, p⟩, x, a, e, q⟩, fun ⟨y, ⟨b, p⟩, x, a, e, q⟩ => ⟨x, y, ⟨e, a, b⟩, p, q⟩⟩

@[simp] theorem holds_add : (R.add R').Holds X v w ↔ ∃ a b, R.Holds X v a ∧ R'.Holds X v b ∧ a + b = w := by
  have e : (R.add R').Holds X v w ↔ ∃ x y, (X.row R.p x = X.row R'.p y ∧ (∀ k, X.row (R.c k) x = 0) ∧ ∀ k, X.row (R'.c k) y = 0) ∧ X.row R'.p y = v ∧ X.row R.q x + X.row R'.q y = w := by
    simp [Holds, Tuple.row_apply, (Equiv.sumArrowEquivProdArrow ..).exists_congr_left, Option.forall, add_neg_eq_zero]
  rw [e]; unfold Holds; grind

theorem Holds.error (h : R.Holds X v w) (s) : X.X.act s v - w ∈ R.error s X := by
  obtain ⟨x, c, rfl, rfl⟩ := h
  exact mem_push.2 ⟨_, trivial, x, c, rfl, by simp [Tuple.row_apply]⟩

theorem uses_graph (m : s ∈ polys S) : (graph s).Uses S := by simp [Uses, m]

theorem Uses.flip (h : R.Uses S) : R.flip.Uses S := fun i => ⟨(h i).2.1, (h i).1, (h i).2.2⟩

theorem Uses.comp (h : R.Uses S) (k : R'.Uses S) : (R.comp R').Uses S := by unfold Uses at *; simp [Option.forall, h, k]

theorem Uses.add (h : R.Uses S) (k : R'.Uses S) : (R.add R').Uses S := by unfold Uses at *; simp [Option.forall, h, k]

theorem push_graph : (graph s).push V = V.map s := by ext; simp [Formula.map]

theorem push_flip : (graph s).flip.push V = V.comap s := by ext; simp [Formula.comap]

theorem dim_push (R : Link G) (l : U X ≤ V X) : X.X.dim (R.push V X) - X.X.dim (R.push U X) ≤ X.X.dim (V X) - X.X.dim (U X) := by
  let Y : Mod (FreeRing G) X.V := ⟨R.ι → X.X.M, finite_pi X.X _, FreeRing.lift 0⟩
  let K := ⨅ k, (X.row (R.c k)).ker
  have a (V : Formula G) := Mod.dim_map (A := Y) (X.row R.q) (K ⊓ (V X).comap (X.row R.p))
  have b (V : Formula G) := Mod.dim_map (A := Y) (X.row R.p) (K ⊓ (V X).comap (X.row R.p))
  simp only [inf_assoc K, inf_of_le_right (LinearMap.ker_le_comap _), ← Submodule.map_inf_eq_map_inf_comap] at b
  have c := Y.dim_mono (inf_le_inf_right (X.row R.q).ker (inf_le_inf_left K (Submodule.comap_mono (f := X.row R.p) l)))
  have d := X.X.dim_mono (sup_le (inf_le_right (a := K.map (X.row R.p))) l)
  rw [Mod.dim_sup, inf_assoc, inf_of_le_right l] at d
  unfold push; linarith [a U, a V, b U, b V]

end Link

def IsSolved (S : Set G) (V : Formula G) : Prop := ∃ R : Link G, R.Uses S ∧ R.push ⊤ = V

namespace IsSolved

open Link

theorem top : IsSolved S ⊤ := ⟨graph 1, uses_graph (one_mem _), by ext; simp⟩

theorem bot : IsSolved S ⊥ := ⟨graph 0, uses_graph (zero_mem _), by ext; simp [eq_comm]⟩

theorem push (h : IsSolved S V) {R : Link G} (u : R.Uses S) : IsSolved S (R.push V) := by
  obtain ⟨R', k, rfl⟩ := h
  exact ⟨_, u.comp k, by ext; simp; grind⟩

theorem sup (h : IsSolved S U) (k : IsSolved S V) : IsSolved S (U ⊔ V) := by
  obtain ⟨R, h, rfl⟩ := h; obtain ⟨R', k, rfl⟩ := k
  have z := (uses_graph (zero_mem (polys S))).flip
  exact ⟨_, (h.comp z).add (k.comp z), by ext; simp [Submodule.mem_sup, and_assoc]⟩

theorem inf (h : IsSolved S U) (k : IsSolved S V) : IsSolved S (U ⊓ V) := by
  obtain ⟨R, k, rfl⟩ := k
  convert h.push ((uses_graph (one_mem _)).add ((uses_graph (zero_mem _)).comp k.flip)) using 1
  ext; simp [and_assoc]

end IsSolved

section

variable (𝒰 : Ultrafilter (Tuple G))

def excess (U V : Formula G) : ℝ := share 𝒰 (U ⊔ V) - share 𝒰 V

theorem excess_le (l : U ≤ V ⊔ W) : excess 𝒰 U V ≤ share 𝒰 W := by
  have := share_mono 𝒰 (sup_le l le_sup_left)
  rw [share_sup 𝒰 V] at this; unfold excess; linarith [(share_mem 𝒰 (V ⊓ W)).1]

theorem excess_sup (U V W) : excess 𝒰 (U ⊔ W) (V ⊔ W) ≤ excess 𝒰 U V := by
  have := share_mono 𝒰 (le_inf (le_sup_right (a := U) (b := V)) (le_sup_left (b := W)))
  unfold excess; linarith [share_sup 𝒰 (U ⊔ V) (V ⊔ W), congrArg (share 𝒰) (show U ⊔ W ⊔ (V ⊔ W) = U ⊔ V ⊔ (V ⊔ W) by ac_rfl)]

theorem excess_inf (U V W) : excess 𝒰 (U ⊓ W) (V ⊓ W) ≤ excess 𝒰 U V := by
  have := share_mono 𝒰 (sup_le_sup_right (inf_le_left (a := U) (b := W)) V)
  unfold excess; linarith [share_sup 𝒰 (U ⊓ W) V, share_sup 𝒰 (U ⊓ W) (V ⊓ W), congrArg (share 𝒰) (show U ⊓ W ⊓ (V ⊓ W) = U ⊓ W ⊓ V by ac_rfl)]

theorem excess_trans (U V W) : excess 𝒰 U W ≤ excess 𝒰 U V + excess 𝒰 V W := by
  have := excess_sup 𝒰 U V W
  unfold excess at *; linarith [share_mono 𝒰 (le_sup_left (a := U ⊔ W) (b := V ⊔ W))]

theorem excess_push (R : Link G) (U V) : excess 𝒰 (R.push U) (R.push V) ≤ excess 𝒰 U V := by
  refine (sub_le_sub_right (share_mono 𝒰 (b := R.push (U ⊔ V)) (sup_le ?_ ?_)) _).trans (le_of_tendsto_of_tendsto' ((tendsto_share ..).sub (tendsto_share ..))
    ((tendsto_share ..).sub (tendsto_share ..)) fun X => by simpa only [← sub_div] using div_le_div_of_nonneg_right (R.dim_push (V := U ⊔ V) le_sup_right) X.X.len_nonneg)
  all_goals intro X; unfold Link.push; gcongr; simp

end

variable (𝒜 ℬ : L → Ultrafilter (Tuple G))

def DefinesAt (S : Set G) (s : FreeRing G) (ε : ℝ) : Prop := ∃ R : Link G, R.Uses S ∧
  ∀ l, share (𝒜 l) (R.error s) ≤ ε ∧ share (ℬ l) (R.error s) ≤ ε ∧ excess (𝒜 l) ⊤ (R.flip.push ⊤) ≤ ε

def Defines (S : Set G) (s : FreeRing G) : Prop := ∀ ε > 0, DefinesAt 𝒜 ℬ S s ε

variable {𝒜 ℬ}

theorem Link.error_le {R : Link G} (h : ∀ X v w, R.Holds X v w → X.X.act s v - w ∈ V X) : R.error s ≤ V := fun X _ m => by
  obtain ⟨_, -, x, c, -, rfl⟩ := mem_push.1 m
  simpa [Tuple.row_apply] using h X _ _ ⟨x, c, rfl, rfl⟩

theorem Defines.of_mem (m : s ∈ polys S) : Defines 𝒜 ℬ S s := fun ε pos => ⟨_, Link.uses_graph m, fun l => by
  rw [bot_unique (Link.error_le (R := .graph s) (by simp)), show Link.push _ ⊤ = ⊤ by ext; simp]; simp [share_bot, excess, pos.le]⟩

theorem Link.Uses.definesAt {R : Link G} (h : R.Uses S) (x : R.ι → FreeRing G) (y : R.κ → FreeRing G) (sub : ∀ i (X : Tuple G), X.X.im (s * R.p i - R.q i - ∑ k, y k * R.c k i) ≤ U X)
    (small : ∀ l, share (𝒜 l) U ≤ ε ∧ share (ℬ l) U ≤ ε) (total : ∀ l, rank (𝒜 l) (1 - ∑ i, R.p i * x i) + ∑ k, rank (𝒜 l) (∑ i, R.c k i * x i) ≤ ε) : DefinesAt 𝒜 ℬ S s ε := by
  have le : R.error s ≤ U := Link.error_le <| by
    rintro X _ _ ⟨v, c, rfl, rfl⟩
    have zero : ∑ i, ∑ k, X.X.act (y k) (X.X.act (R.c k i) (v i)) = 0 := by rw [Finset.sum_comm]; simp only [← map_sum, ← Tuple.row_apply, c, map_zero, Finset.sum_const_zero]
    simpa [Tuple.row_apply, zero] using Submodule.sum_mem (U X) (t := .univ) fun i _ => sub i X ⟨v i, rfl⟩
  refine ⟨R, h, fun l => ⟨(share_mono _ le).trans (small l).1, (share_mono _ le).trans (small l).2, le_trans ?_ (total l)⟩⟩
  have ker (a) : excess (𝒜 l) ⊤ (Formula.comap ⊥ a) ≤ rank (𝒜 l) a := by
    have := excess_push (𝒜 l) (graph a).flip (·.X.im a) ⊥
    rwa [push_flip, push_flip, show Formula.comap (·.X.im a) a = ⊤ from top_unique fun _ v _ => ⟨v, rfl⟩, excess.eq_1 _ _ ⊥, sup_bot_eq, share_bot, sub_zero] at this
  have meet (V W : Formula G) : excess (𝒜 l) ⊤ (V ⊓ W) ≤ excess (𝒜 l) ⊤ V + excess (𝒜 l) ⊤ W := by
    linarith [top_inf_eq W ▸ excess_inf (𝒜 l) ⊤ V W, excess_trans (𝒜 l) ⊤ W (V ⊓ W)]
  have all (t : Finset R.κ) : excess (𝒜 l) ⊤ (t.inf (fun k => Formula.comap ⊥ (∑ i, R.c k i * x i)) ⊓ Formula.comap ⊥ (1 - ∑ i, R.p i * x i)) ≤
      rank (𝒜 l) (1 - ∑ i, R.p i * x i) + ∑ k ∈ t, rank (𝒜 l) (∑ i, R.c k i * x i) := by
    induction t using Finset.cons_induction with
    | empty => simpa using ker _
    | cons k t _ h =>
      rw [Finset.inf_cons, Finset.sum_cons, inf_assoc, add_left_comm]
      exact (meet ..).trans (add_le_add (ker _) h)
  refine le_trans ?_ (all .univ)
  simp only [excess, top_sup_eq]
  refine sub_le_sub_left (share_mono _ fun X v m => (mem_push (R := R.flip) (V := ⊤)).2 ⟨_, Submodule.mem_top, holds_flip.2 ⟨fun i => X.X.act (x i) v, fun k => ?_, ?_, rfl⟩⟩) _
  · simpa [Tuple.row_apply, Formula.comap] using Finset.inf_le (f := fun k => Formula.comap ⊥ (∑ i, R.c k i * x i)) (Finset.mem_univ k) X m.1
  · symm; simpa [Tuple.row_apply, Formula.comap, sub_eq_zero] using m.2

theorem eventually_defines {T} (m : s ∈ polys T) : ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ ⦃𝒜 ℬ : L → _⦄, (∀ a ∈ T, DefinesAt 𝒜 ℬ S (.of a) δ) → DefinesAt 𝒜 ℬ S s ε := by
  suffices ∀ s, ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ ⦃𝒜 ℬ : L → _⦄, (∀ a ∈ T, DefinesAt 𝒜 ℬ S (.of a) δ) → DefinesAt 𝒜 ℬ S (FreeRing.map ((↑) : T → G) s) ε by
    obtain ⟨s, rfl⟩ := (Subring.closure_le (t := (FreeRing.map ((↑) : T → G)).range)).2 (Set.image_subset_iff.2 fun a m => ⟨.of ⟨a, m⟩, FreeRing.map_of ..⟩) m
    exact this s
  clear m; intro s
  have le (𝒰) {U V W : Formula G} (l : U ≤ V ⊔ W) : share 𝒰 U ≤ share 𝒰 V + share 𝒰 W := (share_mono 𝒰 le_sup_left).trans (sub_le_iff_le_add'.1 (excess_le 𝒰 l))
  induction s with
  | neg_one => exact fun ε pos => .of_forall fun _ _ _ _ => Defines.of_mem (by simp) ε pos
  | of a =>
    refine fun ε pos => (eventually_le_nhds pos).mono fun δ le _ _ h => ?_
    rw [FreeRing.map_of]; exact (h a a.2).imp fun _ => .imp_right fun h l => by refine ⟨?_, ?_, ?_⟩ <;> linarith [h l]
  | add s t p q =>
    intro ε pos
    rw [map_add]; generalize FreeRing.map _ s = s, FreeRing.map _ t = t at *
    filter_upwards [p _ (half_pos pos), q _ (half_pos pos)] with δ p q 𝒜 ℬ h
    obtain ⟨R, u, p⟩ := p h; obtain ⟨T, v, q⟩ := q h
    have e : (R.add T).error (s + t) ≤ R.error s ⊔ T.error t := Link.error_le fun X v _ h => by
      obtain ⟨_, _, a, b, rfl⟩ := Link.holds_add.1 h
      simpa [sub_add_sub_comm] using Submodule.add_mem_sup (a.error s) (b.error t)
    refine ⟨_, u.add v, fun l => ⟨by linarith [p l, q l, le (𝒜 l) e], by linarith [p l, q l, le (ℬ l) e], ?_⟩⟩
    rw [show (R.add T).flip.push ⊤ = R.flip.push ⊤ ⊓ T.flip.push ⊤ by ext; simp]
    linarith [p l, q l, top_inf_eq (T.flip.push ⊤) ▸ excess_inf (𝒜 l) ⊤ (R.flip.push ⊤) (T.flip.push ⊤), excess_trans (𝒜 l) ⊤ (T.flip.push ⊤) (R.flip.push ⊤ ⊓ T.flip.push ⊤)]
  | mul s t p q =>
    intro ε pos
    rw [map_mul]; generalize FreeRing.map _ s = s, FreeRing.map _ t = t at *
    filter_upwards [p _ (half_pos pos), q _ (half_pos pos)] with δ p q 𝒜 ℬ h
    obtain ⟨R, u, p⟩ := p h; obtain ⟨T, v, q⟩ := q h
    have e : (R.comp T).error (s * t) ≤ R.error s ⊔ (T.error t).map s := Link.error_le fun X v _ h => by
      obtain ⟨_, a, b⟩ := Link.holds_comp.1 h
      simpa [Formula.map] using Submodule.add_mem_sup (b.error s) (Submodule.mem_map_of_mem (f := X.X.act s) (a.error t))
    have m (𝒰) : share 𝒰 ((T.error t).map s) ≤ share 𝒰 (T.error t) := (share_map ..).trans_le (sub_le_self _ (share_mem ..).1)
    refine ⟨_, u.comp v, fun l => ⟨by linarith [p l, q l, le (𝒜 l) e, m (𝒜 l)], by linarith [p l, q l, le (ℬ l) e, m (ℬ l)], ?_⟩⟩
    rw [show (R.comp T).flip.push ⊤ = T.flip.push (R.flip.push ⊤) by ext; simp; grind]
    linarith [p l, q l, excess_push (𝒜 l) T.flip ⊤ (R.flip.push ⊤), excess_trans (𝒜 l) ⊤ (T.flip.push ⊤) (T.flip.push (R.flip.push ⊤))]

theorem Made.eventually_solved {T} (m : Made T V) (pos : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ ⦃𝒜 ℬ : L → _⦄, (∀ a ∈ T, DefinesAt 𝒜 ℬ S (.of a) δ) →
    ∃ U, IsSolved S U ∧ ∀ l, excess (𝒜 l) V U ≤ ε ∧ excess (ℬ l) U V ≤ ε := by
  have left (𝒰) {U V W : Formula G} (l : U ≤ V) : excess 𝒰 U W ≤ excess 𝒰 V W := sub_le_sub_right (share_mono 𝒰 (sup_le_sup_right l _)) _
  have cut (𝒰) (V W : Formula G) : excess 𝒰 V (W ⊓ V) ≤ excess 𝒰 ⊤ W := by simpa only [top_inf_eq] using excess_inf 𝒰 ⊤ W V
  induction m generalizing ε with
  | bot => exact .of_forall fun _ _ _ _ => ⟨_, .bot, by simp [excess, pos.le]⟩
  | top => exact .of_forall fun _ _ _ _ => ⟨_, .top, by simp [excess, pos.le]⟩
  | sup _ _ p q =>
    filter_upwards [p (half_pos pos), q (half_pos pos)] with δ p q 𝒜 ℬ h
    obtain ⟨_, a, p⟩ := p h; obtain ⟨_, b, q⟩ := q h
    have key {𝒰} {A B C D : Formula G} (p : excess 𝒰 A C ≤ ε / 2) (q : excess 𝒰 B D ≤ ε / 2) : excess 𝒰 (A ⊔ B) (C ⊔ D) ≤ ε := by
      grw [excess_trans 𝒰 _ (C ⊔ B), excess_sup, sup_comm C, sup_comm C, excess_sup, p, q, add_halves]
    exact ⟨_, a.sup b, fun l => ⟨key (p l).1 (q l).1, key (p l).2 (q l).2⟩⟩
  | inf _ _ p q =>
    filter_upwards [p (half_pos pos), q (half_pos pos)] with δ p q 𝒜 ℬ h
    obtain ⟨_, a, p⟩ := p h; obtain ⟨_, b, q⟩ := q h
    have key {𝒰} {A B C D : Formula G} (p : excess 𝒰 A C ≤ ε / 2) (q : excess 𝒰 B D ≤ ε / 2) : excess 𝒰 (A ⊓ B) (C ⊓ D) ≤ ε := by
      grw [excess_trans 𝒰 _ (C ⊓ B), excess_inf, inf_comm C, inf_comm C, excess_inf, p, q, add_halves]
    exact ⟨_, a.inf b, fun l => ⟨key (p l).1 (q l).1, key (p l).2 (q l).2⟩⟩
  | @map V s _ _ p =>
    filter_upwards [@p (ε / 3) (by positivity), eventually_defines (L := L) (S := S) ‹s ∈ _› (ε / 3) (by positivity)] with δ p q 𝒜 ℬ h
    obtain ⟨U, a, p⟩ := p h; obtain ⟨R, u, q⟩ := q h
    refine ⟨_, a.push u, fun l => ⟨?_, ?_⟩⟩
    · grw [excess_trans _ _ (R.push V), excess_push, ← Link.push_graph, excess_trans _ _ ((Link.graph s).push (R.flip.push ⊤ ⊓ V)), excess_push, cut,
        excess_le (V := R.push V) (W := R.error s)]
      · linarith [p l, q l]
      intro X _ m
      obtain ⟨v, ⟨⟨w, r⟩, n⟩, rfl⟩ := by simpa using m
      exact Submodule.mem_sup.2 ⟨w, Link.mem_push.2 ⟨v, n, r⟩, _, r.error s, by simp⟩
    · grw [excess_trans _ _ (R.push V), excess_push, excess_le (U := R.push V) (W := R.error s)]
      · linarith [p l, q l]
      exact fun X w m => let ⟨v, m, r⟩ := Link.mem_push.1 m; Submodule.mem_sup.2 ⟨_, ⟨v, m, rfl⟩, _, neg_mem (r.error s), by simp⟩
  | @comap V s _ _ p =>
    filter_upwards [@p (ε / 3) (by positivity), eventually_defines (L := L) (S := S) ‹s ∈ _› (ε / 3) (by positivity)] with δ p q 𝒜 ℬ h
    obtain ⟨U, a, p⟩ := p h; obtain ⟨R, u, q⟩ := q h
    refine ⟨_, a.push u.flip, fun l => ⟨?_, ?_⟩⟩
    · grw [excess_trans _ _ (R.flip.push V), excess_push, excess_trans _ _ (R.flip.push ⊤ ⊓ V.comap s), cut, left (U := _ ⊓ _) (V := R.flip.push (V ⊔ R.error s)), excess_push,
        excess_le (U := _ ⊔ _) _ le_rfl]
      · linarith [p l, q l]
      refine fun X v m => let ⟨w, _, r⟩ := Link.mem_push.1 m.1; Link.mem_push.2 ⟨w, Submodule.mem_sup.2 ⟨_, m.2, _, neg_mem ((Link.holds_flip.1 r).error s), by simp⟩, r⟩
    · grw [excess_trans _ _ (R.flip.push V), excess_push, left (U := R.flip.push V) (V := (V ⊔ R.error s).comap s), ← Link.push_flip, ← Link.push_flip, excess_push,
        excess_le (U := _ ⊔ _) _ le_rfl]
      · linarith [p l, q l]
      exact fun X v m => let ⟨w, m, r⟩ := Link.mem_push.1 m; Submodule.mem_sup.2 ⟨w, m, _, (Link.holds_flip.1 r).error s, by simp⟩

end FormsAsCovers.Summit.Far.Orders
