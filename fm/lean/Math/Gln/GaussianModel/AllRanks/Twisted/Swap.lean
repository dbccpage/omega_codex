import Gln.GaussianModel.AllRanks.Twisted.Basic

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {J : Type} [Fintype J] {D D' X X' : J → Ω.Sub Unit} {Y : Ω.Sub Unit} {s : J → Auto Ω} {P : Class Ω}
  {k : SubField Ω} {S A : Set Site} {δ : ℝ}

def glue (D X : J → Ω.Sub Unit) : Ω.Sub Unit := univ.inf fun j => X j ⊔ D j

def split (D : J → Ω.Sub Unit) (Y : Ω.Sub Unit) : ℝ := ∑ j, exc Y (D j) - rk Y

def swap (D : J → Ω.Sub Unit) (s : J → Auto Ω) : Ω.Sub (Unit ⊕ Unit) := univ.inf fun j => ((s j).1.copair (-1)).preimage (D j)

omit [Tensor Ω] in
@[simp] theorem rel_swap {x y} : (swap D s).Rel x y ↔ ∀ j, s j • x - y ∈ D j := by simp [swap, Lin.Sub.Rel, Auto.apply_eq, sub_eq_add_neg]

omit [Tensor Ω] in
theorem swap_mem (d : ∀ j, P (D j)) (m : ∀ j, P (s j).1.graph) : P (swap D s) :=
  P.finsetInf fun j _ => (Class.HasMap.copair (m j) Class.HasMap.one.neg).preimage (d j)

omit [Tensor Ω] in
theorem glue_mem (d : ∀ j, P (D j)) (x : ∀ j, P (X j)) : P (glue D X) := P.finsetInf fun j _ => P.sup (x j) (d j)

omit [Tensor Ω] in
theorem smul_glue (a : Auto Ω) (D X : J → Ω.Sub Unit) : a • glue D X = glue (a • D ·) (a • X ·) := by
  simp only [glue, Auto.smul_finsetInf, Auto.smul_sup]

theorem dist_glue (D D' X : J → Ω.Sub Unit) : dist (glue D X) (glue D' X) ≤ ∑ j, dist (D j) (D' j) :=
  (dist_finsetInf ..).trans (sum_le_sum fun _ _ => (dist_sup_sup ..).trans (by simp))

theorem rk_glue_le (D X : J → Ω.Sub Unit) : rk (glue D X) ≤ rk (univ.inf D) + ∑ j, exc (X j) (D j) := by
  grw [rk_le_rk_add_excess _ (univ.inf D), glue, exc_finsetInf_le_sum₂]; simp [exc]

theorem split_le (D D' : J → Ω.Sub Unit) (Y Y') : split D Y ≤ split D' Y' + (Fintype.card J + 1) * dist Y Y' + ∑ j, dist (D j) (D' j) := by
  have := sum_le_sum (s := univ) fun j _ => show exc Y (D j) ≤ exc Y' (D' j) + dist Y Y' + dist (D j) (D' j) by
    linarith [excess_triangle₄ Y Y' (D j), excess_triangle₄ Y' (D' j) (D j), excess_le_dist₂ Y Y', dist_comm (D j) (D' j), excess_le_dist₂ (D' j) (D j)]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  unfold split; linarith [(abs_le.1 (abs_rk_sub_le Y Y')).1]

variable [AddCommGroup J]

variable (Ω J) in
structure Dial where
  Q : Partition Ω J
  turn : J → Auto Ω
  smul_event (i j) : turn j • Q (i + j) = Q i

namespace Dial
variable (d : Dial Ω J)

def In (P : Class Ω) : Prop := d.Q.In P ∧ ∀ j, P (d.turn j).1.graph

theorem In.subset {d : Dial Ω J} (h : d.In (On S)) (l : S ⊆ A) : d.In (On A) := ⟨h.1.subset l, fun j => On.mono (h.2 j) l⟩

theorem rk_event (i) : rk (d.Q i) = (Fintype.card J : ℝ)⁻¹ := by
  have e (j) : rk (d.Q j) = rk (d.Q i) := by rw [← d.smul_event i (j - i)]; simp
  exact eq_inv_of_mul_eq_one_right (by simpa [sum_congr rfl fun j _ => e j] using show ∑ j, rk (d.Q j) = 1 from d.Q.sum_rk)

@[simps] def map (σ : SitedFieldEmbedding Ω Ω') : Dial Ω' J := ⟨d.Q.image σ.toEmb, fun j => Auto.hom σ.toHom (d.turn j), fun i j =>
  (Auto.hom_smul _ _ σ.toHom).symm.trans (congrArg (σ ·) (d.smul_event i j))⟩

theorem In.map {d : Dial Ω J} {P' : Class Ω'} (h : d.In P) (σ : SitedFieldEmbedding Ω Ω') (l : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, P X → P' (σ X)) : (d.map σ).In P' :=
  ⟨fun i => l (h.1 i), fun j => by rw [map_turn, Auto.graph_hom]; exact l (h.2 j)⟩

theorem turn_mix (o : d.In (On S)) (x : ∀ i, On Sᶜ (X i)) (j) : d.turn j • d.Q.mix X = d.Q.mix fun i => X (i + j) := by
  rw [d.Q.mix_unit, d.Q.mix_unit, Auto.smul_finsetSup, ← map_univ_equiv (Equiv.addRight j), sup_map]
  simp [Function.comp_def, Auto.smul_inf, d.smul_event, Auto.smul_of_on (o.2 j) (x _)]

variable [Complete Ω]

variable (J) in
theorem exists_fresh (r : k.Rich) (c : A.Countable) : ∃ (d : Dial Ω J) (S : Set Site), d.In k.toClass ∧ d.In (On S) ∧ S.Countable ∧ Disjoint A S := by
  obtain ⟨Q, e, m, o⟩ := r.packings.exists_uniform J c
  have (j : J) := exists_smul_partition (Q := ⟨fun i => Q (i + j), (sup_map univ (Equiv.addRight j).toEmbedding Q).symm.trans (by rw [map_univ_equiv, Q.sup_eq]),
    by simp [e]⟩) r (fun _ => m _) m (by simp [e]) c (fun _ => o _) o
  choose s a b t using this
  choose T l cT f using o; choose T' l' cT' f' using b
  exact ⟨⟨Q, s, fun i j => t j i⟩, ⋃ j, T j ∪ T' j, ⟨m, a⟩, ⟨fun j => ⟨T j, Set.subset_iUnion_of_subset j (by simp), cT j, f j⟩,
    fun j => ⟨T' j, Set.subset_iUnion_of_subset j (by simp), cT' j, f' j⟩⟩, Set.countable_iUnion fun j => (cT j).union (cT' j),
    Set.subset_compl_iff_disjoint_left.1 (Set.iUnion_subset fun j => Set.union_subset (l j) (l' j))⟩

theorem exists_swap (r : k.Rich) (m : d.In k.toClass) (mD : ∀ j, k (D j)) (o : d.In (On S)) (oD : ∀ j, On Sᶜ (D j)) (c : A.Countable)
    (dj : Disjoint A S) (oA : ∀ j, On Aᶜ (D j)) (z : rk (univ.inf D) ≤ δ) (t : split D ⊤ ≤ δ) :
    ∃ g : Auto Ω, k g.1.graph ∧ On Aᶜ g.1.graph ∧ dist g.1.graph (swap D d.turn) ≤ 5 * δ ∧
      (∀ X : J → Ω.Sub Unit, (∀ i, On Sᶜ (X i)) → (∀ i, split D (X i) ≤ δ) →
        dist (g • d.Q.mix X) (d.Q.mix fun i => glue D fun j => X (i + j)) ≤ 8 * δ) ∧ ∀ Y, On Sᶜ Y → split D Y ≤ δ → dist (g • Y) Y ≤ 10 * δ := by
  have fix (j j') : d.turn j • D j' = D j' := Auto.smul_of_on (o.2 j) (oD j')
  obtain ⟨g, a, b, e⟩ := exists_extends r (swap_mem mD m.2) c (swap_mem oA fun j => On.compl (o.2 j) dj)
  rw [show (swap D d.turn).comap .inr = univ.inf D by ext; rw [mem_comap_inr]; simp, show (swap D d.turn).comap .inl = univ.inf D by
    ext x; rw [mem_comap_inl]; simpa using forall_congr' fun j => by conv_lhs => rw [← fix j j, Auto.mem_smul, inv_smul_smul]] at e
  have big : 1 - δ ≤ rk (swap D d.turn) := by
    have h (f : Ω.Map (Unit ⊕ Unit) Unit) (Z) : exc ⊤ (f.preimage Z) ≤ exc ⊤ Z := by rw [← f.preimage_top]; exact f.excess_preimage_le₄ ⊤ Z
    have : exc ⊤ (swap D d.turn) ≤ ∑ j, exc ⊤ (D j) := by grw [swap, excess_finsetInf_le₂]; exact sum_le_sum fun j _ => h _ (D j)
    rw [excess_of_ge₂ le_top] at this; simp [split] at this t; linarith
  have sw := excess_swap₂ (swap D d.turn) g.1.graph; simp only [Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one] at sw
  have main (X : J → Ω.Sub Unit) (x : ∀ i, On Sᶜ (X i)) (sp : ∀ i, split D (X i) ≤ δ) :
      dist (g • d.Q.mix X) (d.Q.mix fun i => glue D fun j => X (i + j)) ≤ 8 * δ := by
    have eq : (d.Q.mix fun i => glue D fun j => X (i + j)) = glue D fun j => d.turn j • d.Q.mix X := by
      simp only [glue, d.Q.mix_finsetInf, d.turn_mix o x]
      exact inf_congr rfl fun j _ => d.Q.mix_sup_const (fun _ => o.1.off (x _)) (o.1.off (oD j))
    have i : exc (g • d.Q.mix X) (glue D fun j => d.turn j • d.Q.mix X) ≤ exc g.1.graph (swap D d.turn) := by
      refine le_trans (excess_mono₃ le_rfl fun y h => ?_) ((exc_relImage_le₂ g.1.graph (swap D d.turn) (d.Q.mix X) (d.Q.mix X)).trans (by simp))
      obtain ⟨v, m, h⟩ := mem_relImage.1 h
      exact mem_finsetInf.2 fun j _ => Lin.Sub.mem_sup.2 ⟨d.turn j • v, by simpa, _, neg_mem (rel_swap.1 h j), by simp⟩
    have u := rk_glue_le D fun j => d.turn j • d.Q.mix X
    have v := d.Q.mean_le fun i _ => sp i
    have this (j : J) : exc (d.turn j • d.Q.mix X) (D j) = ∑ i, rk (d.Q i) * exc (X i) (D j) := by
      rw [← d.Q.excess_mix_left (fun _ => o.1.off (x _)) (o.1.off (oD j)), ← Auto.excess_smul₂ (d.turn j) (d.Q.mix X), fix]
    simp only [this] at u; simp only [split, mul_sub, sum_sub_distrib, mul_sum] at v
    rw [sum_comm, ← d.Q.rk_mix fun _ => o.1.off (x _)] at v
    rw [eq, dist_eq_two_mul_excess, Auto.rk_smul]; linarith
  refine ⟨g, a, b, by rw [dist_eq_excess_add_excess]; linarith, main, fun Y y sp => ?_⟩
  have := main (fun _ => Y) (fun _ => y) fun _ => sp
  rw [d.Q.mix_const (o.1.off y), d.Q.mix_const (o.1.off (glue_mem oD fun _ => y))] at this
  have l := dist_of_le (show Y ≤ glue D fun _ => Y from Finset.le_inf fun _ _ => le_sup_left)
  unfold split at sp; linarith [dist_triangle_right (g • Y) Y (glue D fun _ => Y), rk_glue_le D fun _ => Y]

end Dial
end Grand.Twisted
