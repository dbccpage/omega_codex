import Gln.GaussianModel.AllRanks.Twisted.CrossRatios
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {I : Type*} {P : Class Ω} {K X Y B B' : Ω.Sub Unit}

theorem congruenceRel_mem (k : P K) (x : P X) (y : P Y) : P (congruenceRel K X Y) := by unfold congruenceRel; in_class

theorem cross_mem (x : P X) (y : P Y) (b : P B) (b' : P B') : P (cross X Y B B') := P.relComp (congruenceRel_mem b x y) (congruenceRel_mem b' y x)

theorem map_cross {Ω' : Lin} (σ : Hom Ω Ω') (X Y B B') : σ (cross X Y B B') = cross (σ X) (σ Y) (σ B) (σ B') := by simp [cross, congruenceRel]

theorem smul_cross (a : Auto Ω) (X Y B B') : a • cross X Y B B' = cross (a • X) (a • Y) (a • B) (a • B' : Ω.Sub Unit) := map_cross (Auto.toHom a) ..

theorem pow_eq_prod (X : Ω.Sub Unit) : X.pow (Unit ⊕ Unit) = X.prod X := by ext; simp [Unique.forall_iff]

theorem cross_le : cross X Y B B' ≤ Y.pow _ := rel_le_iff.2 fun x y h => by
  obtain ⟨z, a, b⟩ := rel_relComp.1 h
  rw [pow_eq_prod, rel_prod]; exact ⟨(rel_congruence_iff.1 a).1.1, (rel_congruence_iff.1 b).1.2⟩

theorem relation_inl_eq : (congruenceRel K X Y).comap .inl = X ⊓ K := by ext; rw [mem_comap_inl]; simp

theorem relation_inr_eq : (congruenceRel K X Y).comap .inr = Y ⊓ K := by ext; rw [mem_comap_inr]; simp

theorem map_fst_congruence : (congruenceRel K X Y).map .fst = X ⊓ (Y ⊔ K) := by
  ext x; simp only [mem_map_fst, rel_congruence_iff, mem_inf, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', exists_eq_right]; tauto

section Ranked
variable [Ranked Ω]

theorem excess_finsetInf_le₂ (X : Ω.Sub ι) (s : Finset I) (Y : I → Ω.Sub ι) : exc X (s.inf Y) ≤ ∑ i ∈ s, exc X (Y i) :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ ..)

theorem dist_congruence_le (K X Y K' X' Y' : Ω.Sub Unit) : dist (congruenceRel K X Y) (congruenceRel K' X' Y') ≤ dist X X' + dist Y Y' + dist K K' := by
  grw [congruenceRel, congruenceRel, dist_inf_inf, dist_comap_le, GaussianFoundations.dist_prod]

theorem dist_cross (X Y B C X' Y' B' C' : Ω.Sub Unit) :
    dist (cross X Y B C) (cross X' Y' B' C') ≤ 2 * dist X X' + 2 * dist Y Y' + dist B B' + dist C C' := by
  unfold cross relComp relSymm
  grw [dist_map_le, dist_inf_inf, dist_comap_le, dist_comap_le, dist_comap_le, dist_congruence_le, dist_congruence_le]; linarith

theorem rk_graph_inf_prod (a : Auto Ω) (X Y : Ω.Sub Unit) : rk (a.1.graph ⊓ X.prod Y) = rk (a • X ⊓ Y) := by
  rw [← rk_map_snd_add, show (a.1.graph ⊓ X.prod Y).comap .inl = ⊥ from
    bot_unique ((comap_mono _ inf_le_left).trans (Auto.graphIso a).kernel.le), rk_bot, add_zero]
  congr 1; ext y; rw [mem_map_snd]; simp [Auto.apply_eq, smul_eq_iff_eq_inv_smul]

theorem excess_smul_le (a : Auto Ω) (R : Ω.Sub (Unit ⊕ Unit)) (X Y : Ω.Sub Unit) : exc (a • X) Y ≤ rk X - rk (R ⊓ X.prod Y) + exc R a.1.graph := by
  have := (rk_le_rk_add_excess (R ⊓ X.prod Y) (a.1.graph ⊓ X.prod Y)).trans (add_le_add le_rfl (excess_inf_right_le ..))
  rw [rk_graph_inf_prod] at this; rw [excess_eq_rank_sub_rank_inf₂, Auto.rk_smul]; linarith

theorem exc_smul_le_add_exc_congruence (a : Auto Ω) {V V' : Ω.Sub Unit} (x : X ≤ V) (y : Y ≤ V') : exc (a • X) Y ≤ exc X (Y ⊔ K) + exc (congruenceRel K V V') a.1.graph := by
  have : congruenceRel K X Y ≤ congruenceRel K V V' ⊓ X.prod Y := rel_le_iff.2 fun _ _ h =>
    have h := rel_congruence_iff.1 h; rel_inf.2 ⟨rel_congruence_iff.2 ⟨⟨x h.1.1, y h.1.2⟩, h.2⟩, rel_prod.2 h.1⟩
  have := (rk_map_le .fst _).trans (rk_mono this)
  rw [map_fst_congruence] at this; linarith [excess_smul_le a (congruenceRel K V V') X Y, excess_eq_rank_sub_rank_inf₂ X (Y ⊔ K)]

theorem dist_smul_le_graph (a b : Auto Ω) (X : Ω.Sub Unit) : dist (a • X) (b • X) ≤ dist a.1.graph b.1.graph :=
  (dist_relImage a.1.graph b.1.graph X X).trans (by simp)

end Ranked

variable [Tensor Ω] {S A : Set Site} {k : SubField Ω}

theorem copy_smul (g) (a : Auto Ω) (X : Ω.Sub ι) : Auto.copy g a • perm g X = perm g (a • X) := (Auto.hom_smul a X (perm g).toHom).symm

theorem copy_mem {a : Auto Ω} (h : k a.1.graph) (g) : k (Auto.copy g a).1.graph := by rw [Auto.graph_copy]; exact k.perm_mem g h

theorem exists_copy_off [Countable I] (c : A.Countable) {X : I → Ω.Sub ι} (o : ∀ i, On Aᶜ (X i)) (a : Auto Ω) :
    ∃ g, (∀ i, perm g (X i) = X i) ∧ On Aᶜ (Auto.copy g a).1.graph :=
  (exists_perm_off_family (ι := fun _ => ι) (κ := fun _ : Unit => _) c o fun _ => a.1.graph).imp fun g h => ⟨h.1, Auto.graph_copy g a ▸ h.2 ()⟩

theorem exists_copy_dist [Countable I] (c : A.Countable) {X Y : I → Ω.Sub ι} (x : ∀ i, On Aᶜ (X i)) (y : ∀ i, On Aᶜ (Y i)) (a : Auto Ω) :
    ∃ g, On Aᶜ (Auto.copy g a).1.graph ∧ ∀ i, dist (Auto.copy g a • X i) (Y i) = dist (a • X i) (Y i) :=
  (exists_copy_off c (X := Sum.elim X Y) (Sum.rec x y) a).imp fun g h => ⟨h.2, fun i => by
    rw [← (perm g).dist_eq (a • X i), ← copy_smul, show perm g (X i) = X i from h.1 (.inl i), show perm g (Y i) = Y i from h.1 (.inr i)]⟩

variable [Complete Ω]

theorem exists_smul_eq (r : k.Rich) (x : k X) (y : k Y) (e : rk X = rk Y) (c : A.Countable) (o : On Aᶜ X) (o' : On Aᶜ Y) :
    ∃ a : Auto Ω, k a.1.graph ∧ On Aᶜ a.1.graph ∧ a • X = Y ∧ dist a.1.graph (1 : Auto Ω).1.graph ≤ dist X Y := by
  obtain ⟨f, m, b, i, -, l⟩ := r.exists_auto x y e
  obtain ⟨g, h, z⟩ := exists_copy_off c (X := fun b => cond b X Y) (Bool.rec o' o) (Auto.ofMap f b)
  refine ⟨_, copy_mem (by simpa) g, z, ?_, ?_⟩
  · rw [← show perm g X = X from h true, copy_smul, Auto.smul_unit, Auto.val_ofMap, i]; exact h false
  · rw [← (Auto.copy g).map_one, Auto.graph_copy, Auto.graph_copy, Emb.dist_eq, Lin.Map.dist_graph, dist_eq_two_mul_excess]
    simp only [Auto.val_ofMap, Units.val_one]; linarith

theorem exists_extends (r : k.Rich) {R : Ω.Sub (Unit ⊕ Unit)} (m : k R) (c : A.Countable) (o : On Aᶜ R) :
    ∃ a : Auto Ω, k a.1.graph ∧ On Aᶜ a.1.graph ∧ exc R a.1.graph ≤ rk (R.comap .inl) + rk (R.comap .inr) := by
  obtain ⟨f, m, b, l⟩ := r.exists_bijective_near m
  obtain ⟨g, h, z⟩ := exists_copy_off c (X := fun _ : Unit => R) (fun _ => o) (Auto.ofMap f b)
  refine ⟨_, copy_mem (by simpa) g, z, ?_⟩
  conv_lhs => rw [← h (), Auto.graph_copy, Emb.excess_hom_eq, Auto.val_ofMap]
  rw [dist_comm, dist_eq_two_mul_excess, Lin.Map.rk_graph] at l; linarith

theorem exists_rk_near (r : k.Rich) (x : k X) {t : ℝ} (p : 0 ≤ t) (l : t ≤ 1) (c : A.Countable) (o : On Aᶜ X) :
    ∃ Y, k Y ∧ On Aᶜ Y ∧ rk Y = t ∧ dist X Y = |rk X - t| := by
  obtain ⟨Y, y, e, d⟩ : ∃ Y, k Y ∧ rk Y = t ∧ dist X Y = |rk X - t| := by
    obtain h | h := le_total t (rk X)
    · obtain ⟨Y, y, -, a, e⟩ := r.exists_between (Class.bot _) x bot_le (by rwa [rk_bot]) h
      exact ⟨Y, y, e, by rw [dist_comm, dist_of_le a, e, abs_of_nonneg (by linarith)]⟩
    · obtain ⟨Y, y, a, -, e⟩ := r.exists_between x (Class.top _) le_top h (by simpa)
      exact ⟨Y, y, e, by rw [dist_of_le a, e, abs_sub_comm, abs_of_nonneg (by linarith)]⟩
  obtain ⟨g, h, z⟩ := exists_perm_off c o Y
  exact ⟨_, k.perm_mem g y, z, by simpa using e, by rw [← d, ← (perm g).dist_eq X Y, h]⟩

theorem exists_smul_partition [Fintype I] (r : k.Rich) {Q Q' : Partition Ω I} (q : Q.In k.toClass) (q' : Q'.In k.toClass) (e : ∀ i, rk (Q i) = rk (Q' i))
    (c : A.Countable) (o : Q.In (On Aᶜ)) (o' : Q'.In (On Aᶜ)) : ∃ a : Auto Ω, k a.1.graph ∧ On Aᶜ a.1.graph ∧ ∀ i, a • Q i = Q' i := by
  classical
  choose f m z t using fun i => r.exists_map (E := (Finset.univ.erase i).sup Q) (Class.finsetSup _ fun j _ => q j) (q' i)
    (by rw [Q.rk_sup, ← e, Finset.sum_erase_add _ _ (Finset.mem_univ i), Q.sum_rk]; simp)
  have s (i) : (∑ j, f j).image (Q i) = Q' i := by
    have : (f i).image (Q i) = Q' i := by
      rw [← t, Lin.Map.range, ← Q.sup_eq, ← Finset.insert_erase (Finset.mem_univ i), Finset.sup_insert, ← z, Lin.Map.image_sup, Lin.Map.image_preimage]; simp
    rw [← this]; ext y; simp only [Lin.Map.mem_image, Lin.Map.sum_apply]
    refine exists_congr fun x => and_congr_right fun h => ?_
    rw [Finset.sum_eq_single_of_mem i (by simp) fun j _ n => ?_]
    simpa using (z j).ge (Finset.le_sup (f := Q) (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ i⟩) h)
  have u : Function.Surjective (∑ j, f j : Ω.Map Unit Unit) :=
    (Lin.Map.surjective_iff _).2 (top_unique (Q'.sup_eq.ge.trans (Finset.sup_le fun i _ => s i ▸ Lin.Map.image_mono _ le_top)))
  have u : Function.Bijective (∑ j, f j : Ω.Map Unit Unit) := ⟨(Lin.Map.injective_iff_surjective _ rfl).2 u, u⟩
  obtain ⟨g, a, b⟩ := exists_copy_dist c o o' (Auto.ofMap _ u)
  exact ⟨_, copy_mem (by rw [Auto.val_ofMap]; exact Class.HasMap.sum fun i _ => m i) g, a, fun i =>
    dist_eq_zero.1 (by rw [b, Auto.smul_unit, Auto.val_ofMap, s, dist_self])⟩

end Grand.Twisted
