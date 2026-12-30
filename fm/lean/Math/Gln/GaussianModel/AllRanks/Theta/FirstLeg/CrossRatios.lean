import Gln.GaussianModel.AllRanks.Theta.FirstLeg.Cell
import Gln.GaussianModel.AllRanks.Twisted.Cancellation
import Gln.GaussianModel.AllRanks.Heights.TensorPowers
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Smoothing.AuxiliarySubspace
noncomputable section
namespace Grand.Theta
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Function Twisted
open GaussianFoundations.Integers (constants)
variable {L : Lin} [World L] {G : HaarGroup} {P I : Type} [Fintype I] [MulAction G P] [Points G P] {A A' ψ z : Profile G} {s δ w : ℝ} {T : Frame L G P}
  {x : P} {f : L.Map Unit Unit} {ρ : G → Auto L}

structure IsStage (T : Frame L G P) (x : P) (ψ : Profile G) (w : ℝ) : Prop where
  rich : (constants L).Rich
  free (β β' : Profile G) : (β ⊔ β').about x = β.about x ⊔ β'.about x
  top : T.K 0 = ⊤
  neutral : Neutral (T.K (ψ.about x))
  pos : 0 < w
  width : T.width = ψ.mass + w

structure IsRatio (T : Frame L G P) (x : P) (ψ : Profile G) (w δ s : ℝ) (z : Profile G) (f : L.Map Unit Unit) (ρ : G → Auto L) (A : Profile G) : Prop where
  le : f.image (T.K (ψ.about x)) ≤ T.K (z.about x)
  rk_image : T.unit * (w - δ * w) ≤ rk (f.image (T.K (ψ.about x)))
  zeros : |z.mass - ψ.mass| ≤ δ * w
  cell : |A.mass - w| ≤ δ * w
  disjoint : Disjoint (ψ.about x + z.about x) (A.about x)
  scales : Scales T x (T.K (ψ.about x)) f ρ A s

namespace IsStage
variable (h : IsStage T x ψ w)
include h

theorem rk_eq : rk (T.K (ψ.about x)) = T.unit * w := by simp [T.rk_K, h.width, h.pos.le]

theorem rk_inf_le (r : IsRatio T x ψ w δ s z f ρ A) :
    rk (T.K (ψ.about x) ⊓ T.K (A.about x)) ≤ T.unit * (δ * w) ∧ rk (T.K (z.about x) ⊓ T.K (A.about x)) ≤ T.unit * (2 * (δ * w)) := by
  have ⟨a, b⟩ := Divisor.disjoint_add_left.1 r.disjoint
  have p := T.unit_pos; have := abs_le.1 r.zeros; have := abs_le.1 r.cell
  simp only [← T.K_add a, ← T.K_add b, T.rk_K, Divisor.mass_add, Divisor.mass_about, h.width]
  constructor <;> gcongr <;> apply max_le <;> linarith

variable (c : Cancel T.sites ⊥ (T.K (ψ.about x))) (n : c.In Neutral) (l : δ < 1)

theorem rk_down_le {ι : Type} [Finite ι] {X : L.Sub ι} (o : On c.newᶜ X) (l : rk X ≤ s * (T.unit * w)) : rk (c.down X) ≤ s := by
  have := c.excess_down_le o (Class.bot _)
  simp only [c.down_bot, excess_bot₂, h.rk_eq, rk_bot, sub_zero] at this
  exact this.trans ((div_le_iff₀ (mul_pos T.unit_pos h.pos)).2 l)

include n l

theorem exists_auto [IsRich L] (r : IsRatio T x ψ w δ s z f ρ A) (o : On c.newᶜ f.graph) : ∃ a : Auto L,
    dist a.1.graph (c.down (ratioRel (T.K (A.about x)) (T.K (ψ.about x)) f 1)) ≤ 9 * δ ∧ ∀ (X : InvertibleMatrixClass L) (g : G → ℝ), Continuous g →
      (∀ u ∈ tsupport A, (matrixClass (ρ u) * X).tilt 1 ≤ g u) → (matrixClass a * X).tilt 1 ≤ 9 * δ + 8 * s + w⁻¹ * ∫ u, A u * g u := by
  have ⟨i₁, i₂⟩ := h.rk_inf_le r
  have e := h.rk_eq; have w0 := h.pos; have u0 := T.unit_pos; have cell := abs_le.1 r.cell
  have oR : On c.newᶜ (ratioRel (T.K (A.about x)) (T.K (ψ.about x)) f 1) := ratioRel_mem (c.off_new (T.on_K _)) (c.off_new (T.on_K _)) o (Auto.one_mem _)
  obtain ⟨a, near⟩ : ∃ a : Auto L, dist a.1.graph (c.down (ratioRel (T.K (A.about x)) (T.K (ψ.about x)) f 1)) ≤ 9 * δ := by
    set R := ratioRel (T.K (A.about x)) (T.K (ψ.about x)) f 1
    obtain ⟨a, -, b, d⟩ := IsRich.out.exists_bijective_near (R := c.down R) trivial
    rw [← c.down_comap (by simp), ← c.down_comap (by simp)] at d
    have h₁ := h.rk_down_le c (s := 3 * δ) (Class.comap _ (f := .inl) oR) <| by
      have := f.rk_exact (T.K (ψ.about x) ⊓ f.preimage (T.K (A.about x)))
      rw [Lin.Map.image_inf_preimage] at this
      rw [show R.comap .inl = T.K (ψ.about x) ⊓ f.preimage (T.K (A.about x)) by ext; rw [mem_comap_inl]; simp [R]]
      linarith [rk_mono (inf_le_inf_right (T.K (A.about x)) r.le), f.rk_exact (T.K (ψ.about x)), r.rk_image,
        rk_mono (inf_le_inf_right f.ker (inf_le_left (a := T.K (ψ.about x)) (b := f.preimage (T.K (A.about x)))))]
    have h₂ := h.rk_down_le c (s := δ) (Class.comap _ (f := .inr) oR) <| by
      rw [show R.comap .inr = T.K (ψ.about x) ⊓ T.K (A.about x) by ext; rw [mem_comap_inr]; simp [R]]; linarith
    have h₃ : 1 - δ ≤ rk (c.down R) := by
      have : exc ((T.K (ψ.about x)).prod (T.K (ψ.about x))) ((f.copair (-1)).preimage (T.K (A.about x))) ≤ T.unit * A.mass :=
        (excess_mono₃ (by simp) le_rfl).trans ((Lin.Map.excess_preimage_le₄ ..).trans (excess_top_le_unit_mul_mass h.top A))
      rw [excess_eq_rank_sub_rank_inf₂, ← ratioRel, rk_prod] at this
      rw [c.rk_down_of_le oR (by simp) fun y m => mem_pow.2 (Sum.rec (fun _ => (Lin.Sub.mem_prod.1 m.1).1) fun _ => (Lin.Sub.mem_prod.1 m.1).2),
        rk_bot, le_div_iff₀ (by rw [e, sub_zero]; positivity)]
      nlinarith
    exact ⟨.ofMap a b, by simp only [Auto.val_ofMap, Nat.card_unique, Nat.cast_one] at d ⊢; linarith⟩
  refine ⟨a, near, fun X g cont le => ?_⟩
  obtain ⟨S, cS, oa, of⟩ := Site.exists_large ((eventually_on a.1.graph).and (eventually_on f.graph))
  obtain ⟨b, ob, rfl⟩ := X.exists_off (cS.union (T.countable.union c.countable))
  have key := r.scales.tilt_le h.free h.top (Divisor.mass_pos.1 (by nlinarith)) (by sites) (On.inr (On.inl (T.on_K _))) (On.inl of) ob cont le
  generalize ratioRel _ _ f 1 = R at *
  have comm : c.down (b.1.graph.relComp R) = b.1.graph.relComp (c.down R) := rel_ext fun u v => by
    obtain ⟨v, rfl⟩ := (Auto.bijective b).2 v
    have k (R : L.Sub (Unit ⊕ Unit)) (u v) : (b.1.graph.relComp R).Rel u (b.1 v) ↔ R.Rel u v := by simp [(Auto.bijective b).1.eq_iff]
    refine c.mem_down.trans (.trans (forall_congr' fun i => ?_) ((k ..).trans c.mem_down).symm)
    rw [show (⊥ : L.Sub Unit).pow (Unit ⊕ Unit) = ⊥ by simp, sup_bot_eq, sup_bot_eq, mem_iff_rel, mem_iff_rel, ← k R]
    have := congr($((commute_of_indep (f := .comp (.ofMat (.pull fun _ => i)) c.ψ) ⟨_, Class.HasMap.comp (.ofMat _) (On.inr c.on_ψ), ob⟩).eq) v)
    simp only [Lin.Map.mul_apply, Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app] at this
    exact iff_of_eq (congrArg _ this)
  obtain ⟨D, bdl, lies, best⟩ := exists_tiltHt' zero_le_one (b.1.graph.relComp R)
  have oY := (On c.newᶜ).relComp (On.mono ob (by sites)) oR
  have size := tiltHt_le zero_le_one (c.down_mem_class n Bdl.bot bdl) (c.down (b.1.graph.relComp R))
  grw [c.ht_down_le n Neutral.bot bdl (lies _ oY), c.dist_down_le (lies _ oY) oY, rk_bot, sub_zero, e, ← mul_div_assoc, ← add_div, best, key, comm] at size
  grw [mul_comm, ← matrixClass_mul_of_indep (Indep.symm ⟨_, On.inl oa, ob⟩), InvertibleMatrixClass.tilt_matrixClass, tiltHt_le_add zero_le_one _ (b.1.graph.relComp (c.down R)), size, Auto.graph_mul,
    dist_relComp, near, dist_self]
  simp only [mul_left_comm _ T.unit, integral_const_mul, mul_div_mul_left _ _ u0.ne']
  simp only [mul_add (A _)]
  rw [integral_add (by exact integrable_smul A cont) (A.integrable.mul_const _), integral_mul_const, ← Divisor.mass_eq_integral, add_div, inv_mul_eq_div]
  have : A.mass * (4 * s) / w ≤ 8 * s := (div_le_iff₀ w0).2 (by nlinarith [r.scales.pos, mul_pos r.scales.pos w0])
  linarith

omit n l in
theorem dist_cross (r : IsRatio T x ψ w δ s z f ρ A) (r' : IsRatio T x ψ w δ s z f ρ A') {a b : Auto L}
    (d : dist a.1.graph (c.down (ratioRel (T.K (A.about x)) (T.K (ψ.about x)) f 1)) ≤ 9 * δ)
    (d' : dist b.1.graph (c.down (ratioRel (T.K (A'.about x)) (T.K (ψ.about x)) f 1)) ≤ 9 * δ) :
    dist (a * b⁻¹).1.graph (c.down (cross (T.K (z.about x)) (T.K (ψ.about x)) (T.K (A.about x)) (T.K (A'.about x)))) ≤ 39 * δ := by
  have o (E) := c.off_new (T.on_K E)
  set Y := cross (T.K (z.about x)) (T.K (ψ.about x)) (T.K (A.about x)) (T.K (A'.about x))
  have slack (K X Y : L.Sub Unit) : (congruenceRel K X Y).comap .inr = Y ⊓ K := by ext; rw [mem_comap_inr]; simp
  have h₁ := h.rk_down_le c (X := Y) (s := 1 + 3 * δ) (Class.relComp _ (link_mem (o _) (o _) (o _)) (link_mem (o _) (o _) (o _))) <| by
    have dom : Y.map .fst ≤ T.K (ψ.about x) := fun u m => by obtain ⟨v, m⟩ := mem_map_fst.1 m; simp [Y, cross] at m; tauto
    have : rk (Y.comap .inr) ≤ T.unit * (2 * (δ * w)) - 0 + T.unit * (δ * w) := by
      simp only [Y, cross]
      rw [← relImage_bot, relImage_relComp, relImage_bot, rk_relImage, slack, slack]
      exact add_le_add (sub_le_sub ((rk_mono inf_le_left).trans (h.rk_inf_le r').2) (rk_nonneg _)) (h.rk_inf_le r).1
    linarith [rk_map_fst_add Y, rk_mono dom, h.rk_eq]
  have le : (c.down (ratioRel (T.K (A.about x)) (T.K (ψ.about x)) f 1)).relComp (c.down (ratioRel (T.K (A'.about x)) (T.K (ψ.about x)) f 1)).relSymm ≤ c.down Y :=
    rel_le_iff.2 fun u v m => c.mem_down.2 fun i => by
      obtain ⟨y, m, m'⟩ := rel_relComp.1 m
      replace m := c.mem_down.1 (rel_relSymm.1 m) i
      replace m' := c.mem_down.1 m' i
      rw [show (⊥ : L.Sub Unit).pow (Unit ⊕ Unit) = ⊥ by simp, sup_bot_eq, mem_iff_rel] at m m' ⊢
      rw [rel_ratioRel] at m m'
      have := r.le (Lin.Map.mem_image.2 ⟨_, m.1.1, rfl⟩)
      exact rel_relComp.2 ⟨_, rel_congruence_iff.2 ⟨⟨m.1.2, this⟩, sub_mem_comm_iff.1 m.2⟩, rel_congruence_iff.2 ⟨⟨this, m'.1.2⟩, m'.2⟩⟩
  have h₂ : exc (a * b⁻¹).1.graph (c.down Y) ≤ 9 * δ + 9 * δ := by
    grw [← le, excess_le_dist₂, Auto.graph_mul, Auto.graph_inv, dist_relComp, d, relSymm, relSymm, dist_comap_le, d']
  rw [dist_eq_two_mul_excess, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one]; linarith

omit n in
theorem exists_presents [IsRich L] {z A : I → Profile G} {f : I → L.Map Unit Unit} {ρ : I → G → Auto L} {Q : Partition L I} (q : Q.In Neutral) (o : Q.In (On T.sitesᶜ))
    (r : ∀ i, IsRatio T x ψ w δ s (z i) (f i) (ρ i) (A i)) (r' : ∀ i, IsRatio T x ψ w δ s (z i) (f i) (ρ i) A') : ∃ a b : Auto L,
      Presents (constants L) (39 * δ) (Q.mix fun i => cross (T.K ((z i).about x)) (T.K (ψ.about x)) (T.K ((A i).about x)) (T.K (A'.about x))) (a * b⁻¹) ∧
      HasLaw (matrixClass a) (fun i => rk (Q i) * w⁻¹) A (fun i u => matrixClass (ρ i u)) (9 * δ + 8 * s) ∧
      HasLaw (matrixClass b) (fun i => rk (Q i) * w⁻¹) (fun _ => A') (fun i u => matrixClass (ρ i u)) (9 * δ + 8 * s) := by
  obtain ⟨S, cS, oq, of⟩ := Site.exists_large ((eventually_all.2 fun i => eventually_on (Q i)).and (eventually_all.2 fun i => eventually_on (f i).graph))
  obtain ⟨c, n, j⟩ := h.rich.exists_cancel (E' := ⊥) (Class.bot _) h.neutral
    (bot_le.lt_of_ne fun e => (mul_pos T.unit_pos h.pos).ne (by rw [← h.rk_eq, ← e, rk_bot])) T.countable (Class.bot _) (T.on_K _) cS
  have off {ι : Type} [Finite ι] {X : L.Sub ι} (o : On S X) := On.mono o j.symm.subset_compl_right
  have oq' : Q.In (On (T.sitesᶜ ∩ S)) := fun i => On.inter (o i) (oq i)
  have away : Q.In (On (T.sites ∪ c.new)ᶜ) := oq'.subset (by sites)
  set Y := fun i => cross (T.K ((z i).about x)) (T.K (ψ.about x)) (T.K ((A i).about x)) (T.K (A'.about x))
  have oY (i) : On T.sites (Y i) := Class.relComp _ (link_mem (T.on_K _) (T.on_K _) (T.on_K _)) (link_mem (T.on_K _) (T.on_K _) (T.on_K _))
  have oD (i) : On (T.sites ∪ c.new) (c.down (Y i)) := c.on_down_of_subset (On.inl (oY i)) (by simp) (by simp)
  choose a d law using fun i => h.exists_auto c n l (r i) (off (of i))
  choose b d' law' using fun i => h.exists_auto c n l (r' i) (off (of i))
  obtain ⟨g, fix, og⟩ := exists_perm_off_family (cS.mono (Set.inter_subset_right (s := T.sitesᶜ))) (fun i => On.mono (oD i) (by sites))
    (κ := fun _ => Unit ⊕ Unit) fun i : I ⊕ I => (Sum.elim a b i).1.graph
  have oa (i) : Q.Off (Auto.copy g (a i)).1.graph := Auto.graph_copy g (a i) ▸ oq'.off (og (.inl i))
  have ob (i) : Q.Off (Auto.copy g (b i)).1.graph := Auto.graph_copy g (b i) ▸ oq'.off (og (.inr i))
  obtain ⟨m, e⟩ := Auto.exists_mix oa
  obtain ⟨m', e'⟩ := Auto.exists_mix ob
  refine ⟨m, m', Presents.of_down c h.rich n (Q.mix_le_iff'.2 fun i => inf_le_of_left_le fun u k => ?_)
    (Partition.In.mix (fun i => off (oq i)) fun i => c.off_new (oY i)) ?_, fun X g c le => ?_, fun X g c le => ?_⟩
  · obtain ⟨_, k, k'⟩ := rel_relComp.1 (mem_iff_rel.1 k)
    exact mem_pow.2 (Sum.rec (fun _ => (rel_congruence_iff.1 k).1.1) fun _ => (rel_congruence_iff.1 k').1.2)
  · have : (m * m'⁻¹).1.graph = Q.mix fun i => (Auto.copy g (a i) * (Auto.copy g (b i))⁻¹).1.graph := by
      simp only [Auto.graph_mul, Auto.graph_inv, e, e', relComp, relSymm, ← Q.mix_comap, ← Q.mix_inf]
      exact (Q.mix_map _ fun i => by have := oa i; have := ob i; in_class).symm
    rw [← Anchored.Smoothing.down_mix c away fun i => o.off_compl (oY i), this]
    refine Q.dist_mix_le (fun i => away.off_compl (oD i)) (fun i => Auto.mul_mem (oa i) (Auto.inv_mem (ob i))) fun i => ?_
    rw [← map_inv, ← map_mul, Auto.graph_copy, ← fix, Emb.dist_eq, dist_comm]
    exact h.dist_cross c (r i) (r' i) (d i) (d' i)
  · simp only [InvertibleMatrixClass.tilt_mix zero_le_one q oa e, matrixClass_copy]
    exact (Q.mean_le_mean fun i _ => law i X _ (c i) (le i)).trans (by simp [mul_add, Finset.sum_add_distrib, avg, mul_assoc])
  · simp only [InvertibleMatrixClass.tilt_mix zero_le_one q ob e', matrixClass_copy]
    exact (Q.mean_le_mean fun i _ => law' i X _ (c i) (le i)).trans (by simp [mul_add, Finset.sum_add_distrib, avg, mul_assoc])

end IsStage
end Grand.Theta
